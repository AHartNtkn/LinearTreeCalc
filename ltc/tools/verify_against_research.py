#!/usr/bin/env python3
"""Cross-verify the Rust `ltc` VM against the recorded ground-truth evaluations in
Research/tree_layer_calculus_research.zip (release/balanced_capture/):

  1. iteration_examples.json: all 11 bare Repeat + all 11 plain Repeat runs (22 runs)
     verifying exact output tree, exact contraction work, and exact physical
     allocated/reclaimed record budgets.
  2. compiler_examples.json: all 23 recorded raw program evaluations verifying
     exact output tree and exact contraction work.
"""
from __future__ import annotations

import json
import re
import subprocess
import tempfile
import zipfile
from pathlib import Path


def raw_json_to_delta(node, paren: bool = False) -> str:
    if node == ["D"]:
        return "Δ"
    assert node[0] == "A", node
    inner = f"{raw_json_to_delta(node[1], False)} {raw_json_to_delta(node[2], True)}"
    return f"({inner})" if paren else inner


def parse_lsf_to_raw_json(s: str):
    s = s.replace(" ", "")
    pos = [0]

    def parse():
        ch = s[pos[0]]
        if ch == "L":
            pos[0] += 1
            return ["D"]
        if ch == "S":
            assert s[pos[0] + 1] == "("
            pos[0] += 2
            x = parse()
            assert s[pos[0]] == ")"
            pos[0] += 1
            return ["A", ["D"], x]
        if ch == "F":
            assert s[pos[0] + 1] == "("
            pos[0] += 2
            x = parse()
            assert s[pos[0]] == ","
            pos[0] += 1
            y = parse()
            assert s[pos[0]] == ")"
            pos[0] += 1
            return ["A", ["A", ["D"], x], y]
        raise ValueError(f"Unexpected char {ch} at {pos[0]} in {s}")

    res = parse()
    assert pos[0] == len(s)
    return res


def run_evals(ltc_bin: Path, exprs: list[str]) -> tuple[list[str], list[tuple[int, int, int]]]:
    lines = [f"eval {e}" for e in exprs]
    with tempfile.TemporaryDirectory() as td:
        f = Path(td) / "verify.ltc"
        f.write_text("\n".join(lines) + "\n", encoding="utf-8")
        proc = subprocess.run(
            [str(ltc_bin), "run", str(f), "--format", "raw", "--stats"],
            capture_output=True,
            text=True,
            check=True,
        )
    outs = proc.stdout.splitlines()
    assert len(outs) == len(exprs), (len(outs), len(exprs))

    stats = []
    err_lines = proc.stderr.splitlines()
    i = 0
    while i < len(err_lines):
        m1 = re.match(r"^--- stats: (\d+) steps ", err_lines[i])
        if m1:
            steps = int(m1.group(1))
            m2 = re.match(
                r"^\s+physical record budget: \+(\d+) allocated, -(\d+) reclaimed$",
                err_lines[i + 1],
            )
            assert m2, err_lines[i + 1]
            stats.append((steps, int(m2.group(1)), int(m2.group(2))))
            i += 2
        else:
            i += 1
    assert len(stats) == len(exprs), (len(stats), len(exprs))
    return outs, stats


def main():
    repo_root = Path(__file__).resolve().parents[2]
    ltc_bin = repo_root / "ltc" / "target" / "release" / "ltc"
    if not ltc_bin.exists():
        subprocess.run(["cargo", "build", "--release"], cwd=repo_root / "ltc", check=True)

    zip_path = repo_root / "Research" / "tree_layer_calculus_research.zip"
    with zipfile.ZipFile(zip_path) as z:
        it = json.loads(z.read("tree_layer_calculus/release/balanced_capture/iteration_examples.json"))
        ce = json.loads(z.read("tree_layer_calculus/release/balanced_capture/compiler_examples.json"))

    # 1. Verify all 22 Repeat iteration examples (bare + plain)
    it_exprs = []
    it_expected = []
    for ev in it["evaluations"]:
        cb_name = ev["callback"]
        inp_delta = raw_json_to_delta(ev["input"], paren=True)
        for kind, prog_key, exp_out_key in [
            ("bare", "Repeat", "expected_bare_output"),
            ("plain", "RepeatPlain", "expected_plain_output"),
        ]:
            prog_delta = raw_json_to_delta(it["normal_programs"][cb_name][prog_key], paren=True)
            it_exprs.append(f"{prog_delta} {inp_delta}")
            sched = ev[kind]["schedules"][0]
            it_expected.append((
                f"{cb_name}/{ev['input_name']}/{kind}",
                raw_json_to_delta(ev[exp_out_key], paren=False),
                ev[kind]["work"],
                sched["transition_allocations"],
                sched["reclaimed"],
            ))

    outs, stats = run_evals(ltc_bin, it_exprs)
    for (label, exp_out, exp_work, exp_alloc, exp_reclaim), got_out, (steps, alloc, reclaim) in zip(
        it_expected, outs, stats
    ):
        assert got_out == exp_out, f"Output mismatch for {label}:\n  got: {got_out}\n  exp: {exp_out}"
        assert steps == exp_work, f"Work mismatch for {label}: {steps} != {exp_work}"
        assert alloc == exp_alloc, f"Alloc mismatch for {label}: {alloc} != {exp_alloc}"
        assert reclaim == exp_reclaim, f"Reclaim mismatch for {label}: {reclaim} != {exp_reclaim}"
    print(f"PASS: All {len(it_expected)} balanced_capture Repeat iteration runs match 100% bit-for-bit (output, work, +alloc, -reclaim)!")

    # 2. Verify all 23 compiler_examples.json raw program runs
    ce_exprs = []
    ce_expected = []
    for ev in ce["evaluations"]:
        pname = ev["program"]
        prog_delta = raw_json_to_delta(ce["programs"][pname], paren=True)
        inp_raw = parse_lsf_to_raw_json(ev["input"])
        out_raw = parse_lsf_to_raw_json(ev["output"])
        ce_exprs.append(f"{prog_delta} {raw_json_to_delta(inp_raw, paren=True)}")
        ce_expected.append((
            f"{pname}({ev['input']})",
            raw_json_to_delta(out_raw, paren=False),
            ev["work"],
        ))

    outs2, stats2 = run_evals(ltc_bin, ce_exprs)
    for (label, exp_out, exp_work), got_out, (steps, _, _) in zip(ce_expected, outs2, stats2):
        assert got_out == exp_out, f"Output mismatch for {label}:\n  got: {got_out}\n  exp: {exp_out}"
        assert steps == exp_work, f"Work mismatch for {label}: {steps} != {exp_work}"
    print(f"PASS: All {len(ce_expected)} balanced_capture compiler_examples runs match 100% bit-for-bit (output & work)!")


if __name__ == "__main__":
    main()
