use crate::bigint::BigUint;
use crate::term::RawTerm;

/// Cached table of Catalan numbers `C_n` and prefix sums `P_n = sum_{k<n} C_k`.
#[derive(Debug, Clone)]
pub struct CatalanTable {
    catalan: Vec<BigUint>,
    prefix: Vec<BigUint>,
}

impl Default for CatalanTable {
    fn default() -> Self {
        Self::new()
    }
}

impl CatalanTable {
    pub fn new() -> Self {
        Self {
            catalan: vec![BigUint::from_u64(1)],
            prefix: vec![BigUint::zero(), BigUint::from_u64(1)],
        }
    }

    pub fn ensure(&mut self, n: usize) {
        while self.catalan.len() <= n {
            let k = self.catalan.len() - 1;
            let numer = self.catalan[k].mul_u64(2 * (2 * (k as u64) + 1));
            let (next, rem) = numer.div_rem_u64((k as u64) + 2);
            debug_assert_eq!(rem, 0);
            let next_prefix = self.prefix.last().unwrap().add(&next);
            self.catalan.push(next);
            self.prefix.push(next_prefix);
        }
    }

    /// Exact bijection: `RawTerm` -> `BigUint` (`N >= 0`).
    pub fn tree_to_nat(&mut self, term: &RawTerm) -> BigUint {
        let total_n = term.internal_nodes();
        self.ensure(total_n);

        enum Frame<'a> {
            Visit(&'a RawTerm),
            Combine,
        }
        let mut stack = vec![Frame::Visit(term)];
        let mut results: Vec<(usize, BigUint)> = Vec::new();

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Visit(t) => match t {
                    RawTerm::Delta => results.push((0, BigUint::zero())),
                    RawTerm::App(l, r) => {
                        stack.push(Frame::Combine);
                        stack.push(Frame::Visit(r));
                        stack.push(Frame::Visit(l));
                    }
                },
                Frame::Combine => {
                    let (m, rr) = results.pop().unwrap();
                    let (k, rl) = results.pop().unwrap();
                    let n = 1 + k + m;
                    let mut rank = self.offset_sum(n, k);
                    if !rl.is_zero() {
                        rank.add_assign(&rl.mul(&self.catalan[m]));
                    }
                    rank.add_assign(&rr);
                    results.push((n, rank));
                }
            }
        }

        let (n, rank) = results.pop().unwrap();
        debug_assert_eq!(n, total_n);
        self.prefix[n].add(&rank)
    }

    fn offset_sum(&self, n: usize, k: usize) -> BigUint {
        if k == 0 {
            return BigUint::zero();
        }
        if k <= n / 2 {
            let mut acc = BigUint::zero();
            for j in 0..k {
                acc.add_assign(&self.catalan[j].mul(&self.catalan[n - 1 - j]));
            }
            acc
        } else {
            let mut tail = BigUint::zero();
            for j in k..n {
                tail.add_assign(&self.catalan[j].mul(&self.catalan[n - 1 - j]));
            }
            self.catalan[n].sub(&tail)
        }
    }

    /// Exact inverse of `tree_to_nat`.
    pub fn nat_to_tree(&mut self, nat: &BigUint) -> RawTerm {
        let mut n = 0usize;
        loop {
            self.ensure(n);
            if nat < &self.prefix[n + 1] {
                break;
            }
            n += 1;
        }
        let r = nat.sub(&self.prefix[n]);

        enum Task {
            Unrank(usize, BigUint),
            BuildApp,
        }
        let mut stack = vec![Task::Unrank(n, r)];
        let mut built: Vec<RawTerm> = Vec::new();

        while let Some(task) = stack.pop() {
            match task {
                Task::Unrank(size, rank) => {
                    if size == 0 {
                        debug_assert!(rank.is_zero());
                        built.push(RawTerm::Delta);
                        continue;
                    }
                    let (k, rem) = self.find_split(size, rank);
                    let m = size - 1 - k;
                    let (rl, rr) = rem.div_rem(&self.catalan[m]);
                    stack.push(Task::BuildApp);
                    stack.push(Task::Unrank(m, rr));
                    stack.push(Task::Unrank(k, rl));
                }
                Task::BuildApp => {
                    let r = built.pop().unwrap();
                    let l = built.pop().unwrap();
                    built.push(RawTerm::app(l, r));
                }
            }
        }

        built.pop().unwrap()
    }

    fn find_split(&self, n: usize, mut rank: BigUint) -> (usize, BigUint) {
        let mut lo = 0usize;
        let mut hi = n - 1;
        let mut rem_total = self.catalan[n].clone();

        loop {
            let term_lo = self.catalan[lo].mul(&self.catalan[n - 1 - lo]);
            if rank < term_lo {
                return (lo, rank);
            }
            rank.sub_assign(&term_lo);
            rem_total.sub_assign(&term_lo);
            lo += 1;
            debug_assert!(lo <= hi);

            let term_hi = if lo == hi {
                rem_total.clone()
            } else {
                self.catalan[hi].mul(&self.catalan[n - 1 - hi])
            };
            let threshold = rem_total.sub(&term_hi);
            if rank >= threshold {
                rank.sub_assign(&threshold);
                return (hi, rank);
            }
            rem_total = threshold;
            hi -= 1;
        }
    }

    /// Bijective raw-tree serialization: `RawTerm <-> Vec<u8>`.
    pub fn encode(&mut self, term: &RawTerm) -> Vec<u8> {
        self.tree_to_nat(term).to_bijective_bytes()
    }

    /// Exact inverse of `encode`. Every byte slice decodes to a unique raw tree.
    pub fn decode(&mut self, bytes: &[u8]) -> RawTerm {
        let nat = BigUint::from_bijective_bytes(bytes);
        self.nat_to_tree(&nat)
    }
}

pub fn encode_raw(term: &RawTerm) -> Vec<u8> {
    CatalanTable::new().encode(term)
}

pub fn decode_raw(bytes: &[u8]) -> RawTerm {
    CatalanTable::new().decode(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    fn all_trees(n: usize) -> Vec<RawTerm> {
        if n == 0 {
            return vec![RawTerm::Delta];
        }
        let mut out = Vec::new();
        for k in 0..n {
            let lefts = all_trees(k);
            let rights = all_trees(n - 1 - k);
            for l in &lefts {
                for r in &rights {
                    out.push(RawTerm::app(l.clone(), r.clone()));
                }
            }
        }
        out
    }

    #[test]
    fn exhaustive_bijection_up_to_n7() {
        let mut table = CatalanTable::new();
        let mut expected_nat = 0u64;
        let mut seen = HashSet::new();
        for n in 0..=7 {
            for t in all_trees(n) {
                let nat = table.tree_to_nat(&t);
                assert_eq!(nat.to_u64(), Some(expected_nat));
                assert_eq!(table.nat_to_tree(&nat), t);
                let bytes = table.encode(&t);
                assert!(seen.insert(bytes.clone()));
                assert_eq!(table.decode(&bytes), t);
                expected_nat += 1;
            }
        }
        assert_eq!(expected_nat, 626);
    }

    #[test]
    fn arbitrary_bytes_roundtrip() {
        let mut table = CatalanTable::new();
        for s in [&[][..], &[0], &[255], &[0, 0], b"tree-layer-125", &[0xDE, 0xAD, 0xBE, 0xEF]] {
            let t = table.decode(s);
            assert_eq!(table.encode(&t).as_slice(), s);
        }
    }
}
