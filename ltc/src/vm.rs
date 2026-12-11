use crate::rules_gen::{
    dispatch_apply, RuleId, FIRST_DYNAMIC, FORK_STATE, NUM_RULE_LABELS, RULE_ALLOC_RECORDS,
    RULE_EDIT_COST, RULE_EDIT_TWO_BLOCK, RULE_NAMES, RULE_RECLAIM_RECORDS, STATIC_NODES,
    STEM_STATE, TAG_L,
};
use crate::term::RawTerm;
use std::fmt;

/// Handle into the VM's flat node arena.
///
/// Invariant:
///   - `0` is an unused sentinel.
///   - `1..FIRST_DYNAMIC` are the immutable, subtree-closed static constant nodes (`TAG_L` = `Δ`).
///   - `FIRST_DYNAMIC..` are uniquely owned dynamic `S(x)` or `F(x, y)` nodes recycled via a free-list.
///   - No dynamic node (`>= FIRST_DYNAMIC`) is ever structurally equal to any static constant.
pub type NodeId = u32;

/// 8-byte native tree node.
/// - `id == TAG_L`: `L` (`Δ`)
/// - `left == 0` (`id != TAG_L`): `S(right)` (`Δ right`)
/// - `left != 0`: `F(left, right)` (`Δ left right`)
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Node {
    pub left: NodeId,
    pub right: NodeId,
}

/// Continuation stack frame for zero-recursion evaluation.
#[derive(Clone, Copy, Debug)]
pub enum Cont {
    ApplyArg(NodeId),
    ApplyFunc(NodeId),
    MakeStem,
    MakeForkWithLeft(NodeId),
    MakeForkWithRight(NodeId),
    SaveAndApply(NodeId, NodeId),
    MakeForkSaved,
    ApplySaved,
    EvalRawRightAndApply(u32),
}

/// Result of one rule dispatch step.
#[derive(Clone, Copy, Debug)]
pub enum Step {
    Value(NodeId),
    TailApply(NodeId, NodeId),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VmError {
    StepLimitExceeded(u64),
}

impl fmt::Display for VmError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VmError::StepLimitExceeded(limit) => {
                write!(f, "reduction step limit exceeded ({} steps)", limit)
            }
        }
    }
}

impl std::error::Error for VmError {}

#[derive(Debug, Clone)]
pub struct RunStats {
    pub steps: u64,
    pub peak_live_nodes: usize,
    pub total_arena_allocs: u64,
    pub histogram: Option<[u64; NUM_RULE_LABELS]>,
}

impl RunStats {
    /// Exact strategy-independent primary ordered-forest edit distance (`sum_r h(r) * edit_cost(r)`).
    pub fn intrinsic_edit_cost(&self) -> Option<u64> {
        self.histogram.map(|h| {
            h.iter()
                .enumerate()
                .map(|(i, &cnt)| cnt * (RULE_EDIT_COST[i] as u64))
                .sum()
        })
    }

    /// Exact strategy-independent two-block edit-cost upper bound (`sum_r h(r) * two_block(r)`).
    pub fn two_block_edit_cost(&self) -> Option<u64> {
        self.histogram.map(|h| {
            h.iter()
                .enumerate()
                .map(|(i, &cnt)| cnt * (RULE_EDIT_TWO_BLOCK[i] as u64))
                .sum()
        })
    }

    pub fn physical_alloc_records(&self) -> Option<u64> {
        self.histogram.map(|h| {
            h.iter()
                .enumerate()
                .map(|(i, &cnt)| cnt * (RULE_ALLOC_RECORDS[i] as u64))
                .sum()
        })
    }

    pub fn physical_reclaim_records(&self) -> Option<u64> {
        self.histogram.map(|h| {
            h.iter()
                .enumerate()
                .map(|(i, &cnt)| cnt * (RULE_RECLAIM_RECORDS[i] as u64))
                .sum()
        })
    }

    pub fn top_rules(&self) -> Vec<(&'static str, u64)> {
        let Some(h) = self.histogram else {
            return Vec::new();
        };
        let mut pairs: Vec<_> = h
            .iter()
            .enumerate()
            .filter(|(_, &c)| c > 0)
            .map(|(i, &c)| (RULE_NAMES[i], c))
            .collect();
        pairs.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(b.0)));
        pairs
    }
}

#[derive(Debug, Clone, Default)]
pub struct RunConfig {
    pub max_steps: Option<u64>,
    pub track_histogram: bool,
}

#[derive(Clone, Copy, Debug)]
enum RawNode {
    Delta,
    App(u32, u32),
}

/// High-efficiency linear arena spine VM for the 129-rule intrinsic-edit calculus.
pub struct Vm {
    pub(crate) nodes: Vec<Node>,
    free_list: Vec<NodeId>,
    pub(crate) conts: Vec<Cont>,
    saved: Vec<NodeId>,
    raw_nodes: Vec<RawNode>,

    steps: u64,
    live_dynamic: usize,
    peak_live_dynamic: usize,
    total_allocs: u64,
    track_histogram: bool,
    histogram: [u64; NUM_RULE_LABELS],
}

impl Default for Vm {
    fn default() -> Self {
        Self::new()
    }
}

impl Vm {
    pub fn new() -> Self {
        let mut nodes = Vec::with_capacity(4096);
        for &(left, right) in &STATIC_NODES {
            nodes.push(Node { left, right });
        }
        debug_assert_eq!(nodes.len(), FIRST_DYNAMIC as usize);
        Self {
            nodes,
            free_list: Vec::with_capacity(1024),
            conts: Vec::with_capacity(512),
            saved: Vec::with_capacity(128),
            raw_nodes: Vec::new(),
            steps: 0,
            live_dynamic: 0,
            peak_live_dynamic: 0,
            total_allocs: 0,
            track_histogram: false,
            histogram: [0; NUM_RULE_LABELS],
        }
    }

    #[inline(always)]
    pub(crate) fn alloc_node(&mut self, left: NodeId, right: NodeId) -> NodeId {
        self.live_dynamic += 1;
        if self.live_dynamic > self.peak_live_dynamic {
            self.peak_live_dynamic = self.live_dynamic;
        }
        self.total_allocs += 1;
        if let Some(id) = self.free_list.pop() {
            self.nodes[id as usize] = Node { left, right };
            id
        } else {
            let id = self.nodes.len() as NodeId;
            self.nodes.push(Node { left, right });
            id
        }
    }

    #[inline(always)]
    pub(crate) fn free_node(&mut self, id: NodeId) {
        if id >= FIRST_DYNAMIC {
            self.live_dynamic -= 1;
            self.free_list.push(id);
        }
    }

    #[inline(always)]
    pub(crate) fn mk_stem(&mut self, x: NodeId) -> NodeId {
        if x < FIRST_DYNAMIC {
            let st = STEM_STATE[x as usize];
            if st != 0 {
                return st as NodeId;
            }
        }
        self.alloc_node(0, x)
    }

    #[inline(always)]
    pub(crate) fn mk_fork(&mut self, x: NodeId, y: NodeId) -> NodeId {
        if x < FIRST_DYNAMIC && y < FIRST_DYNAMIC {
            let st = FORK_STATE[x as usize][y as usize];
            if st != 0 {
                return st as NodeId;
            }
        }
        self.alloc_node(x, y)
    }

    #[inline(always)]
    pub(crate) fn unpack_stem(&self, id: NodeId) -> Option<NodeId> {
        if id == TAG_L {
            return None;
        }
        let n = self.nodes[id as usize];
        if n.left == 0 {
            Some(n.right)
        } else {
            None
        }
    }

    #[inline(always)]
    pub(crate) fn unpack_fork(&self, id: NodeId) -> Option<(NodeId, NodeId)> {
        let n = self.nodes[id as usize];
        if n.left != 0 {
            Some((n.left, n.right))
        } else {
            None
        }
    }

    #[inline(always)]
    pub(crate) fn record_rule(&mut self, rule: RuleId) {
        self.steps += 1;
        if self.track_histogram {
            self.histogram[rule as usize] += 1;
        }
    }

    pub fn live_dynamic_nodes(&self) -> usize {
        self.live_dynamic
    }

    pub fn count_dynamic_nodes(&self, root: NodeId) -> usize {
        let mut count = 0usize;
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            if id < FIRST_DYNAMIC {
                continue;
            }
            count += 1;
            let n = self.nodes[id as usize];
            if n.left == 0 {
                stack.push(n.right);
            } else {
                stack.push(n.left);
                stack.push(n.right);
            }
        }
        count
    }

    pub fn release_tree(&mut self, root: NodeId) {
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            if id < FIRST_DYNAMIC {
                continue;
            }
            let n = self.nodes[id as usize];
            self.free_node(id);
            if n.left == 0 {
                stack.push(n.right);
            } else {
                stack.push(n.left);
                stack.push(n.right);
            }
        }
    }

    pub fn export_raw(&self, root: NodeId) -> RawTerm {
        enum Task {
            Visit(NodeId),
            BuildStem,
            BuildFork,
        }
        let mut stack = vec![Task::Visit(root)];
        let mut out: Vec<RawTerm> = Vec::new();

        while let Some(task) = stack.pop() {
            match task {
                Task::Visit(id) => {
                    if id == TAG_L {
                        out.push(RawTerm::Delta);
                    } else {
                        let n = self.nodes[id as usize];
                        if n.left == 0 {
                            stack.push(Task::BuildStem);
                            stack.push(Task::Visit(n.right));
                        } else {
                            stack.push(Task::BuildFork);
                            stack.push(Task::Visit(n.right));
                            stack.push(Task::Visit(n.left));
                        }
                    }
                }
                Task::BuildStem => {
                    let x = out.pop().unwrap();
                    out.push(RawTerm::stem(x));
                }
                Task::BuildFork => {
                    let y = out.pop().unwrap();
                    let x = out.pop().unwrap();
                    out.push(RawTerm::fork(x, y));
                }
            }
        }
        out.pop().unwrap()
    }

    fn load_raw(&mut self, term: &RawTerm) -> u32 {
        self.raw_nodes.clear();
        enum Frame<'a> {
            Visit(&'a RawTerm),
            BuildApp,
        }
        let mut stack = vec![Frame::Visit(term)];
        let mut ids: Vec<u32> = Vec::new();

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Visit(t) => match t {
                    RawTerm::Delta => {
                        let id = self.raw_nodes.len() as u32;
                        self.raw_nodes.push(RawNode::Delta);
                        ids.push(id);
                    }
                    RawTerm::App(l, r) => {
                        stack.push(Frame::BuildApp);
                        stack.push(Frame::Visit(r));
                        stack.push(Frame::Visit(l));
                    }
                },
                Frame::BuildApp => {
                    let r = ids.pop().unwrap();
                    let l = ids.pop().unwrap();
                    let id = self.raw_nodes.len() as u32;
                    self.raw_nodes.push(RawNode::App(l, r));
                    ids.push(id);
                }
            }
        }
        ids.pop().unwrap()
    }

    fn reset_arena(&mut self) {
        self.nodes.truncate(FIRST_DYNAMIC as usize);
        self.free_list.clear();
        self.conts.clear();
        self.saved.clear();
        self.live_dynamic = 0;
    }

    pub fn eval(&mut self, term: &RawTerm, config: &RunConfig) -> Result<(RawTerm, RunStats), VmError> {
        let root_raw = self.load_raw(term);
        self.conts.clear();
        self.saved.clear();
        self.steps = 0;
        self.peak_live_dynamic = self.live_dynamic;
        self.total_allocs = 0;
        self.track_histogram = config.track_histogram;
        if self.track_histogram {
            self.histogram = [0; NUM_RULE_LABELS];
        }
        let limit = config.max_steps.unwrap_or(u64::MAX);

        enum State {
            EvalRaw(u32),
            Apply(NodeId, NodeId),
            Return(NodeId),
        }

        let mut state = State::EvalRaw(root_raw);
        let result_id = loop {
            match state {
                State::EvalRaw(rid) => match self.raw_nodes[rid as usize] {
                    RawNode::Delta => {
                        state = State::Return(TAG_L);
                    }
                    RawNode::App(l, r) => {
                        if matches!(self.raw_nodes[l as usize], RawNode::Delta) {
                            self.conts.push(Cont::MakeStem);
                            state = State::EvalRaw(r);
                        } else {
                            self.conts.push(Cont::EvalRawRightAndApply(r));
                            state = State::EvalRaw(l);
                        }
                    }
                },
                State::Apply(func, arg) => {
                    if func == TAG_L {
                        state = State::Return(self.mk_stem(arg));
                    } else {
                        let node = self.nodes[func as usize];
                        self.free_node(func);
                        if node.left == 0 {
                            state = State::Return(self.mk_fork(node.right, arg));
                        } else {
                            if self.steps >= limit {
                                self.reset_arena();
                                return Err(VmError::StepLimitExceeded(limit));
                            }
                            match dispatch_apply(self, node.left, node.right, arg) {
                                Step::Value(v) => state = State::Return(v),
                                Step::TailApply(nf, nx) => state = State::Apply(nf, nx),
                            }
                        }
                    }
                }
                State::Return(val) => match self.conts.pop() {
                    None => break val,
                    Some(Cont::ApplyArg(arg)) => state = State::Apply(val, arg),
                    Some(Cont::ApplyFunc(func)) => state = State::Apply(func, val),
                    Some(Cont::MakeStem) => state = State::Return(self.mk_stem(val)),
                    Some(Cont::MakeForkWithLeft(l)) => state = State::Return(self.mk_fork(l, val)),
                    Some(Cont::MakeForkWithRight(r)) => state = State::Return(self.mk_fork(val, r)),
                    Some(Cont::SaveAndApply(f, x)) => {
                        self.saved.push(val);
                        state = State::Apply(f, x);
                    }
                    Some(Cont::MakeForkSaved) => {
                        let l = self.saved.pop().unwrap();
                        state = State::Return(self.mk_fork(l, val));
                    }
                    Some(Cont::ApplySaved) => {
                        let f = self.saved.pop().unwrap();
                        state = State::Apply(f, val);
                    }
                    Some(Cont::EvalRawRightAndApply(r_raw)) => {
                        self.conts.push(Cont::ApplyFunc(val));
                        state = State::EvalRaw(r_raw);
                    }
                },
            }
        };

        debug_assert!(self.saved.is_empty());
        debug_assert_eq!(self.live_dynamic, self.count_dynamic_nodes(result_id));

        let raw_out = self.export_raw(result_id);
        self.release_tree(result_id);
        debug_assert_eq!(self.live_dynamic, 0);

        let stats = RunStats {
            steps: self.steps,
            peak_live_nodes: self.peak_live_dynamic,
            total_arena_allocs: self.total_allocs,
            histogram: if self.track_histogram {
                Some(self.histogram)
            } else {
                None
            },
        };
        Ok((raw_out, stats))
    }
}

pub fn eval_term(term: &RawTerm) -> Result<(RawTerm, RunStats), VmError> {
    Vm::new().eval(term, &RunConfig::default())
}

pub fn eval_term_with_config(
    term: &RawTerm,
    config: &RunConfig,
) -> Result<(RawTerm, RunStats), VmError> {
    Vm::new().eval(term, config)
}
