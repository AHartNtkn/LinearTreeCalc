use std::fmt;

/// A raw tree in the linear tree calculus: `t ::= Δ | t t`.
///
/// Closed normal forms are the native subset:
///   L = Δ
///   S(x) = Δ x
///   F(x, y) = (Δ x) y
#[derive(Clone, PartialEq, Eq, Hash)]
pub enum RawTerm {
    Delta,
    App(Box<RawTerm>, Box<RawTerm>),
}

impl Drop for RawTerm {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        if let RawTerm::App(l, r) = self {
            stack.push(std::mem::replace(l.as_mut(), RawTerm::Delta));
            stack.push(std::mem::replace(r.as_mut(), RawTerm::Delta));
        }
        while let Some(mut node) = stack.pop() {
            if let RawTerm::App(l, r) = &mut node {
                stack.push(std::mem::replace(l.as_mut(), RawTerm::Delta));
                stack.push(std::mem::replace(r.as_mut(), RawTerm::Delta));
            }
        }
    }
}

impl RawTerm {
    #[inline]
    pub fn delta() -> Self {
        RawTerm::Delta
    }

    #[inline]
    pub fn app(l: RawTerm, r: RawTerm) -> Self {
        RawTerm::App(Box::new(l), Box::new(r))
    }

    #[inline]
    pub fn stem(x: RawTerm) -> Self {
        Self::app(RawTerm::Delta, x)
    }

    #[inline]
    pub fn fork(x: RawTerm, y: RawTerm) -> Self {
        Self::app(Self::app(RawTerm::Delta, x), y)
    }

    /// Number of internal `App` nodes (the Catalan size `n`).
    /// Total stored records (`Δ` + `App`) = `2 * n + 1`.
    pub fn internal_nodes(&self) -> usize {
        let mut count = 0usize;
        let mut stack = vec![self];
        while let Some(t) = stack.pop() {
            if let RawTerm::App(l, r) = t {
                count += 1;
                stack.push(l);
                stack.push(r);
            }
        }
        count
    }

    /// Total stored records (`|Δ| = 1`, `|u v| = 1 + |u| + |v|`).
    pub fn record_count(&self) -> usize {
        2 * self.internal_nodes() + 1
    }

    /// True iff `self` is in the native normal-form grammar `N ::= L | S(N) | F(N, N)`.
    pub fn is_native(&self) -> bool {
        let mut stack = vec![self];
        while let Some(t) = stack.pop() {
            match t {
                RawTerm::Delta => {}
                RawTerm::App(l, r) => match l.as_ref() {
                    RawTerm::Delta => stack.push(r),
                    RawTerm::App(ll, lr) if matches!(ll.as_ref(), RawTerm::Delta) => {
                        stack.push(lr);
                        stack.push(r);
                    }
                    _ => return false,
                },
            }
        }
        true
    }

    /// If `self` is native, returns `(constructors ν, leaves ℓ)`.
    pub fn native_metrics(&self) -> Option<(usize, usize)> {
        let mut constructors = 0usize;
        let mut leaves = 0usize;
        let mut stack = vec![self];
        while let Some(t) = stack.pop() {
            match t {
                RawTerm::Delta => {
                    constructors += 1;
                    leaves += 1;
                }
                RawTerm::App(l, r) => match l.as_ref() {
                    RawTerm::Delta => {
                        constructors += 1;
                        stack.push(r);
                    }
                    RawTerm::App(ll, lr) if matches!(ll.as_ref(), RawTerm::Delta) => {
                        constructors += 1;
                        stack.push(lr);
                        stack.push(r);
                    }
                    _ => return None,
                },
            }
        }
        Some((constructors, leaves))
    }

    /// Decode a unary natural number `Δ = 0, Δ n = n + 1`.
    pub fn as_nat(&self) -> Option<u64> {
        let mut cur = self;
        let mut n = 0u64;
        loop {
            match cur {
                RawTerm::Delta => return Some(n),
                RawTerm::App(l, r) if matches!(l.as_ref(), RawTerm::Delta) => {
                    n = n.checked_add(1)?;
                    cur = r;
                }
                _ => return None,
            }
        }
    }

    /// Encode a unary natural number `0 = Δ, n + 1 = Δ n`.
    pub fn from_nat(n: u64) -> Self {
        let mut t = RawTerm::Delta;
        for _ in 0..n {
            t = RawTerm::stem(t);
        }
        t
    }

    /// Decode a boolean (`Δ = false`, `Δ Δ = true`).
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            RawTerm::Delta => Some(false),
            RawTerm::App(l, r)
                if matches!(l.as_ref(), RawTerm::Delta) && matches!(r.as_ref(), RawTerm::Delta) =>
            {
                Some(true)
            }
            _ => None,
        }
    }

    /// Decode a list (`Δ = []`, `(Δ h) t = h :: t`).
    pub fn as_list(&self) -> Option<Vec<&RawTerm>> {
        let mut out = Vec::new();
        let mut cur = self;
        loop {
            match cur {
                RawTerm::Delta => return Some(out),
                RawTerm::App(l, r) => match l.as_ref() {
                    RawTerm::App(ll, lr) if matches!(ll.as_ref(), RawTerm::Delta) => {
                        out.push(lr.as_ref());
                        cur = r.as_ref();
                    }
                    _ => return None,
                },
            }
        }
    }

    /// Format strictly in raw `Δ` and left-associative application syntax.
    pub fn format_raw(&self) -> String {
        enum FmtTask<'a> {
            Term(&'a RawTerm, bool),
            Lit(&'static str),
        }
        let mut out = String::new();
        let mut stack = vec![FmtTask::Term(self, false)];
        while let Some(task) = stack.pop() {
            match task {
                FmtTask::Lit(s) => out.push_str(s),
                FmtTask::Term(t, paren) => match t {
                    RawTerm::Delta => out.push('Δ'),
                    RawTerm::App(l, r) => {
                        if paren {
                            out.push('(');
                            stack.push(FmtTask::Lit(")"));
                        }
                        stack.push(FmtTask::Term(r, true));
                        stack.push(FmtTask::Lit(" "));
                        stack.push(FmtTask::Term(l, false));
                    }
                },
            }
        }
        out
    }

    /// Format using presentation abbreviations `L / S(...) / F(..., ...)`.
    pub fn format_lsf(&self) -> String {
        enum FmtTask<'a> {
            Term(&'a RawTerm),
            Lit(&'static str),
        }
        let mut out = String::new();
        let mut stack = vec![FmtTask::Term(self)];
        while let Some(task) = stack.pop() {
            match task {
                FmtTask::Lit(s) => out.push_str(s),
                FmtTask::Term(t) => match t {
                    RawTerm::Delta => out.push('L'),
                    RawTerm::App(l, r) => match l.as_ref() {
                        RawTerm::Delta => {
                            out.push_str("S(");
                            stack.push(FmtTask::Lit(")"));
                            stack.push(FmtTask::Term(r));
                        }
                        RawTerm::App(ll, lr) if matches!(ll.as_ref(), RawTerm::Delta) => {
                            out.push_str("F(");
                            stack.push(FmtTask::Lit(")"));
                            stack.push(FmtTask::Term(r));
                            stack.push(FmtTask::Lit(", "));
                            stack.push(FmtTask::Term(lr));
                        }
                        _ => {
                            out.push('(');
                            stack.push(FmtTask::Lit(")"));
                            stack.push(FmtTask::Term(r));
                            stack.push(FmtTask::Lit(" "));
                            stack.push(FmtTask::Term(l));
                        }
                    },
                },
            }
        }
        out
    }
}

impl fmt::Debug for RawTerm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.format_raw())
    }
}

impl fmt::Display for RawTerm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.format_raw())
    }
}
