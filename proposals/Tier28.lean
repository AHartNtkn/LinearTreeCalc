import proposals.LiteralBounds

/-!
# Abstract native application

The abstract application table bounds every normal result of the selected
innermost computation. Each saturated native triple chooses one actual rule.
An overlapping table may make other choices under unrestricted rewriting.
-/
namespace Tier28
open LiteralBounds LiteralBounds.Term LiteralBounds.Relation

abbrev Value := {t : Term // Native t}

def leaf : Value := ⟨delta, .leaf⟩
def unary (x : Value) : Value := ⟨stem x.val, .stem x.property⟩
def binary (x y : Value) : Value := ⟨fork x.val y.val, .fork x.property y.property⟩

structure Domain (C : Type u) where
  classify : Value → C
  graph : C → C → C → Prop

/-- Interpretation of a literal expression whose variables already hold native
values. The table may return any number of classes, including zero. -/
def Domain.eval (d : Domain C) (env : Nat → C) : Pattern → C → Prop
  | .delta, c => c = d.classify leaf
  | .hole i, c => c = env i
  | .app f x, c => ∃ a b, d.eval env f a ∧ d.eval env x b ∧ d.graph a b c

/-- The abstract transfer obligations are checked at native L/S applications
and at the chosen concrete rule instance for each saturated native triple. -/
structure Closed (R : Term → Term → Prop) (d : Domain C) : Prop where
  leafApp : ∀ x, d.graph (d.classify leaf) (d.classify x) (d.classify (unary x))
  stemApp : ∀ x y, d.graph (d.classify (unary x)) (d.classify y) (d.classify (binary x y))
  dispatch : ∀ a b x, ∃ (rhs : Pattern) (env : Nat → Value),
    R (.app (binary a b).val x.val) (rhs.instantiate fun i => (env i).val) ∧
    ∀ c, d.eval (fun i => d.classify (env i)) rhs c → d.graph (d.classify (binary a b)) (d.classify x) c

private inductive Expr where
  | value (v : Value)
  | app (f x : Expr)

private def Expr.raw : Expr → Term
  | .value v => v.val
  | .app f x => .app f.raw x.raw

private def Expr.nodes : Expr → Nat
  | .value _ => 1
  | .app f x => f.nodes + x.nodes + 1

private def Expr.predict (d : Domain C) : Expr → C → Prop
  | .value v, c => c = d.classify v
  | .app f x, c => ∃ a b, f.predict d a ∧ x.predict d b ∧ d.graph a b c

private def Expr.instantiate (env : Nat → Value) : Pattern → Expr
  | .delta => .value leaf
  | .hole i => .value (env i)
  | .app f x => .app (instantiate env f) (instantiate env x)

private theorem Expr.raw_instantiate (env : Nat → Value) (p : Pattern) :
    (instantiate env p).raw = p.instantiate (fun i => (env i).val) := by
  induction p <;> simp_all [instantiate, raw, Pattern.instantiate, leaf]

private theorem Expr.predict_instantiate (d : Domain C) (env : Nat → Value) (p : Pattern) (c : C) :
    (instantiate env p).predict d c ↔ d.eval (fun i => d.classify (env i)) p c := by
  induction p generalizing c <;> simp_all [instantiate, predict, Domain.eval]

/-- Administrative moves combine literal native constructors. They keep the
raw term and decrease representation size. Computational moves contract a
single literal redex under its context. -/
private inductive Decreases (R : Term → Term → Prop) (x y : Expr) : Prop where
  | step (h : R x.raw y.raw)
  | administrative (same : x.raw = y.raw) (smaller : y.nodes < x.nodes)

private def Move (R : Term → Term → Prop) (d : Domain C) (x y : Expr) : Prop :=
  Decreases R x y ∧ ∀ c, y.predict d c → x.predict d c

private theorem move_left (ctx : Contextual R) (h : Move R d x y) (a : Expr) :
    Move R d (.app x a) (.app y a) := by
  obtain ⟨smaller, pred⟩ := h
  constructor
  · cases smaller with
    | step s => exact .step (ctx.left s)
    | administrative eq lt => exact .administrative (congrArg (fun u => Term.app u a.raw) eq)
        (by simp only [Expr.nodes]; omega)
  · rintro c ⟨u, v, hu, hv, hg⟩
    exact ⟨u, v, pred u hu, hv, hg⟩

private theorem move_right (ctx : Contextual R) (h : Move R d x y) (f : Expr) :
    Move R d (.app f x) (.app f y) := by
  obtain ⟨smaller, pred⟩ := h
  constructor
  · cases smaller with
    | step s => exact .step (ctx.right s)
    | administrative eq lt => exact .administrative (congrArg (Term.app f.raw) eq)
        (by simp only [Expr.nodes]; omega)
  · rintro c ⟨u, v, hu, hv, hg⟩
    exact ⟨u, v, hu, pred v hv, hg⟩

private theorem value_move (closed : Closed R d) (f x : Value) :
    ∃ next, Move R d (.app (.value f) (.value x)) next := by
  obtain ⟨t, nf⟩ := f
  cases nf with
  | leaf =>
    refine ⟨.value (unary x), .administrative rfl (by decide), ?_⟩
    rintro c rfl; exact ⟨_, _, rfl, rfl, closed.leafApp x⟩
  | @stem v nv =>
    let a : Value := ⟨v, nv⟩
    refine ⟨.value (binary a x), .administrative rfl (by decide), ?_⟩
    rintro c rfl; exact ⟨_, _, rfl, rfl, closed.stemApp a x⟩
  | @fork v w nv nw =>
    let a : Value := ⟨v, nv⟩
    let b : Value := ⟨w, nw⟩
    obtain ⟨rhs, env, step, transfer⟩ := closed.dispatch a b x
    refine ⟨.instantiate env rhs, .step ?_, ?_⟩
    · rw [Expr.raw_instantiate]; exact step
    · intro c hc
      exact ⟨_, _, rfl, rfl, transfer c ((Expr.predict_instantiate d env rhs c).mp hc)⟩

private theorem progress (ctx : Contextual R) (closed : Closed R d) (e : Expr) :
    (∃ v, e = .value v) ∨ ∃ next, Move R d e next := by
  induction e with
  | value v => exact .inl ⟨v, rfl⟩
  | app f x hf hx =>
    rcases hf with ⟨fv, rfl⟩ | ⟨next, step⟩
    · rcases hx with ⟨xv, rfl⟩ | ⟨next, step⟩
      · exact .inr (value_move closed fv xv)
      · exact .inr ⟨_, move_right ctx step _⟩
    · exact .inr ⟨_, move_left ctx step x⟩

private theorem realizes_normal (ctx : Contextual R) (closed : Closed R d) (t : Term)
    (acc : Acc (fun y x => R x y) t) (e : Expr) (eq : e.raw = t) :
    ∃ v : Value, Path R t v.val ∧ e.predict d (d.classify v) := by
  induction acc generalizing e with
  | intro t _ after =>
    let goal (e : Expr) := e.raw = t → ∃ v : Value, Path R t v.val ∧ e.predict d (d.classify v)
    have bySize (k : Nat) : ∀ e : Expr, e.nodes = k → goal e := by
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro e hk ht
        rcases progress ctx closed e with ⟨v, rfl⟩ | ⟨next, smaller, back⟩
        · exact ⟨v, ht ▸ Path.refl, rfl⟩
        · cases smaller with
          | administrative same lt =>
            obtain ⟨v, p, q⟩ := ih next.nodes (hk ▸ lt) next rfl (same.symm.trans ht)
            exact ⟨v, p, back _ q⟩
          | step s =>
            have st : R t next.raw := ht ▸ s
            obtain ⟨v, p, q⟩ := after _ st next rfl
            have pre {x y z : Term} (s : R x y) (p : Path R y z) : Path R x z := by
              induction p with
              | refl => exact .snoc .refl s
              | snoc _ q ih => exact ih.snoc q
            exact ⟨v, pre st p, back _ q⟩
    exact bySize e.nodes e rfl eq

/-- Every exhibited native result of a native call is contained in the abstract
table. Accessibility supplies evaluation of the selected strategy, and
uniqueness identifies its result with the exhibited one. -/
theorem abstract_application_sound (ctx : Contextual R) (closed : Closed R d)
    (normals : ∀ {t}, Native t → Normal R t) (unique : UniqueResults R)
    (strong : AccessibleOnNormalization R) (f x w : Value) (p : Path R (.app f.val x.val) w.val) :
    d.graph (d.classify f) (d.classify x) (d.classify w) := by
  let e := Expr.app (.value f) (.value x)
  obtain ⟨v, trace, a, b, ha, hb, hg⟩ :=
    realizes_normal ctx closed _ (strong p (normals w.property)) e rfl
  obtain rfl : a = d.classify f := ha
  obtain rfl : b = d.classify x := hb
  have eq : v = w := Subtype.ext (unique trace (normals v.property) p (normals w.property))
  exact eq ▸ hg

/-- Any finite single-valued graph on native inputs is a partial computable
test. Distinct native inputs in the list suffice for single-valuedness. -/
def FiniteTables (R : Term → Term → Prop) := ∀ tests : List (Value × Value),
  (tests.map Prod.fst).Nodup → ∃ p : Value, ∀ xy ∈ tests, Path R (.app p.val xy.1.val) xy.2.val

/-- One common finite set of observations suffices to exclude all program
classes. Different classes may be ruled out by different observations. -/
theorem finite_observations_obstruction (ctx : Contextual R) (closed : Closed R d)
    (normals : ∀ {t}, Native t → Normal R t) (unique : UniqueResults R)
    (strong : AccessibleOnNormalization R) (tests : List (Value × Value))
    (distinct : (tests.map Prod.fst).Nodup)
    (excluded : ∀ c, ∃ xy ∈ tests, ¬ d.graph c (d.classify xy.1) (d.classify xy.2)) :
    ¬ FiniteTables R := by
  intro full
  obtain ⟨p, law⟩ := full tests distinct
  obtain ⟨xy, hit, bad⟩ := excluded (d.classify p)
  exact bad (abstract_application_sound ctx closed normals unique strong p xy.1 xy.2 (law xy hit))
end Tier28
