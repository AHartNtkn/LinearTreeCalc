/-!
# Necessary conditions on literal rewrite tables

A selectable nondecreasing step at every reducible term is incompatible with
constant-leaf computation. A selectable nonincreasing step everywhere is
incompatible with literal copying. The two obstructions require uniqueness
of normal results and accessibility of a normalizing call. They make no
assumption about disjoint rules or the order in which redexes are chosen.
-/
namespace LiteralBounds

universe u
namespace Relation
variable {α : Type u} {R : α → α → Prop}

inductive Path (R : α → α → Prop) : α → α → Prop where
  | refl : Path R a a
  | snoc : Path R a b → R b c → Path R a c

def Normal (R : α → α → Prop) (t : α) : Prop := ∀ u, ¬ R t u

def UniqueResults (R : α → α → Prop) : Prop :=
  ∀ {t a b}, Path R t a → Normal R a → Path R t b → Normal R b → a = b

def AccessibleOnNormalization (R : α → α → Prop) : Prop :=
  ∀ {t n}, Path R t n → Normal R n → Acc (fun y x => R x y) t

/-- A scheduler that can always preserve P cannot lead away from the unique
normal outcome of an accessible term. Proving the obstruction in negative
form avoids choosing a strategy or assuming decidability of the relation. -/
theorem no_preserving_cover {P : α → Prop} {t n : α}
    (acc : Acc (fun y x => R x y) t) (unique : UniqueResults R)
    (path : Path R t n) (normal : Normal R n) (start : P t) (finish : ¬ P n) :
    ¬ (∀ {x y}, P x → R x y → ∃ z, R x z ∧ P z) := by
  intro cover
  have impossible (x : α) (hx : Acc (fun y x => R x y) x) :
      Path R t x → P x → False := by
    induction hx with
    | intro x _ ih =>
      intro reached px
      have nx : Normal R x := by
        intro y step
        obtain ⟨z, next, pz⟩ := cover px step
        exact ih z next (reached.snoc next) pz
      exact finish ((unique reached nx path normal) ▸ px)
  exact impossible t acc .refl start

end Relation
open Relation

inductive Term where
  | delta
  | app (fn arg : Term)
open Term
local infixl:70 " ⬝ " => Term.app

def stem (x : Term) := delta ⬝ x
def fork (x y : Term) := stem x ⬝ y

inductive Native : Term → Prop where
  | leaf : Native delta
  | stem : Native x → Native (LiteralBounds.stem x)
  | fork : Native x → Native y → Native (LiteralBounds.fork x y)

def deltaCount : Term → Nat
  | .delta => 1
  | .app x y => deltaCount x + deltaCount y

private theorem count_pos (t : Term) : 0 < deltaCount t := by
  induction t with
  | delta => exact Nat.zero_lt_one
  | app x y ih _ => exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

private def unary : Nat → Term
  | 0 => delta
  | n+1 => stem (unary n)

private theorem unary_native (n : Nat) : Native (unary n) := by
  induction n with
  | zero => exact .leaf
  | succ _ ih => exact .stem ih

private theorem count_unary (n : Nat) : deltaCount (unary n) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1 + deltaCount (unary n) = (n+1)+1
    rw [ih, Nat.add_comm 1 (n + 1)]

inductive Sign where
  | nondecreasing
  | nonincreasing

def Sign.allows (d : Sign) (t u : Term) : Prop :=
  match d with
  | .nondecreasing => deltaCount t ≤ deltaCount u
  | .nonincreasing => deltaCount u ≤ deltaCount t

private theorem Sign.left {d : Sign} {t u : Term} (s : d.allows t u) (c : Term) : d.allows (t ⬝ c) (u ⬝ c) := by
  cases d <;> exact Nat.add_le_add_right s _

private theorem Sign.right {d : Sign} {t u : Term} (s : d.allows t u) (c : Term) : d.allows (c ⬝ t) (c ⬝ u) := by
  cases d <;> exact Nat.add_le_add_left s _

structure Contextual (R : Term → Term → Prop) : Prop where
  left : ∀ {t u c}, R t u → R (t ⬝ c) (u ⬝ c)
  right : ∀ {t u c}, R t u → R (c ⬝ t) (c ⬝ u)

/-- A direction covers the native triples if it is available on every minimal
saturated shape. The step relation may have further overlapping choices. -/
def TripleCover (R : Term → Term → Prop) (d : Sign) : Prop :=
  ∀ {a b c}, Native a → Native b → Native c →
    ∃ u, R (fork a b ⬝ c) u ∧ d.allows (fork a b ⬝ c) u

private theorem native_or_signed {R} (ctx : Contextual R) (cover : TripleCover R d) (t : Term) :
    Native t ∨ ∃ u, R t u ∧ d.allows t u := by
  induction t with
  | delta => exact .inl .leaf
  | app f a ihf iha =>
    cases ihf with
    | inr step =>
      obtain ⟨u, su, dir⟩ := step
      exact .inr ⟨_, ctx.left su, Sign.left dir a⟩
    | inl nf =>
      cases iha with
      | inr step =>
        obtain ⟨u, su, dir⟩ := step
        exact .inr ⟨_, ctx.right su, Sign.right dir f⟩
      | inl na =>
        cases nf with
        | leaf => exact .inl (.stem na)
        | stem x => exact .inl (.fork x na)
        | fork x y => exact .inr (cover x y na)

/-- The cover of native triples provides a step in the specified direction
at every reducible term under unrestricted contextual rewriting. -/
theorem signed_step_of_native_cover {R} (ctx : Contextual R)
    (normal : ∀ {t}, Native t → Normal R t) (cover : TripleCover R d)
    (s : R x y) : ∃ u, R x u ∧ d.allows x u := by
  cases native_or_signed ctx cover x with
  | inl n => exact False.elim (normal n _ s)
  | inr h => exact h

/-- Every universal calculus must at least represent the constant-leaf map. -/
theorem no_nondecreasing_cover {R} (ctx : Contextual R)
    (normals : ∀ {t}, Native t → Normal R t)
    (unique : UniqueResults R) (strong : AccessibleOnNormalization R)
    (erase : Term) (eraseSpec : ∀ {v}, Native v → Path R (erase ⬝ v) delta) :
    ¬ TripleCover R .nondecreasing := by
  intro cover
  have hn := normals Native.leaf
  have p := eraseSpec Native.leaf
  apply no_preserving_cover (P := fun t => 1 < deltaCount t) (strong p hn) unique p hn
  · exact Nat.lt_add_of_pos_left (count_pos erase)
  · exact Nat.lt_irrefl 1
  · intro x y hx step
    obtain ⟨z, next, dir⟩ := signed_step_of_native_cover ctx normals cover step
    exact ⟨z, next, Nat.lt_of_lt_of_le hx dir⟩

/-- Literal copying on the entire native domain forces a normalizing call to
end with more delta leaves than the program and argument had at the start. -/
theorem no_nonincreasing_cover {R} (ctx : Contextual R)
    (normals : ∀ {t}, Native t → Normal R t)
    (unique : UniqueResults R) (strong : AccessibleOnNormalization R)
    (copy : Term) (copySpec : ∀ {v}, Native v → Path R (copy ⬝ v) (fork v v)) :
    ¬ TripleCover R .nonincreasing := by
  intro cover
  let v := unary (deltaCount copy)
  have nv : Native v := unary_native _
  have hn := normals (Native.fork nv nv)
  have p := copySpec nv
  apply no_preserving_cover (P := fun t => deltaCount t ≤ deltaCount (copy ⬝ v))
    (strong p hn) unique p hn
  · exact Nat.le_refl _
  · change ¬ 1 + deltaCount v + deltaCount v ≤ deltaCount copy + deltaCount v
    rw [show deltaCount v = deltaCount copy + 1 from count_unary _]
    exact Nat.not_le_of_gt (Nat.add_lt_add_right
      (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_add_of_pos_left Nat.zero_lt_one)) _)
  · intro x y hx step
    obtain ⟨z, next, dir⟩ := signed_step_of_native_cover ctx normals cover step
    exact ⟨z, next, Nat.le_trans dir hx⟩

/-- Literal size counts fixed delta and application positions, excluding holes. -/
inductive Pattern where
  | delta
  | hole (index : Nat)
  | app (fn arg : Pattern)

namespace Pattern

def deltas : Pattern → Nat
  | .delta => 1
  | .hole _ => 0
  | .app x y => x.deltas + y.deltas

def holes : Pattern → Nat
  | .delta => 0
  | .hole _ => 1
  | .app x y => x.holes + y.holes

def literals : Pattern → Nat
  | .delta => 1
  | .hole _ => 0
  | .app x y => 1 + x.literals + y.literals

def variables : Pattern → List Nat
  | .delta => []
  | .hole i => [i]
  | .app x y => x.variables ++ y.variables

def instantiate (env : Nat → Term) : Pattern → Term
  | .delta => Term.delta
  | .hole i => env i
  | .app x y => (x.instantiate env) ⬝ (y.instantiate env)

theorem count_instantiate (p : Pattern) (env : Nat → Term) :
    deltaCount (p.instantiate env) = p.deltas + (p.variables.map (fun i => deltaCount (env i))).sum := by
  induction p with
  | delta => rfl
  | hole => simp [instantiate, deltas, variables]
  | app x y hx hy =>
    simp only [instantiate, deltaCount, variables, List.map_append, List.sum_append_nat, deltas, hx, hy]
    omega

/-- Every balanced instance changes delta leaves by the same signed amount
as its literal patterns, independently of the sizes of the transferred terms. -/
theorem balanced_change (l r : Pattern) (same : l.variables.Perm r.variables) (env : Nat → Term) :
    deltaCount (r.instantiate env) + l.deltas = deltaCount (l.instantiate env) + r.deltas := by
  rw [count_instantiate, count_instantiate]
  have eq := (same.map (fun i => deltaCount (env i))).sum_nat
  omega

theorem literals_add_one (p : Pattern) : p.literals + 1 = p.holes + 2 * p.deltas := by
  induction p with
  | delta => rfl
  | hole => rfl
  | app x y hx hy =>
    simp only [literals, holes, deltas, Nat.mul_add]
    omega

/-- Balanced sides have even combined literal size. This identity only
needs equal hole counts, so it applies in particular to single-transfer rules. -/
theorem rule_literals (l r : Pattern) (balance : l.holes = r.holes) :
    l.literals + r.literals = 2 * (l.holes + l.deltas + r.deltas - 1) := by
  have hl := literals_add_one l
  have hr := literals_add_one r
  omega

end Pattern
end LiteralBounds

namespace LiteralBounds

abbrev Rule := Pattern × Pattern

def Pattern.rename (f : Nat → Nat) : Pattern → Pattern
  | .delta => .delta
  | .hole i => .hole (f i)
  | .app x y => .app (x.rename f) (y.rename f)

def Rule.canonical (r : Rule) : Rule :=
  let f := r.1.variables.idxOf
  (r.1.rename f, r.2.rename f)

private theorem Pattern.namesLength (p : Pattern) : p.variables.length = p.holes := by
  induction p <;> simp_all [variables, holes]

/-- An intentionally redundant finite universe, independent of dispatch or recursion schemes. -/
def patternPool (alphabet : Nat) : Nat → List Pattern
  | 0 => .delta :: (List.range alphabet).map .hole
  | n+1 =>
    let previous := patternPool alphabet n
    (.delta :: (List.range alphabet).map .hole) ++
      previous.flatMap (fun x => previous.map (Pattern.app x))

private theorem patternPool_covers (p : Pattern) (f : Nat → Nat) (n alphabet : Nat)
    (size : p.literals ≤ n) (names : ∀ i ∈ p.variables, f i < alphabet) :
    p.rename f ∈ patternPool alphabet n := by
  induction n generalizing p with
  | zero =>
    cases p with
    | delta => simp [Pattern.literals] at size
    | hole i => simp [patternPool, Pattern.rename, names i (by simp [Pattern.variables])]
    | app x y => simp [Pattern.literals] at size
  | succ n ih =>
    cases p with
    | delta => simp [patternPool, Pattern.rename]
    | hole i => simp [patternPool, Pattern.rename, names i (by simp [Pattern.variables])]
    | app x y =>
      simp only [Pattern.literals] at size
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨x.rename f, ih _ (by omega) (fun i m => names i (List.mem_append_left _ m)), ?_⟩
      exact List.mem_map.mpr ⟨y.rename f, ih _ (by omega)
        (fun i m => names i (List.mem_append_right _ m)), rfl⟩

def Rule.cost (r : Rule) := r.1.literals + r.2.literals

def rulePool (budget : Nat) : List Rule :=
  let pats := patternPool (budget + 1) budget
  pats.flatMap (fun l => pats.map (fun r => (l, r)))

private theorem rulePool_covers (r : Rule) (cost : r.cost ≤ budget)
    (bound : ∀ i ∈ r.2.variables, i ∈ r.1.variables) : r.canonical ∈ rulePool budget := by
  have len := r.1.namesLength
  have count := r.1.literals_add_one
  dsimp [Rule.cost] at cost
  have index : ∀ i ∈ r.1.variables, r.1.variables.idxOf i < budget + 1 := by
    intro i mem
    have := List.idxOf_lt_length_of_mem mem
    omega
  apply List.mem_flatMap.mpr
  refine ⟨_, patternPool_covers r.1 _ _ _ (by omega) index, ?_⟩
  exact List.mem_map.mpr ⟨_, patternPool_covers r.2 _ _ _ (by omega)
    (fun i mem => index i (bound i mem)), rfl⟩

private def listsFrom (choices : List Rule) : Nat → List (List Rule)
  | 0 => [[]]
  | n+1 => [] :: choices.flatMap (fun r => (listsFrom choices n).map (r :: ·))

def tablePool (budget : Nat) : List (List Rule) := listsFrom (rulePool budget) budget

private theorem listsFrom_covers (rs : List Rule) (n : Nat) (size : rs.length ≤ n)
    (members : ∀ r ∈ rs, r ∈ choices) : rs ∈ listsFrom choices n := by
  induction n generalizing rs with
  | zero =>
    have : rs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, listsFrom]
  | succ n ih =>
    cases rs with
    | nil => simp [listsFrom]
    | cons r rs =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨r, members _ (.head _), List.mem_map.mpr ⟨rs, ?_, rfl⟩⟩
      exact ih rs (by simpa using size) (fun s mem => members s (.tail _ mem))

private theorem memberCost (r : Rule) (rs : List Rule) (h : r ∈ rs) :
    r.cost ≤ (rs.map Rule.cost).sum := by
  induction rs with
  | nil => cases h
  | cons a tail ih =>
    rcases List.mem_cons.mp h with rfl | inside
    · simp
    · exact Nat.le_trans (ih inside) (Nat.le_add_left _ _)

/-- Every bounded table appears after canonically naming its holes. The necessary
conditions here are weaker than linearity and universality: every RHS hole must
be bound and each LHS must have a literal. -/
theorem tablePool_covers (rs : List Rule) (budget : Nat)
    (cost : (rs.map Rule.cost).sum ≤ budget)
    (valid : ∀ r ∈ rs, 0 < r.1.literals ∧ ∀ i ∈ r.2.variables, i ∈ r.1.variables) :
    rs.map Rule.canonical ∈ tablePool budget := by
  have len : rs.length ≤ (rs.map Rule.cost).sum := by
    induction rs with
    | nil => simp
    | cons r rest ih =>
      have positive := (valid r (.head _)).1
      have next := ih (by simp_all [Rule.cost]; omega) (fun s mem => valid s (.tail _ mem))
      simp [Rule.cost] at *; omega
  apply listsFrom_covers
  · simpa using Nat.le_trans len cost
  · intro r mem
    obtain ⟨s, inside, rfl⟩ := List.mem_map.mp mem
    exact rulePool_covers _ (Nat.le_trans (memberCost s rs inside) cost) (valid s inside).2

end LiteralBounds

namespace LiteralBounds

private theorem recoverName (ns : List Nat) (i : Nat) (h : i ∈ ns) :
    ns[ns.idxOf i]? = some i := by
  induction ns with
  | nil => cases h
  | cons a tail ih =>
    by_cases eq : a = i
    · subst a; simp
    · have mem := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      have no : (a == i) = false := by simpa using eq
      simpa [List.idxOf_cons, no] using ih mem

private theorem Pattern.rename_instance (p : Pattern) (f : Nat → Nat) (env alt : Nat → Term)
    (same : ∀ i ∈ p.variables, alt (f i) = env i) :
    (p.rename f).instantiate alt = p.instantiate env := by
  induction p with
  | delta => rfl
  | hole i => exact same _ (by simp [variables])
  | app l r il ir =>
    simp only [rename, instantiate]
    rw [il (fun i mem => same i (List.mem_append_left _ mem)),
        ir (fun i mem => same i (List.mem_append_right _ mem))]

/-- Canonical naming preserves the complete root rewrite relation in both directions. -/
theorem canonical_instances (r : Rule) (bound : ∀ i ∈ r.2.variables, i ∈ r.1.variables) (s t : Term) :
    (∃ env, r.1.instantiate env = s ∧ r.2.instantiate env = t) ↔
    ∃ alt, r.canonical.1.instantiate alt = s ∧ r.canonical.2.instantiate alt = t := by
  constructor
  · rintro ⟨env, hs, ht⟩
    let alt (j : Nat) := env (r.1.variables[j]?.getD 0)
    have same (i : Nat) (h : i ∈ r.1.variables) : alt (r.1.variables.idxOf i) = env i := by
      simp [alt, recoverName _ _ h]
    exact ⟨alt, (r.1.rename_instance _ env _ same).trans hs,
      (r.2.rename_instance _ env _ (fun i h => same i (bound i h))).trans ht⟩
  · rintro ⟨alt, hs, ht⟩
    let env (i : Nat) := alt (r.1.variables.idxOf i)
    exact ⟨env, (r.1.rename_instance _ env alt (fun _ _ => rfl)).symm.trans hs,
      (r.2.rename_instance _ env alt (fun _ _ => rfl)).symm.trans ht⟩

end LiteralBounds

namespace LiteralBounds

def tableCost (rs : List Rule) := (rs.map Rule.cost).sum

private theorem Pattern.rename_literals (p : Pattern) (f : Nat → Nat) :
    (p.rename f).literals = p.literals := by
  induction p <;> simp_all [Pattern.rename, Pattern.literals]

private theorem canonical_cost (rs : List Rule) : tableCost (rs.map Rule.canonical) = tableCost rs := by
  induction rs with
  | nil => rfl
  | cons r tail ih =>
    change r.canonical.cost + tableCost (tail.map Rule.canonical) = r.cost + tableCost tail
    simp [Rule.canonical, Rule.cost, Pattern.rename_literals, ih]

/-- A feasible incumbent puts a genuine global minimizer in a finite pool,
even if there is no decision procedure for the semantic admissibility predicate. -/
theorem minimum_in_finite_pool (good : List Rule → Prop)
    (renameInvariant : ∀ rs, good rs → good (rs.map Rule.canonical))
    (wellFormed : ∀ rs, good rs → ∀ r ∈ rs, 0 < r.1.literals ∧ ∀ i ∈ r.2.variables, i ∈ r.1.variables)
    (incumbent : List Rule) (admitted : good incumbent) :
    ∃ rs, good rs ∧ rs ∈ tablePool (tableCost incumbent) ∧
      ∀ other, good other → tableCost rs ≤ tableCost other := by
  have minimize (n : Nat) (existsAt : ∃ rs, good rs ∧ tableCost rs = n) :
      ∃ rs, good rs ∧ ∀ other, good other → tableCost rs ≤ tableCost other := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases smaller : ∃ m, m < n ∧ ∃ rs, good rs ∧ tableCost rs = m
      · obtain ⟨m, lt, witness⟩ := smaller
        exact ih m lt witness
      · obtain ⟨rs, ok, size⟩ := existsAt
        refine ⟨rs, ok, fun other yes => ?_⟩
        rw [size]
        exact Nat.le_of_not_gt (fun lt => smaller ⟨_, lt, other, yes, rfl⟩)
  obtain ⟨rs, yes, least⟩ := minimize _ ⟨incumbent, admitted, rfl⟩
  refine ⟨rs.map Rule.canonical, renameInvariant rs yes,
    tablePool_covers rs _ (least incumbent admitted) (wellFormed rs yes), ?_⟩
  rw [canonical_cost]
  exact least

end LiteralBounds
