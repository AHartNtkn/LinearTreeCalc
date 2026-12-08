import proposals.LiteralBounds

/-!
# Obstructions to linear exit rules

The terms are closed Δ/application trees. All inner reductions are permitted.
A program need only compute its specified result on native inputs. In particular,
the distinguishing programs below need not themselves be native or normalizing.
-/
namespace Tier24
open LiteralBounds LiteralBounds.Relation
open LiteralBounds.Term
local infixl:70 " ⬝ " => Term.app

/-- A one-hole application context may place its argument at any depth. -/
inductive Context where
  | hole
  | left (c : Context) (a : Term)
  | right (f : Term) (c : Context)

def Context.fill : Context → Term → Term
  | .hole, t => t
  | .left c a, t => c.fill t ⬝ a
  | .right f c, t => f ⬝ c.fill t

private def Context.compose (outer inner : Context) : Context :=
  match outer with
  | .hole => inner
  | .left c t => .left (c.compose inner) t
  | .right t c => .right t (c.compose inner)

private theorem Context.fill_compose (outer inner : Context) (a : Term) :
    (outer.compose inner).fill a = outer.fill (inner.fill a) := by
  induction outer with
  | hole => rfl
  | left _ t ih => exact congrArg (· ⬝ t) ih
  | right t _ ih => exact congrArg (t ⬝ ·) ih

private theorem Context.liftStep (c : Context) (ctx : Contextual R) (s : R x y) :
    R (c.fill x) (c.fill y) := by
  induction c with
  | hole => exact s
  | left _ _ ih => exact ctx.left ih
  | right _ _ ih => exact ctx.right ih

private theorem Context.liftPath (c : Context) (ctx : Contextual R) (p : Path R x y) :
    Path R (c.fill x) (c.fill y) := by
  induction p with
  | refl => exact .refl
  | snoc _ s ih => exact ih.snoc (c.liftStep ctx s)

private theorem path_append (p : Path R x y) (q : Path R y z) : Path R x z := by
  induction q with
  | refl => exact p
  | snoc _ s ih => exact ih.snoc s

private theorem acc_subterm (c : Context) (ctx : Contextual R) (x : Term)
    (h : Acc (fun y x => R x y) (c.fill x)) : Acc (fun y x => R x y) x := by
  generalize eq : c.fill x = t at h
  induction h generalizing x with
  | intro t _ ih =>
    constructor
    intro y step
    exact ih (c.fill y) (eq ▸ c.liftStep ctx step) y rfl

private theorem acc_normal {R : Term → Term → Prop} (acc : Acc (fun y x => R x y) x) :
    ∃ n, Path R x n ∧ Normal R n := by
  induction acc with
  | intro t _ ih =>
    by_cases step : ∃ u, R t u
    · obtain ⟨u, s⟩ := step
      obtain ⟨n, p, normal⟩ := ih u s
      exact ⟨n, path_append (.snoc .refl s) p, normal⟩
    · exact ⟨t, .refl, fun u s => step ⟨u, s⟩⟩

/-- A normalized enclosing term forces an accessible subterm to have a native result. -/
private theorem subterm_native {R : Term → Term → Prop} (ctx : Contextual R)
    (complete : ∀ {t}, Normal R t → Native t) (strong : AccessibleOnNormalization R)
    (c : Context) (p : Path R (c.fill x) n) (hn : Normal R n) :
    ∃ v, Path R x v ∧ Native v := by
  obtain ⟨v, pv, nv⟩ := acc_normal (acc_subterm c ctx x (strong p hn))
  exact ⟨v, pv, complete nv⟩

/-- A stem containing reducible data cannot normalize to Δ. -/
theorem stem_cannot_erase {R : Term → Term → Prop} (ctx : Contextual R)
    (forms : ∀ {t}, Native t ↔ Normal R t) (unique : UniqueResults R)
    (strong : AccessibleOnNormalization R) (a : Term) : ¬ Path R (stem a) delta := by
  intro erases
  obtain ⟨v, av, nv⟩ := subterm_native ctx forms.mpr strong (.right delta .hole) erases (forms.mp .leaf)
  have clash := unique erases (forms.mp .leaf) ((Context.right delta .hole).liftPath ctx av) (forms.mp (.stem nv))
  cases clash

/-- A fork containing reducible data cannot normalize to Δ. -/
theorem fork_cannot_erase {R : Term → Term → Prop} (ctx : Contextual R)
    (forms : ∀ {t}, Native t ↔ Normal R t) (unique : UniqueResults R)
    (strong : AccessibleOnNormalization R) (a b : Term) : ¬ Path R (fork a b) delta := by
  intro erases
  let ca := Context.left (.right delta .hole) b
  obtain ⟨u, au, nu⟩ := subterm_native ctx forms.mpr strong ca erases (forms.mp .leaf)
  obtain ⟨v, bv, nv⟩ := subterm_native ctx forms.mpr strong (.right (stem a) .hole) erases (forms.mp .leaf)
  have both := path_append (ca.liftPath ctx au) ((Context.right (stem u) .hole).liftPath ctx bv)
  have clash := unique erases (forms.mp .leaf) both (forms.mp (.fork nu nv))
  cases clash

/-- Full native computability includes the constant-Δ function and both ways
of returning Δ or stem Δ according to whether a native input is a leaf. -/
structure LeafTests (R : Term → Term → Prop) : Prop where
  constant : ∃ f, ∀ {v}, Native v → Path R (f ⬝ v) delta
  branching : ∀ (l n : Term), Native l → Native n → ∃ g,
    Path R (g ⬝ delta) l ∧ ∀ {v}, Native v → v ≠ delta → Path R (g ⬝ v) n

private theorem separate_at {R} (tests : LeafTests R) (nv : Native v) :
    ∃ f g b, Path R (f ⬝ v) delta ∧ Path R (g ⬝ v) delta ∧
      Path R (f ⬝ b) delta ∧ Path R (g ⬝ b) (stem delta) := by
  obtain ⟨f, hf⟩ := tests.constant
  have ns : Native (stem delta) := .stem .leaf
  have diff : stem delta ≠ delta := by intro eq; cases eq
  by_cases eq : v = delta
  · subst v
    obtain ⟨g, yes, no⟩ := tests.branching _ _ .leaf ns
    exact ⟨f, g, stem delta, hf .leaf, yes, hf ns, no ns diff⟩
  · obtain ⟨g, yes, no⟩ := tests.branching _ _ ns .leaf
    exact ⟨f, g, delta, hf nv, no nv eq, hf .leaf, yes⟩

/-- Two normalizing starts sharing a descendant must have equal results.
Only uniqueness of normal results and accessibility on normalization are used. -/
private theorem shared_descendant {R : Term → Term → Prop} (unique : UniqueResults R)
    (strong : AccessibleOnNormalization R) (p : Path R x a) (na : Normal R a)
    (q : Path R y b) (nb : Normal R b) (xz : Path R x z) (yz : Path R y z) : a = b := by
  have down {s t : Term} (path : Path R s t) (h : Acc (fun y x => R x y) s) : Acc (fun y x => R x y) t := by
    induction path with
    | refl => exact h
    | snoc _ step ih => exact ih.inv step
  obtain ⟨n, zn, nn⟩ := acc_normal (down xz (strong p na))
  exact (unique p na (path_append xz zn) nn).trans (unique (path_append yz zn) nn q nb)

/-- A single application to a fixed argument loses information about a program.
No surrounding one-hole context can recover *every* original program. This
also excludes closed arguments that initially contain a redex. -/
theorem no_function_position_exit {R : Term → Term → Prop} (ctx : Contextual R)
    (forms : ∀ {t}, Native t ↔ Normal R t) (unique : UniqueResults R)
    (strong : AccessibleOnNormalization R) (tests : LeafTests R) (c : Context) (a : Term) :
    ¬ (∀ x, Path R (c.fill (x ⬝ a)) x) := by
  intro exits
  have down (c : Context) (x : Term) (a b : Term) (h : Path R a b) :
      Path R (c.fill (x ⬝ a)) (c.fill (x ⬝ b)) :=
    c.liftPath ctx ((Context.right x .hole).liftPath ctx h)
  let inside := c.compose (.right delta .hole)
  have erases : Path R (inside.fill a) delta := by
    rw [show inside.fill a = c.fill (delta ⬝ a) from c.fill_compose _ a]
    exact exits delta
  obtain ⟨v, av, nv⟩ := subterm_native ctx forms.mpr strong inside erases (forms.mp .leaf)
  obtain ⟨f, g, b, fv, gv, fb, gb⟩ := separate_at tests nv
  let cb := Context.left .hole b
  have collapse (h : Term) (hv : Path R (h ⬝ v) delta) :
      Path R (cb.fill (c.fill (h ⬝ a))) (cb.fill (c.fill delta)) :=
    cb.liftPath ctx (path_append (down c h a v av) (c.liftPath ctx hv))
  have clash := shared_descendant unique strong (path_append (cb.liftPath ctx (exits f)) fb)
    (forms.mp .leaf) (path_append (cb.liftPath ctx (exits g)) gb) (forms.mp (.stem .leaf))
    (collapse f fv) (collapse g gv)
  cases clash

/-- If selected steps cover the saturated native triples, the selected contextual
relation suffices to obtain the unique native result of every normalizing call. -/
theorem normalize_in_cover {R Q : Term → Term → Prop} (incl : ∀ {x y}, Q x y → R x y)
    (ctx : Contextual Q) (cover : ∀ {a b c}, Native a → Native b → Native c →
      ∃ u, Q (fork a b ⬝ c) u)
    (forms : ∀ {t}, Native t ↔ Normal R t) (unique : UniqueResults R)
    (strong : AccessibleOnNormalization R) (path : Path R x n) (normal : Normal R n) :
    Path Q x n := by
  have progress (t : Term) : Native t ∨ ∃ u, Q t u := by
    induction t with
    | delta => exact .inl .leaf
    | app f a hf ha =>
      rcases hf with nf | ⟨u, step⟩
      · rcases ha with na | ⟨u, step⟩
        · cases nf with
          | leaf => exact .inl (.stem na)
          | stem nt => exact .inl (.fork nt na)
          | fork nt nu => exact .inr (cover nt nu na)
        · exact .inr ⟨_, ctx.right step⟩
      · exact .inr ⟨_, ctx.left step⟩
  have reach (t : Term) (acc : Acc (fun y x => R x y) t) :
      Path R x t → Path Q t n := by
    induction acc with
    | intro t _ ih =>
      intro seen
      rcases progress t with native | ⟨u, step⟩
      · exact (unique seen (forms.mp native) path normal) ▸ Path.refl
      · exact path_append (.snoc .refl step) (ih u (incl step) (seen.snoc (incl step)))
  exact reach x (strong path normal) .refl

/-- A contextual subrelation that never produces Δ in one step cannot cover
all native triples in a calculus computing the constant-Δ map. In particular
the selected rules cannot consist only of rules with application right sides. -/
theorem no_nonexit_cover {R Q : Term → Term → Prop} (incl : ∀ {x y}, Q x y → R x y)
    (ctx : Contextual Q) (nonexit : ∀ {x}, ¬ Q x delta)
    (forms : ∀ {t}, Native t ↔ Normal R t) (unique : UniqueResults R)
    (strong : AccessibleOnNormalization R) (erase : Term) (erases : Path R (erase ⬝ delta) delta) :
    ¬ (∀ {a b c}, Native a → Native b → Native c → ∃ u, Q (fork a b ⬝ c) u) := by
  intro cover
  have path := normalize_in_cover incl ctx cover forms unique strong erases (forms.mp .leaf)
  cases path with
  | snoc _ step => exact nonexit step

/-- A native program with empty domain and native representatives of constants
are consequences of native computability for partial, respectively total, functions. -/
structure PartialPrograms (R : Term → Term → Prop) where
  nowhere : Term
  nativeNowhere : Native nowhere
  emptyDomain : ∀ {v n}, Native v → Native n → ¬ Path R (nowhere ⬝ v) n
  constant : ∀ {v}, Native v → ∃ k, Native k ∧ ∀ {a}, Native a → Path R (k ⬝ a) v

private noncomputable def tower {R} (p : PartialPrograms R) : Nat → {v : Term // Native v}
  | 0 => ⟨p.nowhere, p.nativeNowhere⟩
  | n+1 =>
    let previous := tower p n
    ⟨(p.constant previous.property).choose, (p.constant previous.property).choose_spec.1⟩

private theorem tower_step {R} (p : PartialPrograms R) (n : Nat) (a : Term) (na : Native a) :
    Path R ((tower p (n+1)).val ⬝ a) (tower p n).val :=
  (p.constant (tower p n).property).choose_spec.2 na

/-- Each hole's quota is its number of arguments in its left-hand call.
The right child of an application is fully applied at its own quota. -/
inductive Arity (quota : Nat → Nat) : Pattern → Nat → Prop where
  | hole (i) : Arity quota (.hole i) (quota i)
  | app : Arity quota f (n+1) → Arity quota a 0 → Arity quota (.app f a) n

private theorem arity_eval {R} (ctx : Contextual R) (p : PartialPrograms R) (h : Arity quota t n) :
    Path R (t.instantiate (fun i => (tower p (quota i)).val)) (tower p n).val := by
  induction h with
  | hole => exact .refl
  | @app f n a _ _ hf ha =>
    let arg := a.instantiate (fun i => (tower p (quota i)).val)
    exact path_append ((Context.left .hole arg).liftPath ctx hf)
      (path_append ((Context.right (tower p (n+1)).val .hole).liftPath ctx ha)
        (tower_step p n _ (tower p 0).property))

private def applyArgs (f : Term) : List Term → Term
  | [] => f
  | a :: rest => applyArgs (f ⬝ a) rest

private def argsContext : List Term → Context
  | [] => .hole
  | a :: rest => (argsContext rest).compose (.left .hole a)

private theorem fill_argsContext (args : List Term) (f : Term) :
    (argsContext args).fill f = applyArgs f args := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih => exact ((argsContext rest).fill_compose _ f).trans (ih _)

private theorem acc_after {R : Term → Term → Prop} (p : Path R x y) (h : Acc (fun y x => R x y) x) :
    Acc (fun y x => R x y) y := by
  induction p with
  | refl => exact h
  | snoc _ step ih => exact ih.inv step

/-- Consuming more than its quota must apply a native empty-domain program. -/
private theorem over_quota {R} (ctx : Contextual R) (forms : ∀ {t}, Native t ↔ Normal R t)
    (p : PartialPrograms R) (n : Nat) (args : List Term) (over : n < args.length) :
    ¬ Acc (fun y x => R x y) (applyArgs (tower p n).val args) := by
  induction n generalizing args with
  | zero =>
    cases args with
    | nil => cases over
    | cons a rest =>
      intro acc
      rw [applyArgs, ← fill_argsContext] at acc
      have appAcc := acc_subterm (argsContext rest) ctx _ acc
      obtain ⟨v, av, nv⟩ := acc_normal (acc_subterm (.right p.nowhere .hole) ctx a appAcc)
      have next := (Context.right p.nowhere .hole).liftPath ctx av
      obtain ⟨z, vz, nz⟩ := acc_normal (acc_after next appAcc)
      exact p.emptyDomain (forms.mpr nv) (forms.mpr nz) vz
  | succ n ih =>
    cases args with
    | nil => cases over
    | cons a rest =>
      intro acc
      rw [applyArgs, ← fill_argsContext] at acc
      have appAcc := acc_subterm (argsContext rest) ctx _ acc
      obtain ⟨v, av, nv⟩ := acc_normal (acc_subterm (.right (tower p (n+1)).val .hole) ctx a appAcc)
      have contracted := path_append ((Context.right (tower p (n+1)).val .hole).liftPath ctx av)
        (tower_step p n v (forms.mpr nv))
      have next := acc_after ((argsContext rest).liftPath ctx contracted) acc
      rw [fill_argsContext] at next
      exact ih rest (Nat.lt_of_succ_lt_succ over) next

private theorem bound_ground_call {R} (ctx : Contextual R) (forms : ∀ {t}, Native t ↔ Normal R t)
    (strong : AccessibleOnNormalization R) (p : PartialPrograms R)
    (lhs rhs : Pattern) (arity : Arity quota lhs 0)
    (rule : ∀ env, Path R (lhs.instantiate env) (rhs.instantiate env))
    (i : Nat) (c : Context) (args : List Term)
    (occurs : rhs.instantiate (fun j => (tower p (quota j)).val) =
      c.fill (applyArgs (tower p (quota i)).val args)) : args.length ≤ quota i := by
  apply Nat.le_of_not_gt
  intro over
  have rootAcc := strong (arity_eval ctx p arity) (forms.mp (tower p 0).property)
  have rhsAcc := acc_after (rule _) rootAcc
  rw [occurs] at rhsAcc
  exact over_quota ctx forms p _ args over (acc_subterm c ctx _ rhsAcc)

/-- An occurrence of the indicated pattern anywhere inside a rule side. -/
inductive Occurs (t : Pattern) : Pattern → Prop where
  | here : Occurs t t
  | left : Occurs t f → Occurs t (.app f a)
  | right : Occurs t a → Occurs t (.app f a)

/-- A variable at the function head followed by that many arguments. -/
inductive VariableHead (i : Nat) : Pattern → Nat → Prop where
  | bare : VariableHead i (.hole i) 0
  | applied : VariableHead i f n → VariableHead i (.app f a) (n+1)

private theorem instantiate_occurs (h : Occurs sub t) (env : Nat → Term) :
    ∃ c : Context, t.instantiate env = c.fill (sub.instantiate env) := by
  induction h with
  | here => exact ⟨.hole, rfl⟩
  | @left f a _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨.left c (a.instantiate env), congrArg (· ⬝ a.instantiate env) hc⟩
  | @right a f _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨.right (f.instantiate env) c, congrArg (f.instantiate env ⬝ ·) hc⟩

private theorem applyArgs_append (f : Term) (xs ys : List Term) :
    applyArgs f (xs ++ ys) = applyArgs (applyArgs f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih => exact ih _

private theorem instantiate_head (h : VariableHead i sub n) (env : Nat → Term) :
    ∃ args, args.length = n ∧ sub.instantiate env = applyArgs (env i) args := by
  induction h with
  | bare => exact ⟨[], rfl, rfl⟩
  | @applied f n a _ ih =>
    obtain ⟨as, hn, ht⟩ := ih
    refine ⟨as ++ [a.instantiate env], by simp [hn], ?_⟩
    rw [applyArgs_append, ← ht]
    rfl

/-- A pure linear left side cannot introduce extra arguments at any variable
head on the right. The quota derivation and the offending occurrence are
purely syntactic and admit repeated checking without interpreting a program. -/
theorem no_extra_variable_arguments {R} (ctx : Contextual R) (forms : ∀ {t}, Native t ↔ Normal R t)
    (strong : AccessibleOnNormalization R) (p : PartialPrograms R)
    (lhs rhs : Pattern) (arity : Arity quota lhs 0)
    (rule : ∀ env, Path R (lhs.instantiate env) (rhs.instantiate env))
    (occurs : Occurs sub rhs) (head : VariableHead i sub n) : n ≤ quota i := by
  let env (j : Nat) := (tower p (quota j)).val
  obtain ⟨c, hc⟩ := instantiate_occurs occurs env
  obtain ⟨as, hn, ht⟩ := instantiate_head head env
  exact hn ▸ bound_ground_call ctx forms strong p lhs rhs arity rule i c as
    (hc.trans (congrArg c.fill ht))

/-- Native finite partial lookup programs. Every deterministic finite table is
a partial computable map on native trees, including the empty-domain cases. -/
structure FiniteLookups (R : Term → Term → Prop) : Prop where
  one : ∀ {marker tag}, Native marker → Native tag → ∃ p, Native p ∧
    ∀ {v n}, Native v → Native n → (Path R (p ⬝ v) n ↔ v = marker ∧ n = tag)
  two : ∀ {marker tag key value}, Native marker → Native tag → Native key → Native value →
    key ≠ marker → ∃ p, Native p ∧ ∀ {v n}, Native v → Native n →
      (Path R (p ⬝ v) n ↔ (v = marker ∧ n = tag) ∨ (v = key ∧ n = value))

private inductive Address where
  | root
  | left (parent : Address)
  | right (parent : Address)
  deriving DecidableEq

private def Address.tree : Address → Term
  | .root => delta
  | .left a => stem a.tree
  | .right a => fork delta a.tree

private theorem Address.tree_native (a : Address) : Native a.tree := by
  induction a with
  | root => exact .leaf
  | left a ih => exact .stem ih
  | right a ih => exact .fork .leaf ih

private theorem Address.tree_injective (x y : Address) (eq : x.tree = y.tree) : x = y := by
  induction x generalizing y with
  | root => cases y <;> simp_all [Address.tree, stem, fork]
  | left a ih =>
    cases y with
    | left b => exact congrArg Address.left (ih b (Term.app.inj eq).2)
    | root | right => cases eq
  | right a ih =>
    cases y with
    | right b => exact congrArg Address.right (ih b (Term.app.inj eq).2)
    | root | left => cases eq

private def Address.tag (a : Address) := fork delta a.tree

private theorem Address.tag_native (a : Address) : Native a.tag := .fork .leaf a.tree_native

private theorem Address.tag_ne (a : Address) : a.tag ≠ stem delta := by
  intro h; cases h

/-- Marker-only states appear at the root and at right children. A left child
additionally accepts its right sibling and returns the parent. -/
private noncomputable def markerCode {R} (look : FiniteLookups R) (a : Address) :
    {q : Term // Native q} :=
  ⟨(look.one Native.leaf a.tag_native).choose, (look.one Native.leaf a.tag_native).choose_spec.1⟩

private theorem marker_spec {R} (look : FiniteLookups R) (a : Address) (nv : Native v) (nn : Native n) :
    Path R ((markerCode look a).val ⬝ v) n ↔ v = delta ∧ n = a.tag :=
  (look.one Native.leaf a.tag_native).choose_spec.2 nv nn

private theorem marker_ne_delta {R} (look : FiniteLookups R) (a : Address) :
    (markerCode look a).val ≠ delta := by
  intro eq
  have h : Path R ((markerCode look a).val ⬝ delta) (stem delta) := by rw [eq]; exact .refl
  exact a.tag_ne ((marker_spec look a Native.leaf (.stem .leaf)).mp h).2.symm

private noncomputable def code {R} (look : FiniteLookups R) : Address → {q : Term // Native q}
  | .root => markerCode look .root
  | .right a => markerCode look (.right a)
  | .left a =>
    let h := look.two Native.leaf (Address.left a).tag_native
      (markerCode look (.right a)).property (code look a).property (marker_ne_delta look _)
    ⟨h.choose, h.choose_spec.1⟩

private theorem siblings_spec {R} (look : FiniteLookups R) (a : Address) (nv : Native v) (nn : Native n) :
    Path R ((code look (.left a)).val ⬝ v) n ↔
      (v = delta ∧ n = (Address.left a).tag) ∨
      (v = (code look (.right a)).val ∧ n = (code look a).val) :=
  (look.two Native.leaf (Address.left a).tag_native
    (markerCode look (.right a)).property (code look a).property (marker_ne_delta look _)).choose_spec.2 nv nn

private theorem code_mark {R} (look : FiniteLookups R) (a : Address) :
    Path R ((code look a).val ⬝ delta) a.tag := by
  cases a with
  | root => exact (marker_spec look _ .leaf (Address.tag_native _)).mpr ⟨rfl, rfl⟩
  | right a => exact (marker_spec look _ .leaf (Address.tag_native _)).mpr ⟨rfl, rfl⟩
  | left a => exact (siblings_spec look _ .leaf (Address.tag_native _)).mpr (.inl ⟨rfl, rfl⟩)

private theorem code_ne_delta {R} (look : FiniteLookups R)
    (forms : ∀ {t}, Native t ↔ Normal R t) (unique : UniqueResults R) (a : Address) :
    (code look a).val ≠ delta := by
  intro eq
  have h := code_mark look a
  rw [eq] at h
  exact a.tag_ne (unique h (forms.mp a.tag_native) .refl (forms.mp (.stem .leaf)))

private theorem code_injective {R} (look : FiniteLookups R)
    (forms : ∀ {t}, Native t ↔ Normal R t) (unique : UniqueResults R)
    (x y : Address) (eq : (code look x).val = (code look y).val) : x = y := by
  have hx := code_mark look x
  rw [eq] at hx
  have same := unique hx (forms.mp x.tag_native) (code_mark look y) (forms.mp y.tag_native)
  exact x.tree_injective y ((Term.app.inj same).2)

private theorem code_transition {R} (look : FiniteLookups R)
    (forms : ∀ {t}, Native t ↔ Normal R t) (unique : UniqueResults R)
    (a b : Address) (nn : Native n) (step : Path R ((code look a).val ⬝ (code look b).val) n) :
    ∃ p, a = .left p ∧ b = .right p ∧ n = (code look p).val := by
  have excluded := code_ne_delta look forms unique b
  cases a with
  | root => exact False.elim (excluded ((marker_spec look _ (code look b).property nn).mp step).1)
  | right a => exact False.elim (excluded ((marker_spec look _ (code look b).property nn).mp step).1)
  | left a =>
    rcases (siblings_spec look _ (code look b).property nn).mp step with mark | trans
    · exact False.elim (excluded mark.1)
    · exact ⟨a, rfl, code_injective look forms unique _ _ trans.1, trans.2⟩

/-- Patterns in the pure applicative fragment contain variables and application. -/
inductive Pure : Pattern → Prop where
  | hole (i) : Pure (.hole i)
  | app : Pure f → Pure x → Pure (.app f x)

private def atAddress (t : Pattern) : Address → Option Pattern
  | .root => some t
  | .left p => match atAddress t p with
    | some (.app f _) => some f
    | _ => none
  | .right p => match atAddress t p with
    | some (.app _ x) => some x
    | _ => none

private def location (t : Pattern) (pos : Address) (i : Nat) : Address :=
  match t with
  | .delta | .hole _ => pos
  | .app f x => if i ∈ f.variables then location f (.left pos) i else location x (.right pos) i

private theorem location_at {tree : Pattern} (t : Pattern) (p : Address)
    (here : atAddress tree p = some t) (mem : i ∈ t.variables) :
    atAddress tree (location t p i) = some (.hole i) := by
  induction t generalizing p with
  | delta => cases mem
  | hole j => simpa [Pattern.variables] using (show atAddress tree p = some (.hole i) by
      have eq : i = j := by simpa [Pattern.variables] using mem
      exact eq ▸ here)
  | app f x ihf ihx =>
    rw [location]; split
    · exact ihf _ (by simp [atAddress, here]) (by assumption)
    · exact ihx _ (by simp [atAddress, here])
        ((List.mem_append.mp mem).resolve_left (by assumption))

private theorem code_eval {R} (ctx : Contextual R) (look : FiniteLookups R)
    (t : Pattern) (pure : Pure t) (linear : t.variables.Nodup)
    (p : Address) (env : Nat → Term)
    (assigned : ∀ i ∈ t.variables, env i = (code look (location t p i)).val) :
    Path R (t.instantiate env) (code look p).val := by
  induction pure generalizing p with
  | hole i => exact (assigned i (by simp [Pattern.variables])) ▸ Path.refl
  | @app f x hf hx ihf ihx =>
    obtain ⟨lf, lx, distinct⟩ := List.nodup_append.mp linear
    have left := ihf lf (Address.left p) (fun i h => by
      simpa [location, h] using assigned i (List.mem_append_left _ h))
    have right := ihx lx (Address.right p) (fun i h => by
      have no : i ∉ f.variables := fun h' => distinct i h' i h rfl
      simpa [location, no] using assigned i (List.mem_append_right _ h))
    exact path_append ((Context.left .hole (x.instantiate env)).liftPath ctx left)
      (path_append ((Context.right (code look (.left p)).val .hole).liftPath ctx right)
        ((siblings_spec look p (code look (.right p)).property (code look p).property).mpr
          (.inr ⟨rfl, rfl⟩)))

private theorem recognize_pure {R} (ctx : Contextual R) (look : FiniteLookups R)
    (forms : ∀ {t}, Native t ↔ Normal R t) (unique : UniqueResults R)
    (strong : AccessibleOnNormalization R) (lhs : Pattern) (t : Pattern) (pure : Pure t)
    (bound : ∀ i ∈ t.variables, i ∈ lhs.variables) (nn : Native n)
    (out : Path R (t.instantiate (fun i => (code look (location lhs .root i)).val)) n) :
    ∃ p, atAddress lhs p = some t ∧ n = (code look p).val := by
  let env (i : Nat) := (code look (location lhs .root i)).val
  induction pure generalizing n with
  | hole i =>
    exact ⟨_, location_at lhs .root rfl (bound i (by simp [Pattern.variables])),
      unique out (forms.mp nn) .refl (forms.mp (code look _).property)⟩
  | @app f x hf hx ihf ihx =>
    obtain ⟨fn, qf, nf⟩ := subterm_native ctx forms.mpr strong (.left .hole (x.instantiate env))
      out (forms.mp nn)
    obtain ⟨xn, qx, nx⟩ := subterm_native ctx forms.mpr strong (.right (f.instantiate env) .hole)
      out (forms.mp nn)
    obtain ⟨fp, atf, rfl⟩ := ihf (fun i h => bound i (List.mem_append_left _ h)) nf qf
    obtain ⟨xp, atx, rfl⟩ := ihx (fun i h => bound i (List.mem_append_right _ h)) nx qx
    have fur := (Context.left .hole (x.instantiate env)).liftPath ctx qf
    have xar := (Context.right (code look fp).val .hole).liftPath ctx qx
    have both := path_append fur xar
    have acc := acc_after both (strong out (forms.mp nn))
    obtain ⟨w, pw, nw⟩ := acc_normal acc
    have eq := unique out (forms.mp nn) (path_append both pw) nw
    obtain ⟨p, rfl, rfl, hw⟩ := code_transition look forms unique fp xp (forms.mpr nw) pw
    refine ⟨p, ?_, eq.trans hw⟩
    cases par : atAddress lhs p with
    | none => simp [atAddress, par] at atf
    | some t =>
      cases t <;> simp_all [atAddress]

private theorem occurs_trans (h : Occurs u v) (outer : Occurs v t) : Occurs u t := by
  induction outer with
  | here => exact h
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

private theorem pure_subterm_of_comparable {R} (ctx : Contextual R) (look : FiniteLookups R)
    (forms : ∀ {t}, Native t ↔ Normal R t) (unique : UniqueResults R)
    (strong : AccessibleOnNormalization R) (lhs rhs u : Pattern) (hl : Pure lhs)
    (linear : lhs.variables.Nodup) (hu : Pure u)
    (bound : ∀ i ∈ u.variables, i ∈ lhs.variables)
    (comparable : ∀ env, Path R (lhs.instantiate env) (rhs.instantiate env) ∨
      Path R (rhs.instantiate env) (lhs.instantiate env)) (sub : Occurs u rhs) :
    Occurs u lhs := by
  let env (i : Nat) := (code look (location lhs .root i)).val
  have out := code_eval ctx look lhs hl linear .root env (fun _ _ => rfl)
  have normal := forms.mp (code look .root).property
  have acc : Acc (fun y x => R x y) (rhs.instantiate env) := by
    rcases comparable env with forward | backward
    · exact acc_after forward (strong out normal)
    · exact strong (path_append backward out) normal
  obtain ⟨c, hc⟩ := instantiate_occurs sub env
  rw [hc] at acc
  obtain ⟨n, pn, nn⟩ := acc_normal (acc_subterm c ctx _ acc)
  obtain ⟨p, hu, _⟩ := recognize_pure ctx look forms unique strong lhs u hu bound (forms.mpr nn) pn
  have occurrence {t : Pattern} (a : Address) : atAddress lhs a = some t → Occurs t lhs := by
    induction a generalizing t with
    | root => intro h; cases h; exact .here
    | left a ih =>
      intro child
      cases par : atAddress lhs a with
      | none => simp [atAddress, par] at child
      | some pt =>
        cases pt with
        | delta | hole => simp [atAddress, par] at child
        | app l r =>
          have e : l = t := by simpa [atAddress, par] using child
          subst t
          exact occurs_trans (.left .here) (ih par)
    | right a ih =>
      intro child
      cases par : atAddress lhs a with
      | none => simp [atAddress, par] at child
      | some pt =>
        cases pt with
        | delta | hole => simp [atAddress, par] at child
        | app l r =>
          have e : r = t := by simpa [atAddress, par] using child
          subst t
          exact occurs_trans (.right .here) (ih par)
  exact occurrence p hu

/-- In a linear pure left side, every pure subterm of a valid right side
must already occur literally at some position of the left side. -/
theorem pure_subterm_necessary {R} (ctx : Contextual R) (look : FiniteLookups R)
    (forms : ∀ {t}, Native t ↔ Normal R t) (unique : UniqueResults R)
    (strong : AccessibleOnNormalization R) (lhs rhs u : Pattern) (hl : Pure lhs)
    (linear : lhs.variables.Nodup) (hu : Pure u)
    (bound : ∀ i ∈ u.variables, i ∈ lhs.variables)
    (rule : ∀ env, Path R (lhs.instantiate env) (rhs.instantiate env)) (sub : Occurs u rhs) :
    Occurs u lhs :=
  pure_subterm_of_comparable ctx look forms unique strong lhs rhs u hl linear hu bound
    (fun env => .inl (rule env)) sub

/-- With a linear pure right side, every bound pure subterm of the left side
must occur literally on the right. Directed reduction of the left instance
to the normalizing right instance forces all its subterms to normalize. -/
theorem pure_subterm_necessary_of_pure_rhs {R} (ctx : Contextual R) (look : FiniteLookups R)
    (forms : ∀ {t}, Native t ↔ Normal R t) (unique : UniqueResults R)
    (strong : AccessibleOnNormalization R) (lhs rhs u : Pattern) (hr : Pure rhs)
    (linear : rhs.variables.Nodup) (hu : Pure u)
    (bound : ∀ i ∈ u.variables, i ∈ rhs.variables)
    (rule : ∀ env, Path R (lhs.instantiate env) (rhs.instantiate env)) (sub : Occurs u lhs) :
    Occurs u rhs :=
  pure_subterm_of_comparable ctx look forms unique strong rhs lhs u hr linear hu bound
    (fun env => .inr (rule env)) sub

/-- A balanced pure-to-pure rule cannot occur, including the identical case.
The contradiction uses the nonempty root step and accessibility at the chosen
native finite-lookup input. No assumption about left-side shape is required. -/
theorem no_pure_to_pure_rule {R} (ctx : Contextual R) (look : FiniteLookups R)
    (forms : ∀ {t}, Native t ↔ Normal R t) (unique : UniqueResults R)
    (strong : AccessibleOnNormalization R) (lhs rhs : Pattern) (hl : Pure lhs)
    (linear : lhs.variables.Nodup) (hr : Pure rhs) (bound : ∀ i ∈ rhs.variables, i ∈ lhs.variables) :
    ¬ (∀ env, R (lhs.instantiate env) (rhs.instantiate env)) := by
  intro rule
  let env (i : Nat) := (code look (location lhs .root i)).val
  have out := code_eval ctx look lhs hl linear .root env (fun _ _ => rfl)
  have normal := forms.mp (code look .root).property
  have acc := strong out normal
  have step := rule env
  obtain ⟨n, q, nn⟩ := acc_normal (acc.inv step)
  have same := unique (path_append (.snoc .refl step) q) nn out normal
  obtain ⟨p, atp, codeEq⟩ := recognize_pure ctx look forms unique strong lhs rhs hr bound (forms.mpr nn) q
  have rootEq := code_injective look forms unique p .root (codeEq.symm.trans same)
  subst p
  have equal : lhs = rhs := Option.some.inj atp
  subst rhs
  have impossible {t : Term} (a : Acc (fun y x => R x y) t) (self : R t t) : False := by
    induction a with
    | intro _ _ ih => exact ih _ self self
  exact impossible acc step

namespace Probe

/-- The identity and native constant programs used in the semantic probe. -/
structure Library (R : Term → Term → Prop) where
  identity : Term
  identityNative : Native identity
  identityLaw : ∀ {v}, Native v → Path R (identity ⬝ v) v
  constant : (v : Term) → Native v → {k : Term // Native k}
  constantLaw : ∀ {v a} (nv : Native v), Native a → Path R ((constant v nv).val ⬝ a) v

inductive Value where
  | leaf
  | stem (t : Value)
  | fork (x y : Value)
  | identity
  | constant (v : Value)
  deriving DecidableEq

def meaning {R} (lib : Library R) : Value → {v : Term // Native v}
  | .leaf => ⟨delta, .leaf⟩
  | .stem t => ⟨stem (meaning lib t).val, .stem (meaning lib t).property⟩
  | .fork x y => ⟨fork (meaning lib x).val (meaning lib y).val,
      .fork (meaning lib x).property (meaning lib y).property⟩
  | .identity => ⟨lib.identity, lib.identityNative⟩
  | .constant v => lib.constant (meaning lib v).val (meaning lib v).property

inductive Slot where | first | second | third

def ExitLaw (R : Term → Term → Prop) : Slot → Prop
  | .first => ∀ v, Path R (fork v delta ⬝ delta) v
  | .second => ∀ v, Path R (fork delta v ⬝ delta) v
  | .third => ∀ v, Path R (fork delta delta ⬝ v) v

def project : Slot → Value → Value → Value → Option Value
  | .first, a, .leaf, .leaf => some a
  | .second, .leaf, b, .leaf => some b
  | .third, .leaf, .leaf, c => some c
  | _, _, _, _ => none

def applyValue (k : Slot) : Value → Value → Option Value
  | .leaf, v => some (.stem v)
  | .stem a, v => some (.fork a v)
  | .fork a b, v => project k a b v
  | .identity, v => some v
  | .constant a, _ => some a

private theorem project_sound {R} (lib : Library R) (k : Slot) (law : ExitLaw R k)
    (a b v w : Value) (yes : project k a b v = some w) :
    Path R (fork (meaning lib a).val (meaning lib b).val ⬝ (meaning lib v).val) (meaning lib w).val := by
  cases k with
  | first => cases b <;> cases v <;> simp [project] at yes; subst w; exact law _
  | second => cases a <;> cases v <;> simp [project] at yes; subst w; exact law _
  | third => cases a <;> cases b <;> simp [project] at yes; subst w; exact law _

theorem applyValue_sound {R} (lib : Library R) (k : Slot) (law : ExitLaw R k)
    (f v w : Value) (yes : applyValue k f v = some w) :
    Path R ((meaning lib f).val ⬝ (meaning lib v).val) (meaning lib w).val := by
  cases f with
  | leaf => cases yes; exact .refl
  | stem t => cases yes; exact .refl
  | fork a b => exact project_sound lib k law a b v w yes
  | identity => cases yes; exact lib.identityLaw (meaning lib v).property
  | constant a => cases yes; exact lib.constantLaw _ (meaning lib v).property

def eval (k : Slot) (env : Nat → Value) : Pattern → Option Value
  | .delta => some .leaf
  | .hole i => some (env i)
  | .app f x => do
    let fv ← eval k env f
    let xv ← eval k env x
    applyValue k fv xv

theorem eval_sound {R} (ctx : Contextual R) (lib : Library R) (k : Slot)
    (law : ExitLaw R k) (env : Nat → Value) (t : Pattern) (v : Value)
    (yes : eval k env t = some v) :
    Path R (t.instantiate (fun i => (meaning lib (env i)).val)) (meaning lib v).val := by
  induction t generalizing v with
  | delta => cases yes; exact .refl
  | hole i => cases yes; exact .refl
  | app f x hf hx =>
    cases fval : eval k env f with
    | none => simp [eval, fval] at yes
    | some fv =>
      cases xval : eval k env x with
      | none => simp [eval, fval, xval] at yes
      | some xv =>
        have done : applyValue k fv xv = some v := by simpa [eval, fval, xval] using yes
        let xe := x.instantiate (fun i => (meaning lib (env i)).val)
        exact path_append ((Context.left .hole xe).liftPath ctx (hf fv fval))
          (path_append ((Context.right (meaning lib fv).val .hole).liftPath ctx (hx xv xval))
            (applyValue_sound lib k law fv xv v done))

/-- Every accepted probe equality follows from directed reduction to both native
answers. Thus any sound observation distinguishing those answers rejects a rule. -/
theorem equal_probe_answers {R} (ctx : Contextual R) (lib : Library R) (k : Slot)
    (law : ExitLaw R k) (forms : ∀ {t}, Native t → Normal R t) (unique : UniqueResults R)
    (lhs rhs : Pattern) (rule : ∀ e, Path R (lhs.instantiate e) (rhs.instantiate e))
    (env : Nat → Value) (vl vr : Value)
    (hl : eval k env lhs = some vl) (hr : eval k env rhs = some vr) :
    (meaning lib vl).val = (meaning lib vr).val :=
  unique (eval_sound ctx lib k law env lhs vl hl) (forms (meaning lib vl).property)
    (path_append (rule _) (eval_sound ctx lib k law env rhs vr hr)) (forms (meaning lib vr).property)

private theorem all_identity {R} (ctx : Contextual R) (lib : Library R)
    (t : Pattern) (pure : Pure t) :
    Path R (t.instantiate (fun _ => lib.identity)) lib.identity := by
  induction pure with
  | hole => exact .refl
  | @app f x _ _ hf hx =>
    exact path_append ((Context.left .hole (x.instantiate _)).liftPath ctx hf)
      (path_append ((Context.right lib.identity .hole).liftPath ctx hx) (lib.identityLaw lib.identityNative))

/-- An identical pure rewrite contradicts accessibility on the all-identity closing substitution. -/
theorem no_identical_pure_rule {R} (ctx : Contextual R) (lib : Library R)
    (forms : ∀ {t}, Native t → Normal R t) (strong : AccessibleOnNormalization R)
    (t : Pattern) (ht : Pure t) : ¬ (∀ e, R (t.instantiate e) (t.instantiate e)) := by
  intro self
  have absurdStep {t : Term} (acc : Acc (fun y x => R x y) t) (h : R t t) : False := by
    induction acc with
    | intro _ _ ih => exact ih _ h h
  exact absurdStep (strong (all_identity ctx lib t ht) (forms lib.identityNative)) (self _)

private theorem identity_fork {R} (lib : Library R) (forms : ∀ {t}, Native t → Normal R t)
    (unique : UniqueResults R) : ∃ a b, lib.identity = fork a b := by
  have hi := lib.identityLaw Native.leaf
  generalize eq : lib.identity = t at hi
  have nt := eq ▸ lib.identityNative
  cases nt with
  | leaf => exact False.elim (by cases unique hi (forms .leaf) .refl (forms (.stem .leaf)))
  | stem a => exact False.elim (by cases unique hi (forms .leaf) .refl (forms (.fork a .leaf)))
  | fork a b => exact ⟨_, _, rfl⟩

private theorem constant_fork {R} (lib : Library R) (forms : ∀ {t}, Native t → Normal R t)
    (unique : UniqueResults R) (nv : Native v) : ∃ a b, (lib.constant v nv).val = fork a b := by
  have ha := lib.constantLaw nv Native.leaf
  have hb := lib.constantLaw nv (Native.stem Native.leaf)
  generalize eq : (lib.constant v nv).val = t at ha hb
  have nt := eq ▸ (lib.constant v nv).property
  cases nt with
  | leaf =>
    have va := unique ha (forms nv) .refl (forms (.stem .leaf))
    have vb := unique hb (forms nv) .refl (forms (.stem (.stem .leaf)))
    cases va.symm.trans vb
  | stem n =>
    have va := unique ha (forms nv) .refl (forms (.fork n .leaf))
    have vb := unique hb (forms nv) .refl (forms (.fork n (.stem .leaf)))
    cases va.symm.trans vb
  | fork a b => exact ⟨_, _, rfl⟩

def Value.arity : Value → Nat
  | .leaf => 0
  | .stem _ => 1
  | _ => 2

private def rootArity : Term → Nat
  | .delta => 0
  | .app f _ => rootArity f + 1

private theorem arity_sound {R} (lib : Library R) (forms : ∀ {t}, Native t → Normal R t)
    (unique : UniqueResults R) (v : Value) : rootArity (meaning lib v).val = v.arity := by
  cases v with
  | leaf | stem | fork => rfl
  | identity =>
    obtain ⟨a, b, eq⟩ := identity_fork lib forms unique
    change rootArity lib.identity = 2
    rw [eq]; rfl
  | constant v =>
    obtain ⟨a, b, eq⟩ := constant_fork lib forms unique (meaning lib v).property
    change rootArity (lib.constant _ _).val = 2
    rw [eq]; rfl

private theorem id_ne_constant {R} (lib : Library R) (forms : ∀ {t}, Native t → Normal R t)
    (unique : UniqueResults R) (nv : Native v) : lib.identity ≠ (lib.constant v nv).val := by
  intro eq
  have same {a} (na : Native a) : a = v := by
    have out := lib.identityLaw na
    rw [eq] at out
    exact unique out (forms na) (lib.constantLaw nv na) (forms nv)
  cases (same Native.leaf).trans (same (Native.stem Native.leaf)).symm

/-- Observable differences of native constructors and of named programs.
An opaque fork program and an explicit fork can denote the same tree. -/
inductive Different : Value → Value → Prop where
  | arity : a.arity ≠ b.arity → Different a b
  | stem : Different a b → Different (.stem a) (.stem b)
  | forkLeft : Different a b → Different (.fork a x) (.fork b y)
  | forkRight : Different x y → Different (.fork a x) (.fork b y)
  | identityConstant : Different .identity (.constant a)
  | constantIdentity : Different (.constant a) .identity
  | constants : Different a b → Different (.constant a) (.constant b)

theorem different_sound {R} (lib : Library R) (forms : ∀ {t}, Native t → Normal R t)
    (unique : UniqueResults R) (d : Different a b) : (meaning lib a).val ≠ (meaning lib b).val := by
  induction d with
  | arity h =>
    exact fun eq => h ((arity_sound lib forms unique _).symm.trans
      ((congrArg rootArity eq).trans (arity_sound lib forms unique _)))
  | stem _ ih => exact fun eq => ih (Term.app.inj eq).2
  | forkLeft _ ih => exact fun eq => ih (Term.app.inj (Term.app.inj eq).1).2
  | forkRight _ ih => exact fun eq => ih (Term.app.inj eq).2
  | identityConstant => exact id_ne_constant lib forms unique _
  | constantIdentity => exact Ne.symm (id_ne_constant lib forms unique _)
  | @constants a b _ ih =>
    intro eq
    have qa := lib.constantLaw (meaning lib a).property Native.leaf
    change (lib.constant _ _).val = (lib.constant _ _).val at eq
    rw [eq] at qa
    exact ih (unique qa (forms (meaning lib a).property) (lib.constantLaw (meaning lib b).property Native.leaf)
      (forms (meaning lib b).property))

end Probe

/-- The least equivalence and application congruence containing the supplied
ground equations. Restricting the instances to a finite collection is allowed. -/
inductive Congruence (E : Term → Term → Prop) : Term → Term → Prop where
  | eqn : E a b → Congruence E a b
  | refl : Congruence E a a
  | symm : Congruence E a b → Congruence E b a
  | trans : Congruence E a b → Congruence E b c → Congruence E a c
  | app : Congruence E f g → Congruence E x y → Congruence E (f ⬝ x) (g ⬝ y)

/-- Global confluence ensures that every ground equality produced by
congruence closure joins by directed paths in the unrestricted calculus. -/
theorem ground_congruence_joins {R E} (ctx : Contextual R)
    (confluent : ∀ {s a b}, Path R s a → Path R s b → ∃ w, Path R a w ∧ Path R b w)
    (sound : ∀ {s t}, E s t → Path R s t) (h : Congruence E x y) :
    ∃ z, Path R x z ∧ Path R y z := by
  induction h with
  | eqn h => exact ⟨_, sound h, .refl⟩
  | refl => exact ⟨_, .refl, .refl⟩
  | symm _ ih => obtain ⟨w, aw, bw⟩ := ih; exact ⟨w, bw, aw⟩
  | trans _ _ ih ij =>
    obtain ⟨w, aw, bw⟩ := ih
    obtain ⟨z, bz, cz⟩ := ij
    obtain ⟨v, wv, zv⟩ := confluent bw bz
    exact ⟨v, path_append aw wv, path_append cz zv⟩
  | @app f g x y _ _ ih ij =>
    obtain ⟨w, fw, gw⟩ := ih
    obtain ⟨v, xv, yv⟩ := ij
    exact ⟨w ⬝ v, path_append ((Context.left .hole x).liftPath ctx fw)
        ((Context.right w .hole).liftPath ctx xv),
      path_append ((Context.left .hole y).liftPath ctx gw) ((Context.right w .hole).liftPath ctx yv)⟩

/-- Two different native trees in one ground congruence class refute admissibility. -/
theorem ground_congruence_native {R E} (ctx : Contextual R)
    (confluent : ∀ {s a b}, Path R s a → Path R s b → ∃ w, Path R a w ∧ Path R b w)
    (forms : ∀ {t}, Native t → Normal R t) (sound : ∀ {s t}, E s t → Path R s t)
    (nx : Native x) (ny : Native y) (h : Congruence E x y) : x = y := by
  have fixed {a b : Term} (na : Normal R a) (p : Path R a b) : a = b := by
    induction p with
    | refl => rfl
    | snoc _ step ih => exact False.elim (na _ (ih ▸ step))
  obtain ⟨w, xw, yw⟩ := ground_congruence_joins ctx confluent sound h
  exact (fixed (forms nx) xw).trans (fixed (forms ny) yw).symm

end Tier24
