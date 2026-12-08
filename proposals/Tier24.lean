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

end Tier24
