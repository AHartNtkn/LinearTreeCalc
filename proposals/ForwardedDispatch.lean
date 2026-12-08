/-!
# Seven-rule shared dispatch

Open syntax permits proof on literal patterns followed by arbitrary substitution.
The closed object terms are exactly the expressions built from delta and app.
The layout is 00-201, the packing law is pair0-1-0, and the fork order is zero.
-/
namespace ForwardedDispatch

inductive Expr where
  | delta
  | app (fn arg : Expr)
  | var (index : Nat)

local infixl:70 " ⬝ " => Expr.app
def L := Expr.delta
def S (x : Expr) := L ⬝ x
def F (x y : Expr) := S x ⬝ y
def E (x r : Expr) := F L x ⬝ r
def D (f g : Expr) := F (S f) g
def T (v a b z : Expr) := F (F b v) a ⬝ z
def I := F L L
def B (f g : Expr) := F (F g L) f
def C (f g : Expr) := F (F I (S g)) f
def K (r : Expr) := C (S L) r
def H (f : Expr) := C (B L (C (B L L) L)) f

def leafHandler := B (S (F (C I L) L)) (B L (B L (C I L)))
def stemHandler := B (S (F (B (S (D I L)) (B L (B L (S I)))) L)) (B L (B (S I) L))
private def forkPart := C (B L (B (S I) L)) (B L (C (B L L) L))
def forkHandler := B (S (B L (C L I))) (B L (C (B L
  (B (S (F (B (S (F forkPart L)) (B L (B L forkPart))) L)) (B L (B (S I) L)))) L))
def forward (f g v : Expr) := T v (K leafHandler) (K stemHandler) (K forkHandler) ⬝ f ⬝ g

/-- All seven primitive root clauses. -/
inductive Root : Expr → Expr → Prop where
  | eL : Root (E L r) r
  | eS : Root (E (S x) r) (E x r)
  | eF : Root (E (F x y) r) (E x (E y r))
  | tL : Root (T L a b z) (a ⬝ (b ⬝ z))
  | tS : Root (T (S x) a b z) (b ⬝ (a ⬝ z) ⬝ x)
  | tF : Root (T (F x y) a b z) (z ⬝ (a ⬝ b) ⬝ x ⬝ y)
  | d : Root (D f g ⬝ v) (forward f g v)

inductive Step : Expr → Expr → Prop where
  | root : Root t u → Step t u
  | left : Step t u → Step (t ⬝ v) (u ⬝ v)
  | right : Step t u → Step (v ⬝ t) (v ⬝ u)

inductive Reduces : Expr → Expr → Prop where
  | refl : Reduces t t
  | cons : Step t u → Reduces u v → Reduces t v

namespace Reduces
theorem single (s : Step t u) : Reduces t u := .cons s .refl
theorem trans (p : Reduces t u) (q : Reduces u v) : Reduces t v := by
  induction p with
  | refl => exact q
  | cons s _ ih => exact .cons s (ih q)
theorem left (p : Reduces t u) (v : Expr) : Reduces (t ⬝ v) (u ⬝ v) := by
  induction p with
  | refl => exact .refl
  | cons s _ ih => exact .cons (.left s) ih
theorem right (v : Expr) (p : Reduces t u) : Reduces (v ⬝ t) (v ⬝ u) := by
  induction p with
  | refl => exact .refl
  | cons s _ ih => exact .cons (.right s) ih
end Reduces

def inst (env : Nat → Expr) : Expr → Expr
  | .delta => L
  | .var i => env i
  | .app a b => inst env a ⬝ inst env b

theorem Step.instantiate (s : Step t u) (env : Nat → Expr) : Step (inst env t) (inst env u) := by
  induction s with
  | root r =>
    cases r with
    | eL => exact .root .eL
    | eS => exact .root .eS
    | eF => exact .root .eF
    | tL => exact .root .tL
    | tS => exact .root .tS
    | tF => exact .root .tF
    | d => exact .root .d
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Reduces.instantiate (p : Reduces t u) (env : Nat → Expr) :
    Reduces (inst env t) (inst env u) := by
  induction p with
  | refl => exact .refl
  | cons s _ ih => exact .cons (s.instantiate env) ih

private inductive Shape : Expr → Type where
  | leaf : Shape L
  | stem (x : Expr) : Shape (S x)
  | fork (x y : Expr) : Shape (F x y)

private def shape (t : Expr) : Option (Shape t) :=
  match t with
  | .delta => some .leaf
  | .var _ => none
  | .app a b =>
    match shape a with
    | some .leaf => some (.stem b)
    | some (.stem x) => some (.fork x b)
    | some (.fork _ _) | none => none

/-- A proof-producing strategy for the E/T fragment used during forwarding. -/
private def contract (t : Expr) : Option {u // Step t u} :=
  match t with
  | .delta | .var _ => none
  | .app operator z =>
    match shape operator with
    | some (.fork control payload) =>
      match shape control with
      | some .leaf =>
        match shape payload with
        | some .leaf => some ⟨_, .root .eL⟩
        | some (.stem _) => some ⟨_, .root .eS⟩
        | some (.fork _ _) => some ⟨_, .root .eF⟩
        | none => none
      | some (.fork b tag) =>
        match shape tag with
        | some .leaf => some ⟨_, .root (.tL (a := payload) (b := b) (z := z))⟩
        | some (.stem _) => some ⟨_, .root .tS⟩
        | some (.fork _ _) => some ⟨_, .root .tF⟩
        | none => none
      | some (.stem _) | none => none
    | some .leaf | some (.stem _) | none => none

private noncomputable def advance (t : Expr) : Option {u // Step t u} :=
  Expr.rec (motive := fun e => Option {u // Step e u}) none
    (fun l r left right =>
      match contract (l ⬝ r) with
      | some s => some s
      | none =>
        match left with
        | some s => some ⟨_, .left s.property⟩
        | none =>
          match right with
          | some s => some ⟨_, .right s.property⟩
          | none => none)
    (fun _ => none) t

private noncomputable def reducePrefix (fuel : Nat) (t : Expr) : {u // Reduces t u} :=
  Nat.rec (motive := fun _ => (e : Expr) → {u // Reduces e u})
    (fun _ => ⟨_, .refl⟩)
    (fun _ next e =>
      match advance e with
      | none => ⟨_, .refl⟩
      | some s =>
        let tail := next s.val
        ⟨tail.val, .cons s.property tail.property⟩) fuel t

private def env (f g x y : Expr) : Nat → Expr
  | 0 => f
  | 1 => g
  | 2 => x
  | _ => y

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private def holeF := Expr.var 0
private def holeG := Expr.var 1
private def holeX := Expr.var 2
private def holeY := Expr.var 3

private theorem leafPrefix : Reduces (forward holeF holeG L) (D (holeF ⬝ L) (holeG ⬝ L)) :=
  (reducePrefix 196 _).property
private theorem stemPrefix : Reduces (forward holeF holeG (S holeX)) (D (B holeF L) (B holeG L) ⬝ holeX) :=
  (reducePrefix 190 _).property
private theorem forkPrefix : Reduces (forward holeF holeG (F holeX holeY)) (D (H holeF) (H holeG) ⬝ holeX ⬝ holeY) :=
  (reducePrefix 116 _).property

theorem distLeaf (p q : Expr) : Reduces (D p q ⬝ L) (D (p ⬝ L) (q ⬝ L)) :=
  .cons (.root .d) (leafPrefix.instantiate (env p q L L))
theorem distStem (p q a : Expr) : Reduces (D p q ⬝ S a) (D (B p L) (B q L) ⬝ a) :=
  .cons (.root .d) (stemPrefix.instantiate (env p q a L))
theorem distFork (p q a b : Expr) : Reduces (D p q ⬝ F a b) (D (H p) (H q) ⬝ a ⬝ b) :=
  .cons (.root .d) (forkPrefix.instantiate (env p q a b))


inductive Tree where
  | leaf
  | stem (x : Tree)
  | fork (x y : Tree)

def Tree.term : Tree → Expr
  | .leaf => L
  | .stem a => S a.term
  | .fork a b => F a.term b.term

theorem compose (p q a : Expr) : Reduces (B p q ⬝ a) (p ⬝ (q ⬝ a)) := .single (.root .tL)

private theorem helperPrefix : Reduces (H holeF ⬝ holeX) (B holeF (S holeX)) := (reducePrefix 6 _).property
private theorem helper (p a : Expr) : Reduces (H p ⬝ a) (B p (S a)) :=
  helperPrefix.instantiate (env p L a L)

private theorem inD (p : Reduces a a') (q : Reduces b b') : Reduces (D a b) (D a' b') :=
  ((Reduces.right L (Reduces.right L p)).left b).trans (Reduces.right _ q)

/-- The distribution invariant is the native distributor form itself. -/
theorem distribution (v : Tree) (p q : Expr) :
    Reduces (D p q ⬝ v.term) (D (p ⬝ v.term) (q ⬝ v.term)) := by
  induction v generalizing p q with
  | leaf => exact distLeaf p q
  | stem a ih =>
    exact ((distStem p q _).trans (ih _ _)).trans (inD (compose ..) (compose ..))
  | fork a b iha ihb =>
    exact (((((distFork p q _ _).trans ((iha _ _).left _)).trans
      ((inD (helper p _) (helper q _)).left _)).trans (ihb _ _)).trans
      (inD (compose ..) (compose ..)))

private def peelStem := C (C (B L (S (K I))) (K L)) (K L)
def decode := C (C (B L (S (K L))) (K L)) (K (B (S (B L L)) peelStem))
private theorem decodePrefix : Reduces (decode ⬝ D holeF holeG) (holeF ⬝ holeG) := (reducePrefix 44 _).property

theorem decodePair (p q : Expr) : Reduces (decode ⬝ D p q) (p ⬝ q) :=
  decodePrefix.instantiate (env p q L L)

def U (p q : Expr) := B decode (D p q)

theorem substitution (v : Tree) (p q : Expr) :
    Reduces (U p q ⬝ v.term) ((p ⬝ v.term) ⬝ (q ⬝ v.term)) :=
  ((compose ..).trans (Reduces.right decode (distribution v p q))).trans (decodePair ..)

theorem copying (v : Tree) : Reduces (U L I ⬝ v.term) (F v.term v.term) :=
  (substitution v L I).trans (.single (.right (.root .eL)))

def Normal (t : Expr) : Prop := ∀ u, ¬ Step t u

private theorem normalLeaf : Normal L := by
  intro u h
  cases h with
  | root h => cases h

private theorem normalStem (hx : Normal x) : Normal (S x) := by
  intro u h
  cases h with
  | root h => cases h
  | left h => exact normalLeaf _ h
  | right h => exact hx _ h

private theorem normalFork (hx : Normal x) (hy : Normal y) : Normal (F x y) := by
  intro u h
  cases h with
  | root h => cases h
  | left h => exact normalStem hx _ h
  | right h => exact hy _ h

theorem Tree.normal (v : Tree) : Normal v.term := by
  induction v with
  | leaf => exact normalLeaf
  | stem _ ih => exact normalStem ih
  | fork _ _ ihx ihy => exact normalFork ihx ihy


inductive Closed : Expr → Prop where
  | delta : Closed L
  | app : Closed p → Closed q → Closed (p ⬝ q)

private theorem saturated (a b c : Tree) : ∃ u, Root (F a.term b.term ⬝ c.term) u := by
  cases a with
  | leaf =>
    cases b with
    | leaf => exact ⟨_, .eL⟩
    | stem _ => exact ⟨_, .eS⟩
    | fork _ _ => exact ⟨_, .eF⟩
  | stem _ => exact ⟨_, .d⟩
  | fork _ tag =>
    cases tag with
    | leaf => exact ⟨_, .tL⟩
    | stem _ => exact ⟨_, .tS⟩
    | fork _ _ => exact ⟨_, .tF⟩

theorem normal_iff_native (h : Closed t) : Normal t ↔ ∃ v : Tree, v.term = t := by
  constructor
  · induction h with
    | delta => exact fun _ => ⟨.leaf, rfl⟩
    | app _ _ ihf iha =>
      intro hn
      cases ihf (fun _ s => hn _ (.left s)) with
      | intro v hv =>
        cases hv
        cases iha (fun _ s => hn _ (.right s)) with
        | intro w hw =>
          cases hw
          cases v with
          | leaf => exact ⟨.stem w, rfl⟩
          | stem a => exact ⟨.fork a w, rfl⟩
          | fork a b =>
            cases saturated a b w with
            | intro u s => exact False.elim (hn u (.root s))
  · intro e
    cases e with
    | intro v h => exact h ▸ v.normal

theorem erase (v : Tree) (r : Expr) : Reduces (E v.term r) r := by
  induction v generalizing r with
  | leaf => exact .single (.root .eL)
  | stem _ ih => exact .cons (.root .eS) (ih r)
  | fork _ _ iha ihb => exact .cons (.root .eF) ((iha _).trans (ihb r))

theorem exchange (p q a : Expr) : Reduces (C p q ⬝ a) (p ⬝ a ⬝ q) :=
  .cons (.root .tS) (.single (.left (.root .eL)))

theorem const_select (v : Tree) (r : Expr) : Reduces (K r ⬝ v.term) r :=
  (exchange ..).trans (erase ..)

private def Tree.k (v : Tree) : Tree := .fork (.fork (.fork .leaf .leaf) (.stem v)) (.stem .leaf)

def Q (a b c : Expr) := C (C (B L (S (K b))) (K a)) (K c)
private theorem casePrefix : Reduces (Q holeF holeG holeX ⬝ holeY) (T holeY (K holeF) (K holeG) (K holeX)) :=
  (reducePrefix 5 _).property
theorem caseCode_apply (a b c v : Expr) : Reduces (Q a b c ⬝ v) (T v (K a) (K b) (K c)) :=
  casePrefix.instantiate (env a b c v)

theorem case_leaf (a b c : Tree) : Reduces (Q a.term b.term c.term ⬝ L) a.term :=
  (caseCode_apply ..).trans (.cons (.root .tL)
    ((Reduces.right _ (const_select c.k b.term)).trans (const_select b a.term)))

theorem case_stem (a b c : Tree) (v : Expr) : Reduces (Q a.term b.term c.term ⬝ S v) (b.term ⬝ v) :=
  (caseCode_apply ..).trans (.cons (.root .tS)
    (((Reduces.right _ (const_select c.k a.term)).trans (const_select a b.term)).left v))

theorem case_fork (a b c : Tree) (v w : Expr) :
    Reduces (Q a.term b.term c.term ⬝ F v w) (c.term ⬝ v ⬝ w) :=
  (caseCode_apply ..).trans (.cons (.root .tF)
    ((((Reduces.right _ (const_select b.k a.term)).trans (const_select a c.term)).left v).left w))

theorem caseCode_normal (a b c : Tree) : Normal (Q a.term b.term c.term) := by
  repeat first | apply normalFork | apply normalStem | exact normalLeaf | exact Tree.normal _

theorem substCode_normal (a b : Tree) : Normal (U a.term b.term) := by
  repeat first | apply normalFork | apply normalStem | exact normalLeaf | exact Tree.normal _

end ForwardedDispatch
