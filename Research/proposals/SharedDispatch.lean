/-!
# Shared dispatch with nine primitive clauses

The object language has only a constant and binary application. The declarations
below expand the three dispatch forms at layout (0, 0, (1, 2, 0)), fork order
zero and distribution law pair0-10-3. A step may contract at any position.
-/

namespace SharedDispatch

inductive Term where
  | delta
  | app (fn arg : Term)

open Term
local infixl:70 " ⬝ " => Term.app

def L := delta
def S (x : Term) := L ⬝ x
def F (x y : Term) := S x ⬝ y

def E (e r : Term) := F L e ⬝ r
def D (f g : Term) := F (S f) g
def T (t a b z : Term) := F (F a b) t ⬝ z
def I := F L L
def B (f g : Term) := F (F f g) L
def C (f g : Term) := F (F f I) (S g)
def pack (p q : Term) := F (S (F p L)) (F q L)
def H (f : Term) := B (S f) L

inductive Label where
  | eraseLeaf | eraseStem | eraseFork | caseLeaf | caseStem | caseFork | distLeaf | distStem | distFork

/-- The complete set of primitive root contractions. -/
inductive Root : Label → Term → Term → Prop where
  | eraseLeaf : Root .eraseLeaf (E L r) r
  | eraseStem : Root .eraseStem (E (S x) r) (E x r)
  | eraseFork : Root .eraseFork (E (F x y) r) (E x (E y r))
  | caseLeaf : Root .caseLeaf (T L a b z) (a ⬝ (b ⬝ z))
  | caseStem : Root .caseStem (T (S x) a b z) (b ⬝ (a ⬝ z) ⬝ x)
  | caseFork : Root .caseFork (T (F x y) a b z) (z ⬝ (a ⬝ b) ⬝ x ⬝ y)
  | distLeaf : Root .distLeaf (D f g ⬝ L) (pack (f ⬝ L) (g ⬝ L))
  | distStem : Root .distStem (D f g ⬝ S x) (D (B f L) (B g L) ⬝ x)
  | distFork : Root .distFork (D f g ⬝ F x y) (D (H f) (H g) ⬝ x ⬝ y)

inductive Step : Term → Term → Prop where
  | root : Root i a b → Step a b
  | left : Step a b → Step (a ⬝ c) (b ⬝ c)
  | right : Step a b → Step (c ⬝ a) (c ⬝ b)

/-- A directed sequence of exactly n unrestricted primitive contractions. -/
inductive Steps : Nat → Term → Term → Prop where
  | refl : Steps 0 a a
  | next : Steps n a b → Step b c → Steps (n + 1) a c

namespace Steps

theorem single (h : Step a b) : Steps 1 a b := .next .refl h

theorem trans (h : Steps n a b) (k : Steps m b c) : Steps (n + m) a c := by
  induction k with
  | refl => exact h
  | next _ s ih => exact .next (ih h) s

theorem left (h : Steps n a b) (c : Term) : Steps n (a ⬝ c) (b ⬝ c) := by
  induction h with
  | refl => exact .refl
  | next _ s ih => exact .next ih (.left s)

theorem right (h : Steps n a b) (c : Term) : Steps n (c ⬝ a) (c ⬝ b) := by
  induction h with
  | refl => exact .refl
  | next _ s ih => exact .next ih (.right s)

end Steps

/-- A native value and its literal embedding into application syntax. -/
inductive Tree where
  | leaf
  | stem (child : Tree)
  | fork (left right : Tree)

def Tree.term : Tree → Term
  | .leaf => L
  | .stem x => S x.term
  | .fork x y => F x.term y.term

def Tree.nodes : Tree → Nat
  | .leaf => 1
  | .stem x => 1 + x.nodes
  | .fork x y => 1 + x.nodes + y.nodes

theorem erase (v : Tree) (r : Term) : Steps v.nodes (E v.term r) r := by
  induction v generalizing r with
  | leaf => exact .single (.root .eraseLeaf)
  | stem x ih => exact (Steps.single (.root .eraseStem)).trans (ih r)
  | fork x y ihx ihy =>
    exact ((Steps.single (.root .eraseFork)).trans (ihx (E y.term r))).trans (ihy r)

theorem identity (x : Term) : Step (I ⬝ x) x := .root .eraseLeaf

theorem compose (f g z : Term) : Step (B f g ⬝ z) (f ⬝ (g ⬝ z)) := .root .caseLeaf

theorem exchange (f g z : Term) : Steps 2 (C f g ⬝ z) (f ⬝ z ⬝ g) :=
  .next (.single (.root .caseStem)) (.left (identity (f ⬝ z)))

private theorem packSteps (ha : Step a a') (hb : Step b b') :
    Steps 2 (pack a b) (pack a' b') :=
  .next (.single (.left (.right (.right (.left (.right ha)))))) (.right (.left (.right hb)))

/-- Cost of the prefix up to the literal packed result, with both coefficient
applications left suspended at the endpoint. -/
def Tree.distributionCost : Tree → Nat
  | .leaf => 1
  | .stem x => 1 + x.distributionCost + 2
  | .fork x y => 1 + x.distributionCost + 2 + y.distributionCost + 2

theorem distribution (v : Tree) (f g : Term) :
    Steps v.distributionCost (D f g ⬝ v.term) (pack (f ⬝ v.term) (g ⬝ v.term)) := by
  induction v generalizing f g with
  | leaf => exact .single (.root .distLeaf)
  | stem x ih =>
    exact ((Steps.single (.root .distStem)).trans (ih (B f L) (B g L))).trans
      (packSteps (compose f L x.term) (compose g L x.term))
  | fork x y ihx ihy =>
    have assemble : Steps 2 (pack (H f ⬝ x.term) (H g ⬝ x.term))
        (D (B f (S x.term)) (B g (S x.term))) :=
      packSteps (compose (S f) L x.term) (compose (S g) L x.term)
    exact ((((Steps.single (.root .distFork)).trans ((ihx (H f) (H g)).left y.term)).trans
      (assemble.left y.term)).trans (ihy (B f (S x.term)) (B g (S x.term)))).trans
      (packSteps (compose f (S x.term) y.term) (compose g (S x.term) y.term))

def Normal (t : Term) : Prop := ∀ u, ¬ Step t u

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

private theorem saturatedReducible (x y z : Tree) : ∃ i u, Root i (F x.term y.term ⬝ z.term) u := by
  cases x with
  | leaf =>
    cases y with
    | leaf => exact ⟨_, _, .eraseLeaf⟩
    | stem _ => exact ⟨_, _, .eraseStem⟩
    | fork _ _ => exact ⟨_, _, .eraseFork⟩
  | stem _ =>
    cases z with
    | leaf => exact ⟨_, _, .distLeaf⟩
    | stem _ => exact ⟨_, _, .distStem⟩
    | fork _ _ => exact ⟨_, _, .distFork⟩
  | fork _ _ =>
    cases y with
    | leaf => exact ⟨_, _, .caseLeaf⟩
    | stem _ => exact ⟨_, _, .caseStem⟩
    | fork _ _ => exact ⟨_, _, .caseFork⟩

theorem normal_iff_native (t : Term) : Normal t ↔ ∃ v : Tree, v.term = t := by
  constructor
  · induction t with
    | delta => exact fun _ => ⟨.leaf, rfl⟩
    | app f a ihf iha =>
      intro h
      cases ihf (fun _ s => h _ (.left s)) with
      | intro v hv =>
        cases hv
        cases iha (fun _ s => h _ (.right s)) with
        | intro w hw =>
          cases hw
          cases v with
          | leaf => exact ⟨.stem w, rfl⟩
          | stem x => exact ⟨.fork x w, rfl⟩
          | fork x y =>
            cases saturatedReducible x y w with
            | intro _ redex =>
              cases redex with
              | intro u step => exact False.elim (h u (.root step))
  · intro h
    cases h with
    | intro v hv => exact hv ▸ v.normal

private theorem forkCostArithmetic (a b : Nat) :
    1 + a + 2 + b + 2 + 2 = 3 + (a + 2) + (b + 2) := by
  rw [Nat.add_comm 1 a, Nat.add_comm 3 (a + 2)]
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg Nat.succ ih

theorem distributionCost_add_two (v : Tree) : v.distributionCost + 2 = 3 * v.nodes := by
  induction v with
  | leaf => rfl
  | stem x ih =>
    show 1 + x.distributionCost + 2 + 2 = 3 * (1 + x.nodes)
    rw [Nat.mul_add, Nat.mul_one, ← ih, Nat.add_comm 1 x.distributionCost,
        Nat.add_comm 3 (x.distributionCost + 2)]
  | fork x y ihx ihy =>
    show 1 + x.distributionCost + 2 + y.distributionCost + 2 + 2 = 3 * (1 + x.nodes + y.nodes)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, ← ihx, ← ihy]
    exact forkCostArithmetic _ _

/-- A constant program first routes a discarded argument into structural erasure. -/
def constCode (r : Term) := C (S L) r

theorem constCode_apply (r z : Term) : Steps 2 (constCode r ⬝ z) (E z r) :=
  exchange (S L) r z

/-- The native first projection, curried so that its first output is a constant program. -/
def firstProjection := B (S (F (S L) I)) L

theorem firstProjection_apply (r : Term) : Step (firstProjection ⬝ r) (constCode r) :=
  compose (S (F (S L) I)) L r

/-- A direct eliminator for a saturated fork. The fields may contain active terms. -/
def split (k : Term) := C (S I) (constCode k)

theorem split_fork (k x y : Term) : Steps 7 (split k ⬝ F x y) (k ⬝ x ⬝ y) :=
  (((exchange (S I) (constCode k) (F x y)).trans (.single (.root .caseFork))).trans
    (((constCode_apply k (S L)).left x).left y)).trans (((erase (.stem .leaf) k).left x).left y)

private def unstem := C (S (F L (S L))) L

private theorem unstem_stem (w : Term) : Steps 5 (unstem ⬝ S w) w :=
  ((exchange (S (F L (S L))) L (S w)).trans (.single (.root .caseStem))).trans
    (erase (.stem .leaf) w)

private def untag := split firstProjection

private theorem untag_fork (p : Term) : Steps 11 (untag ⬝ F p L) p :=
  (((split_fork firstProjection p L).trans ((Steps.single (firstProjection_apply p)).left L)).trans
    (constCode_apply p L)).trans (erase .leaf p)

private def untagLeft := B untag unstem

private theorem untagLeft_apply (p : Term) : Steps 17 (untagLeft ⬝ S (F p L)) p :=
  ((Steps.single (compose untag unstem (S (F p L)))).trans
    ((unstem_stem (F p L)).right untag)).trans (untag_fork p)

/-- Construct the literal B operator with a fixed right field. -/
private def composeWith (h : Term) := C (B L (C L h)) L

private theorem composeWith_apply (h u : Term) : Steps 5 (composeWith h ⬝ u) (B u h) :=
  ((exchange (B L (C L h)) L u).trans ((Steps.single (compose L (C L h) u)).left L)).trans
    (((exchange L h u).right L).left L)

private def combineFields := B (composeWith untag) untagLeft

private theorem combineFields_apply (x y : Term) :
    Steps 7 (combineFields ⬝ x ⬝ y) ((untagLeft ⬝ x) ⬝ (untag ⬝ y)) :=
  (((Steps.single (compose (composeWith untag) untagLeft x)).left y).trans
    ((composeWith_apply untag (untagLeft ⬝ x)).left y)).trans
    (.single (compose (untagLeft ⬝ x) untag y))

/-- Decode this distribution stencil without evaluating either payload. -/
def decode := split combineFields

theorem decode_pack (p q : Term) : Steps 42 (decode ⬝ pack p q) (p ⬝ q) :=
  (((split_fork combineFields (S (F p L)) (F q L)).trans
    (combineFields_apply (S (F p L)) (F q L))).trans
    ((untagLeft_apply p).left (untag ⬝ F q L))).trans ((untag_fork q).right p)

def substCode (f g : Term) := B decode (D f g)

theorem substitution (v : Tree) (f g : Term) :
    Steps (1 + v.distributionCost + 42) (substCode f g ⬝ v.term) ((f ⬝ v.term) ⬝ (g ⬝ v.term)) :=
  ((Steps.single (compose decode (D f g) v.term)).trans ((distribution v f g).right decode)).trans
    (decode_pack (f ⬝ v.term) (g ⬝ v.term))

theorem decode_normal : Normal decode := by
  repeat first | exact normalLeaf | apply normalStem | apply normalFork

theorem substCode_normal (hf : Normal f) (hg : Normal g) : Normal (substCode f g) := by
  repeat first | exact hf | exact hg | exact decode_normal | exact normalLeaf | apply normalStem | apply normalFork

/-- Contextual contraction carrying its primitive rule label. -/
inductive LabelStep (i : Label) : Term → Term → Prop where
  | root : Root i a b → LabelStep i a b
  | left : LabelStep i a b → LabelStep i (a ⬝ c) (b ⬝ c)
  | right : LabelStep i a b → LabelStep i (c ⬝ a) (c ⬝ b)

theorem LabelStep.step (s : LabelStep i a b) : Step a b := by
  induction s with
  | root h => exact .root h
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem step_iff_label (a b : Term) : Step a b ↔ ∃ i, LabelStep i a b := by
  constructor
  · intro s
    induction s with
    | root h => exact ⟨_, .root h⟩
    | left _ ih =>
      cases ih with
      | intro i t => exact ⟨i, .left t⟩
    | right _ ih =>
      cases ih with
      | intro i t => exact ⟨i, .right t⟩
  · intro s
    cases s with
    | intro _ h => exact h.step

private theorem noLeafStep (s : LabelStep i L t) : False := normalLeaf t s.step

private theorem inStem {P : Term → Prop} (s : LabelStep i (S x) t)
    (child : ∀ x', LabelStep i x x' → P (S x')) : P t := by
  cases s with
  | root h => cases h
  | left h => exact False.elim (noLeafStep h)
  | right h => exact child _ h

private theorem inFork {P : Term → Prop} (s : LabelStep i (F x y) t)
    (first : ∀ x', LabelStep i x x' → P (F x' y))
    (second : ∀ y', LabelStep i y y' → P (F x y')) : P t := by
  cases s with
  | root h => cases h
  | left h =>
    apply inStem h
    intro x' inner
    exact first x' inner
  | right h => exact second _ h

-- Invert steps through fixed native constructors until they reach a parameter.
-- Rebuild the same labelled step at that parameter's sole position in the RHS.
local syntax "routeResidual " ident " using " term : tactic
macro_rules
  | `(tactic| routeResidual $h:ident using $rule:term) => `(tactic|
    first
    | exact False.elim (noLeafStep $h)
    | (refine ⟨_, ?_, $rule⟩
       repeat first | exact $h | apply LabelStep.left | apply LabelStep.right
       done)
    | (apply inStem $h
       intro child sub
       routeResidual sub using $rule)
    | (apply inFork $h <;> intro child sub <;> routeResidual sub using $rule))

private theorem rootLeft (root : Root i (l ⬝ r) b) (inner : LabelStep j l l') :
    ∃ d, LabelStep j b d ∧ Root i (l' ⬝ r) d := by
  cases root with
  | eraseLeaf => routeResidual inner using Root.eraseLeaf
  | eraseStem => routeResidual inner using Root.eraseStem
  | eraseFork => routeResidual inner using Root.eraseFork
  | caseLeaf => routeResidual inner using Root.caseLeaf
  | caseStem => routeResidual inner using Root.caseStem
  | caseFork => routeResidual inner using Root.caseFork
  | distLeaf => routeResidual inner using Root.distLeaf
  | distStem => routeResidual inner using Root.distStem
  | distFork => routeResidual inner using Root.distFork

private theorem rootRight (root : Root i (l ⬝ r) b) (inner : LabelStep j r r') :
    ∃ d, LabelStep j b d ∧ Root i (l ⬝ r') d := by
  cases root with
  | eraseLeaf => routeResidual inner using Root.eraseLeaf
  | eraseStem => routeResidual inner using Root.eraseStem
  | eraseFork => routeResidual inner using Root.eraseFork
  | caseLeaf => routeResidual inner using Root.caseLeaf
  | caseStem => routeResidual inner using Root.caseStem
  | caseFork => routeResidual inner using Root.caseFork
  | distLeaf => routeResidual inner using Root.distLeaf
  | distStem => routeResidual inner using Root.distStem
  | distFork => routeResidual inner using Root.distFork

private theorem rootPeak (r : Root i a b) (s : LabelStep j a c) :
    (i = j ∧ b = c) ∨ ∃ d, LabelStep j b d ∧ LabelStep i c d := by
  cases s with
  | root t =>
    cases r <;> cases t <;> exact .inl ⟨rfl, rfl⟩
  | left t =>
    cases rootLeft r t with
    | intro d h => exact .inr ⟨d, h.1, .root h.2⟩
  | right t =>
    cases rootRight r t with
    | intro d h => exact .inr ⟨d, h.1, .root h.2⟩

private theorem swapPeak (h : (j = i ∧ c = b) ∨ ∃ d, LabelStep i c d ∧ LabelStep j b d) :
    (i = j ∧ b = c) ∨ ∃ d, LabelStep j b d ∧ LabelStep i c d := by
  cases h with
  | inl e => exact .inl ⟨e.1.symm, e.2.symm⟩
  | inr sq =>
    cases sq with
    | intro d p => exact .inr ⟨d, p.2, p.1⟩

/-- Competing contractions either give the same labelled result or commute
in one step on each side, exchanging the two primitive rule labels. -/
theorem labelledDiamond (h : LabelStep i a b) (k : LabelStep j a c) :
    (i = j ∧ b = c) ∨ ∃ d, LabelStep j b d ∧ LabelStep i c d := by
  induction h generalizing c with
  | root r => exact rootPeak r k
  | left h ih =>
    cases k with
    | root r => exact swapPeak (rootPeak r (.left h))
    | right s => exact .inr ⟨_, .right s, .left h⟩
    | left s =>
      cases ih s with
      | inl e => exact .inl ⟨e.1, congrArg (fun t => t ⬝ _) e.2⟩
      | inr sq =>
        cases sq with
        | intro _ p => exact .inr ⟨_, .left p.1, .left p.2⟩
  | right h ih =>
    cases k with
    | root r => exact swapPeak (rootPeak r (.right h))
    | left s => exact .inr ⟨_, .left s, .right h⟩
    | right s =>
      cases ih s with
      | inl e => exact .inl ⟨e.1, congrArg (fun t => _ ⬝ t) e.2⟩
      | inr sq =>
        cases sq with
        | intro _ p => exact .inr ⟨_, .right p.1, .right p.2⟩


/-- A reduction with the sum of any chosen nonnegative per-rule event counts. -/
inductive WorkPath (cost : Label → Nat) : Term → Term → Nat → Prop where
  | nil : WorkPath cost t t 0
  | cons : LabelStep i t u → WorkPath cost u v w → WorkPath cost t v (cost i + w)

private theorem peel (hn : Normal n) (p : WorkPath cost t n w)
    (s : LabelStep i t u) : ∃ r, WorkPath cost u n r ∧ w = cost i + r := by
  induction p generalizing i u with
  | nil => exact False.elim (hn _ ((step_iff_label _ _).2 ⟨_, s⟩))
  | cons first rest ih =>
    match labelledDiamond first s with
    | .inl ⟨rfl, rfl⟩ => exact ⟨_, rest, rfl⟩
    | .inr ⟨_, a, b⟩ =>
      match ih hn a with
      | ⟨r, tail, eq⟩ => exact ⟨_, .cons b tail, by rw [eq]; exact Nat.add_left_comm ..⟩

/-- Complete reductions agree on the result and on every sum of per-label costs.
Choosing one label's indicator counts its multiplicity. -/
theorem normalizationWork (hu : Normal u) (hv : Normal v)
    (p : WorkPath cost t u w) (q : WorkPath cost t v k) : u = v ∧ w = k := by
  induction q generalizing w with
  | nil =>
    cases p with
    | nil => exact ⟨rfl, rfl⟩
    | cons s _ => exact False.elim (hv _ ((step_iff_label _ _).2 ⟨_, s⟩))
  | cons s _ ih =>
    match peel hu p s with
    | ⟨_, tail, eq⟩ =>
      match ih hv tail with
      | ⟨e, rfl⟩ => exact ⟨e, eq⟩

/-- Every contextual strategy terminates when a normal form is reachable. -/
theorem stronglyNormalizingOfPath (hn : Normal n) (p : WorkPath (fun _ => 1) t n k) :
    Acc (fun u t => Step t u) t := by
  induction k generalizing t with
  | zero =>
    constructor
    intro u step
    match (step_iff_label _ _).1 step with
    | ⟨_, s⟩ =>
      match peel hn p s with
      | ⟨r, _, eq⟩ =>
        rw [Nat.add_comm 1 r] at eq
        exact Nat.noConfusion eq
  | succ k ih =>
    constructor
    intro u step
    match (step_iff_label _ _).1 step with
    | ⟨_, s⟩ =>
      match peel hn p s with
      | ⟨r, tail, eq⟩ =>
        rw [Nat.add_comm 1 r] at eq
        exact ih ((Nat.succ.inj eq).symm ▸ tail)

private theorem WorkPath.snoc (p : WorkPath cost t u w) (s : LabelStep i u v) :
    WorkPath cost t v (w + cost i) := by
  induction p with
  | nil => rw [Nat.zero_add]; exact WorkPath.cons s WorkPath.nil
  | cons first _ ih => rw [Nat.add_assoc]; exact WorkPath.cons first (ih s)

theorem Steps.unitWork (p : Steps k t u) : WorkPath (fun _ => 1) t u k := by
  induction p with
  | refl => exact .nil
  | next _ s ih =>
    match (step_iff_label _ _).1 s with
    | ⟨_, h⟩ => exact ih.snoc h

def Reduces (t u : Term) : Prop := ∃ k, Steps k t u

private theorem Reduces.trans (h : Reduces t u) (p : Reduces u v) : Reduces t v := by
  match h, p with
  | ⟨_, a⟩, ⟨_, b⟩ => exact ⟨_, a.trans b⟩

private theorem Reduces.left (h : Reduces t u) (r : Term) : Reduces (t ⬝ r) (u ⬝ r) := by
  match h with
  | ⟨_, a⟩ => exact ⟨_, a.left r⟩

private theorem Reduces.right (l : Term) (h : Reduces t u) : Reduces (l ⬝ t) (l ⬝ u) := by
  match h with
  | ⟨_, a⟩ => exact ⟨_, a.right l⟩

private theorem Reduces.one (s : Step t u) : Reduces t u := ⟨_, Steps.single s⟩

def Tree.constTree (r : Tree) : Tree :=
  .fork (.fork (.stem .leaf) (.fork .leaf .leaf)) (.stem r)

theorem constCode_native (r : Tree) : r.constTree.term = constCode r.term := rfl

theorem constCode_select (v : Tree) (r : Term) : Reduces (constCode r ⬝ v.term) r :=
  ⟨_, (constCode_apply _ _).trans (erase _ _)⟩

def caseCode (a b c : Term) := C (S (F (constCode a) (constCode b))) (constCode c)

theorem caseCode_normal (a b c : Tree) : Normal (caseCode a.term b.term c.term) :=
  Tree.normal (.fork (.fork (.stem (.fork a.constTree b.constTree)) (.fork .leaf .leaf)) (.stem c.constTree))

private theorem caseCode_apply (a b c v : Term) :
    Reduces (caseCode a b c ⬝ v) (T v (constCode a) (constCode b) (constCode c)) :=
  ⟨_, exchange _ _ _⟩

theorem case_leaf (a b c : Tree) : Reduces (caseCode a.term b.term c.term ⬝ L) a.term := by
  exact (caseCode_apply ..).trans ((Reduces.one (.root .caseLeaf)).trans
    ((Reduces.right _ (constCode_select c.constTree b.term)).trans (constCode_select b a.term)))

theorem case_stem (a b c : Tree) (x : Term) :
    Reduces (caseCode a.term b.term c.term ⬝ S x) (b.term ⬝ x) := by
  exact (caseCode_apply ..).trans ((Reduces.one (.root .caseStem)).trans
    (((Reduces.right _ (constCode_select c.constTree a.term)).trans (constCode_select a b.term)).left x))

theorem case_fork (a b c : Tree) (x y : Term) :
    Reduces (caseCode a.term b.term c.term ⬝ F x y) (c.term ⬝ x ⬝ y) := by
  exact (caseCode_apply ..).trans ((Reduces.one (.root .caseFork)).trans
    ((((Reduces.right _ (constCode_select b.constTree a.term)).trans (constCode_select a c.term)).left x).left y))

def copyCode := substCode L I

theorem copyCode_normal : Normal copyCode := substCode_normal normalLeaf (normalFork normalLeaf normalLeaf)

theorem copy_tree (v : Tree) :
    Steps ((1 + v.distributionCost + 42) + 1) (copyCode ⬝ v.term) (F v.term v.term) :=
  .next (substitution v L I) (.right (identity v.term))

/-- Move one selected contraction across a finite reduction.
It has at most one residual at the far end. -/
private theorem slide (s : LabelStep i t u) (p : Steps n t v) :
    ∃ q, Reduces u q ∧ (v = q ∨ LabelStep i v q) := by
  induction p generalizing i u with
  | refl => exact ⟨_, ⟨0, .refl⟩, .inr s⟩
  | next _ step ih =>
    match ih s, (step_iff_label _ _).1 step with
    | ⟨_, path, .inl rfl⟩, _ => exact ⟨_, path.trans (Reduces.one step), .inl rfl⟩
    | ⟨_, path, .inr residual⟩, ⟨_, nextStep⟩ =>
      match labelledDiamond residual nextStep with
      | .inl ⟨_, same⟩ => exact ⟨_, path, .inl same.symm⟩
      | .inr ⟨_, afterQ, afterV⟩ => exact ⟨_, path.trans (Reduces.one afterQ.step), .inr afterV⟩

/-- Confluence for arbitrary finite reductions, including terms without a normal form. -/
theorem confluence (p : Reduces t u) (q : Reduces t v) : ∃ w, Reduces u w ∧ Reduces v w := by
  cases q with
  | intro _ path =>
    induction path with
    | refl => exact ⟨_, ⟨0, .refl⟩, p⟩
    | next _ step ih =>
      match ih p, (step_iff_label _ _).1 step with
      | ⟨_, fromU, ⟨_, fromV⟩⟩, ⟨_, s⟩ =>
        match slide s fromV with
        | ⟨_, left, .inl rfl⟩ => exact ⟨_, fromU, left⟩
        | ⟨_, left, .inr right⟩ => exact ⟨_, fromU.trans (Reduces.one right.step), left⟩

end SharedDispatch
