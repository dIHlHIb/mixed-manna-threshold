import Finite
namespace Manna
open Scalar List

/-- The lists enumerate the whole agent and item types exactly once. -/
structure Market (I J F : Type) where
  agents : List I
  items : List J
  agent : I
  uniqueI : agents.Nodup
  uniqueJ : items.Nodup
  everyone : ∀ i, i ∈ agents
  complete : ∀ c, c ∈ items
  v : I → J → F

abbrev Allocation (I J : Type) := J → I

variable {I J F : Type} [Scalar F] [DecidableEq I] [DecidableEq J]
variable (m : Market I J F)

/-- Normalized values. The pairwise size comparison is equivalent to
using the largest cost, including when there is no strict chore. -/
def Domain : Prop :=
  ∀ c, (∀ i, m.v i c < 0) →
    (∀ i j, m.v i c = m.v j c) ∧
    ∀ i g, 0 < m.v i g → -(m.v i c) ≤ m.v i g

def allocations := tables m.agents m.agent m.items

omit [Scalar F] [DecidableEq I] in
theorem listed (A : Allocation I J) : A ∈ allocations m :=
  covers _ _ _ m.complete A (fun _ => m.everyone _)

def term (A : Allocation I J) (i j : I) (c : J) : F :=
  if A c = j then m.v i c else 0

def bundle (A : Allocation I J) (i j : I) := sumF m.items (term m A i j)
def own (A : Allocation I J) (i : I) := bundle m A i i

def without (A : Allocation I J) (i j : I) (c : J) :=
  sumF (m.items.erase c) (term m A i j)

def Fair (A : Allocation I J) (i j : I) : Prop :=
  bundle m A i j ≤ own m A i ∨
  (∃ c, A c = i ∧ bundle m A i j ≤ without m A i i c) ∨
  (∃ c, A c = j ∧ without m A i j c ≤ own m A i)

def EF1 (A : Allocation I J) := ∀ i j, Fair m A i j

def Support (A : Allocation I J) (w : I → F) :=
  ∀ c i, w i * m.v i c ≤ w (A c) * m.v (A c) c

def Pos (w : I → F) := ∀ i, 0 < w i

/-- Shares have common positive denominator D. Over a field one can
take D = 1. Over the integers all rational shares are allowed. -/
def fPO (A : Allocation I J) : Prop :=
  ∀ (D : F) (q : I → J → F), 0 < D → (∀ i c, 0 ≤ q i c) →
    (∀ c, sumF m.agents (fun i => q i c) = D) →
    (∀ i, D*own m A i ≤ sumF m.items (fun c => q i c*m.v i c)) →
    ∀ i, sumF m.items (fun c => q i c*m.v i c) ≤ D*own m A i

variable {m} {A : Allocation I J} {w : I → F}

theorem peel {j : I} {c : J} (e : A c = j) (i : I) :
    bundle m A i j = m.v i c + without m A i j c := by
  unfold bundle without
  rw [extract m.uniqueJ (m.complete c)]
  simp [term,e]

omit [DecidableEq J] in
theorem someGood {j : I} (h : 0 < own m A j) : ∃ g, A g = j ∧ 0 < m.v j g := by
  apply Classical.byContradiction
  intro no
  apply clash h
  rw [← sumZero m.items]
  apply sumLe
  intro c _
  unfold term
  split
  · rename_i e;exact rev (fun u => no ⟨c,e,u⟩)
  · exact self _

omit [DecidableEq J] in
theorem someBad {j : I} (h : own m A j < 0) : ∃ g, A g = j ∧ m.v j g < 0 := by
  apply Classical.byContradiction
  intro no
  apply clash h
  rw [← sumZero m.items]
  apply sumLe
  intro c _
  unfold term
  split
  · rename_i e;exact rev (fun u => no ⟨c,e,u⟩)
  · exact self _

omit [DecidableEq J] in
theorem supportedTerm (sp : Support m A w) (i j : I) (c : J) :
    w i * term m A i j c ≤ w j * term m A j j c := by
  unfold term
  split
  · rename_i eq
    rw [← eq]
    exact sp c i
  · rw [mulZero,mulZero];exact self _

omit [DecidableEq J] in
theorem supportedBundle (sp : Support m A w) (i j : I) :
    w i * bundle m A i j ≤ w j * own m A j := by
  unfold own bundle
  rw [sumMul,sumMul]
  exact sumLe (fun c _ => supportedTerm sp _ _ c)

theorem supportedRest (sp : Support m A w) (i j : I) (c : J) :
    w i * without m A i j c ≤ w j * without m A j j c := by
  unfold without
  rw [sumMul,sumMul]
  exact sumLe (fun g _ => supportedTerm sp _ _ g)

omit [DecidableEq I] [DecidableEq J] in
theorem strictChore (pw : Pos w) (sp : Support m A w) {c : J}
    (h : m.v (A c) c < 0) (i : I) : m.v i c < 0 := by
  have e := ltle (mulLt (pw (A c)) h) (eqLe (mulZero _))
  have u := lelt (sp c i) e
  exact flip (fun a => clash u (by simpa only [mulZero] using mulL (pw i) a))

omit [DecidableEq J] in
theorem supportedPO (pw : Pos w) (sp : Support m A w) : fPO m A := by
  intro D q _ nq totalQ better j
  apply rev
  intro improves
  let f := fun i c => w i*(D*term m A i i c)
  let g := fun i c => w i*(q i c*m.v i c)
  have row (i) : sumF m.items (f i) = w i*(D*own m A i) := by
    unfold own bundle
    rw [sumMul,sumMul]
  have row' (i) : sumF m.items (g i) = w i*sumF m.items (fun c => q i c*m.v i c) := by
    rw [sumMul]
  have gain : sumF m.agents (fun i => sumF m.items (f i)) <
      sumF m.agents (fun i => sumF m.items (g i)) := by
    apply sumLt _ (m.everyone j)
    · rw [row,row'];exact mulLt (pw j) improves
    · intro i _;rw [row,row'];exact mulL (pw i) (better i)
  rw [commute _ _ f,commute _ _ g] at gain
  apply clash gain
  apply sumLe
  intro c _
  have only : sumF m.agents (fun i => f i c) = D*(w (A c)*m.v (A c) c) := by
    rw [extract m.uniqueI (m.everyone (A c))]
    have z : sumF (m.agents.erase (A c)) (fun i => f i c) = 0 := by
      rw [← sumZero (m.agents.erase (A c))]
      apply sumEq
      intro i hi
      have ne : A c ≠ i := by intro e;rw [← e] at hi;exact m.uniqueI.not_mem_erase hi
      simp only [f,term,if_neg ne,mulZero]
    rw [z,add0]
    simp only [f,term,↓reduceIte];ac_rfl
  rw [only,← totalQ c,swapMul, sumMul]
  apply sumLe
  intro i _
  exact chain (eqLe (show g i c = q i c*(w i*m.v i c) by unfold g; ac_rfl))
    (by rw [swapMul _ (q i c)];exact mulNN (nq i c) (sp c i))

#print axioms supportedPO
end Manna
