import Least
namespace Manna

open Scalar List
variable {I J F : Type} [Scalar F] [DecidableEq I] [DecidableEq J]
variable (m : Market I J F)

/-- Observer i's possible comparison values, before or after a deletion. -/
def alternatives (i : I) := (allocations m).flatMap fun A =>
  m.agents.flatMap fun j =>
    bundle m A i j :: m.items.map (without m A i j)

theorem options (i j : I) (A : Allocation I J) :
    bundle m A i j ∈ alternatives m i ∧ ∀ c, without m A i j c ∈ alternatives m i := by
  have insert (z) (h : z ∈ bundle m A i j :: m.items.map (without m A i j)) :
      z ∈ alternatives m i :=
    mem_flatMap.mpr ⟨A,listed m A,mem_flatMap.mpr ⟨j,m.everyone j,h⟩⟩
  exact ⟨insert _ mem_cons_self, fun c =>
    insert _ (mem_cons_of_mem _ (mem_map.mpr ⟨c,m.complete c,rfl⟩))⟩

theorem gap (i : I) (x : F) :
    ∃ t, 0 < t ∧ x < t ∧ ∀ y ∈ alternatives m i, 0 < y → x < y → t ≤ y := by
  let l := 1 :: (x+1) :: alternatives m i
  have ex : ∃ y ∈ l, 0 < y ∧ x < y := by
    rcases total 0 x with h|h
    · exact ⟨x+1,by simp [l],lelt h (grow _ pos1),grow _ pos1⟩
    · exact ⟨1,by simp [l],pos1,lelt h pos1⟩
  obtain ⟨y,_,⟨a,b⟩,e⟩ := minimum l (fun z => 0 < z ∧ x < z) id ex
  exact ⟨y,a,b,fun z hz p q => e z (by simp [l,hz]) ⟨p,q⟩⟩

/-- A strictly better positive target, at most any attainable strictly
better comparison value when own utility is nonnegative. -/
noncomputable def target (i : I) (x : F) := Classical.choose (gap m i x)
theorem targetSpec (i : I) (x : F) :
    0 < target m i x ∧ x < target m i x ∧
    ∀ y ∈ alternatives m i, 0 < y → x < y → target m i x ≤ y :=
  Classical.choose_spec (gap m i x)

abbrev Weights (I F : Type) := Option I → F
def price (w : Weights I F) (i : I) := w (some i)

noncomputable def label (A : Allocation I J) (i : I) := target m i (own m A i)

noncomputable def rootArc (A : Allocation I J) (i : I) : Arc (Option I) F :=
  ⟨none,some i,1,label m A i⟩

def goodArc (A : Allocation I J) (c : J) (i : I) : Arc (Option I) F :=
  ⟨some i,some (A c),m.v i c,m.v (A c) c⟩

def debtArc (A : Allocation I J) (c : J) (i : I) : Arc (Option I) F :=
  ⟨some (A c),some i,-m.v (A c) c,-m.v i c⟩

inductive Active (A : Allocation I J) : Arc (Option I) F → Prop
  | floor (i) : Active A (rootArc m A i)
  | good (c i) : 0 < m.v i c → 0 < m.v (A c) c → Active A (goodArc m A c i)
  | debt (c i) : m.v (A c) c < 0 → m.v i c < 0 → Active A (debtArc m A c i)

def nodes := none :: m.agents.map some

omit [Scalar F] [DecidableEq I] [DecidableEq J] in
theorem nodeMem (x : Option I) : x ∈ nodes m := by
  cases x <;> simp [nodes,m.everyone]

omit [DecidableEq I] [DecidableEq J] in
theorem negPositive {x : F} (h : x < 0) : 0 < -x := by
  have e := diffPos h
  rwa [zeroAdd] at e

noncomputable def graph (A : Allocation I J) : System (Option I) F where
  nodes := nodes m
  root := none
  cover := nodeMem m
  arcs := (m.agents.map (rootArc m A)) ++ m.items.flatMap (fun c =>
    (m.agents.map (goodArc m A c)) ++ m.agents.map (debtArc m A c))
  active := Active m A
  finite := by
    intro e h
    cases h with
    | floor i => exact mem_append.mpr (.inl (mem_map.mpr ⟨i,m.everyone _,rfl⟩))
    | good c i _ _ =>
      exact mem_append.mpr (.inr (mem_flatMap.mpr ⟨c,m.complete c,
        mem_append.mpr (.inl (mem_map.mpr ⟨i,m.everyone _,rfl⟩))⟩))
    | debt c i _ _ =>
      exact mem_append.mpr (.inr (mem_flatMap.mpr ⟨c,m.complete c,
        mem_append.mpr (.inr (mem_map.mpr ⟨i,m.everyone _,rfl⟩))⟩))
  pos := by
    intro e h
    cases h with
    | floor i => exact ⟨pos1,(targetSpec m i _).1⟩
    | good _ _ a b => exact ⟨a,b⟩
    | debt _ _ a b => exact ⟨negPositive a,negPositive b⟩
  anchor := by
    intro i h
    cases i with
    | none => contradiction
    | some j => exact ⟨_,.floor j,rfl,rfl⟩

def Feasible (A : Allocation I J) (w : Weights I F) :=
  (∀ i, 0 ≤ own m A i) ∧ Pos w ∧ Support m A (price w) ∧
  ∀ i, w none ≤ price w i * label m A i

variable {m} {A : Allocation I J} {w : Weights I F}

theorem fitsOf (h : Feasible m A w) : (graph m A).Fits w := by
  refine ⟨h.2.1,?_⟩
  intro e he
  change Active m A e at he
  cases he with
  | floor i =>
    change w none * 1 ≤ _
    rw [mul1];exact h.2.2.2 i
  | good c i _ _ => exact h.2.2.1 c i
  | debt c i _ _ =>
    change price w (A c)*(-m.v (A c) c) ≤ price w i*(-m.v i c)
    rw [mulNeg,mulNeg];exact negFlip (h.2.2.1 c i)

def Candidate (m : Market I J F) (A : Allocation I J) :=
  (∀ i, 0 ≤ own m A i) ∧ ∃ u, Pos u ∧ Support m A u

theorem feasibleOf (can : Candidate m A) (f : (graph m A).Fits w) : Feasible m A w := by
  obtain ⟨ok,u,pu,su⟩ := can
  refine ⟨ok,f.1,?_,?_⟩
  · intro c i
    by_cases neg : m.v (A c) c < 0
    · have e := f.2 _ (show Active m A _ from .debt c i neg (strictChore pu su neg i))
      change price w (A c)*(-m.v (A c) c) ≤ price w i*(-m.v i c) at e
      rw [mulNeg,mulNeg] at e
      exact negRev e
    by_cases pos : 0 < m.v i c
    · have pt := posBack (pu _) (ltle (positive (pu i) pos) (su c i))
      exact f.2 _ (show Active m A _ from .good c i pos pt)
    exact chain (by simpa only [mulZero] using mulL (f.1 (some i)) (rev pos) :
        price w i*m.v i c ≤ 0)
      (by simpa only [mulZero] using mulL (f.1 (some (A c))) (rev neg))
  · intro i
    have e := f.2 _ (show Active m A _ from .floor i)
    change w none * 1 ≤ price w i * label m A i at e
    rwa [mul1] at e

#print axioms feasibleOf
end Manna
