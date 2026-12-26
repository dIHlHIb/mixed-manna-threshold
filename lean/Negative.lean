import Transfers

namespace Manna
open Scalar List
variable {I J F : Type} [Scalar F]

/-- Change in the two squares when a common negative entry v
moves from a bundle worth v+x to one worth y. -/
theorem contract {x y v : F} (neg : v < 0) (h : x < y) :
    x*x + (v+y)*(v+y) < (v+x)*(v+x) + y*y := by
  have e := mulLtR (negPositive neg) h
  rw [mulNeg,mulNeg] at e
  have u : v*y < v*x := by
    apply flip
    intro a
    apply clash e
    rw [swapMul v x,swapMul v y] at a
    exact negFlip a
  have g := ltlt (addLtL (v*y) u) (addLtR (v*x) u)
  have a := addLtL (x*x+v*v+y*y) g
  simp only [expandR,distribute]
  apply ltle _ (eqLe (show x*x+v*v+y*y+(v*x+v*x) = _ by ac_rfl))
  exact lelt (eqLe (by ac_rfl)) a

def Equal (m : Market I J F) (A : Allocation I J) :=
  Support m A (fun _ => 1)

variable [DecidableEq I]
def energy (m : Market I J F) (A : Allocation I J) :=
  sumF m.agents (fun i => own m A i*own m A i)

variable {m : Market I J F} {A : Allocation I J}

theorem equalBundle (sp : Equal m A) (i j : I) : bundle m A i j ≤ own m A j := by
  simpa only [oneMul] using supportedBundle sp i j

variable [DecidableEq J]

theorem balanced (m : Market I J F) :
    ∃ A, Equal m A ∧ ∀ B, Equal m B → energy m A ≤ energy m B := by
  have pick (c) : ∃ i, ∀ k, m.v k c ≤ m.v i c := by
    obtain ⟨i,_,_,e⟩ := maximum m.agents (fun _ => True) (fun k => m.v k c)
      ⟨m.agent,m.everyone _,trivial⟩
    exact ⟨i,fun k => e k (m.everyone _) trivial⟩
  let B := fun c => Classical.choose (pick c)
  have sp : Equal m B := by
    intro c i
    rw [oneMul,oneMul]
    exact Classical.choose_spec (pick c) i
  obtain ⟨A,_,ha,e⟩ := minimum (allocations m) (Equal m) (energy m) ⟨B,listed _ _,sp⟩
  exact ⟨A,ha,fun H h => e H (listed _ _) h⟩

theorem settled (dom : Domain m) (sp : Equal m A)
    (best : ∀ B, Equal m B → energy m A ≤ energy m B)
    {i c} (owner : A c = i) (neg : m.v i c < 0) (j : I) :
    own m A j ≤ without m A i i c := by
  subst i
  have str := strictChore (fun _ => pos1) sp neg
  have val := (dom c str).1 j (A c)
  by_cases e : A c = j
  · subst j
    unfold own
    rw [peel (c:=c) rfl]
    simpa only [zeroAdd] using addR (without m A (A c) (A c) c) (weak neg)
  apply rev
  intro gap
  have keep : Equal m (give A c j) := keepSupport sp (by rw [val])
  apply clash _ (best _ keep)
  unfold energy
  apply pairLt m.uniqueI (m.everyone (A c)) (m.everyone j) e
  · rw [afterFrom m rfl e, afterTo m e,val]
    have eq : own m A (A c) = m.v (A c) c + without m A (A c) (A c) c :=
      peel (c:=c) rfl _
    rw [eq]
    exact contract neg gap
  · intro k hi hj
    rw [afterOther m hi hj]

/-- A negative agent can delete an own chore against any target.
The same bound for one negative agent handles all observers with
nonnegative utility, by deletion from positive target bundles. -/
theorem negativeFair (dom : Domain m) (sp : Equal m A)
    (best : ∀ B, Equal m B → energy m A ≤ energy m B)
    {k} (negative : own m A k < 0) : EF1 m A := by
  intro i j
  by_cases neg : own m A i < 0
  · obtain ⟨c,hc,v⟩ := someBad neg
    exact .inr (.inl ⟨c,hc,chain (equalBundle sp i j) (settled dom sp best hc v j)⟩)
  by_cases pos : 0 < own m A j
  · obtain ⟨g,hg,vg⟩ := someGood pos
    obtain ⟨c,hc,vc⟩ := someBad negative
    have str := strictChore (fun _ => pos1) sp (c:=c) (by rw [hc];exact vc)
    have size := (dom c str).2 j g vg
    rw [(dom c str).1 j k] at size
    have cap : own m A j ≤ -m.v k c := by
      apply chain (settled dom sp best hc vc j)
      apply dropL (z:=m.v k c)
      rw [cancel,← peel hc]
      exact weak negative
    have sub : without m A j j g ≤ 0 := by
      apply dropL (z:=m.v j g)
      rw [add0,← peel hg]
      exact chain cap size
    have ob : without m A i j g ≤ without m A j j g := by
      simpa only [oneMul] using supportedRest sp i j g
    exact .inr (.inr ⟨g,hg,chain ob (chain sub (rev neg))⟩)
  exact .inl (chain (equalBundle sp i j) (chain (rev pos) (rev neg)))

#print axioms settled
#print axioms negativeFair
end Manna
