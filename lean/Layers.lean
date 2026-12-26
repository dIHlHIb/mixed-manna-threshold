import Targets
import Repair

namespace Manna
open Scalar List
variable {I J F : Type} [Scalar F] [DecidableEq I] [DecidableEq J]

def worth (m : Market I J F) (w : Weights I F) (i : I) (c : J) := price w i * m.v i c

/-- Distances from the extra root, along tight inequalities. A good
points from another maximizer to the owner. A chore reverses the arc. -/
structure Ranked (m : Market I J F) (A : Allocation I J) (w : Weights I F)
    (r : I → Nat) : Prop where
  valid : Feasible m A w
  base : ∀ i, w none = price w i * label m A i → r i ≤ 1
  edges : ∀ c i, worth m w i c = worth m w (A c) c →
    (0 < worth m w i c → r (A c) ≤ r i + 1) ∧
    (worth m w i c < 0 → r i ≤ r (A c) + 1)

variable {m : Market I J F} {A : Allocation I J} {w : Weights I F} {r : I → Nat}

theorem toLevels (h : Ranked m A w r) :
    (graph m A).Levels w (fun x => x.elim 0 r) := by
  refine ⟨rfl,?_⟩
  intro e t
  obtain ⟨act,eq⟩ := t
  change Active m A e at act
  cases act with
  | floor i =>
    change w none*1 = price w i*label m A i at eq
    rw [mul1] at eq
    exact h.base i eq
  | good c i p _ =>
    exact (h.edges c i eq).1 (positive (h.valid.2.1 _) p)
  | debt c i _ ng =>
    change price w (A c)*(-m.v (A c) c) = price w i*(-m.v i c) at eq
    rw [mulNeg,mulNeg] at eq
    have e := anti (negRev (eqLe eq)) (negRev (eqLe eq.symm))
    exact (h.edges c i e).2 (ltle (mulLt (h.valid.2.1 _) ng) (eqLe (mulZero _)))

/-- Each good counts at its owner's level, each chore at the reversed
level. Using squared counts reuses the one-coordinate identity in Repair. -/
noncomputable def depth (m : Market I J F) (w : Weights I F) (r : I → Nat)
    (A : Allocation I J) (c : J) := by
  classical
  exact if 0 < worth m w (A c) c then r (A c) else (nodes m).length - r (A c)

def height (m : Market I J F) (r : I → Nat) := Repair.squares r m.agents
noncomputable def cost (m : Market I J F) (w : Weights I F) (r : I → Nat)
    (A : Allocation I J) := Repair.squares (depth m w r A) m.items

structure Optimal (m : Market I J F) (A : Allocation I J) (w : Weights I F)
    (r : I → Nat) : Prop extends Ranked m A w r where
  bounded : ∀ i, r i ≤ (nodes m).length
  highest : ∀ t, Ranked m A w t → height m t ≤ height m r
  cheapest : ∀ B, Ranked m B w r → cost m w r A ≤ cost m w r B

theorem optimize (start : Feasible m A w) :
    ∃ B u t, Optimal m B u t := by
  have ex : ∃ B ∈ allocations m, Candidate m B ∧ ∃ u, (graph m B).Fits u :=
    ⟨A,listed _ _,⟨start.1,price w,fun i => start.2.1 _,start.2.2.1⟩,w,fitsOf start⟩
  obtain ⟨B,_,cb,u,fit,full⟩ := System.optimal _ _ _ (nodes m) none
    (nodeMem m) (fun _ => rfl) ex
  have limits (H : Allocation I J) (t) (g : Ranked m H u t) (i : I) :
      t i ≤ (nodes m).length :=
    System.bounded (full H (listed _ _)
      ⟨g.valid.1,price u,fun _ => g.valid.2.1 _,g.valid.2.2.1⟩ (fitsOf g.valid))
      (toLevels g) (some i)
  let candidates := (allocations m).flatMap fun H =>
    (tables (range ((nodes m).length+1)) 0 m.agents).map (fun t => (H,t))
  have coversAll (H : Allocation I J) (t) (g : Ranked m H u t) : (H,t) ∈ candidates :=
    mem_flatMap.mpr ⟨H,listed _ _,mem_map.mpr
      ⟨t,covers _ _ _ m.everyone t (fun i => mem_range.mpr (Nat.lt_succ_of_le (limits H t g i))),rfl⟩⟩
  have zero : Ranked m B u (fun _ => 0) :=
    ⟨feasibleOf cb fit,by simp,by simp⟩
  obtain ⟨⟨H,t⟩,_,g,top⟩ := best candidates (fun z => Ranked m z.1 u z.2)
    (fun a b => height m b.2 ≤ height m a.2) (fun _ _ _ _ => Nat.le_total _ _)
    (fun _ _ _ _ _ _ l k => Nat.le_trans k l) ⟨_,coversAll _ _ zero,zero⟩
  obtain ⟨D,_,gd,bot⟩ := best (allocations m) (fun E => Ranked m E u t)
    (fun L K => cost m u t L ≤ cost m u t K) (fun _ _ _ _ => Nat.le_total _ _)
    (fun _ _ _ _ _ _ => Nat.le_trans) ⟨H,listed _ _,g⟩
  refine ⟨D,u,t,gd,limits D t gd,?_,fun E ge => bot E (listed _ _) ge⟩
  intro k gk
  exact top _ (coversAll _ _ gk) gk

omit [Scalar F] [DecidableEq I] [DecidableEq J] in
theorem squaresLt {X : Type} [DecidableEq X] {l : List X} (nd : l.Nodup)
    {i} (hi : i ∈ l) {f g : X → Nat} (h : f i < g i)
    (eq : ∀ j, j ≠ i → f j = g j) : Repair.squares f l < Repair.squares g l := by
  have e := Repair.replaceOne f g i l nd hi eq
  have a := Nat.mul_le_mul_right (f i) (Nat.le_of_lt h)
  have b := Nat.mul_lt_mul_of_pos_left h (show 0 < g i by omega)
  omega

/-- A slack agent has a tight incoming arc from a lower level. -/
theorem incoming (h : Optimal m A w r) {j : I}
    (slack : w none < price w j * label m A j) :
    ∃ c i, worth m w i c = worth m w (A c) c ∧
      ((A c = j ∧ 0 < worth m w i c ∧ r i < r j) ∨
       (i = j ∧ worth m w i c < 0 ∧ r (A c) < r j)) := by
  apply Classical.byContradiction
  intro no
  let t := fun i => if i = j then r i + 1 else r i
  have ranked : Ranked m A w t := by
    refine ⟨h.valid,?_,?_⟩
    · intro i e
      have ne : i ≠ j := by intro a;subst i; exact clash slack (eqLe e.symm)
      simpa [t,ne] using h.base i e
    intro c i tie
    have b := h.edges c i tie
    constructor
    · intro p
      have a := b.1 p
      by_cases e : A c = j
      · have u : r j ≤ r i := Nat.le_of_not_gt (fun v => no ⟨c,i,tie,.inl ⟨e,p,v⟩⟩)
        simp only [t,e,↓reduceIte];split <;> omega
      · simp only [t,if_neg e];split <;> omega
    · intro p
      have a := b.2 p
      by_cases e : i = j
      · have u : r j ≤ r (A c) := Nat.le_of_not_gt (fun v => no ⟨c,i,tie,.inr ⟨e,p,v⟩⟩)
        simp only [t,e,↓reduceIte];split <;> omega
      · simp only [t,if_neg e];split <;> omega
  have lt : height m r < height m t :=
    squaresLt m.uniqueI (m.everyone j) (by simp [t]) (by intro k hk;simp [t,hk])
  exact Nat.not_lt_of_ge (h.highest t ranked) lt

#print axioms optimize
#print axioms incoming
end Manna
