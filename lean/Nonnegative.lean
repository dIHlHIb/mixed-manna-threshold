import Transfers
namespace Manna
open Scalar List

variable {I J F : Type} [Scalar F] [DecidableEq I] [DecidableEq J]
variable {m : Market I J F} {A : Allocation I J} {w : Weights I F} {r : I → Nat}

/-- A strict failure against a target forces it to be rich enough
even after *any* one of its own items is removed. -/
theorem rich (f : Feasible m A w) {i j : I} (bad : ¬ Fair m A i j) :
    0 < own m A j ∧ w none < price w j * label m A j ∧
    ∀ c, A c = j → w none ≤ price w j * without m A j j c := by
  have beats (z) (opt : z ∈ alternatives m i) (h : ¬ z ≤ own m A i) :
      w none ≤ price w i * z := by
    have lt := flip h
    exact chain (f.2.2.2 i) (mulL (f.2.1 _) ((targetSpec m i _).2.2 z opt (lelt (f.1 i) lt) lt))
  have e := chain (beats _ (options m i j A).1 (fun h => bad (.inl h)))
    (supportedBundle f.2.2.1 i j)
  refine ⟨posBack (f.2.1 _) (ltle (f.2.1 _) e),
    lelt e (mulLt (f.2.1 _) (targetSpec m j _).2.1),?_⟩
  intro c hc
  exact chain (beats _ ((options m i j A).2 c) (fun h => bad (.inr (.inr ⟨c,hc,h⟩))))
    (supportedRest f.2.2.1 i j c)

omit [DecidableEq I] [DecidableEq J] in
theorem costCovered (dom : Domain m) (pw : Pos w) (sp : Support m A (price w))
    {c : J} {i : I} (loss : worth m w i c < 0) (tie : worth m w i c = worth m w (A c) c)
    {g : J} (pos : 0 < m.v i g) : -m.v i c ≤ m.v i g := by
  have neg : m.v (A c) c < 0 := by
    rw [tie] at loss
    exact flip (fun h => clash loss (by simpa only [mulZero] using mulL (pw (some (A c))) h))
  exact (dom c (strictChore (fun k => pw (some k)) sp neg)).2 i g pos

theorem optimalFair (dom : Domain m) (h : Optimal m A w r) : EF1 m A := by
  intro k j
  apply Classical.byContradiction
  intro bad
  obtain ⟨pos,slack,paid⟩ := rich h.valid bad
  obtain ⟨c,i,tie,route⟩ := incoming h slack
  have pw := h.valid.2.1
  rcases route with ⟨owner,p,down⟩|⟨rfl,ng,up⟩
  · subst j
    have ne : A c ≠ i := by intro e;rw [e] at down;omega
    apply noMove h tie (.inl ⟨p,down⟩)
    · rw [afterFrom m rfl ne];exact paid c rfl
    · apply gainEnough h.valid
      rw [afterTo m ne,swapAdd]
      exact grow _ (posBack (pw _) p)
  · obtain ⟨g,hg,vg⟩ := someGood pos
    have ne : A c ≠ i := by intro e;rw [e] at up;omega
    apply noMove h tie (.inr ⟨ng,up⟩)
    · apply gainEnough h.valid
      rw [afterFrom m rfl ne]
      have neg : m.v (A c) c < 0 := by
        rw [tie] at ng
        exact flip (fun a => clash ng (by simpa only [mulZero] using mulL (pw (some (A c))) a))
      unfold own
      rw [peel rfl]
      simpa only [zeroAdd] using addLtR (without m A (A c) (A c) c) neg
    · apply chain (paid g hg)
      apply mulL (pw (some i))
      rw [afterTo m ne,own,peel hg,← plus]
      have size := costCovered dom pw h.valid.2.2.1 ng tie vg
      have nn : 0 ≤ m.v i c + m.v i g := by
        have u := addL (m.v i c) size
        rwa [cancel] at u
      simpa only [zeroAdd] using addR (without m A i i g) nn

/-- Any nonnegative supported allocation suffices as a starting point.
The output weights and allocation can both change. -/
theorem fromNonnegative (dom : Domain m) (can : Candidate m A) :
    ∃ B, EF1 m B ∧ fPO m B := by
  obtain ⟨ok,u,pu,sp⟩ := can
  obtain ⟨i,_,_,lo⟩ := minimum m.agents (fun _ => True)
    (fun i => u i*label m A i) ⟨m.agent,m.everyone _,trivial⟩
  let w : Weights I F := fun k => k.elim (u i * label m A i) u
  have pw : Pos w := by
    intro k
    cases k with
    | none => exact positive (pu _) (targetSpec m i _).1
    | some j => exact pu j
  have start : Feasible m A w := ⟨ok,pw,sp,fun j => lo j (m.everyone _) trivial⟩
  obtain ⟨B,z,t,h⟩ := optimize start
  exact ⟨B,optimalFair dom h,supportedPO (fun k => h.valid.2.1 (some k)) h.valid.2.2.1⟩

#print axioms optimalFair
#print axioms fromNonnegative
end Manna
