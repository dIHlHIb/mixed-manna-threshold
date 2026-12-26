import Negative
import Nonnegative

namespace Manna
open Scalar List
variable {I J F : Type} [Scalar F]

/-- Original units. d is only used on columns strictly negative for
every agent. The size comparison is required separately for each
such column, so the condition is empty in the absence of chores. -/
def Threshold (m : Market I J F) (b : I → F) (d : J → F) :=
  Pos b ∧ ∀ c, (∀ i, m.v i c < 0) →
    0 < d c ∧ (∀ i, m.v i c = -(b i*d c)) ∧
    ∀ i g, 0 < m.v i g → b i*d c ≤ m.v i g

def rescale (m : Market I J F) (u : I → F) : Market I J F :=
  { m with v := fun i c => u i*m.v i c }

def prod (b : I → F) : List I → F
  | [] => 1
  | i::l => b i * prod b l

theorem prodPos {b : I → F} (p : Pos b) (l : List I) : 0 < prod b l := by
  induction l with
  | nil => exact pos1
  | cons i l ih => exact positive (p i) ih

variable [DecidableEq I]
theorem prodErase (b : I → F) {l : List I} {i : I} (hi : i ∈ l) :
    prod b (l.erase i)*b i = prod b l := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    by_cases e : j = i
    · subst j; simp only [erase_cons_head,prod];exact swapMul _ _
    have h := ih ((mem_cons.mp hi).resolve_left (Ne.symm e))
    rw [erase_cons_tail (by simpa using e),prod,prod,times,h]

variable {m : Market I J F} {u b : I → F} {d : J → F} {A : Allocation I J}

/-- Instead of division, multiply row i by the product of all b
except its own. Every normalized cost gains the same common factor. -/
theorem normalize (h : Threshold m b d) :
    ∃ u, Pos u ∧ Domain (rescale m u) := by
  let u := fun i => prod b (m.agents.erase i)
  have pu : Pos u := fun _ => prodPos h.1 _
  refine ⟨u,pu,?_⟩
  intro c hc
  have neg (i) : m.v i c < 0 :=
    flip (fun e => clash (hc i) (by simpa only [mulZero] using mulL (pu i) e))
  obtain ⟨_,eq,size⟩ := h.2 c neg
  have val (i) : (rescale m u).v i c = -(prod b m.agents*d c) := by
    change prod b (m.agents.erase i) * m.v i c = _
    rw [eq,mulNeg,← times,prodErase _ (m.everyone i)]
  refine ⟨fun i j => (val i).trans (val j).symm,?_⟩
  intro i g p
  have e := mulL (pu i) (size i g (posBack (pu i) p))
  change -(u i*m.v i c) ≤ u i*m.v i g
  rw [eq,mulNeg]
  have inv (z : F) : - -z = z := by
    apply anti
    · apply dropL (z:=-z);rw [cancel,negAdd];exact self _
    · apply dropL (z:=-z);rw [cancel,negAdd];exact self _
  rwa [inv]

theorem sameSum (m : Market I J F) (u : I → F) (A : Allocation I J) (i j : I) (l : List J) :
    sumF l (term (rescale m u) A i j) = u i*sumF l (term m A i j) := by
  rw [sumMul]
  apply sumEq
  intro c _
  unfold term
  split
  · rfl
  · exact (mulZero _).symm

theorem sameOwn (m : Market I J F) (u : I → F) (A : Allocation I J) (i : I) :
    own (rescale m u) A i = u i*own m A i := sameSum _ _ _ _ _ _

theorem restorePO (pu : Pos u) (po : fPO (rescale m u) A) : fPO m A := by
  intro D q pd nq totals compare i
  have scaled (j) : sumF (rescale m u).items (fun c => q j c*(rescale m u).v j c) =
      u j*sumF m.items (fun c => q j c*m.v j c) := by
    rw [sumMul]
    apply sumEq (l:=m.items)
    intro c _
    change q j c*(u j*m.v j c) = _
    ac_rfl
  have e (j) : D*own (rescale m u) A j = u j*(D*own m A j) := by
    rw [sameOwn];ac_rfl
  have h := po D q pd nq totals (fun j => by rw [scaled,e];exact mulL (pu j) (compare j)) i
  rw [scaled,e] at h
  exact unmul (pu i) h

variable [DecidableEq J]
theorem restoreFair (pu : Pos u) (fair : EF1 (rescale m u) A) : EF1 m A := by
  intro i j
  have comp : bundle (rescale m u) A i j = u i*bundle m A i j := sameSum _ _ _ _ _ _
  have omitOne (k c) : without (rescale m u) A i k c = u i*without m A i k c :=
    sameSum _ _ _ _ _ _
  have f := fair i j
  unfold Fair at f
  simp only [comp,sameOwn,omitOne] at f
  rcases f with e|⟨c,h,e⟩|⟨c,h,e⟩
  · exact .inl (unmul (pu i) e)
  · exact .inr (.inl ⟨c,h,unmul (pu i) e⟩)
  · exact .inr (.inr ⟨c,h,unmul (pu i) e⟩)

theorem normalizedExistence (dom : Domain m) : ∃ A, EF1 m A ∧ fPO m A := by
  obtain ⟨B,s,lo⟩ := balanced m
  by_cases h : ∀ i, 0 ≤ own m B i
  · exact fromNonnegative (A:=B) dom ⟨h,_,fun _ => pos1,s⟩
  obtain ⟨i,neg⟩ := Classical.not_forall.mp h
  exact ⟨B,negativeFair dom s lo (flip neg),supportedPO (fun _ => pos1) s⟩

#print axioms normalizedExistence
#print axioms normalize
#print axioms restoreFair
#print axioms restorePO
end Manna
