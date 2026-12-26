import Layers
namespace Manna
open Scalar List

variable {I J F : Type} [Scalar F] [DecidableEq I] [DecidableEq J]
variable {m : Market I J F} {A : Allocation I J} {w : Weights I F} {r : I → Nat}
variable {c : J} {i j : I}

def give (A : Allocation I J) (c : J) (j : I) : Allocation I J :=
  fun k => if k = c then j else A k

omit [Scalar F] [DecidableEq I] in
theorem moved (A : Allocation I J) (c : J) (j : I) : give A c j c = j := by simp [give]

theorem sameRest (m : Market I J F) (A : Allocation I J) (c : J) (b k : I) :
    without m (give A c b) k k c = without m A k k c := by
  apply sumEq
  intro g hg
  have h : g ≠ c := by intro e;subst g; exact m.uniqueJ.not_mem_erase hg
  simp [term,give,h]

theorem loose (m : Market I J F) (ne : A c ≠ i) :
    own m A i = without m A i i c := by
  unfold own bundle without
  rw [extract m.uniqueJ (m.complete c)]
  simp [term,ne,zeroAdd]

theorem afterFrom (m : Market I J F) (_h : A c = i) (ne : i ≠ j) :
    own m (give A c j) i = without m A i i c := by
  rw [loose m (c:=c) (by rw [moved];exact Ne.symm ne),sameRest]

theorem afterTo (m : Market I J F) (ne : A c ≠ j) :
    own m (give A c j) j = m.v j c + own m A j := by
  rw [loose m ne]
  unfold own
  rw [peel (moved A c j),sameRest]

theorem afterOther (m : Market I J F) {k : I} (a : k ≠ A c) (b : k ≠ j) :
    own m (give A c j) k = own m A k := by
  rw [loose m (c:=c) (by rw [moved];exact Ne.symm b),sameRest,loose m (Ne.symm a)]

omit [DecidableEq I] in
theorem keepSupport {u : I → F} (sp : Support m A u)
    (tie : u j*m.v j c = u (A c)*m.v (A c) c) : Support m (give A c j) u := by
  intro g i
  by_cases eq : g = c
  · subst g;rw [moved,tie];exact sp c i
  · simpa only [give,if_neg eq] using sp g i

theorem gainEnough (h : Feasible m A w) {B : Allocation I J}
    (gain : own m A i < own m B i) : w none ≤ price w i*own m B i := by
  have opt : own m B i ∈ alternatives m i := (options m i i B).1
  exact chain (h.2.2.2 i) (mulL (h.2.1 _) ((targetSpec m i _).2.2 _ opt (lelt (h.1 i) gain) gain))

/-- For a tight transfer, the two changed agents have slack if their
new weighted utilities cover the threshold. Every other label is fixed.
Moving a good down a level or a chore up a level preserves the distance
inequalities and strictly decreases the secondary cost. -/
theorem noMove (h : Optimal m A w r) (tie : worth m w j c = worth m w (A c) c)
    (direction : (0 < worth m w j c ∧ r j < r (A c)) ∨
                 (worth m w j c < 0 ∧ r (A c) < r j))
    (fromOK : w none ≤ price w (A c)*own m (give A c j) (A c))
    (toOK : w none ≤ price w j*own m (give A c j) j) : False := by
  let B := give A c j
  have pw := h.valid.2.1
  have secure (i) (e : i = A c ∨ i = j) :
      0 ≤ own m B i ∧ w none < price w i*label m B i := by
    have cov : w none ≤ price w i*own m B i := by
      rcases e with rfl|rfl
      · exact fromOK
      · exact toOK
    exact ⟨weak (posBack (pw _) (ltle (pw none) cov)),
      lelt cov (mulLt (pw _) (targetSpec m i _).2.1)⟩
  have fix (i) (e : ¬ (i = A c ∨ i = j)) : own m B i = own m A i :=
    afterOther m (fun a => e (.inl a)) (fun a => e (.inr a))
  have feasible : Feasible m B w := by
    refine ⟨?_,pw,keepSupport h.valid.2.2.1 tie,?_⟩
    · intro i
      by_cases e : i = A c ∨ i = j
      · exact (secure _ e).1
      · rw [fix i e];exact h.valid.1 i
    · intro i
      by_cases e : i = A c ∨ i = j
      · exact weak (secure _ e).2
      · rw [label,fix i e];exact h.valid.2.2.2 i
  have ranked : Ranked m B w r := by
    refine ⟨feasible,?_,?_⟩
    · intro i eq
      by_cases e : i = A c ∨ i = j
      · exact False.elim (clash (secure _ e).2 (eqLe eq.symm))
      rw [label,fix i e] at eq
      exact h.base _ eq
    intro g i eq
    by_cases e : g = c
    · subst g
      have owner : B c = j := moved A c j
      rw [owner] at eq ⊢
      have old := h.edges c i (eq.trans tie)
      rw [eq] at old ⊢
      rcases direction with ⟨p,d⟩|⟨p,d⟩
      · exact ⟨fun _ => Nat.le_trans (Nat.le_of_lt d) (old.1 p),
          fun q => False.elim (clash p (weak q))⟩
      · exact ⟨fun q => False.elim (clash q (weak p)),
          fun _ => Nat.le_trans (old.2 p) (Nat.add_le_add_right (Nat.le_of_lt d) 1)⟩
    · have owner : B g = A g := by simp [B,give,e]
      rw [owner] at eq ⊢;exact h.edges g i eq
  apply Nat.not_lt_of_ge (h.cheapest B ranked)
  apply squaresLt m.uniqueJ (m.complete c)
  · unfold depth
    rw [show B c = j from moved _ _ _,← tie]
    rcases direction with ⟨p,d⟩|⟨p,d⟩
    · rw [if_pos p,if_pos p];exact d
    · have u := h.bounded j
      simp only [if_neg (fun e => clash e (weak p))]
      omega
  · intro k hk
    unfold depth; rw [show B k = A k by simp [B,give,hk]]

#print axioms noMove
end Manna
