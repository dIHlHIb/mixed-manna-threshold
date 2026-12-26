import Prices

namespace Manna.System
open Scalar List
variable {I F X : Type} [Scalar F]

/-- Minimize the sum of weights divided by the root weight. First
obtain least ratios for each feasible allocation. This reduces the
second minimization to a finite list. At the minimum even a change
of allocation at the same weights preserves spanning. -/
theorem optimal (xs : List X) (G : X → System I F) (P : X → Prop)
    (nodes : List I) (r : I) (nr : ∀ i, i ∈ nodes) (root : ∀ x, (G x).root = r)
    (ex : ∃ x ∈ xs, P x ∧ ∃ w, (G x).Fits w) :
    ∃ x ∈ xs, P x ∧ ∃ w, (G x).Fits w ∧
      ∀ y ∈ xs, P y → (G y).Fits w → (G y).Spans w := by
  classical
  let Q := fun x => P x ∧ ∃ w, (G x).Fits w
  have pick (x) : ∃ w, Q x → (G x).Fits w ∧ (G x).Spans w := by
    by_cases h : Q x
    · obtain ⟨_,u,f⟩ := h
      obtain ⟨w,a,b⟩ := attainable f
      exact ⟨w,fun _ => ⟨a,b⟩⟩
    · exact ⟨fun _ => 0,fun z => False.elim (h z)⟩
  let w := fun x => Classical.choose (pick x)
  have hw (x) : Q x → (G x).Fits (w x) ∧ (G x).Spans (w x) :=
    Classical.choose_spec (pick x)
  have pos (x) (h : Q x) := (hw x h).1.1 r
  let cost := fun x => sumF nodes (w x)
  obtain ⟨x,hx,qx,minimal⟩ := best xs Q (fun a b => cost a * w b r ≤ cost b * w a r)
    (fun _ _ _ _ => total _ _)
    (fun a b c qa qb qc => fracTrans (pos a qa) (pos b qb) (pos c qc)) ex
  refine ⟨x,hx,qx.1,w x,(hw x qx).1,?_⟩
  intro y hy py f U hU step j
  apply Classical.byContradiction
  intro out
  obtain ⟨v,fv,le,lt,_⟩ := extend f hU step out
  rw [root] at le lt
  have qy : Q y := ⟨py,_,f⟩
  have lb := least (hw y qy).1 (hw y qy).2 fv
  rw [root] at lb
  have lower : cost y * v r ≤ sumF nodes v * w y r := by
    unfold cost
    rw [swapMul,swapMul (sumF nodes v),sumMul,sumMul]
    exact sumLe (fun i _ => lb i)
  have drop : sumF nodes v * w x r < cost x * v r := by
    unfold cost
    rw [swapMul,swapMul (sumF nodes (w x)),sumMul,sumMul]
    apply sumLt _ (nr j)
    · rw [swapMul,swapMul (v r)]; exact lt
    · intro i _;rw [swapMul,swapMul (v r)];exact le i
  exact clash drop (fracTrans (pos x qx) (pos y qy) (fv.1 r) (minimal y hy qy) lower)

def Levels (S : System I F) (w : I → F) (r : I → Nat) :=
  r S.root = 0 ∧ ∀ e, S.Tight w e → r e.dst ≤ r e.src + 1

theorem bounded {S : System I F} {w : I → F} {r : I → Nat}
    (sp : S.Spans w) (lv : S.Levels w r) (i : I) : r i ≤ S.nodes.length := by
  classical
  have through (k) (h : k < r i) : ∃ j, r j = k := by
    apply Classical.byContradiction
    intro no
    have low := sp (fun j => r j ≤ k) (by change r S.root ≤ k; rw [lv.1];omega) (by
      intro e t a
      have := lv.2 e t
      have : r e.src ≠ k := fun eq => no ⟨_,eq⟩
      omega) i
    omega
  suffices aux : ∀ n, ∀ (l : List I), l.length = n → ∀ k,
      (∀ j, k ≤ r j → j ∈ l) → r i ≤ k+n by
    simpa using aux _ S.nodes rfl 0 (fun j _ => S.cover j)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l len k all
    by_cases h : k < r i
    · obtain ⟨j,eq⟩ := through k h
      have mem := all j (by omega)
      have := length_pos_of_mem mem
      have size := length_erase_of_mem mem
      have u := ih _ (show (l.erase j).length < n by omega) _ rfl (k+1) (by
        intro z h'
        rw [mem_erase_of_ne (show z ≠ j by intro e;subst z;omega)]
        exact all z (by omega))
      omega
    · omega

#print axioms optimal
#print axioms bounded
end Manna.System
