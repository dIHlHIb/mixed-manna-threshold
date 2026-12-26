import Scalars
namespace Manna
open Scalar List

/-- Finite minimization with a predicate on the candidates. -/
theorem best {X : Type} (l : List X) (P : X → Prop) (r : X → X → Prop)
    (tot : ∀ x y, P x → P y → r x y ∨ r y x)
    (tr : ∀ x y z, P x → P y → P z → r x y → r y z → r x z)
    (ne : ∃ x ∈ l, P x) : ∃ x ∈ l, P x ∧ ∀ y ∈ l, P y → r x y := by
  induction l with
  | nil => simp at ne
  | cons a l ih =>
    by_cases ex : ∃ x ∈ l, P x
    · obtain ⟨x,hx,px,b⟩ := ih ex
      by_cases pa : P a
      · rcases tot a x pa px with h|h
        · refine ⟨a,by simp,pa,?_⟩
          intro y hy py
          rcases mem_cons.mp hy with rfl|hy
          · exact (tot _ _ py py).elim id id
          · exact tr _ _ _ pa px py h (b _ hy py)
        · refine ⟨x,by simp [hx],px,?_⟩
          intro y hy py
          rcases mem_cons.mp hy with rfl|hy
          · exact h
          · exact b y hy py
      · refine ⟨x,by simp [hx],px,?_⟩
        intro y hy py
        exact b y ((mem_cons.mp hy).resolve_left (by intro e;subst y;contradiction)) py
    · obtain ⟨x,hx,px⟩ := ne
      obtain rfl := (mem_cons.mp hx).resolve_right (fun h => ex ⟨_,h,px⟩)
      refine ⟨_,by simp,px,?_⟩
      intro y hy py
      obtain rfl := (mem_cons.mp hy).resolve_right (fun h => ex ⟨_,h,py⟩)
      exact (tot _ _ py py).elim id id

theorem minimum {X F : Type} [Scalar F] (l : List X) (P : X → Prop) (f : X → F)
    (ne : ∃ x ∈ l, P x) : ∃ x ∈ l, P x ∧ ∀ y ∈ l, P y → f x ≤ f y :=
  best l P (fun x y => f x ≤ f y) (fun _ _ _ _ => total _ _) (fun _ _ _ _ _ _ => chain) ne

theorem maximum {X F : Type} [Scalar F] (l : List X) (P : X → Prop) (f : X → F)
    (ne : ∃ x ∈ l, P x) : ∃ x ∈ l, P x ∧ ∀ y ∈ l, P y → f y ≤ f x :=
  best l P (fun x y => f y ≤ f x) (fun _ _ _ _ => total _ _) (fun _ _ _ _ _ _ u v => chain v u) ne

/-- All functions on a finite domain, with the supplied finite codomain. -/
def tables {X Y : Type} [DecidableEq X] (ys : List Y) (d : Y) : List X → List (X → Y)
  | [] => [fun _ => d]
  | x::xs => ys.flatMap (fun y => (tables ys d xs).map
      (fun f i => if i = x then y else f i))

theorem covers {X Y : Type} [DecidableEq X] (xs : List X) (ys : List Y) (d : Y)
    (all : ∀ x, x ∈ xs) (f : X → Y) (hf : ∀ x, f x ∈ ys) : f ∈ tables ys d xs := by
  have aux (l : List X) : ∃ g ∈ tables ys d l, ∀ x ∈ l, g x = f x := by
    induction l with
    | nil => exact ⟨_,mem_cons_self,by simp⟩
    | cons x l ih =>
      obtain ⟨g,hg,e⟩ := ih
      refine ⟨_,mem_flatMap.mpr ⟨f x,hf x,mem_map.mpr ⟨g,hg,rfl⟩⟩,?_⟩
      intro i hi
      by_cases eq : i = x
      · simp [eq]
      · simp [eq,e i ((mem_cons.mp hi).resolve_left eq)]
  obtain ⟨g,hg,e⟩ := aux xs
  rwa [← show g = f from funext (fun i => e i (all i))]

variable {F X : Type} [Scalar F]

def sumF (l : List X) (f : X → F) : F :=
  match l with
  | [] => 0
  | x::xs => f x + sumF xs f

theorem sumEq {l : List X} {f g : X → F} (e : ∀ i ∈ l, f i = g i) :
    sumF l f = sumF l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [sumF,sumF,e i (by simp),ih (fun j hj => e _ (by simp [hj]))]

theorem sumLe {l : List X} {f g : X → F} (e : ∀ i ∈ l, f i ≤ g i) :
    sumF l f ≤ sumF l g := by
  induction l with
  | nil => exact self _
  | cons i l ih => exact addBoth (e i (by simp)) (ih (fun j hj => e _ (by simp [hj])))

theorem sumLt {l : List X} {f g : X → F} (e : ∀ i ∈ l, f i ≤ g i)
    {j : X} (h : j ∈ l) (u : f j < g j) : sumF l f < sumF l g := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    have et : ∀ k ∈ l, f k ≤ g k := fun k hk => e _ (by simp [hk])
    rcases mem_cons.mp h with rfl|h
    · exact ltle (addLtR _ u) (addL _ (sumLe et))
    · exact lelt (addR _ (e i (by simp))) (addLtL _ (ih et h))

theorem sumZero (l : List X) : sumF l (fun _ => (0 : F)) = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [sumF,ih,add0]

theorem sumMul (l : List X) (f : X → F) (w : F) :
    w*sumF l f = sumF l (fun i => w*f i) := by
  induction l with
  | nil => exact mulZero _
  | cons i l ih => rw [sumF,sumF,distribute,ih]

theorem sumAdd (l : List X) (f g : X → F) :
    sumF l (fun i => f i + g i) = sumF l f + sumF l g := by
  induction l with
  | nil => exact (add0 _).symm
  | cons i l ih => rw [sumF,sumF,sumF,ih];ac_rfl

theorem commute {Y : Type} (xs : List X) (ys : List Y) (f : X → Y → F) :
    sumF xs (fun i => sumF ys (f i)) = sumF ys (fun j => sumF xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (sumZero _).symm
  | cons x xs ih =>
    rw [sumF,ih,← sumAdd];rfl

theorem extract [DecidableEq X] {xs : List X} (nd : xs.Nodup) {i : X} (hi : i ∈ xs)
    (f : X → F) : sumF xs f = f i + sumF (xs.erase i) f := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    by_cases e : j = i
    · subst j; simp [sumF]
    · have h := ih (nodup_cons.mp nd).2 ((mem_cons.mp hi).resolve_left (Ne.symm e))
      rw [sumF,h,erase_cons_tail (by simpa using e),sumF]
      ac_rfl

theorem pairLt [DecidableEq X] {xs : List X} (nd : xs.Nodup) {i j : X} (hi : i ∈ xs)
    (hj : j ∈ xs) (ne : i ≠ j) {f g : X → F}
    (h : f i + f j < g i + g j) (eq : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    sumF xs f < sumF xs g := by
  have h' := (mem_erase_of_ne (Ne.symm ne)).mpr hj
  have same : sumF ((xs.erase i).erase j) f = sumF ((xs.erase i).erase j) g := by
    apply sumEq
    intro k hk
    exact eq k (by intro e; subst k; exact nd.not_mem_erase (erase_subset hk))
      (by intro e;subst k;exact (nd.erase i).not_mem_erase hk)
  rw [extract nd hi f,extract nd hi g,extract (nd.erase i) h' f,extract (nd.erase i) h' g,
    ← plus,← plus,same]
  exact addLtR _ h

#print axioms pairLt
end Manna
