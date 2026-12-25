import Std

namespace Repair

/- §4, integer units. Count at every positive integer level, so that
a gap between distinct levels simply repeats the corresponding count. -/
def mass (count : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => mass count k + count (k+1)

theorem interlace (a b : Nat → Nat) (h : Nat)
    (counts : ∀ k, 1 ≤ k → k ≤ h → a k ≤ b k + 1) :
    mass a h ≤ mass b h + h := by
  induction h with
  | zero => simp [mass]
  | succ k ih =>
    have := ih (fun j hj ej => counts j hj (by omega))
    have := counts (k+1) (by omega) (by omega)
    simp only [mass]
    omega

/-- One comparison with a target having a largest owned good of value h.
The two reconstruction hypotheses use the same total chore cost D.
The witness may have additional benefits above h. The label comparison
uses delta = 1/2, and support is for the bundle left after this deletion. -/
theorem deleteGood (a b : Nat → Nat) (h : Nat) (D target witness self other wi wj : Int)
    (counts : ∀ k, 1 ≤ k → k ≤ h → a k ≤ b k + 1)
    (cap : target + D = mass a h) (lower : (mass b h : Int) ≤ witness + D)
    (pi : 0 < wi) (pj : 0 < wj)
    (labels : wj * (2*witness+1) ≤ wi * (2*self+1))
    (support : wi * other ≤ wj * (target - h)) : other ≤ self := by
  have countBound := interlace a b h counts
  have le : target - h ≤ witness := by omega
  have := Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt pj)
  rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one, Int.mul_left_comm wj,
      Int.mul_left_comm wi] at labels
  apply Classical.byContradiction
  intro hn
  have big := Int.mul_le_mul_of_nonneg_left (show self+1 ≤ other by omega) (Int.le_of_lt pi)
  rw [Int.mul_add,Int.mul_one] at big
  omega

/-- If every poorest witness has a negative label then each designated
agent holds a chore. Its itemwise support forces a common weight. -/
theorem commonWeight {I : Type} (w u cost : I → Int)
    (neg : ∀ i, w i * (2 * u i + 1) < 0) (pos : ∀ i, 0 < w i)
    (chore : ∀ i, u i < 0 → 0 < cost i ∧ ∀ j, w i * cost i ≤ w j * cost i)
    (i j : I) : w i = w j := by
  have least (r s : I) : w r ≤ w s := by
    have hu : u r < 0 := by
      apply Classical.byContradiction
      intro hn
      have := Int.mul_pos (pos r) (show 0 < 2 * u r + 1 by omega)
      have := neg r
      omega
    obtain ⟨hc,hw⟩ := chore r hu
    have e := hw s
    rw [Int.mul_comm, Int.mul_comm (w s)] at e
    exact Int.le_of_mul_le_mul_left e hc
  exact Int.le_antisymm (least i j) (least j i)

/- The nonpositive group. Goods are fixed, costs are common.
A list entry d represents a chore of cost d+1. Equal costs may repeat. -/
variable {I : Type} [DecidableEq I]
abbrev Chores (I : Type) := I → List Nat

def bill : List Nat → Nat
  | [] => 0
  | d::ds => d+1 + bill ds

def debt (goods : I → Nat) (a : Chores I) (i : I) := bill (a i) - goods i

def Valid (goods : I → Nat) (a : Chores I) := ∀ i, goods i ≤ bill (a i)

def Settled (goods : I → Nat) (a : Chores I) :=
  ∀ i j, debt goods a i ≤ debt goods a j ∨
    ∃ d ∈ a i, debt goods a i ≤ debt goods a j + (d+1)

def shift (a : Chores I) (i j : I) (d : Nat) (ds : List Nat) : Chores I :=
  fun k => if k = i then ds else if k = j then d :: a j else a k

/-- A sequence of actual chore moves. Every intermediate state stays
nonpositive and its greatest debt stays below the initial bound. -/
inductive Moves (goods : I → Nat) (bound : Nat) : Chores I → Chores I → Prop
  | done (a) : Moves goods bound a a
  | step {a b i j d ds} : i ≠ j → a i = d :: ds →
      Valid goods (shift a i j d ds) →
      (∀ k, debt goods (shift a i j d ds) k ≤ bound) →
      Moves goods bound (shift a i j d ds) b → Moves goods bound a b

def squares (f : I → Nat) : List I → Nat
  | [] => 0
  | i :: is => f i * f i + squares f is

theorem replaceOne (f g : I → Nat) (i : I) (l : List I) (nd : l.Nodup)
    (hi : i ∈ l) (same : ∀ k, k ≠ i → f k = g k) :
    squares f l + g i * g i = squares g l + f i * f i := by
  have eq (r : List I) (hn : i ∉ r) : squares f r = squares g r := by
    induction r with
    | nil => rfl
    | cons k ks ih =>
      simp at hn
      simp [squares,same k (Ne.symm hn.1),ih hn.2]
  induction l with
  | nil => contradiction
  | cons k ks ih =>
    simp only [List.nodup_cons] at nd
    by_cases e : k = i
    · subst k
      simp only [squares,eq ks nd.1]
      omega
    · have := ih nd.2 (by simpa [Ne.symm e] using hi)
      simp only [squares,same k e]
      omega

theorem contract (f g : I → Nat) (i j : I) (l : List I) (nd : l.Nodup)
    (hi : i ∈ l) (hj : j ∈ l) (ne : i ≠ j)
    (same : ∀ k, k ≠ i → k ≠ j → f k = g k)
    (p : Nat) (hp : 0 < p) (gap : g j < f i)
    (ei : f i = g i + p) (ej : g j = f j + p) : squares g l < squares f l := by
  let m := fun k => if k = i then g i else f k
  have r := replaceOne f m i l nd hi (by intro k h; simp [m,h])
  have s := replaceOne m g j l nd hj (by
    intro k h
    by_cases e : k = i
    · simp [e,m]
    · simp [m,e,same k e h])
  simp only [m, ↓reduceIte, Ne.symm ne] at r s
  have h := Nat.mul_lt_mul_of_pos_left (show f j < g i by omega) hp
  simp only [ei, ej, Nat.add_mul] at r s
  simp only [Nat.mul_add, Nat.mul_comm (g i) p, Nat.mul_comm (f j) p] at r s
  omega


theorem redistribute (people : List I) (nd : people.Nodup) (all : ∀ i, i ∈ people)
    (goods : I → Nat) (bound : Nat) (a : Chores I)
    (ok : Valid goods a) (lim : ∀ i, debt goods a i ≤ bound) :
    ∃ b, Moves goods bound a b ∧ Valid goods b ∧
      (∀ i, debt goods b i ≤ bound) ∧ Settled goods b := by
  suffices aux : ∀ e, ∀ x, squares (debt goods x) people = e →
      Valid goods x → (∀ i, debt goods x i ≤ bound) →
      ∃ b, Moves goods bound x b ∧ Valid goods b ∧
        (∀ i, debt goods b i ≤ bound) ∧ Settled goods b from aux _ a rfl ok lim
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro x he valid bounded
    by_cases done : Settled goods x
    · exact ⟨x, .done _, valid, bounded, done⟩
    unfold Settled at done
    obtain ⟨i,no⟩ := Classical.not_forall.mp done
    obtain ⟨j,bad⟩ := Classical.not_forall.mp no
    have lt : debt goods x j < debt goods x i :=
      Nat.lt_of_not_ge (fun h => bad (.inl h))
    have ne : i ≠ j := by intro h; rw [h] at lt; omega
    cases hx : x i with
    | nil => simp [debt,hx,bill] at lt
    | cons d ds =>
      have gap : debt goods x j + (d+1) < debt goods x i :=
        Nat.lt_of_not_ge (fun h => bad (.inr ⟨d,by simp [hx],h⟩))
      let y := shift x i j d ds
      have yi : y i = ds := by simp [y,shift]
      have yj : y j = d :: x j := by simp [y,shift,Ne.symm ne]
      have same (k) (u : k ≠ i) (v : k ≠ j) : x k = y k := by simp [y,shift,u,v]
      have di : goods i ≤ bill ds := by
        simp only [debt,hx,bill] at gap
        omega
      have dj := valid j
      have ei : debt goods x i = debt goods y i + (d+1) := by
        simp only [debt,hx,yi,bill]
        omega
      have ej : debt goods y j = debt goods x j + (d+1) := by
        simp only [debt,yj,bill]
        omega
      have vy : Valid goods y := by
        intro k
        by_cases u : k = i
        · simpa [u,yi] using di
        by_cases v : k = j
        · simp only [v,yj,bill]; omega
        rw [← same k u v]
        exact valid k
      have rest (k) (u : k ≠ i) (v : k ≠ j) : debt goods x k = debt goods y k := by
        simp [debt,same k u v]
      have by' : ∀ k, debt goods y k ≤ bound := by
        intro k
        have := bounded i
        by_cases u : k = i
        · subst k; omega
        by_cases v : k = j
        · subst k; omega
        rw [← rest k u v]
        exact bounded k
      have dec := contract _ _ i j people nd (all i) (all j) ne rest (d+1)
        (by omega) (by omega) ei ej
      rw [he] at dec
      obtain ⟨b,m,v,h,s⟩ := ih _ dec y rfl vy by'
      exact ⟨b,.step ne hx vy by' m,v,h,s⟩

theorem exampleMove :
    ∃ b, Moves (fun _ : Bool => 0) 4 (fun i => if i then [1,1] else []) b ∧
      Valid (fun _ => 0) b ∧ (∀ i, debt (fun _ => 0) b i ≤ 4) ∧ Settled (fun _ => 0) b :=
  redistribute [false,true] (by decide) (by intro i; cases i <;> decide)
    _ _ _ (by intro i; cases i <;> decide) (by intro i; cases i <;> decide)

theorem exampleDeletion :
    (3 : Int) ≤ 3 :=
  deleteGood (fun _ => 2) (fun _ => 1) 3 0 6 3 3 3 1 1
    (by intros; exact Nat.le_refl 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms interlace
#print axioms deleteGood
#print axioms commonWeight
#print axioms redistribute
#print axioms exampleMove
#print axioms exampleDeletion
end Repair
