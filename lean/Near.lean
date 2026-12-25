import Std

/- §6. The near-proportional family at every pair of integer parameters. -/
namespace Near

inductive Agent where | A | B | C deriving DecidableEq
inductive Item where | g | c₁ | c₂ | c₃ deriving DecidableEq
open Agent Item

abbrev Allocation := Item → Agent

/-- V is the value 4Rt in row A. -/
def val (t V : Int) (i : Agent) : Item → Int
  | g => if i = A then V else V+1
  | c₁ | c₂ => if i = A then -t else -(t+1)
  | c₃ => -(4*t)

def total (f : Item → Int) := f g + f c₁ + f c₂ + f c₃

def part (t V : Int) (a : Allocation) (i j : Agent) (k : Item) :=
  if a k = j then val t V i k else 0

def u (t V : Int) (a : Allocation) (i j : Agent) := total (part t V a i j)

def EF1 (t V : Int) (a : Allocation) :=
  ∀ i j, u t V a i j ≤ u t V a i i ∨
    ∃ k, u t V a i j - part t V a i j k ≤ u t V a i i - part t V a i i k

def PO (t V : Int) (a : Allocation) :=
  ∀ b : Allocation, (∀ i, u t V a i i ≤ u t V b i i) →
    ∀ i, u t V b i i ≤ u t V a i i

/-- Add Δ divided by D to the whole assignment. -/
def feasible (a : Allocation) (D : Int) (Δ : Item → Agent → Int) :=
  0 < D ∧ (∀ k, Δ k A + Δ k B + Δ k C = 0) ∧
    ∀ k i, 0 ≤ (if a k = i then D else 0) + Δ k i

def gain (t V : Int) (Δ : Item → Agent → Int) (i : Agent) :=
  total (fun k => val t V i k * Δ k i)

def Trade (t V : Int) (a : Allocation) :=
  ∃ D Δ, feasible a D Δ ∧ (∀ i, 0 ≤ gain t V Δ i) ∧ ∃ i, 0 < gain t V Δ i

variable {t V R : Int} {a : Allocation}

theorem size (ht : 2 ≤ t) (hr : 2 ≤ R) : 8*t ≤ 4*R*t := by
  exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)

theorem together (ht : 2 ≤ t) (hv : 8*t ≤ V) (hf : EF1 t V a) : a c₃ = a g := by
  apply Classical.byContradiction
  intro ne
  let i := a c₃
  let j := a g
  have ni : i ≠ j := ne
  have hi : a c₃ = i := rfl
  have hj : a g = j := rfl
  have sm (l : Agent) (k : Item) (hk : k = c₁ ∨ k = c₂) :
      -(t+1) ≤ part t V a i l k ∧ part t V a i l k ≤ 0 := by
    rcases hk with rfl|rfl <;> simp only [part,val] <;> split <;> (try split) <;> omega
  have := sm i c₁ (.inl rfl)
  have := sm i c₂ (.inr rfl)
  have := sm j c₁ (.inl rfl)
  have := sm j c₂ (.inr rfl)
  have g₁ : part t V a i i g = 0 := by simp [part,hj,Ne.symm ni]
  have g₂ : V ≤ part t V a i j g := by simp [part,hj,val]; split <;> omega
  have c₁' : part t V a i i c₃ = -(4*t) := by simp [part,hi,val]
  have c₂' : part t V a i j c₃ = 0 := by simp [part,hi,ni]
  rcases hf i j with h|⟨k,h⟩
  · unfold u total at h
    omega
  · unfold u total at h
    cases k <;> omega

theorem smallOutside (ht : 2 ≤ t) (hf : EF1 t V a) (pair : a c₃ = a g) (ne : a g ≠ A) :
    ∃ k, (k = c₁ ∨ k = c₂) ∧ a k ≠ A := by
  by_cases h : a c₁ = A
  · by_cases e : a c₂ = A
    · have empty : ∃ j, j ≠ A ∧ a g ≠ j := by
        cases q : a g
        · contradiction
        · exact ⟨C,by decide,by decide⟩
        · exact ⟨B,by decide,by decide⟩
      obtain ⟨j,n,b⟩ := empty
      rcases hf A j with f | ⟨k,f⟩
      · simp [u,total,part,val,h,e,pair,ne,b,Ne.symm n] at f; omega
      · cases k <;> simp [u,total,part,val,h,e,pair,ne,b,Ne.symm n] at f <;> omega
    · exact ⟨c₂,.inr rfl,e⟩
  · exact ⟨c₁,.inl rfl,h⟩

def send (i j : Agent) (p : Int) (l : Agent) :=
  (if j = l then p else 0) - (if i = l then p else 0)

theorem transfer {D p : Int} {k : Item} {i j : Agent} (h : a k = i)
    (lo : 0 ≤ p) (hi : p ≤ D) :
    ∀ l, 0 ≤ (if a k = l then D else 0) + send i j p l := by
  intro l
  rw [h]
  unfold send
  split <;> split <;> omega

theorem fromA (hr : 2 ≤ R) (hg : a g = A) (hc : a c₃ = A) : Trade t (4*R*t) a := by
  let Δ : Item → Agent → Int := fun k => match k with
    | g => send A B 1
    | c₃ => send A B R
    | _ => fun _ => 0
  have e : 4*t*R = 4*R*t := by ac_rfl
  refine ⟨R,Δ,⟨by omega,?_,?_⟩,?_,B,?_⟩
  · intro k
    cases k <;> simp [Δ,send] <;> omega
  · intro k
    cases k
    case g => exact transfer hg (by decide : (0 : Int) ≤ 1) (by omega)
    case c₃ => exact transfer hc (by omega : 0 ≤ R) (by omega)
    all_goals intro l; simp only [Δ]; split <;> omega
  · intro i
    cases i <;> simp [gain,total,Δ,send,val,Int.mul_neg,Int.neg_mul] <;> omega
  · simp [gain,total,Δ,send,val,Int.mul_neg,Int.neg_mul] <;> omega

/-- If the small chore starts with the pair holder, the final transfer
is to the same agent and vanishes. Otherwise it compensates the third agent. -/
theorem fromOther (ht : 2 ≤ t) (hr : 2 ≤ R) (ne : a g ≠ A)
    (hc : a c₃ = a g) (k : Item) (hk : k = c₁ ∨ k = c₂) (nk : a k ≠ A) :
    Trade t (4*R*t) a := by
  let D := 4*R*t
  let p := (t+1)*R
  have hd : 8*t ≤ D := size ht hr
  have lo : 0 ≤ p := Int.mul_nonneg (by omega) (by omega)
  have hi : p ≤ D := by
    unfold p D
    rw [show 4*R*t = 4*t*R by ac_rfl]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  let Δ := fun l => if l = k then send (a k) A D else match l with
    | g => send (a g) A t
    | c₃ => send (a g) (a k) p
    | _ => fun _ => 0
  have bal : 4*t*p = (t+1)*D := by unfold p D; ac_rfl
  have cash : (t+1)*D = t*D+D := by rw [Int.add_mul,Int.one_mul]
  have ev : (D+1)*t = t*D+t := by rw [Int.add_mul,Int.one_mul,Int.mul_comm D]
  have calcG (i : Agent) : gain t D Δ i =
      (if i = A then D else D+1)*send (a g) A t i +
      (if i = A then -t else -(t+1))*send (a k) A D i +
      (-(4*t))*send (a g) (a k) p i := by
    rcases hk with rfl|rfl <;> simp [gain,total,Δ,val]
  refine ⟨D,Δ,⟨by omega,?_,?_⟩,?_,a g,?_⟩
  · intro l
    have z (i j : Agent) (x : Int) : send i j x A + send i j x B + send i j x C = 0 := by
      cases i <;> cases j <;> simp [send] <;> omega
    unfold Δ
    split
    · exact z _ _ _
    · cases l <;> first | exact z _ _ _ | rfl
  · intro l
    unfold Δ
    split
    · subst l
      exact transfer rfl (by omega : 0 ≤ D) (by omega)
    · cases l
      case g => exact transfer rfl (by omega : 0 ≤ t) (by omega)
      case c₃ => exact transfer hc lo hi
      all_goals intro i; simp only [Int.add_zero]; split <;> omega
  · intro i
    change 0 ≤ gain t D Δ i
    rw [calcG]
    cases i <;> cases eg : a g <;> cases es : a k <;>
      try contradiction
    all_goals simp only [send,reduceCtorEq,↓reduceIte,Int.sub_zero,Int.zero_sub,
        Int.sub_self,Int.mul_zero,Int.mul_neg,Int.neg_mul,Int.mul_comm D t] <;> omega
  · change 0 < gain t D Δ (a g)
    rw [calcG]
    cases eg : a g <;> cases es : a k <;>
      try contradiction
    all_goals simp only [send,reduceCtorEq,↓reduceIte,Int.sub_zero,Int.zero_sub,
        Int.sub_self,Int.mul_zero,Int.mul_neg,Int.neg_mul,Int.mul_comm D t] <;> omega


theorem obstruction (ht : 2 ≤ t) (hr : 2 ≤ R) (hf : EF1 t (4*R*t) a) :
    Trade t (4*R*t) a := by
  have h := together ht (size ht hr) hf
  by_cases e : a g = A
  · exact fromA hr e (h.trans e)
  · obtain ⟨k,hk,ne⟩ := smallOutside ht hf h e
    exact fromOther ht hr e h k hk ne

def witness : Allocation
  | c₁ => A
  | _ => B

theorem witnessFair (ht : 2 ≤ t) (hv : 8*t ≤ V) : EF1 t V witness := by
  intro i j
  right
  refine ⟨if j = B then g else c₁,?_⟩
  cases i <;> cases j <;> simp [u,total,part,val,witness] <;> omega

theorem witnessPO (ht : 2 ≤ t) (hv : 8*t ≤ V) : PO t V witness := by
  intro b h
  have ha := h A
  have hb := h B
  have hc := h C
  simp [u,total,part,val,witness] at ha hb hc
  have top : b g = B := by
    by_cases he : b g = B
    · exact he
    · simp [he] at hb
      split at hb <;> split at hb <;> split at hb <;> omega
  simp [top] at ha hb hc
  have empty : b c₁ ≠ C ∧ b c₂ ≠ C ∧ b c₃ ≠ C := by
    split at hc <;> split at hc <;> split at hc <;> simp_all <;> omega
  have big : b c₃ = B := by
    cases e : b c₃
    · simp [e] at ha
      split at ha <;> split at ha <;> omega
    · rfl
    · exact False.elim (empty.2.2 e)
  have pair : (b c₁ = A ∧ b c₂ = B) ∨ (b c₁ = B ∧ b c₂ = A) := by
    cases e : b c₁ <;> cases f : b c₂ <;> simp_all <;> omega
  intro i
  rcases pair with ⟨e,f⟩|⟨e,f⟩ <;> cases i <;> simp [u,total,part,val,witness,top,big,e,f] <;> omega

/-- The two rows B and C cost exactly one more on each small chore,
and have the same largest cost as A. Inequalities are cross-multiplied. -/
theorem bounds (ht : 2 ≤ t) (hr : 2 ≤ R) (i : Agent) (k : Item) (hk : k ≠ g) :
    let V := 4*R*t
    0 < val t V i g ∧ 0 < -val t V i k ∧ -val t V i k ≤ 4*t ∧ R*(4*t) ≤ val t V i g ∧
    -val t V A k ≤ -val t V i k ∧ t*(-val t V i k) ≤ (t+1)*(-val t V A k) := by
  have hv := size ht hr
  have e : R*(4*t) = 4*R*t := by ac_rfl
  have a := Int.mul_le_mul_of_nonneg_right (show t ≤ t+1 by omega) (show 0 ≤ 4*t by omega)
  have b := Int.mul_le_mul_of_nonneg_right (show t ≤ t+1 by omega) (show 0 ≤ t by omega)
  have c : t*(t+1) = (t+1)*t := Int.mul_comm _ _
  cases i <;> cases k <;> simp_all [val] <;> omega

theorem near (ht : 2 ≤ t) (hr : 2 ≤ R) :
    EF1 t (4*R*t) witness ∧ PO t (4*R*t) witness ∧
      ∀ b, EF1 t (4*R*t) b → Trade t (4*R*t) b :=
  ⟨witnessFair ht (size ht hr),witnessPO ht (size ht hr),fun _ => obstruction ht hr⟩

theorem exampleTwo : EF1 2 16 witness ∧ PO 2 16 witness ∧ Trade 2 16 witness := by
  obtain ⟨h,p,w⟩ := near (t := 2) (R := 2) (by decide) (by decide)
  exact ⟨h,p,w _ h⟩

#print axioms together
#print axioms obstruction
#print axioms bounds
#print axioms witnessFair
#print axioms witnessPO
#print axioms near
#print axioms exampleTwo
end Near
