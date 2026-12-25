import Std

/- The one-chore family in §5. Integer numerators represent exact shares. -/
namespace Sharp

inductive Agent where | A | B | C deriving DecidableEq, Repr
inductive Item where | g | z | y₁ | y₂ | s | c deriving DecidableEq, Repr
open Agent Item

abbrev Allocation := Item → Agent

def value (t : Int) : Agent → Item → Int
  | A, g => 3*t+1
  | B, g => 3*t-1
  | C, g => 3*t
  | A, z => t-1
  | B, z => t-2
  | C, z => t-7
  | A, y₁ | A, y₂ => t-8
  | B, y₁ | B, y₂ => t-6
  | C, y₁ | C, y₂ => t-7
  | A, s => t-10
  | B, s => t-9
  | C, s => t-8
  | _, c => -t

def total (f : Item → Int) := f g + f z + f y₁ + f y₂ + f s + f c

def part (t : Int) (a : Allocation) (i j : Agent) (k : Item) :=
  if a k = j then value t i k else 0

def bundle (t : Int) (a : Allocation) (i j : Agent) := total (part t a i j)

/-- Deleting k removes its contribution wherever held. If held by
a third agent, the comparison is just the original comparison. -/
def EF1 (t : Int) (a : Allocation) : Prop :=
  ∀ i j, bundle t a i j ≤ bundle t a i i ∨
    ∃ k, bundle t a i j - part t a i j k ≤ bundle t a i i - part t a i i k

def PO (t : Int) (a : Allocation) : Prop :=
  ∀ b : Allocation, (∀ i, bundle t a i i ≤ bundle t b i i) →
    ∀ i, bundle t b i i ≤ bundle t a i i

/-- Add Δ / D to the original 0-1 assignment. Column sums stay one. -/
def Feasible (a : Allocation) (D : Int) (Δ : Item → Agent → Int) : Prop :=
  0 < D ∧ (∀ k, Δ k A + Δ k B + Δ k C = 0) ∧
  ∀ k i, 0 ≤ (if a k = i then D else 0) + Δ k i

def gain (t : Int) (Δ : Item → Agent → Int) (i : Agent) :=
  total (fun k => value t i k * Δ k i)

/-- A feasible, strictly Pareto-improving fractional reassignment.
Utility changes are multiplied by the positive common denominator. -/
def Trade (t : Int) (a : Allocation) : Prop :=
  ∃ D Δ, Feasible a D Δ ∧ (∀ i, 0 ≤ gain t Δ i) ∧ ∃ i, 0 < gain t Δ i

def send (i j : Agent) (q : Int) (l : Agent) :=
  (if j = l then q else 0) - (if i = l then q else 0)

theorem send_ok {a : Allocation} {k : Item} {i j : Agent} {q D : Int}
    (h : a k = i) (hq : 0 ≤ q) (hD : q ≤ D) :
    send i j q A + send i j q B + send i j q C = 0 ∧
    ∀ l, 0 ≤ (if a k = l then D else 0) + send i j q l := by
  constructor
  · cases i <;> cases j <;> simp [send] <;> omega
  · intro l
    rw [h]
    unfold send
    split <;> split <;> omega

theorem idle_ok {a : Allocation} {k : Item} {D : Int} (hd : 0 ≤ D) :
    ∀ i, 0 ≤ (if a k = i then D else 0) + (0 : Int) := by
  intro i
  split <;> omega

/-- The payer can send some good and enough of the chore to break even. -/
theorem payerTrade {a : Allocation} {t : Int} (ht : 16 ≤ t) (k : Item)
    (hk : k ≠ c) (j : Agent) (ho : a k = a c)
    (hu : value t (a c) k < value t j k) : Trade t a := by
  let i := a c
  let u := value t i k
  have hp : 0 < u := by
    unfold u
    cases i <;> cases k <;> simp_all only [value] <;> omega
  have ne : a c ≠ j := by intro h; rw [h] at hu; omega
  let Δ := fun l => if l = k then send (a c) j t else
    if l = c then send (a c) j u else fun _ => 0
  have hg (l : Agent) : gain t Δ l =
      value t l k * send (a c) j t l + (-t) * send (a c) j u l := by
    cases k <;> cases l <;> simp_all only [gain, total, Δ, value, ↓reduceIte,
      reduceCtorEq, Int.mul_zero, Int.zero_add, Int.add_zero] <;> contradiction
  refine ⟨t+u, Δ, ⟨by omega, ?_, ?_⟩, ?_, j, ?_⟩
  · intro l
    unfold Δ
    split
    · exact (send_ok (j := j) (D := t+u) ho (by omega : 0 ≤ t) (by omega)).1
    · split
      · exact (send_ok (j := j) (D := t+u) (a := a) (k := c) rfl
          (by omega : 0 ≤ u) (by omega)).1
      · rfl
  · intro l
    unfold Δ
    split
    · subst l
      exact (send_ok ho (by omega : 0 ≤ t) (by omega)).2
    · split
      · subst l
        exact (send_ok rfl (by omega : 0 ≤ u) (by omega)).2
      · exact idle_ok (by omega)
  · intro l
    rw [hg]
    by_cases e : a c = l
    · subst l
      simp [send, Ne.symm ne, u, i, Int.mul_neg, Int.neg_mul, Int.mul_comm] <;> omega
    · by_cases f : j = l
      · subst l
        simp [send, ne, Int.neg_mul, Int.mul_comm t]
        have := Int.mul_lt_mul_of_pos_left hu (by omega : 0 < t)
        simp only [Int.mul_comm t] at this
        unfold u i
        omega
      · simp [send, e, f]
  · rw [hg]
    simp [send, ne, Int.neg_mul, Int.mul_comm t]
    have := Int.mul_lt_mul_of_pos_left hu (by omega : 0 < t)
    simp only [Int.mul_comm t] at this
    unfold u i
    omega


theorem zTrade {a : Allocation} {t : Int} (ht : 16 ≤ t)
    (hg : a g = A) (hz : a z = C) : Trade t a := by
  let D := 3*t+1
  let Δ := fun k => match k with
    | g => send A C (t-1)
    | z => send C A D
    | _ => fun _ => (0 : Int)
  have hD : 0 < D := by unfold D; omega
  refine ⟨D, Δ, ⟨hD, ?_, ?_⟩, ?_, C, ?_⟩
  · intro k
    cases k <;> simp [Δ, send] <;> omega
  · intro k
    cases k
    · exact (send_ok hg (by omega : 0 ≤ t-1) (by unfold D; omega)).2
    · exact (send_ok hz (by omega : 0 ≤ D) (by omega)).2
    all_goals exact idle_ok (by omega)
  · intro i
    cases i <;> simp [gain, total, Δ, send, value, D, Int.mul_neg, Int.mul_sub,
      Int.add_mul, Int.mul_one, Int.one_mul, Int.mul_comm (t-7), Int.mul_comm (t-1)] <;>
      (try simp only [Int.neg_mul, Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_one]) <;> omega
  · simp [gain, total, Δ, send, value, D, Int.mul_neg, Int.mul_sub,
      Int.add_mul, Int.mul_one, Int.one_mul, Int.mul_comm (t-7), Int.mul_comm (t-1)] <;>
      simp only [Int.neg_mul, Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_one] <;> omega

theorem yTrade {a : Allocation} {t : Int} (ht : 16 ≤ t)
    (hg : a g = A) (hc : a c = A) (k : Item) (hk : k = y₁ ∨ k = y₂)
    (hy : a k = C) : Trade t a := by
  let D := t*(3*t+1)
  let X := (t-6)*t
  let Y := (t-6)*(3*t+1)
  have hD : 0 < D := Int.mul_pos (by omega) (by omega)
  have hX : 0 ≤ X := Int.mul_nonneg (by omega) (by omega)
  have hY : 0 ≤ Y := Int.mul_nonneg (by omega) (by omega)
  have hXD : X ≤ D := by
    unfold X D
    rw [Int.mul_comm (t-6)]
    exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hYD : Y ≤ D := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  let Δ := fun l => if l = k then send C B D else match l with
    | g => send A C X
    | c => send A B Y
    | _ => fun _ => 0
  have eqA : (3*t+1)*X = t*Y := by unfold X Y; ac_rfl
  have eqB : (t-6)*D = t*Y := by unfold D Y; ac_rfl
  have eqC : (t-7)*D < (3*t)*X := by
    unfold D X
    rw [Int.mul_left_comm, Int.mul_comm (t-7), Int.mul_comm (t-6),
        Int.mul_left_comm (3*t)]
    apply Int.mul_lt_mul_of_pos_left _ (by omega)
    simp only [Int.add_mul, Int.one_mul, Int.mul_sub]
    omega
  refine ⟨D, Δ, ⟨hD, ?_, ?_⟩, ?_, C, ?_⟩
  · intro l
    unfold Δ
    split <;> cases l <;> simp [send] <;> omega
  · intro l
    unfold Δ
    split
    · subst l
      exact (send_ok hy (by omega : 0 ≤ D) (by omega)).2
    · cases l
      case g => exact (send_ok hg hX hXD).2
      case c => exact (send_ok hc hY hYD).2
      all_goals exact idle_ok (by omega)
  · intro i
    rcases hk with rfl | rfl <;> cases i <;>
      simp [gain, total, Δ, send, value, Int.mul_neg, Int.neg_mul] <;> omega
  · rcases hk with rfl | rfl <;>
      simp [gain, total, Δ, send, value, Int.mul_neg, Int.neg_mul] <;> omega


variable {t : Int} {a : Allocation}

theorem reject {i j : Agent} (ne : i ≠ j) (h : bundle t a i i < bundle t a i j)
    (own : ∀ k, bundle t a i i - part t a i i k < bundle t a i j)
    (other : ∀ k, bundle t a i i < bundle t a i j - part t a i j k) : ¬ EF1 t a := by
  intro hf
  rcases hf i j with e | ⟨k,e⟩
  · omega
  · by_cases he : a k = i
    · have hz : part t a i j k = 0 := by simp [part, he, ne]
      have := own k
      omega
    · have hz : part t a i i k = 0 := by simp [part, he]
      have := other k
      omega

theorem positiveParts (ht : 16 ≤ t) (i j : Agent) :
    0 ≤ part t a i j g ∧ 0 ≤ part t a i j z ∧ 0 ≤ part t a i j y₁ ∧
    0 ≤ part t a i j y₂ ∧ 0 ≤ part t a i j s ∧ -t ≤ part t a i j c := by
  cases i <;> simp only [part, value] <;> repeat' apply And.intro
  all_goals split <;> omega

theorem poorPayer (ht : 16 ≤ t) (i : Agent) (hc : a c = i)
    (hg : a g ≠ i) (hu : bundle t a i i < 0) : ¬ EF1 t a := by
  have top : t ≤ part t a i (a g) g := by cases i <;> simp [part,value] <;> omega
  have hz : part t a i (a g) c = 0 := by simp [part, hc, Ne.symm hg]
  have po := positiveParts (a := a) ht i i
  have pt := positiveParts (a := a) ht i (a g)
  apply reject (Ne.symm hg)
  · unfold bundle total at *
    omega
  · intro k
    unfold bundle total at *
    cases k <;> omega
  · intro k
    unfold bundle total at *
    cases k <;> omega

theorem Bpays (ht : 16 ≤ t) (hc : a c = B) (hg : a g ≠ B)
    (hz : a z ≠ B) (hs : a s ≠ B) : ¬ EF1 t a := by
  have hu : bundle t a B B ≤ t-12 := by
    simp [bundle,total,part,value,hc,hg,hz,hs]
    split <;> split <;> omega
  have pair : ∃ j, B ≠ j ∧ ((a g = j ∧ a z = j) ∨ (a g = j ∧ a s = j) ∨
      (a z = j ∧ a s = j)) := by
    cases eg : a g <;> cases ez : a z <;> cases es : a s <;>
      simp_all <;> first | (refine ⟨A,?_⟩; decide) | (refine ⟨C,?_⟩; decide)
  obtain ⟨j, ne, h⟩ := pair
  have pc : part t a B j c = 0 := by simp [part,hc,ne]
  have pp : (part t a B j g = 3*t-1 ∧ part t a B j z = t-2) ∨
      (part t a B j g = 3*t-1 ∧ part t a B j s = t-9) ∨
      (part t a B j z = t-2 ∧ part t a B j s = t-9) := by
    rcases h with ⟨e,f⟩ | ⟨e,f⟩ | ⟨e,f⟩ <;> simp [part,value,e,f]
  have po := positiveParts (a := a) ht B B
  have pt := positiveParts (a := a) ht B j
  have big : 2*t-11 ≤ bundle t a B j := by unfold bundle total; omega
  apply reject ne (by omega)
  · intro k
    cases k <;> omega
  · intro k
    unfold bundle total
    unfold bundle total at hu
    cases k <;> omega

theorem trapped (ht : 16 ≤ t) (hc : a c = A) (hg : a g = A)
    (hz : a z ≠ C) (hy : a y₁ = B) (hy' : a y₂ = B) : ¬ EF1 t a := by
  have hu : bundle t a C C ≤ t-8 := by
    simp [bundle,total,part,value,hc,hg,hz,hy,hy']
    split <;> omega
  have pc : part t a C B c = 0 := by simp [part,hc]
  have pc' : part t a C C c = 0 := by simp [part,hc]
  have py : part t a C B y₁ = t-7 := by simp [part,hy,value]
  have py' : part t a C B y₂ = t-7 := by simp [part,hy',value]
  have po := positiveParts (a := a) ht C C
  have pt := positiveParts (a := a) ht C B
  have big : 2*t-14 ≤ bundle t a C B := by unfold bundle total; omega
  apply reject (by decide : C ≠ B) (by omega)
  · intro k
    cases k <;> omega
  · intro k
    unfold bundle total
    unfold bundle total at hu
    cases k <;> omega


/-- Every EF1 allocation, at every integer parameter in §5, admits a trade. -/
theorem obstruction (ht : 16 ≤ t) (hf : EF1 t a) : Trade t a := by
  apply Classical.byContradiction
  intro hn
  have best (k : Item) (hk : k ≠ c) (j : Agent)
      (hu : value t (a c) k < value t j k) : a k ≠ a c :=
    fun ho => hn (payerTrade ht k hk j ho hu)
  cases hc : a c with
  | A =>
    rw [hc] at best
    have hy := best y₁ (by decide) B (by simp [value] <;> omega)
    have hy' := best y₂ (by decide) B (by simp [value] <;> omega)
    have hs := best s (by decide) C (by simp [value] <;> omega)
    by_cases hg : a g = A
    · have hz : a z ≠ C := fun e => hn (zTrade ht hg e)
      have bys (k : Item) (hk : k = y₁ ∨ k = y₂) (h : a k ≠ A) : a k = B := by
        have h' : a k ≠ C := fun e => hn (yTrade ht hg hc k hk e)
        cases e : a k <;> simp_all
      exact trapped ht hc hg hz (bys y₁ (.inl rfl) hy) (bys y₂ (.inr rfl) hy') hf
    · apply poorPayer ht A hc hg _ hf
      simp [bundle, total, part, value, hc, hg, hy, hy', hs]
      split <;> omega
  | B =>
    rw [hc] at best
    exact Bpays ht hc (best g (by decide) A (by simp [value] <;> omega))
      (best z (by decide) A (by simp [value] <;> omega))
      (best s (by decide) C (by simp [value] <;> omega)) hf
  | C =>
    rw [hc] at best
    have hg := best g (by decide) A (by simp [value] <;> omega)
    have hz := best z (by decide) A (by simp [value] <;> omega)
    have hy := best y₁ (by decide) B (by simp [value] <;> omega)
    have hy' := best y₂ (by decide) B (by simp [value] <;> omega)
    apply poorPayer ht C hc hg _ hf
    simp [bundle, total, part, value, hc, hg, hz, hy, hy']
    split <;> omega

def witness : Allocation
  | g | c => A
  | z | y₁ => B
  | y₂ | s => C

theorem witnessFair (ht : 16 ≤ t) : EF1 t witness := by
  intro i j
  right
  refine ⟨match j with | A => g | B => z | C => y₂, ?_⟩
  cases i <;> cases j <;> simp [bundle,total,part,value,witness] <;> omega


def unit (a : Allocation) (i : Agent) (k : Item) : Int := if a k = i then 1 else 0
def small (a : Allocation) (i : Agent) :=
  unit a i z + unit a i y₁ + unit a i y₂ + unit a i s

theorem four (a : Allocation) : small a A + small a B + small a C = 4 := by
  have h (k : Item) : unit a A k + unit a B k + unit a C k = 1 := by
    unfold unit
    cases a k <;> decide
  have := h z
  have := h y₁
  have := h y₂
  have := h s
  unfold small
  omega

theorem nonnegSmall (a : Allocation) (i : Agent) : 0 ≤ small a i := by
  unfold small unit
  split <;> split <;> split <;> split <;> decide

theorem needs (ht : 16 ≤ t) (i : Agent) (h : bundle t witness i i ≤ bundle t a i i)
    (hg : a g ≠ i) : (if i = A then 3 else 2 : Int) ≤ small a i := by
  have ha : part t a i i c ≤ 0 := by
    cases i <;> simp [part,value] <;> split <;> omega
  have hw : t < bundle t witness i i := by
    cases i <;> simp [bundle,total,part,witness,value] <;> omega
  have hw' : i = A → 2*t < bundle t witness i i := by
    rintro rfl
    simp [bundle,total,part,witness,value] <;> omega
  have per (k : Item) (hk : k ≠ g) : part t a i i k = 0 ∧ unit a i k = 0 ∨
      part t a i i k ≤ t ∧ unit a i k = 1 := by
    unfold part unit
    split
    · right
      refine ⟨?_, rfl⟩
      cases i <;> cases k <;> simp_all [value] <;> omega
    · exact .inl ⟨rfl,rfl⟩
  have gz : part t a i i g = 0 := by simp [part,hg]
  have := per z (by decide)
  have := per y₁ (by decide)
  have := per y₂ (by decide)
  have := per s (by decide)
  unfold bundle total at h hw hw'
  unfold small
  split
  · have := hw' (by assumption)
    omega
  · omega

theorem bestB (ht : 16 ≤ t) (hg : a g ≠ B) (hb : small a B = 2)
    (h : bundle t witness B B ≤ bundle t a B B) :
    a c ≠ B ∧ a z = B ∧ a s ≠ B ∧ (a y₁ = B ∨ a y₂ = B) ∧
    bundle t a B B ≤ bundle t witness B B := by
  simp only [bundle,total,part,witness,value,small,unit,hg,↓reduceIte,reduceCtorEq] at *
  split at hb <;> split at hb <;> split at hb <;> split at hb <;>
    by_cases hc : a c = B <;> simp_all <;> omega

theorem witnessPO (ht : 16 ≤ t) : PO t witness := by
  intro b h
  have sum := four b
  have ha := h A
  have hb := h B
  have hc := h C
  have ga : b g = A := by
    by_cases e : b g = A
    · exact e
    have na := needs ht A ha e
    cases f : b g
    · contradiction
    · have nc := needs ht C hc (by simp [f])
      have := nonnegSmall b B
      simp at nc na
      omega
    · have nb := needs ht B hb (by simp [f])
      have := nonnegSmall b C
      simp at nb na
      omega
  have gb : b g ≠ B := by simp [ga]
  have gc : b g ≠ C := by simp [ga]
  have nb := needs ht B hb gb
  have nc := needs ht C hc gc
  simp at nb nc
  have := nonnegSmall b A
  have ea : small b A = 0 := by omega
  have ec : small b C = 2 := by omega
  obtain ⟨cb,zb,sb,yb,ub⟩ := bestB ht gb (by omega) hb
  have cc : b c ≠ C ∧ bundle t b C C ≤ bundle t witness C C := by
    have yc : b y₁ ≠ C ∨ b y₂ ≠ C := by
      rcases yb with y|y <;> simp [y]
    clear ha hb ub sum ea nb nc
    simp only [bundle,total,part,witness,value,small,unit,gc,zb,↓reduceIte,reduceCtorEq] at hc ec ⊢
    split at ec <;> split at ec <;> split at ec <;>
      by_cases c' : b c = C <;> simp_all <;> omega
  have ca : b c = A := by cases e : b c <;> simp_all
  intro i
  cases i
  · have empty : b z ≠ A ∧ b y₁ ≠ A ∧ b y₂ ≠ A ∧ b s ≠ A := by
      unfold small unit at ea
      split at ea <;> split at ea <;> split at ea <;> split at ea <;> simp_all
    simp [bundle,total,part,witness,ga,ca,empty.1,empty.2.1,empty.2.2.1,empty.2.2.2]
  · exact ub
  · exact cc.2


/-- The minimum positive entry and the common cost are attained exactly. -/
theorem profile (ht : 16 ≤ t) :
    (∀ i, value t i c = -t) ∧ value t A s = t-10 ∧
    (∀ i k, k ≠ c → 0 < value t i k ∧ t-10 ≤ value t i k) := by
  refine ⟨by intro i; cases i <;> rfl, rfl, ?_⟩
  intro i k h
  cases i <;> cases k <;> simp_all [value] <;> omega

theorem sharpness (p q : Int) (hq : 0 < q) (hp : p < q) :
    ∃ t : Int, 16 ≤ t ∧ (∀ i, value t i c = -t) ∧
      (∀ i k, k ≠ c → 0 < value t i k ∧ p*t ≤ q * value t i k) ∧
      EF1 t witness ∧ PO t witness ∧ (∀ a, EF1 t a → Trade t a) := by
  let t := 16+10*q
  have ht : 16 ≤ t := by unfold t; omega
  obtain ⟨hc,_,hs⟩ := profile ht
  refine ⟨t, ht, hc, ?_, witnessFair ht, witnessPO ht, fun _ => obstruction ht⟩
  intro i k hk
  have e := Int.mul_le_mul_of_nonneg_left (hs i k hk).2 (Int.le_of_lt hq)
  have f := Int.mul_le_mul_of_nonneg_right (show p+1 ≤ q by omega) (show 0 ≤ t by omega)
  rw [Int.mul_sub, Int.mul_comm q 10] at e
  rw [Int.add_mul,Int.one_mul] at f
  exact ⟨(hs i k hk).1, by omega⟩

theorem example16 : EF1 16 witness ∧ PO 16 witness ∧ Trade 16 witness :=
  ⟨witnessFair (by decide), witnessPO (by decide), obstruction (by decide) (witnessFair (by decide))⟩

#print axioms profile
#print axioms obstruction
#print axioms witnessFair
#print axioms witnessPO
#print axioms sharpness
#print axioms example16
end Sharp
