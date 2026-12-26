import Std
namespace Manna

/-- Laws of a nontrivial linearly ordered commutative ring. No
completeness, division, Archimedean or discreteness assumption. -/
class Scalar (F : Type) extends Zero F, OfNat F 1, Add F, Neg F, Mul F, LE F, LT F where
  total (x y : F) : x ≤ y ∨ y ≤ x
  chain {x y z : F} : x ≤ y → y ≤ z → x ≤ z
  anti {x y : F} : x ≤ y → y ≤ x → x = y
  less {x y : F} : x < y ↔ x ≤ y ∧ x ≠ y
  plus (x y z : F) : x + y + z = x + (y + z)
  swapAdd (x y : F) : x + y = y + x
  add0 (x : F) : x + 0 = x
  cancel (x : F) : x + -x = 0
  times (x y z : F) : x*y*z = x*(y*z)
  swapMul (x y : F) : x*y = y*x
  mul1 (x : F) : x*1 = x
  distribute (x y z : F) : x*(y+z) = x*y+x*z
  addL (x : F) {y z : F} : y ≤ z → x+y ≤ x+z
  positive {x y : F} : 0 < x → 0 < y → 0 < x*y
  pos1 : (0 : F) < 1

instance : Scalar Int where
  total := Int.le_total
  chain := Int.le_trans
  anti := Int.le_antisymm
  less := Int.lt_iff_le_and_ne
  plus := Int.add_assoc
  swapAdd := Int.add_comm
  add0 := Int.add_zero
  cancel := by intro;omega
  times := Int.mul_assoc
  swapMul := Int.mul_comm
  mul1 := Int.mul_one
  distribute := Int.mul_add
  addL := fun x {_ _} h => Int.add_le_add_left h x
  positive := Int.mul_pos
  pos1 := by decide

open Scalar
variable {F : Type} [Scalar F] {x y z t : F}
instance : Std.Commutative (α:=F) (· + ·) := ⟨swapAdd⟩
instance : Std.Associative (α:=F) (· + ·) := ⟨plus⟩
instance : Std.Commutative (α:=F) (· * ·) := ⟨swapMul⟩
instance : Std.Associative (α:=F) (· * ·) := ⟨times⟩

theorem self (x : F) : x ≤ x := (total x x).elim id id
theorem weak (h : x < y) : x ≤ y := (less.mp h).1
theorem clash (h : x < y) (e : y ≤ x) : False := (less.mp h).2 (anti (weak h) e)
theorem flip (h : ¬ x ≤ y) : y < x :=
  less.mpr ⟨(total x y).resolve_left h,fun e => h (by rw [e]; exact self _)⟩
theorem rev (h : ¬ x < y) : y ≤ x := Classical.byContradiction (fun e => h (flip e))
theorem ltle (a : x < y) (b : y ≤ z) : x < z :=
  less.mpr ⟨chain (weak a) b,fun e => clash a (e.symm ▸ b)⟩
theorem lelt (a : x ≤ y) (b : y < z) : x < z :=
  less.mpr ⟨chain a (weak b),fun e => clash b (e ▸ a)⟩
theorem ltlt (a : x < y) (b : y < z) : x < z := ltle a (weak b)
theorem eqLe (h : x = y) : x ≤ y := h ▸ self _
theorem addR (x : F) (h : y ≤ z) : y+x ≤ z+x := by
  rw [swapAdd y,swapAdd z];exact addL _ h
theorem addBoth (a : x ≤ y) (b : z ≤ t) : x+z ≤ y+t := chain (addR z a) (addL y b)

theorem zeroAdd (x : F) : 0+x = x := by rw [swapAdd,add0]
theorem negAdd (x : F) : -x+x = 0 := by rw [swapAdd,cancel]
theorem addCancel (x y : F) : x + -y + y = x := by rw [plus,negAdd,add0]
theorem dropL (h : z+x ≤ z+y) : x ≤ y := by
  have := addL (-z) h
  rwa [← plus,← plus,negAdd,zeroAdd,zeroAdd] at this
theorem dropR (h : x+z ≤ y+z) : x ≤ y := by
  rw [swapAdd x,swapAdd y] at h; exact dropL h
theorem addLtL (x : F) (h : y < z) : x+y < x+z :=
  flip (fun e => clash h (dropL e))
theorem addLtR (x : F) (h : y < z) : y+x < z+x :=
  flip (fun e => clash h (dropR e))
theorem grow (x : F) (h : 0 < y) : x < x+y := by
  have := addLtL x h; rwa [add0] at this
theorem growWeak (x : F) (h : 0 ≤ y) : x ≤ x+y := by
  have := addL x h; rwa [add0] at this
theorem diffPos (h : x < y) : 0 < y + -x := by
  have := addLtR (-x) h; rwa [cancel] at this

theorem oneMul (x : F) : 1*x = x := by rw [swapMul,mul1]
theorem mulZero (x : F) : x*0 = 0 := by
  have e := distribute x 0 0
  rw [add0] at e
  have h : x*0 + x*0 = x*0 + 0 := e.symm.trans (add0 _).symm
  exact anti (dropL (eqLe h)) (dropL (eqLe h.symm))
theorem zeroMul (x : F) : 0*x = 0 := by rw [swapMul,mulZero]
theorem expandR (x y z : F) : (x+y)*z = x*z+y*z := by
  rw [swapMul,distribute,swapMul z x,swapMul z y]
theorem mulNeg (x y : F) : x*(-y) = -(x*y) := by
  have e : x*y + x*(-y) = x*y + -(x*y) := by rw [← distribute,cancel,mulZero,cancel]
  exact anti (dropL (eqLe e)) (dropL (eqLe e.symm))
theorem mulLt (p : 0 < z) (h : x < y) : z*x < z*y := by
  have a := addLtR (z*x) (positive p (diffPos h))
  rwa [zeroAdd,distribute,mulNeg,addCancel] at a
theorem mulLtR (p : 0 < z) (h : x < y) : x*z < y*z := by
  rw [swapMul x,swapMul y];exact mulLt p h
theorem mulL (p : 0 < z) (h : x ≤ y) : z*x ≤ z*y := by
  by_cases e : x = y
  · rw [e];exact self _
  · exact weak (mulLt p (less.mpr ⟨h,e⟩))
theorem mulR (p : 0 < z) (h : x ≤ y) : x*z ≤ y*z := by
  rw [swapMul x,swapMul y];exact mulL p h
theorem mulNN (p : 0 ≤ z) (h : x ≤ y) : z*x ≤ z*y := by
  by_cases e : 0 = z
  · rw [← e,zeroMul,zeroMul];exact self _
  · exact mulL (less.mpr ⟨p,e⟩) h
theorem unmul (p : 0 < z) (h : z*x ≤ z*y) : x ≤ y := rev (fun e => clash (mulLt p e) h)
theorem unmulR (p : 0 < z) (h : x*z ≤ y*z) : x ≤ y := rev (fun e => clash (mulLtR p e) h)
theorem posBack (p : 0 < z) (h : 0 < z*x) : 0 < x :=
  flip (fun e => clash h (by simpa only [mulZero] using mulL p e))
theorem negRev (h : -x ≤ -y) : y ≤ x := by
  have e := addR (x+y) h
  rwa [← plus,negAdd,zeroAdd,swapAdd x y,← plus,negAdd,zeroAdd] at e
theorem negFlip (h : x ≤ y) : -y ≤ -x := by
  apply dropR (z:=x+y)
  rw [← plus ( -x),negAdd,zeroAdd,swapAdd x y,← plus,negAdd,zeroAdd]
  exact h

#print axioms mulLt
end Manna
