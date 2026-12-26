import Normalization

namespace Manna

/-- The §§1–4 existence theorem. The agent type is finite nonempty,
the item type finite, and utilities belong to any linearly ordered
commutative ring. Allocations are total item-to-agent functions. -/
theorem existence {I J F : Type} [Scalar F] [DecidableEq I] [DecidableEq J]
    (m : Market I J F) (b : I → F) (d : J → F)
    (positive : ∀ i, 0 < b i)
    (chores : ∀ c, (∀ i, m.v i c < 0) →
      0 < d c ∧ (∀ i, m.v i c = -(b i*d c)) ∧
      ∀ i g, 0 < m.v i g → b i*d c ≤ m.v i g) :
    ∃ A : J → I, EF1 m A ∧ fPO m A := by
  obtain ⟨u,pu,dom⟩ := normalize (m:=m) (b:=b) (d:=d) ⟨positive,chores⟩
  obtain ⟨A,fair,po⟩ := normalizedExistence dom
  exact ⟨A,restoreFair pu fair,restorePO pu po⟩

/-- Two agents with unequal multipliers, two strict chores, a good
with a sign disagreement and a column with maximum zero. -/
def sample : Market Bool (Bool × Bool) Int where
  agents := [false,true]
  items := [(false,false),(false,true),(true,false),(true,true)]
  agent := false
  uniqueI := by decide
  uniqueJ := by decide
  everyone := by intro i; cases i <;> decide
  complete := by rintro ⟨a,b⟩;cases a <;> cases b <;> decide
  v := fun i c => match c with
    | (false,false) => if i then -6 else -4
    | (false,true) => if i then -3 else -2
    | (true,false) => if i then -1 else 4
    | (true,true) => if i then 0 else -2

def multipliers (i : Bool) : Int := if i then 3 else 2
def costs (c : Bool × Bool) : Int := if c.2 then 1 else 2

theorem atBoundary :
    Threshold sample multipliers costs ∧
    sample.v false (true,false) = 4 ∧ sample.v false (false,false) = -4 := by
  refine ⟨⟨?_,?_⟩,rfl,rfl⟩
  · intro i; cases i <;> decide
  · rintro ⟨a,b⟩ neg
    cases a <;> cases b
    · refine ⟨by decide,?_,?_⟩
      · intro i;cases i <;> decide
      · rintro i ⟨x,y⟩;cases i <;> cases x <;> cases y <;> decide
    · refine ⟨by decide,?_,?_⟩
      · intro i;cases i <;> decide
      · rintro i ⟨x,y⟩;cases i <;> cases x <;> cases y <;> decide
    · exact False.elim ((by decide : ¬ sample.v false (true,false) < 0) (neg false))
    · exact False.elim ((by decide : ¬ sample.v true (true,true) < 0) (neg true))

theorem exampleExistence : ∃ A, EF1 sample A ∧ fPO sample A :=
  existence sample multipliers costs atBoundary.1.1 atBoundary.1.2

#print axioms existence
#print axioms atBoundary
#print axioms exampleExistence
end Manna
