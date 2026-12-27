import GaussTwo

namespace RefereeIndependentCheck

theorem frozen_target_binding : GaussTwo.trace (-3,3,-2) [-2,2] = some ((1,1,-2),(-1,-2,-2,-5)) ∧
GaussTwo.trace (1,-5,22) [-1,-2,-2,-2] = some ((1,1,-2),(-3,4,-1,1)) ∧
GaussTwo.act (-3,3,-2) GaussTwo.start = (1,-5,22) ∧
GaussTwo.act (-3,3,-2) GaussTwo.unit = (-3,3,-2) ∧
GaussTwo.det GaussTwo.start = 1 ∧ GaussTwo.det GaussTwo.unit = 1 ∧
GaussTwo.score (GaussTwo.orbit (-2)) = (63,6,13) ∧
∀ e : Int, e ≠ -2 → GaussTwo.better (GaussTwo.orbit (-2)) (GaussTwo.orbit e) :=
  GaussTwo.sharp

end RefereeIndependentCheck

#print axioms RefereeIndependentCheck.frozen_target_binding
