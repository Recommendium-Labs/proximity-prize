import ProximityPrize.SubmissionLower.ScalarGrade7060

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Scalar interpolation at 70.60 bits (`T = 178855`, `95/299`).
The order-two box (555, 756, 243, 115) has prefix rank at most 1524182542
and surplus 100478940 for agreement 178855. -/

namespace Koala7060.ScalarSource
open Koala7060.ScalarCore (source native_shape moments prefix_bound)
open Finset
open scoped BigOperators

def small7060 : i4.Source := ⟨555, 756, 243, 115, source.E⟩

theorem small7060_shape : i4.Rz small7060 :=
  ⟨native_shape.multiplicity, native_shape.top_pos, native_shape.index_top,
   native_shape.total_index, native_shape.characteristic, native_shape.support, native_shape.lower⟩

theorem small_equation (w : i4.Node → i4.K) :
    ∃ Q : P5_8.Equation, i4.ato small7060 Q ∧
      ∀ f ∈ i4.close 178855 w, PolynomialDifferential.differentialSpecialization Q f = 0 := by
  have hs : i4.Rz small7060 := small7060_shape
  have hw : small7060.m ≤ small7060.m * 178855 - i4.N * small7060.B := by decide
  have silent : i4.axY small7060 757 := by
    intro x hx hq
    have hb : x.q ≤ 756 := (native_shape.support x hx).1
    omega
  have pre : i4.aWw small7060 757 ≤ 1524182542 := prefix_bound
  have hrank := (a9M.proof 178855 small7060 757 hs hw le_rfl silent).trans pre
  have hr := (cw9.proof 178855 small7060 hs hw w).trans (Nat.mul_le_mul_left i4.n hrank)
  have hdim := i4.cqa 178855 small7060 hs hw
  have hc : small7060.E.card = 9509622 := moments.1
  have hq : (∑ j ∈ small7060.E, j.q) = 4153582420 := moments.2.1
  have hv : (∑ j ∈ small7060.E, j.v) = 1499381258 := moments.2.2
  have hm : small7060.m = 555 := rfl
  have surplus : i4.n * 1524182542 + i4.N * (∑ j ∈ small7060.E, j.q) <
      small7060.m * 178855 * small7060.E.card + ∑ j ∈ small7060.E, j.v := by
    rw [hc, hq, hv, hm]
    decide +kernel
  rw [← hdim] at surplus
  have hlt : i4.Vv 178855 small7060 w < Fintype.card (i4.apU 178855 small7060) :=
    hr.trans_lt (Nat.lt_of_add_lt_add_right surplus)
  obtain ⟨Q, hQ, hwt, hlocal⟩ := i4.interpolant hs hw w hlt
  exact ⟨Q, hQ, i4.specializes (A := 178855) (s := small7060) (w := w) hwt hlocal⟩

end Koala7060.ScalarSource
