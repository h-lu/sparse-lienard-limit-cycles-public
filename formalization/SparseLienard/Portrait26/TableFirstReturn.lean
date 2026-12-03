import SparseLienard.UpperReturn
import SparseLienard.Portrait26.Isolated

noncomputable section
namespace SparseLienard.Portrait26
open Set Certificate Hilbert16Target PlanarDynamics

/-- The full first return to the positive axis exists at every positive
launch below the balanced reference of the classical seven-term field. -/
theorem classical_upper_return {a h : ℝ} (ha : parameterBox.Contains a) (bal : balancedReference a)
    (height : h ∈ Ioo 0 ((C*D*N^14:ℚ):ℝ)) :
    let X := field (classicalPrimitive a) 1
    let k := upperHit X h
    let gap := lowerHit X 1 h-lowerHit X (-1) h
    k ∈ Ioo 0 ((C*D*N^14:ℚ):ℝ) ∧ (h<k ↔ gap<0) ∧ (k<h ↔ 0<gap) ∧
      ∃ T, ∃ γ : ℝ → Plane, IsIntegralCurveOn γ (fun _ => fieldValue X) (Icc 0 T) ∧
        γ 0=axis h ∧ γ T=axis k ∧ IsFirstReturn γ upperAxis T := by
  obtain ⟨b,⟨R⟩,⟨L⟩⟩ := bal
  have scaled : (C:ℝ)*((D*N^14:ℚ):ℝ)=((C*D*N^14:ℚ):ℝ) := by push_cast; ring
  have right := (classical_flight_of_seed R).some
  have left := (classical_flight_of_seed L).some
  rw [scaled] at right left
  exact full_return_below_balance (classical_divisible _) right left
    (fun y hy _ side => classical_halfFlight ha hy.1 hy.2 side) height

/-- The signed column for the displacement of the full upper-axis
first return at all twelve valley endpoints in Table S1. -/
theorem table_upper_return_sign (e : Endpoint) (mem : e ∈ endpoints) {a : ℝ}
    (ha : parameterBox.Contains a) (bal : balancedReference a) :
    let h := ((C*(N^14*e.height):ℚ):ℝ)
    let displacement := upperHit (field (classicalPrimitive a) 1) h-h
    if e.positive then displacement<0 else 0<displacement := by
  have tests : endpoints.all (fun f => decide (0<C*(N^14*f.height) ∧ C*(N^14*f.height)<C*D*N^14))=true := by decide +kernel
  have ⟨lo,hi⟩ := of_decide_eq_true (List.all_eq_true.mp tests e mem)
  obtain ⟨_,inc,dec,_⟩ := classical_upper_return ha bal ⟨(Rat.cast_pos.mpr lo),Rat.cast_lt.mpr hi⟩
  have signs := valley_classical_sign e mem ha bal
  dsimp only at signs ⊢
  split <;> rename_i yes
  · rw [ite_eq_left yes] at signs; exact sub_neg.mpr (dec.mpr signs)
  · rw [ite_eq_right yes] at signs; exact sub_pos.mpr (inc.mpr signs)

end SparseLienard.Portrait26
