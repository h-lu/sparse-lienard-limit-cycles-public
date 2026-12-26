module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.BalancedDepthTests
public import SparseLienard.TrinomialPreparation

public section

/-! Negative incoming tests below any fixed prescribed height on a monic
trinomial. Radial dilation leaves the same three physical coefficients. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem trinomial_deep_incoming {m : ℕ} (hm : 2 ≤ m) (odd : Odd m) {b : ℝ} (bp : 0<b) (lam : ℝ) :
    ∀ᶠ A : ℝ in atTop,
      SignedIncomingHits (X^(2*m)+C b*X^(2*m-1)+C lam*X^m) (-(A^(2*m))) 1 := by
  let d := 2*m
  let p := d-1
  have dp : m<d := by dsimp [d]; omega
  have pd : p<d := by dsimp [p,d]; omega
  have od : Odd p := ⟨m-1,by dsimp [p,d]; omega⟩
  have even : Even d := even_two_mul m
  have mass := depth_monomial_positive (d := d) (p := p) (by dsimp [p,d]; omega)
  have pos : 0<depthIntegral (X^d : ℝ[X]).eval (X^p : ℝ[X]).eval 1 := by
    simpa [depthIntegral] using mass
  have depths := prepared_negative_depth_signs (d := d) (m := m) (k := 1) (E := X^d) (Q := X^p)
    hm odd dp bp (abs_nonneg lam) zero_lt_one (fun x hx => by simp [pow_nonneg hx])
    (fun x _ => by simp) (by simpa using pd) (fun x => by simp [even.neg_pow])
    (fun x => by simp [od.neg_pow]) (pow_dvd_pow X (by dsimp [d]; omega)) (pow_dvd_pow X (by dsimp [p,d]; omega))
    (fun _ => (1:ℝ)) (fun _ => zero_lt_one) (fun _ => pos.ne')
  filter_upwards [depths,eventually_gt_atTop (0:ℝ)] with A all ap
  obtain ⟨u,v,U,V,sign⟩ := all lam le_rfl 0
  have same := monomial_preparation_eq m ap b lam
  rw [same,mul_one] at U V
  exact ⟨u,v,U,V,by simpa only [one_mul] using pos_of_mul_pos_right sign pos.le⟩

end SparseLienard
