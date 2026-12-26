module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.IncomingMassLimit
public import SparseLienard.PhysicalScaleLimits
public import SparseLienard.TailCoefficient

public section

/-! A physical incoming intercept at a fixed depth, evaluated along a
varying coefficient and a vanishing restoring strength. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem incomingHit_monomial_mass {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {P : ℝ[X]} {m : ℕ} {a μ k σ c d K : ℝ} (dvd : X^2∣P) (hm : 2 ≤ m)
    (sub : (m:ℝ)<d) (unit : σ*σ=1) (cp : 0<c) (dp : 2<d)
    (tail : ∀ r≥K, c*r^d≤P.eval (σ*r)) (kn : k≤0) (km : k<μ)
    (floor : ∀ r≥0, μ≤(P+C a*X^m).eval (σ*r))
    {z ε : ι → ℝ} (param : Tendsto z l (𝓝 a)) (strength : Tendsto ε l (𝓝 0))
    (pos : ∀ᶠ i in l, 0<ε i) :
    Tendsto (fun i => (k-incomingHit (P+C (z i)*X^m) (ε i) σ k)/ε i) l
      (𝓝 (radialMass (fun r => (P+C a*X^m).eval (σ*r)) k)) := by
  let W := fun b : ℝ => P+C b*X^m
  let q := fun r => (W a).eval (σ*r)
  let f := fun r : ℝ => (σ*r)^m
  have qc : Continuous q := (W a).continuous.comp (continuous_const.mul continuous_id)
  have fc : Continuous f := (continuous_const.mul continuous_id).pow m
  have grow (b : ℝ) : ∃ R : ℝ, ∀ r≥R, c/2*r^d≤(W b).eval (σ*r) := by
    obtain ⟨R,hR⟩ := power_tail_add_monomial unit cp sub tail |b|
    exact ⟨R,fun r hr => hR r hr b le_rfl⟩
  obtain ⟨R,far⟩ := grow a
  obtain ⟨M,_,control⟩ := relative_monomial_below (m := m) qc kn (fun r hr => km.trans_le (floor r hr)) (half_pos cp) sub.le far
  have sn : |σ|=1 := by rcases mul_self_eq_one_iff.mp unit with h|h <;> norm_num [h]
  have rel (r : ℝ) (rp : 0≤r) : |f r|≤M*(q r-k) := by simpa [f,abs_pow,abs_mul,sn,abs_of_nonneg rp] using control r rp
  let prop := fun (i : ι) (y : ℝ → ℝ) => IncomingGraph (fun r => (W (z i)).eval (σ*r)) (ε i) k y
  let y := fun i => Classical.epsilon (prop i)
  have actual : ∀ᶠ i in l, prop i (y i) := by
    filter_upwards [pos] with i ep
    obtain ⟨K',tail'⟩ := grow (z i)
    exact Classical.epsilon_spec (incoming_graph_exists (add_monomial_double_zero dvd hm _) ep unit (half_pos cp) dp tail' k)
  have eq (i : ι) (r : ℝ) : q r+(z i-a)*f r=(W (z i)).eval (σ*r) := by
    simp only [q,W,f,eval_add,eval_C_mul,eval_pow,eval_X]; ring
  have conv := incoming_mass_limit qc fc kn km floor (half_pos cp) dp far rel
    (show Tendsto (fun i => z i-a) l (𝓝 0) by simpa using param.sub_const a) strength pos
    (y := y) (actual.mono (fun i h => by simpa only [eq] using h))
  apply conv.congr'
  filter_upwards [actual,pos] with i h ep
  change IncomingGraph _ _ _ _ at h
  rw [h.incomingHit_eq ep.le]

end SparseLienard
