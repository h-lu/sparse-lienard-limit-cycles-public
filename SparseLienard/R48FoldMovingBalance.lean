module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldLowerLimit
public import SparseLienard.OrdinaryBalance

public section

/-! M1 identifies the limiting inner coefficient even while the entire
triple of fold controls moves inside its compact calibration box. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Filter Polynomial
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential
set_option maxHeartbeats 700000

theorem moving_ascent_residual_limit {ι : Type*} {f : Filter ι} {P : ℝ[X]} {d m : ℕ}
    (dvd : X^2∣P) (deg : P.natDegree=d) (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1)
    {R : ι → ℝ} {w : ι → Controls} {q lo hi M a l r : ℝ} (large : Tendsto R f atTop)
    (boxed : ∀ᶠ i in f, w i∈controlBox lo hi M) (qlim : Tendsto (fun i => (w i).1) f (𝓝 q))
    (ap : 0<a) (ar : a≤r) (rr : r≤1) (A : ∀ i, AscendingMark (literal P d m (R i) (w i)) 1 (R i*a) (R i*l) (R i*r)) :
    Tendsto (fun i => ascentResidual (A i)) f (𝓝 (ordinaryGap (P+C q*X^m) 1)) := by
  obtain ⟨v,vp,K₀,one,barrier⟩ := literal_power_cut (by omega : 2≤d) ed deg cp (by omega : m<d) lo hi M
  obtain ⟨u,up,K₁,base⟩ := inner_power_tail deg cp ed (by omega : 2≤d) (by omega : m<d) q
  let c := min u v
  let K := max K₀ K₁
  have cn : 0<c := lt_min up vp
  have realD : 2<(d:ℝ) := by exact_mod_cast (show 2<d by omega)
  have cuts {y σ : ℝ} (before : y≤1) (side : σ=1 ∨ σ= -1) :
      ∀ᶠ i in f, ∀ x∈Icc K (R i*y), c*x^(d:ℝ)≤(literal P d m (R i) (w i)).eval (σ*x) := by
    filter_upwards [large.eventually_gt_atTop 0,boxed] with i rp hw
    intro x hx
    have first := (le_max_left ..).trans hx.1
    have done := hx.2.trans (show R i*y≤R i by simpa only [mul_one] using mul_le_mul_of_nonneg_left before rp.le)
    rw [Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_right (min_le_right u v) (pow_nonneg ((show 0≤K₀ by linarith only [one]).trans first) d)).trans
      (barrier x first _ done _ hw σ side)
  have travel := large.atTop_mul_const ap
  have grow : Tendsto (fun i => (literal P d m (R i) (w i)).eval (R i*a)) f atTop := by
    apply tendsto_atTop_mono' f _ (tendsto_const_nhds.pos_mul_atTop cn ((tendsto_pow_atTop (by omega : d≠0)).comp travel))
    filter_upwards [travel.eventually_ge_atTop K,cuts (ar.trans rr) (σ := 1) (.inl rfl)] with i high bound
    simpa only [one_mul,Real.rpow_natCast,id_eq,Function.comp_apply] using bound (R i*a) (right_mem_Icc.mpr high)
  have div := dvd_add dvd (dvd_mul_of_dvd_right (pow_dvd_pow X mm) (C q))
  apply ascending_mark_gap_limit (K := K) A div zero_lt_one cn realD
    (fun i => ((double_zero_iff _).mp (literal_double_zero dvd (by omega : 2≤d) mm (R i) (w i))).1)
  · intro σ side x hx
    rw [Real.rpow_natCast]
    have old := base x ((le_max_right K₀ K₁).trans hx) σ (by simpa only [mem_insert_iff,mem_singleton_iff] using side)
    rw [Real.rpow_natCast] at old
    exact (mul_le_mul_of_nonneg_right (min_le_left u v) (pow_nonneg (by linarith only [one,(le_max_left K₀ K₁).trans hx]) d)).trans old
  · simpa only [one_mul] using cuts (ar.trans rr) (σ := 1) (.inl rfl)
  · simpa only [neg_one_mul] using cuts rr (σ := -1) (.inr rfl)
  · exact grow
  · intro σ side k kp
    exact literal_local_uniform P d m large boxed qlim σ (by simpa only [mem_insert_iff,mem_singleton_iff] using side) kp

/-- Every cluster value of the inner control at exact M1 is the unique
coefficient balancing the two ordinary limits of the inner polynomial. -/
theorem inner_limit_of_m1 {ι : Type*} {f : Filter ι} [NeBot f] {P : ℝ[X]} {d m : ℕ}
    (dvd : X^2∣P) (deg : P.natDegree=d) (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1) (odd : Odd m)
    {R : ι → ℝ} {w : ι → Controls} {q lo hi M a l r : ℝ} (large : Tendsto R f atTop)
    (boxed : ∀ᶠ i in f, w i∈controlBox lo hi M) (qlim : Tendsto (fun i => (w i).1) f (𝓝 q))
    (ap : 0<a) (ar : a≤r) (rr : r≤1) (A : ∀ i, AscendingMark (literal P d m (R i) (w i)) 1 (R i*a) (R i*l) (R i*r))
    (match₁ : ∀ᶠ i in f, ascentResidual (A i)=0) : q=balanceCoefficient P 1 m := by
  have limit := moving_ascent_residual_limit dvd deg cp ed mm md large boxed qlim ap ar rr A
  have eq := tendsto_nhds_unique_of_eventuallyEq limit (tendsto_const_nhds (x := (0:ℝ))) match₁
  obtain ⟨u,up,K,base⟩ := inner_power_tail deg cp ed (by omega : 2≤d) (by omega : m<d) 0
  have both := unique_ordinary_balance dvd zero_lt_one up (by exact_mod_cast (show 2<d by omega) : 2<(d:ℝ)) mm
    (by exact_mod_cast (show m<d by omega) : (m:ℝ)<d) odd (fun x hx => by simpa using base x hx 1 (.inl rfl))
    (fun x hx => by simpa using base x hx (-1) (.inr rfl))
  exact (both.2.2.2.1 q).mp eq

end SparseLienard.R48Fold
