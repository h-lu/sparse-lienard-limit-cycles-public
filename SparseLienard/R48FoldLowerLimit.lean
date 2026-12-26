module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.FiniteIncomingTransfer
public import SparseLienard.R48FoldInwardCut
public import SparseLienard.PhysicalScaleLimits

public section

/-! Actual lower hits of bounded descending marks converge to the
prescribed-height incoming hit of the limiting inner polynomial. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Filter Polynomial
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential
set_option maxHeartbeats 700000

theorem literal_local_uniform {ι : Type*} {f : Filter ι} (P : ℝ[X]) (d m : ℕ)
    {R : ι → ℝ} {w : ι → Controls} {lo hi M q : ℝ} (large : Tendsto R f atTop)
    (boxed : ∀ᶠ i in f, w i∈controlBox lo hi M) (qlim : Tendsto (fun i => (w i).1) f (𝓝 q))
    (σ : ℝ) (side : σ=1 ∨ σ= -1) {K : ℝ} (kp : 0≤K) :
    TendstoUniformlyOn (fun i x => (literal P d m (R i) (w i)).eval (σ*x))
      (fun x => (P+C q*X^m).eval (σ*x)) f (Icc 0 K) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η ep
  let B := 1+K^m
  have bp : 0<B := by dsimp only [B]; positivity
  have small := Metric.tendsto_nhds.mp qlim (η/2/B) (div_pos (half_pos ep) bp)
  filter_upwards [large.eventually (extension_local (P := P) d P.leadingCoeff M K (half_pos ep)),boxed,small] with i close hw near
  intro x hx
  have loc : σ*x∈Icc (-K) K := by rcases side with rfl|rfl <;> rcases hx with ⟨_,_⟩ <;> constructor <;> linarith
  have ex := close _ hw.2.1 _ hw.2.2 _ loc
  rw [Real.dist_eq] at near ⊢
  have sn : |σ|=1 := by rcases side with rfl|rfl <;> norm_num
  have pwr : |(σ*x)^m|≤B := by
    rw [abs_pow,abs_mul,sn,one_mul,abs_of_nonneg hx.1]
    dsimp only [B]; linarith only [pow_le_pow_left₀ hx.1 hx.2 m]
  have add : |((w i).1-q)*(σ*x)^m|<η/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left pwr (abs_nonneg _)).trans_lt ((lt_div_iff₀ bp).mp near)
  have eq : literal P d m (R i) (w i)=extension P d P.leadingCoeff (R i) (w i).2.1 (w i).2.2+C (w i).1*X^m := by
    unfold literal extension; ring
  rw [abs_sub_comm,eq]
  simp only [eval_add,eval_C_mul,eval_pow,eval_X]
  have tri := abs_add_le ((extension P d P.leadingCoeff (R i) (w i).2.1 (w i).2.2).eval (σ*x)-P.eval (σ*x))
    (((w i).1-q)*(σ*x)^m)
  convert (tri.trans_lt (show _<η by linarith only [ex,add])) using 2; ring

theorem inner_power_tail {P : ℝ[X]} {d m : ℕ} (deg : P.natDegree=d) (cp : 0<P.leadingCoeff)
    (ed : Even d) (hd : 2≤d) (md : m<d) (q : ℝ) :
    ∃ c>0, ∃ K : ℝ, ∀ x≥K, ∀ σ : ℝ, σ=1 ∨ σ= -1 → c*x^(d:ℝ)≤(P+C q*X^m).eval (σ*x) := by
  have small := (natDegree_C_mul_X_pow_le q m).trans_lt (deg ▸ md : m<P.natDegree)
  have top := natDegree_add_eq_left_of_natDegree_lt small
  have lc : (P+C q*X^m).leadingCoeff=P.leadingCoeff := by
    simp only [leadingCoeff,top,coeff_add,coeff_eq_zero_of_natDegree_lt small,add_zero]
  obtain ⟨c,pc,K,_,bound⟩ := extension_power_cut hd ed (top.trans deg) (lc ▸ cp) 0
  exact ⟨c,pc,K,fun x hx σ side => by rw [Real.rpow_natCast]; exact (bound x hx σ side).1⟩

/-- The inner coefficient may move. Only its limit enters the incoming
ordinate. The terminal shape coefficients can vary throughout their box. -/
theorem descending_lower_tendsto {ι : Type*} {f : Filter ι} {P : ℝ[X]} {d m : ℕ}
    (dvd : X^2∣P) (deg : P.natDegree=d) (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1)
    {R z : ι → ℝ} {w : ι → Controls} {q lo hi M H σ a : ℝ} (large : Tendsto R f atTop)
    (boxed : ∀ᶠ i in f, w i∈controlBox lo hi M) (qlim : Tendsto (fun i => (w i).1) f (𝓝 q))
    (side : σ=1 ∨ σ= -1) (D : DescendingCuts (crest d P.leadingCoeff) H)
    (loc : ∀ᶠ i in f, z i∈Ioo D.left D.right)
    (S : ∀ i, DescendingMark (literal P d m (R i) (w i)) 1 σ (R i^d*H) (R i*z i))
    (height : Tendsto (fun i => (S i).flight.path (S i).time 1) f (𝓝 a)) :
    Tendsto (fun i => (S i).lower) f (𝓝 (incomingHit (P+C q*X^m) 1 σ a)) := by
  obtain ⟨c,pc,K,tail⟩ := inner_power_tail deg cp ed (by omega : 2≤d) (by omega : m<d) q
  have base : X^2∣P+C q*X^m := dvd_add dvd (dvd_mul_of_dvd_right (pow_dvd_pow X mm) _)
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have realD : 2<(d:ℝ) := by exact_mod_cast (show 2<d by omega)
  let Y := polynomialIncomingFamily base zero_lt_one unit pc realD (fun x hx => tail x hx σ side)
  have id := (Y.solves a).incomingHit_eq zero_le_one
  rw [id]
  let A := |a|+1
  have bounded := height.abs.eventually_lt_const (show |a|<A by dsimp [A]; linarith)
  obtain ⟨c',cp',cut⟩ := uniform_inward_cut dvd deg cp ed mm md lo hi M A σ side D
  apply finite_hits_tendsto_incoming (Y.solves a) zero_le_one height (inwardTailBound_tendsto realD 1 c')
    (fun _ hp => literal_local_uniform P d m large boxed qlim σ side hp)
  filter_upwards [cut] with k avail
  intro η ep
  filter_upwards [large.eventually (avail η ep),boxed,loc,bounded] with i estimates hw hz hh
  obtain ⟨y,G,axis,_,nn,loss⟩ := estimates (w i) hw (z i) hz (S i) hh.le
  exact ⟨y,G,axis,nn,loss⟩

end SparseLienard.R48Fold
