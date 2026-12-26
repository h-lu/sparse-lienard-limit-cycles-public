module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ScaledInwardStrip
public import SparseLienard.R48FoldHeightPartners
public import SparseLienard.R48FoldTails

public section

/-! The two-scale inward loss for the selected descending turns of the
literal terminal polynomial, uniformly over the whole control box. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Filter Polynomial
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential
set_option maxHeartbeats 750000

theorem literal_power_cut {P : ℝ[X]} {d m : ℕ} (hd : 2≤d) (ed : Even d) (deg : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (md : m<d) (lo hi M : ℝ) :
    ∃ c>0, ∃ K≥(1:ℝ), ∀ x≥K, ∀ R≥x, ∀ w∈controlBox lo hi M, ∀ σ : ℝ, σ=1 ∨ σ= -1 →
      c*x^d≤(literal P d m R w).eval (σ*x) := by
  obtain ⟨t,tp,K,one,base⟩ := extension_power_cut hd ed deg cp M
  let B := |lo|+|hi|
  refine ⟨t/2,half_pos tp,max K (2*B/t),one.trans (le_max_left ..),?_⟩
  intro x hx R xr w hw σ side
  have xK := (le_max_left ..).trans hx
  have xp := zero_lt_one.trans_le (one.trans xK)
  have baseVal := (base x xK σ side).2 R xr w.2.1 hw.2.1 w.2.2 hw.2.2
  have param : |w.1|≤B := by
    apply abs_le.mpr; dsimp only [B]; constructor <;>
      linarith only [hw.1.1,hw.1.2,neg_abs_le lo,le_abs_self hi,abs_nonneg lo,abs_nonneg hi]
  have power := pow_le_pow_right₀ (one.trans xK) (show m≤d-1 by omega)
  have xn := (div_le_iff₀ tp).mp ((le_max_right ..).trans hx)
  have prod := mul_le_mul_of_nonneg_right xn (pow_nonneg xp.le (d-1))
  have id : x*x^(d-1)=x^d := by rw [← pow_succ']; congr 1; omega
  have cost : B*x^m≤t/2*x^d := by
    rw [← id]; linarith only [prod,mul_le_mul_of_nonneg_left power (add_nonneg (abs_nonneg lo) (abs_nonneg hi))]
  have signed : |w.1*(σ*x)^m|≤t/2*x^d := by
    have sn : |σ|=1 := by rcases side with rfl|rfl <;> norm_num
    rw [abs_mul,abs_pow,abs_mul,sn,one_mul,abs_of_pos xp]
    exact (mul_le_mul_of_nonneg_right param (pow_nonneg xp.le m)).trans cost
  have eq : literal P d m R w=extension P d P.leadingCoeff R w.2.1 w.2.2+C w.1*X^m := by
    unfold literal extension; ring
  rw [eq,eval_add,eval_C_mul,eval_pow,eval_X]
  linarith only [baseVal,(abs_le.mp signed).1]

/-- At physical radius R the inward branch of every bounded-height
marked turn loses arbitrarily little ordinate at large R. -/
theorem uniform_inward_strip {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1) (lo hi M A σ : ℝ)
    (side : σ=1 ∨ σ= -1) {H η : ℝ} (D : DescendingCuts (crest d P.leadingCoeff) H) (tol : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M, ∀ z∈Ioo D.left D.right,
      let W := literal P d m R w
      ∀ S : DescendingMark W 1 σ (R^d*H) (R*z), |S.flight.path S.time 1|≤A →
        ∃ y : ℝ → ℝ, InwardGraphOn (fun x => W.eval (σ*x)) 1 (Icc 0 R) y ∧ y 0=S.lower ∧
          (∀ t∈Icc S.time S.flight.time, σ*S.flight.path t 0≤R → y (σ*S.flight.path t 0)=S.flight.path t 1) ∧
          0≤S.flight.path S.time 1-y R ∧ S.flight.path S.time 1-y R<η := by
  let γ := (1+D.left)/2
  have first : 1<γ := by dsimp [γ]; linarith only [D.beyond]
  have inner : γ<D.left := by dsimp [γ]; linarith only [D.beyond]
  let V := crest d P.leadingCoeff D.left/4
  have vp : 0<V := div_pos D.left_pos (by norm_num)
  let sm := smooth_radial P d m σ
  obtain ⟨N,np,fall⟩ := sm.derivPoly.uniform_falling (E := (crestPoly d P.leadingCoeff).derivative)
    (compact_controlBox lo hi M) (fun w => by simp only [radial_zero]) (inner.trans D.interval).le (fun x hx => by
      rw [crest_derivative (by omega)]
      have one := first.trans_le hx.1
      have dp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
      exact mul_neg_of_pos_of_neg (mul_pos (mul_pos cp dp) (pow_pos (zero_lt_one.trans one) _))
        (sub_neg.mpr (one_lt_pow₀ one (by decide))))
  have level : Tendsto (fun R : ℝ => A/R^d) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  have layer : Tendsto (fun R : ℝ => 1/R^d) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  filter_upwards [tendsto_inv_atTop_zero.eventually fall,normalized_uniform degree md ed lo hi M D.cut vp,
    layer.eventually_lt_const (sub_pos.mpr inner),level.eventually_lt_const vp,
    (inwardStripCost_tendsto (by omega : 2<d) γ D.right V N).eventually_lt_const tol,
    eventually_gt_atTop (1:ℝ)] with R falling close gap small tiny big
  intro w hw z hz
  dsimp only
  intro S hs
  let W := literal P d m R w
  let F := normalized P d m R w
  let Q := radial P d m σ R⁻¹ w
  have rp := zero_lt_one.trans big
  have dp := pow_pos rp d
  have coord (x : ℝ) : Q.eval x=F.eval (σ*x) := by
    simp only [Q,F,radial_eq degree md ed rp w σ side,eval_comp,eval_C_mul,eval_X]
  have scaled (x : ℝ) : W.eval (σ*(R*x))=R^d*Q.eval x := by
    rw [coord]; simp only [F,normalized,eval_rescaled,div_inv_eq_mul,← mul_assoc,mul_inv_cancel₀ dp.ne',one_mul,W]
    congr 1; ring
  have turn := S.turning.trans (scaled z)
  have top : Q.eval z<V := by
    have le := (le_abs_self _).trans hs
    rw [turn,mul_comm] at le
    exact ((le_div_iff₀ dp).mpr le).trans_lt small
  have floor (x : ℝ) (hx : x∈Icc 1 γ) : V≤Q.eval x-Q.eval z := by
    have xc := hx.2.trans (((inner.trans D.interval).trans D.separated).trans D.finite).le
    have obs := (abs_lt.mp (close w hw σ side x ⟨zero_le_one.trans hx.1,xc⟩)).1
    have val := (crest_falls (by omega : 1≤d) cp).antitoneOn (show x∈Ici 1 from hx.1)
      (show D.left∈Ici 1 from D.beyond.le) (hx.2.trans inner.le)
    rw [coord]
    change -(crest d P.leadingCoeff D.left/4)<F.eval (σ*x)-crest d P.leadingCoeff x at obs
    dsimp only [V] at top ⊢
    linarith only [obs,val,top,D.left_pos]
  have room := gap.le.trans ((show D.left-γ≤z-γ by linarith only [hz.1]).trans
    (le_mul_of_one_le_left (sub_nonneg.mpr (inner.trans hz.1).le) big.le))
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  obtain ⟨y,G,axis,physical,nn,loss⟩ := S.scaled_inward_strip unit
    ((double_zero_iff _).mp (literal_double_zero dvd (by omega : 2≤d) mm R w)).1 big.le (by omega : 2≤d)
    first.le (inner.trans hz.1) hz.2.le vp np room scaled floor
    (fun x hx => falling w hw x ⟨hx.1,hx.2.trans hz.2.le⟩)
  exact ⟨y,G,axis,physical,nn,loss.trans_lt tiny⟩

/-- The shared-cut lower-hit hypothesis of Lemma 5.1 on the literal
R48 family. The remaining cutoff error tends to zero as K tends to infinity. -/
theorem uniform_inward_cut {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1) (lo hi M A σ : ℝ)
    (side : σ=1 ∨ σ= -1) {H : ℝ} (D : DescendingCuts (crest d P.leadingCoeff) H) :
    ∃ c>0, ∀ᶠ K : ℝ in atTop, ∀ η>0, ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M, ∀ z∈Ioo D.left D.right,
      let W := literal P d m R w
      ∀ S : DescendingMark W 1 σ (R^d*H) (R*z), |S.flight.path S.time 1|≤A →
        ∃ y : ℝ → ℝ, InwardGraphOn (fun x => W.eval (σ*x)) 1 (Icc 0 K) y ∧ y 0=S.lower ∧
          (∀ t∈Icc S.time S.flight.time, σ*S.flight.path t 0≤K → y (σ*S.flight.path t 0)=S.flight.path t 1) ∧
          0≤S.flight.path S.time 1-y K ∧ S.flight.path S.time 1-y K≤η+inwardTailBound 1 c d K := by
  obtain ⟨c,cp',K₀,_,barrier⟩ := literal_power_cut (by omega : 2≤d) ed degree cp (by omega : m<d) lo hi M
  have dd : 2<(d:ℝ) := by exact_mod_cast (show 2<d by omega)
  refine ⟨c,cp',?_⟩
  filter_upwards [eventually_ge_atTop K₀,eventually_gt_atTop (0:ℝ),
    eventually_tail_dominates_height cp' (by linarith only [dd] : 0<(d:ℝ)) A] with K base kp dominates
  intro η ep
  filter_upwards [uniform_inward_strip dvd degree cp ed mm md lo hi M A σ side D ep,eventually_ge_atTop K] with R strip wide
  intro w hw z hz
  dsimp only
  intro S hs
  obtain ⟨y,G,axis,physical,nn,loss⟩ := strip w hw z hz S hs
  have height := (le_abs_self _).trans hs
  have cap : y R≤A := by linarith only [nn,height]
  have tail := (G.mono (Icc_subset_Icc_left (b := R) kp.le)).tail_loss (by norm_num) cp' dd kp wide dominates
    (fun x hx => by rw [Real.rpow_natCast]; exact barrier x (base.trans hx.1) R hx.2 w hw σ side) cap
  exact ⟨y,G.mono (Icc_subset_Icc_right wide),axis,fun t ht bound => physical t ht (bound.trans wide),
    by linarith only [nn,tail.1],by linarith only [loss,tail.2,inwardTailBound_nonneg (by norm_num : (0:ℝ)≤1) cp' dd (kp.le.trans wide)]⟩

end SparseLienard.R48Fold
