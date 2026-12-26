module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldRelativeGap
public import SparseLienard.RegularLevelSlope
public import SparseLienard.LevelActionSecant

public section

/-! Same-side physical height increments on the terminal descent.
The error is uniform in the controls and in both bounded heights. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Filter Polynomial MeasureTheory
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential
set_option maxHeartbeats 750000

theorem fold_height_scale {d : ℕ} (hd : 2≤d) {R : ℝ} (rp : 0<R) :
    foldEpsilon d R*R^d=1/R^(d-2) := by
  have fact : R^d=R^(d-2)*R^2 := by rw [← pow_add]; congr 1; omega
  rw [foldEpsilon,fact]; field_simp

/-- Equation (physical-deficit) of the frozen proof. The common coefficient
is the positive magnitude of the potential slope at the limiting zero. -/
theorem physical_deficit_rate {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1) (lo hi M A σ : ℝ)
    (ap : 0≤A) (side : σ=1 ∨ σ= -1) {H : ℝ} (hp : 0<H) (D : DescendingCuts (crest d P.leadingCoeff) H)
    {z₀ : ℝ} (loc : z₀∈Ioo D.left D.right) (zero : crest d P.leadingCoeff z₀=0) :
    let n := -(crestPoly d P.leadingCoeff).derivative.divX.eval z₀
    0<n ∧ ∃ C≥(0:ℝ), ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M, ∀ h : ℝ, |h|≤A → ∀ k : ℝ, |k|≤A →
      let ε := foldEpsilon d R
      let Δ := fun v => selectedDeficit (normalized P d m R w) ε σ H D.left D.right (v/R^d)
      0<Δ h ∧ 0<Δ k ∧ |ε*R^d*Real.log (Δ h/Δ k)-n*(h-k)|≤C*(1/R+1/R^(d-2)) := by
  let E := crestPoly d P.leadingCoeff
  let n := -E.derivative.divX.eval z₀
  have np : 0<n := neg_pos.mpr (crest_slope_negative (by omega) cp (D.beyond.trans loc.1))
  have fall (x : ℝ) (hx : x∈Icc D.left D.right) : E.derivative.eval x<0 := by
    rw [show E=crestPoly d P.leadingCoeff from rfl,crest_derivative (by omega)]
    have one := D.beyond.trans_le hx.1
    have dp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos cp dp) (pow_pos (zero_lt_one.trans one) _))
      (sub_neg.mpr (one_lt_pow₀ one (by decide)))
  obtain ⟨C,cn,rate⟩ := uniform_relative_gap dvd degree cp ed mm md lo hi M A σ side hp D
  obtain ⟨V,vp,near⟩ := regular_small_level_slope (smooth_jetPoly P d m σ) (compact_controlBox lo hi M)
    E (Ioo_subset_Icc_self loc) ((crestPoly_eval ..).trans zero) fall ap
  let B := C+2*A*V
  refine ⟨np,B,add_nonneg cn (by positivity),?_⟩
  filter_upwards [rate,uniform_descending_marks_at dvd degree ed mm md lo hi M A hp D,
    tendsto_inv_atTop_zero.eventually (regular_radial_crest (m := m) (by omega : 1≤d) cp lo hi M σ D),
    eventually_gt_atTop (1:ℝ)] with R bound shots crests big
  intro w hw h hh k hk
  let F := normalized P d m R w
  let Q := radial P d m σ R⁻¹ w
  let g := Q.derivative.divX
  let ε := foldEpsilon d R
  let Δ := fun v => selectedDeficit F ε σ H D.left D.right (v/R^d)
  have rp := zero_lt_one.trans big
  have rp' := pow_pos rp d
  have ep : 0<ε := sq_pos_of_pos (div_pos rp rp')
  have rate₁ := bound w hw h hh k hk
  have ti : R⁻¹∈Icc (0:ℝ) 1 := ⟨(inv_pos.mpr rp).le,inv_le_one_of_one_le₀ big.le⟩
  let G := (crests w hw).some
  have desc := regular_on_cut degree md ed rp w side D G
  obtain ⟨x,hx,S,hit,_,_,_⟩ := shots w hw σ side h hh
  obtain ⟨y,hy,S₀,hit₀,_,_,_⟩ := shots w hw σ side k hk
  let φ := fun u => F.eval (σ*potentialRadius u)
  let T := fun v : ℝ => v^2/2
  have lpos := zero_lt_one.trans D.beyond
  have rpos := lpos.trans D.interval
  have lift {q} (hq : q∈Ioo D.left D.right) : T q∈Icc (T D.left) (T D.right) :=
    ⟨by dsimp only [T]; linarith only [pow_le_pow_left₀ lpos.le hq.1.le 2],
     by dsimp only [T]; linarith only [pow_le_pow_left₀ (lpos.trans hq.1).le hq.2.le 2]⟩
  have lower {u} (hu : u∈Icc (T D.left) (T D.right)) : potentialRadius u∈Icc D.left D.right :=
    ⟨(potentialRadius_sq_div_two lpos.le) ▸ potentialRadius_mono hu.1,
     (potentialRadius_sq_div_two rpos.le) ▸ potentialRadius_mono hu.2⟩
  have xlevel : F.eval (σ*x)=h/R^d := S.turning.symm.trans hit
  have ylevel : F.eval (σ*y)=k/R^d := S₀.turning.symm.trans hit₀
  have xval : φ (T x)=h/R^d := by simpa only [φ,T,potentialRadius_sq_div_two (lpos.trans hx.1).le] using xlevel
  have yval : φ (T y)=k/R^d := by simpa only [φ,T,potentialRadius_sq_div_two (lpos.trans hy.1).le] using ylevel
  have slope := radial_slope dvd degree md mm ed rp w σ side
  have fc : Continuous φ := F.continuous.comp (continuous_const.mul potentialRadius_continuous)
  have vc : Continuous (radialFall g) := (g.continuous.comp potentialRadius_continuous).neg
  obtain ⟨s,hs,secant⟩ := level_action_secant (lift hy) (lift hx) fc.continuousOn vc.continuousOn
    (fun u hu => radial_profile_deriv slope ((show 0≤T D.left by dsimp [T]; positivity).trans_lt hu.1))
    (fun u hu eq => by
      have z : g.eval (potentialRadius u)=0 := neg_eq_zero.mp eq
      have bad := slope (potentialRadius u)
      change potentialRadius u*g.eval (potentialRadius u)=_ at bad
      rw [z,mul_zero] at bad
      exact (desc _ (lower ⟨hu.1.le,hu.2.le⟩)).ne bad.symm)
  rw [xval,yval] at secant
  have rad := potentialRadius_mono.mapsTo_uIcc hs
  simp only [T,potentialRadius_sq_div_two (lpos.trans hx.1).le,potentialRadius_sq_div_two (lpos.trans hy.1).le] at rad
  have sub := uIcc_subset_Icc (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hx)
  have level := (desc.strictAntiOn.antitoneOn.mono sub).mapsTo_uIcc rad
  change F.eval (σ*potentialRadius s)∈uIcc (F.eval (σ*y)) (F.eval (σ*x)) at level
  rw [xlevel,ylevel] at level
  have scaleBound {v : ℝ} (hv : |v|≤A) : |v/R^d|≤A*R⁻¹ := by
    rw [abs_div,abs_of_pos rp',← div_eq_mul_inv]
    exact div_le_div₀ ap hv rp (by simpa using pow_le_pow_right₀ big.le (show 1≤d by omega))
  have interval {v : ℝ} (hv : |v|≤A) : v/R^d∈Icc (-(A*R⁻¹)) (A*R⁻¹) := abs_le.mp (scaleBound hv)
  have small := abs_le.mpr ((uIcc_subset_Icc (interval hk) (interval hh)) level)
  have coord : Q.eval (potentialRadius s)=F.eval (σ*potentialRadius s) := by
    simp only [Q,F,radial_eq degree md ed rp w σ side,eval_comp,eval_C_mul,eval_X]
  have sBound := (near R⁻¹ ti w hw _ (sub rad) (coord ▸ small)).2
  change |g.eval (potentialRadius s)-E.derivative.divX.eval z₀|≤V*R⁻¹ at sBound
  have variation : |radialFall g s-n|≤V/R := by
    rw [radialFall,show -g.eval (potentialRadius s)-n= -(g.eval (potentialRadius s)-E.derivative.divX.eval z₀) by dsimp only [n]; ring,abs_neg,div_eq_mul_inv]
    exact sBound
  have width := (abs_sub h k).trans (show |h|+|k|≤2*A by linarith only [hh,hk])
  have sErr := mul_le_mul variation width (abs_nonneg _) (div_nonneg vp rp.le)
  rw [← abs_mul] at sErr
  dsimp only at rate₁
  rw [levelRadius_eq desc hx xlevel,levelRadius_eq desc hy ylevel] at rate₁
  change 0<Δ h ∧ 0<Δ k ∧ |Real.log (Δ h/Δ k)+(∫ u in T y..T x, (radialFall g u)^2)/ε|≤C at rate₁
  obtain ⟨dh,dk,logError⟩ := rate₁
  rw [secant] at logError
  have scale := mul_pos ep rp'
  have scaled := mul_le_mul_of_nonneg_left logError scale.le
  rw [← abs_of_pos scale,← abs_mul] at scaled
  have identity : ε*R^d*(Real.log (Δ h/Δ k)+(-(h/R^d-k/R^d)*radialFall g s)/ε)=
      ε*R^d*Real.log (Δ h/Δ k)-radialFall g s*(h-k) := by field_simp; ring
  rw [identity,abs_of_pos scale,show ε*R^d*C=(1/R^(d-2))*C from congrArg (· * C) (fold_height_scale (by omega) rp)] at scaled
  refine ⟨dh,dk,?_⟩
  change |ε*R^d*Real.log (Δ h/Δ k)-n*(h-k)|≤B*(1/R+1/R^(d-2))
  have tri := abs_add_le (ε*R^d*Real.log (Δ h/Δ k)-radialFall g s*(h-k)) ((radialFall g s-n)*(h-k))
  rw [show ε*R^d*Real.log (Δ h/Δ k)-radialFall g s*(h-k)+(radialFall g s-n)*(h-k)=
      ε*R^d*Real.log (Δ h/Δ k)-n*(h-k) by ring] at tri
  dsimp only [B]
  have cross₁ := mul_nonneg cn (one_div_pos.mpr rp).le
  have cross₂ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) ap) vp) (one_div_pos.mpr (pow_pos rp (d-2))).le
  apply (tri.trans (add_le_add scaled sErr)).trans
  apply sub_nonneg.mp
  convert add_nonneg cross₁ cross₂ using 1; ring

end SparseLienard.R48Fold
