module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Potential

public section

/-! Strict ordering of physical lower hits in Filippov's potential coordinate. -/

noncomputable section
namespace SparseLienard
open Set Polynomial Hilbert16Target
open scoped ContDiff

/-- A scalar subsolution with drift bounded above by K times its absolute
value, and strict forcing throughout the interior, finishes strictly below zero.
Only continuity is needed at the two ends. -/
theorem strict_negative_of_abs_drift {f d : ℝ → ℝ} {T K : ℝ} (time : 0 < T)
    (fc : ContinuousOn f (Icc 0 T)) (init : f 0 ≤ 0)
    (fd : ∀ s ∈ Ioo 0 T, HasDerivAt f (d s) s)
    (drift : ∀ s ∈ Ioo 0 T, d s < K*|f s|) : f T < 0 := by
  let weight := fun (a s : ℝ) => Real.exp (a*s)*f s
  have wc (a : ℝ) : ContinuousOn (weight a) (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul fc
  have wd (a s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (weight a) (Real.exp (a*s)*(a*f s+d s)) s := by
    convert! (((hasDerivAt_id s).const_mul a).exp.mul (fd s hs)) using 1
    simp only [id_eq]; ring
  have nonpos (u : ℝ) (hu : u ∈ Icc 0 T) : f u ≤ 0 := by
    by_contra! pos
    let J := Icc 0 u
    let Z := J ∩ f ⁻¹' Iic 0
    have compact : IsCompact Z := isCompact_Icc.of_isClosed_subset
      ((fc.mono (Icc_subset_Icc_right hu.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
    obtain ⟨t,⟨ht,ft⟩,last⟩ := compact.exists_isGreatest ⟨0,left_mem_Icc.mpr hu.1,init⟩
    change f t ≤ 0 at ft
    have tu : t < u := ht.2.lt_of_ne (fun e => pos.not_ge (e ▸ ft))
    have down : AntitoneOn (weight (-K)) (Icc t u) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        ((wc _).mono (Icc_subset_Icc ht.1 hu.2)) (f' := fun s => Real.exp (-K*s)*(-K*f s+d s))
      · intro s hs
        rw [interior_Icc] at hs
        exact (wd _ _ ⟨ht.1.trans_lt hs.1,hs.2.trans_le hu.2⟩).hasDerivWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have fs : 0 < f s := lt_of_not_ge
          (fun neg => (last ⟨⟨ht.1.trans hs.1.le,hs.2.le⟩,neg⟩).not_gt hs.1)
        have ds := drift s ⟨ht.1.trans_lt hs.1,hs.2.trans_le hu.2⟩
        rw [abs_of_pos fs] at ds
        apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        linarith
    have val := down (left_mem_Icc.mpr tu.le) (right_mem_Icc.mpr tu.le) tu.le
    exact (mul_pos (Real.exp_pos _) pos).not_ge
      (val.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ft))
  have fall : StrictAntiOn (weight K) (Icc 0 T) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) (wc _)
      (f' := fun s => Real.exp (K*s)*(K*f s+d s))
    · intro s hs; rw [interior_Icc] at hs; exact (wd _ _ hs).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have ds := drift s hs
      rw [abs_of_nonpos (nonpos s ⟨hs.1.le,hs.2.le⟩)] at ds
      apply mul_neg_of_pos_of_neg (Real.exp_pos _)
      linarith
  have val := fall (left_mem_Icc.mpr time.le) (right_mem_Icc.mpr time.le) time
  simp only [weight,mul_zero,Real.exp_zero,one_mul] at val
  exact lt_of_not_ge (fun n => (val.trans_le init).not_ge (mul_nonneg (Real.exp_pos _).le n))

/-- Divisibility by X² makes the radial profile Lipschitz in the square
of the radius, including at the axis where the square-root coordinate is singular. -/
theorem profile_lipschitz_square {P : ℝ[X]} (divisible : X^2 ∣ P) (σ R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      |P.eval (σ*x)-P.eval (σ*y)| ≤ K*|x^2-y^2| := by
  obtain ⟨Q,rfl⟩ := divisible
  let A := fun x => σ^2*Q.eval (σ*x)
  have smooth : ContDiff ℝ 1 Q.eval := by simpa using (Polynomial.contDiff_aeval (𝕜 := ℝ) Q 1)
  have sm : ContDiff ℝ 1 A := contDiff_const.mul (smooth.comp (contDiff_const.mul contDiff_id))
  obtain ⟨k,lip⟩ := sm.contDiffOn.exists_lipschitzOnWith (s := Icc 0 R) one_ne_zero
    (convex_Icc _ _) isCompact_Icc
  obtain ⟨M,bound⟩ := (isCompact_Icc (a := 0) (b := R)).exists_bound_of_continuousOn
    sm.continuous.continuousOn
  let m := max 0 M
  let r := max 0 R
  refine ⟨m+r*k,add_nonneg (le_max_left _ _) (mul_nonneg (le_max_left _ _) k.coe_nonneg),?_⟩
  intro x hx y hy
  have de : |A x-A y| ≤ k*|x-y| := by simpa only [Real.dist_eq] using lip.dist_le_mul x hx y hy
  have mx : |A x| ≤ m := (bound x hx).trans (le_max_right _ _)
  have ys : y^2 ≤ r*(x+y) := calc
    _ ≤ r*y := by rw [sq]; exact mul_le_mul_of_nonneg_right (hy.2.trans (le_max_right _ _)) hy.1
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hx.1]) (le_max_left _ _)
  have diff : |x^2-y^2| = |x-y| *(x+y) := by
    rw [show x^2-y^2=(x-y)*(x+y) by ring,abs_mul,abs_of_nonneg (add_nonneg hx.1 hy.1)]
  have evalA (z : ℝ) : (X^2*Q).eval (σ*z) = z^2*A z := by simp [A]; ring
  rw [evalA,evalA,show x^2*A x-y^2*A y=(x^2-y^2)*A x+y^2*(A x-A y) by ring]
  calc
    _ ≤ |(x^2-y^2)*A x| + |y^2*(A x-A y)| := abs_add_le ..
    _ ≤ |x^2-y^2| *m+y^2*(k*|x-y|) := by
      rw [abs_mul (x^2-y^2) _,abs_mul (y^2) _,abs_of_nonneg (sq_nonneg y)]
      exact add_le_add (mul_le_mul_of_nonneg_left mx (abs_nonneg _))
        (mul_le_mul_of_nonneg_left de (sq_nonneg y))
    _ ≤ |x^2-y^2| *m+(r*(x+y))*(k*|x-y|) := by
      gcongr
    _ = _ := by rw [diff]; ring

/-- Two potential graphs with strictly ordered profiles along the first graph
have strictly ordered physical lower endpoints. -/
theorem PotentialGraph.lower_lt {q₁ q₂ : ℝ → ℝ} {ε h b₁ b₂ : ℝ}
    (G : PotentialGraph q₁ ε h b₁) (H : PotentialGraph q₂ ε h b₂) (he : 0 < ε) (bh : b₁ < h)
    (lip : ∀ R : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      |q₂ x-q₂ y| ≤ K*|x^2-y^2|)
    (order : ∀ s ∈ Ioo 0 (h-b₁), q₁ (G.radius s) < q₂ (G.radius s)) : b₁ < b₂ := by
  by_contra! bad
  let L := h-b₁
  have len : 0 < L := sub_pos.mpr bh
  have incl : Icc 0 L ⊆ Icc 0 (h-b₂) := Icc_subset_Icc_right (by dsimp [L]; linarith)
  have hc := H.continuous.mono incl
  obtain ⟨M,m⟩ := isCompact_Icc.exists_bound_of_continuousOn G.continuous
  obtain ⟨N,n⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨K,_,bound⟩ := lip (max M N)
  let w := fun s => (H.radius s)^2/2-(G.radius s)^2/2
  let d := fun s => (q₁ (G.radius s)-q₂ (H.radius s))/ε
  have neg : w L < 0 := by
    apply strict_negative_of_abs_drift (f := w) (K := 2*K/ε) (d := d) len
      (((hc.pow 2).div_const 2).sub ((G.continuous.pow 2).div_const 2))
    · simp [w,G.start,H.start]
    · intro s hs
      have ht : s ∈ Ioo 0 (h-b₂) := ⟨hs.1,hs.2.trans_le (sub_le_sub_left bad _)⟩
      convert! (H.equation s ht).sub (G.equation s hs) using 1
      dsimp [d]; ring
    · intro s hs
      have ht : s ∈ Ioo 0 (h-b₂) := ⟨hs.1,hs.2.trans_le (sub_le_sub_left bad _)⟩
      have gs := G.positive s hs
      have hh := H.positive s ht
      have gR : G.radius s ≤ max M N := (le_abs_self _).trans ((m s ⟨hs.1.le,hs.2.le⟩).trans (le_max_left _ _))
      have hR : H.radius s ≤ max M N := (le_abs_self _).trans ((n s ⟨hs.1.le,hs.2.le⟩).trans (le_max_right _ _))
      have le := (le_abs_self _).trans (bound _ ⟨gs.le,gR⟩ _ ⟨hh.le,hR⟩)
      have diff : |(G.radius s)^2-(H.radius s)^2| = 2*|w s| := by
        rw [show (G.radius s)^2-(H.radius s)^2 = -(2*w s) by dsimp [w]; ring,abs_neg,abs_mul]
        norm_num
      rw [diff] at le
      have lt := order s hs
      change _ / ε < _
      apply (div_lt_iff₀ he).mpr
      field_simp
      nlinarith only [lt,le]
  change (H.radius L)^2/2-(G.radius (h-b₁))^2/2 < 0 at neg
  rw [G.finish] at neg
  nlinarith [sq_nonneg (H.radius L)]

/-- Strict radial ordering only needs to hold at radii visited by the first
half-flight. The opposite profile can come from another field or the other half. -/
theorem HalfFlight.lower_lt_of_profile {P Q : ℝ[X]} {ε σ τ h b c : ℝ}
    (H : HalfFlight (field P ε) σ h b) (G : HalfFlight (field Q ε) τ h c)
    (he : 0 < ε) (hu : σ*σ=1) (hv : τ*τ=1) (divisible : X^2 ∣ Q)
    (order : ∀ t ∈ Ioo 0 H.time, let r := σ * H.path t 0
      P.eval (σ*r) < Q.eval (τ*r)) : b < c := by
  obtain ⟨A,align⟩ := H.potential he hu
  obtain ⟨B,_⟩ := G.potential he hv
  apply A.lower_lt B he (H.lower_neg.trans H.upper_pos) (profile_lipschitz_square divisible τ)
  intro s hs
  let loss := fun t => h-H.path t 1
  have fc : ContinuousOn loss (Icc 0 H.time) := continuousOn_const.sub
    ((continuous_apply 1).comp_continuousOn H.solves.continuousOn)
  have at0 : loss 0 = 0 := by simp [loss,H.start]
  have atT : loss H.time = h-b := by simp [loss,H.finish]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc H.time_pos.le fc
    (show s ∈ Icc (loss 0) (loss H.time) by rw [at0,atT]; exact ⟨hs.1.le,hs.2.le⟩)
  have inner : t ∈ Ioo 0 H.time :=
    ⟨ht.1.lt_of_ne (fun e => hs.1.ne (by rwa [← e,at0] at eq)),
      ht.2.lt_of_ne (fun e => hs.2.ne (by rw [e,atT] at eq; exact eq.symm))⟩
  rw [← eq]
  change P.eval (σ * A.radius (h-H.path t 1)) < Q.eval (τ * A.radius (h-H.path t 1))
  rw [align t ht]
  exact order t inner

end SparseLienard
