import SparseLienard.Portrait26.Seed

noncomputable section
namespace SparseLienard.Portrait26
open Certificate

def evenFactor (r : ℝ) : ℝ := 1-467/80*r^10+97/20*r^12

theorem evenFactor_lower (r : ℝ) : 1/100 < evenFactor r := by
  let s : ℝ := 2335/2328
  let u := r^2
  have fact : evenFactor r =
      (1-467/80*s^5+97/20*s^6) + (97/20)*(u-s)^2*
        (u^4+4/5*s*u^3+3/5*s^2*u^2+2/5*s^3*u+1/5*s^4) := by
    dsimp [evenFactor,u,s]
    ring
  rw [fact]
  have base : (1/100 : ℝ) < 1-467/80*s^5+97/20*s^6 := by norm_num [s]
  have hu : 0 ≤ u := sq_nonneg _
  have hs : 0 ≤ s := by norm_num [s]
  exact lt_add_of_lt_of_nonneg base (by positivity)

inductive FactorInput | r | w | β | α
private def correction (s : ℚ) : Expr FactorInput :=
  let r := Expr.var FactorInput.r
  let w := Expr.var FactorInput.w
  Expr.const s * Expr.var .β * w * (1 - Expr.const (3959/3375)*r^(2:ℕ) +
    Expr.const (17/125)*r^(12:ℕ)) - Expr.const s * Expr.var .α * w^(7:ℕ)

private def factorValues (r w a : ℝ) : FactorInput → ℝ
  | .r => r
  | .w => w
  | .β => B
  | .α => a

private def factorBoxes (outer : Bool) : FactorInput → Box
  | .r => if outer then ⟨0,R⟩ else ⟨0,1/2⟩
  | .w => if outer then ⟨0,2/N⟩ else ⟨0,1/4⟩
  | .β => ⟨1,2⟩
  | .α => ⟨0,6⟩

private theorem seed_factor (s : ℚ) (a x : ℝ) (hx : x ≠ 0) :
    (profile s true a).eval x = x^14 *(evenFactor (x/N) +
      (correction s).value (factorValues (x/N) (1/x) a)) := by
  rw [seed_profile,literal_profile]
  change _ = x^14 * (evenFactor (x/N) + ((s:ℝ)*B*(1/x)*
    ((((1:ℚ):ℝ) + -(((3959/3375:ℚ):ℝ)*(x/N)^2)) + ((17/125:ℚ):ℝ)*(x/N)^12) +
    -((s:ℝ)*a*(1/x)^7)))

  push_cast
  have hn : (N:ℝ) ≠ 0 := by norm_num [N]
  simp only [evenFactor]
  field_simp
  ring

/-- Uniform lower barrier on the entire tail used for finite returns. -/
theorem seed_tail (right : Bool) {a x : ℝ} (ha : parameterBox.Contains a)
    (hx : 4 ≤ x) (hR : x ≤ (R:ℝ)*N) :
    x^14/200 ≤ (profile (halfSign right) true a).eval x := by
  have hn : 0 < (N:ℝ) := by norm_num [N]
  have hp : 0 < x := by linarith
  let r := x/(N:ℝ)
  let w := 1/x
  let v := factorValues r w a
  have hr : 0 ≤ r := div_nonneg hp.le hn.le
  have hw : 0 ≤ w := one_div_nonneg.mpr hp.le
  have close (outer : Bool) (rmem : (factorBoxes outer .r).Contains r)
      (wmem : (factorBoxes outer .w).Contains w) : ∀ i, (factorBoxes outer i).Contains (v i) := by
    intro i
    cases i
    · exact rmem
    · exact wmem
    · exact ⟨by simpa [factorBoxes,v,factorValues] using B_bounds.1.le,by simpa [factorBoxes,v,factorValues] using B_bounds.2.le⟩
    · exact ⟨by simpa [factorBoxes,v,factorValues] using (parameter_bounds ha).1.le,
        by simpa [factorBoxes,v,factorValues] using (parameter_bounds ha).2.le⟩
  rw [seed_factor _ _ _ hp.ne']
  change _ ≤ x^14 * (evenFactor r + (correction (halfSign right)).value v)
  suffices h : 1/200 ≤ evenFactor r + (correction (halfSign right)).value v by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h (pow_nonneg hp.le 14)
  by_cases small : r ≤ 1/2
  · have rmem : (factorBoxes false .r).Contains r := ⟨by simpa [factorBoxes] using hr,by simpa [factorBoxes,v,factorValues] using small⟩
    have wmem : (factorBoxes false .w).Contains w :=
      ⟨by simpa [factorBoxes] using hw,by simpa [factorBoxes,w] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hx⟩
    have corr := ((correction (halfSign right)).sound (close false rmem wmem)).1
    have cert : -(7/10 : ℚ) ≤ ((correction (halfSign right)).enclose (factorBoxes false)).lo := by
      cases right <;> decide +kernel
    have bound := (Rat.cast_le (K := ℝ)).mpr cert
    push_cast at bound
    have low := bound.trans corr
    have power := pow_le_pow_left₀ hr small 10
    norm_num1 at power
    unfold evenFactor
    linarith [pow_nonneg hr 12]
  · have rmem : (factorBoxes true .r).Contains r := ⟨by simpa [factorBoxes] using hr, (div_le_iff₀ hn).mpr hR⟩
    have wx : 1/x ≤ 2/(N:ℝ) := by
      apply (div_le_div_iff₀ hp hn).mpr
      have := (lt_div_iff₀ hn).mp (not_le.mp small)
      linarith
    have wmem : (factorBoxes true .w).Contains w := ⟨by simpa [factorBoxes] using hw,by simpa [factorBoxes,v,factorValues,w] using wx⟩
    have corr := ((correction (halfSign right)).sound (close true rmem wmem)).1
    have cert : -(1/200 : ℚ) ≤ ((correction (halfSign right)).enclose (factorBoxes true)).lo := by
      cases right <;> decide +kernel
    have bound := (Rat.cast_le (K := ℝ)).mpr cert
    push_cast at bound
    have low := bound.trans corr
    linarith [evenFactor_lower r]

end SparseLienard.Portrait26
