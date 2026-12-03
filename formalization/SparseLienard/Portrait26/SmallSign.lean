import SparseLienard.Portrait26.Balance
import SparseLienard.SmallDisk

noncomputable section
namespace SparseLienard.Portrait26
open Certificate Set

def firstSeedLaunch : ℚ := 1/(100*C^2)
private def diskRadius : ℚ := 1/(50*C)

private def oddQuotient : Expr Input :=
  let x : Expr Input := .var .radius
  let β : Expr Input := .var .beta
  β*(x^6 + (.const (-3959/(3375*N^2)) : Expr Input)*x^8 +
    (.const (17/(125*N^12)) : Expr Input)*x^18) - .var .alpha

private theorem odd_identity (a x : ℝ) :
    (profile 1 true a).eval x-(profile 1 true a).eval (-x) =
      2*x^7*oddQuotient.value (input B a x) := by
  simp only [seed_profile,literal_profile,Rat.cast_one,one_mul]
  change _ = 2*x^7*(B*(x^6+((-3959/(3375*N^2):ℚ):ℝ)*x^8+
    ((17/(125*N^12):ℚ):ℝ)*x^18)-a)
  push_cast
  have hn : (N:ℝ) ≠ 0 := by norm_num [N]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
private theorem odd_negative {a x : ℝ} (ha : parameterBox.Contains a) (hx : 0 < x)
    (high : x ≤ (diskRadius:ℝ)) : (profile 1 true a).eval x < (profile 1 true a).eval (-x) := by
  let I : Box := ⟨0,diskRadius⟩
  have env (i : Input) : (boxes bBox parameterBox I i).Contains (input B a x i) := by
    cases i
    · exact B_mem
    · exact ha
    · exact ⟨by simpa [boxes,input,I] using hx.le,high⟩
  have test : (oddQuotient.enclose (boxes bBox parameterBox I)).hi < 0 := by decide +kernel
  have neg := (Expr.sound oddQuotient env).2.trans_lt
    (show ((oddQuotient.enclose (boxes bBox parameterBox I)).hi:ℝ) < 0 by exact_mod_cast test)
  exact sub_neg.mp ((odd_identity a x).trans_lt (mul_neg_of_pos_of_neg (by positivity) neg))

private theorem first_disk_small {a : ℝ} (ha : parameterBox.Contains a) :
    ∀ r ∈ Icc (0:ℝ) diskRadius, |(profile 1 true a).eval r| ≤ (firstSeedLaunch:ℝ)/4 := by
  let I : Box := ⟨0,diskRadius⟩
  let V := evaluate .value 1 true parameterBox I
  have test : -(firstSeedLaunch/4) ≤ V.lo ∧ V.hi ≤ firstSeedLaunch/4 := by decide +kernel
  intro r hr
  have mem : I.Contains r := ⟨by simpa [I] using hr.1,hr.2⟩
  have encl := evaluate_sound ha mem .value 1 true
  exact abs_le.mpr ⟨le_trans (by exact_mod_cast test.1) encl.1,encl.2.trans (by exact_mod_cast test.2)⟩

/-- The negative sign at the first seed endpoint, for actual canonical
half-returns, uniformly over the closed parameter bracket. -/
theorem first_seed_gap_negative {a : ℝ} (ha : parameterBox.Contains a) :
    lowerHit (seedField a) 1 firstSeedLaunch - lowerHit (seedField a) (-1) firstSeedLaunch < 0 := by
  have pos : 0 < (firstSeedLaunch:ℝ) := by norm_num [firstSeedLaunch,C]
  have high : (firstSeedLaunch:ℝ) ≤ ((D*N^14:ℚ):ℝ) := by norm_num [firstSeedLaunch,C,D,N]
  let H := (seed_canonical_flight ha pos high (σ := 1) (by simp)).some
  let G := (seed_canonical_flight ha pos high (σ := -1) (by simp)).some
  have he : 0 < 1/(C:ℝ)^2 := by norm_num [C]
  have bound := H.radius_lt_of_small he (by norm_num) (δ := diskRadius) (by norm_num [diskRadius,C])
    (by norm_num [firstSeedLaunch,diskRadius,C]) (by simpa only [one_mul] using first_disk_small ha)
  apply sub_neg.mpr (H.lower_lt_of_profile G he (by norm_num) (by norm_num) (seed_divisible a) ?_)
  intro t ht
  have r := H.side t ht
  have upper := bound t ht
  simp only [one_mul,neg_one_mul] at r upper ⊢
  exact odd_negative ha r upper.le

end SparseLienard.Portrait26
