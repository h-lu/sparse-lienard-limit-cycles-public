import SparseLienard.Interval
import SparseLienard.Field

/-! The algebraic seed and the exact parameter interval from the electronic
supplement. Dyadic root brackets below are rational certificates. -/

noncomputable section
namespace SparseLienard.Portrait26

open Set Certificate

def seedEq {K : Type*} [Ring K] (x : K) : K :=
  x^20 - 13*(x^14+x^6) - 12*(x^13+x^7) + 1

def vBox : Box :=
  let n : ℚ := 4821791319435736507116076898235805610544592057071021454605127843171697416484542896097287772777919647774634396311118919328488604711548656
  ⟨n / 2^450, (n+1) / 2^450⟩

def bBox : Box :=
  let n : ℚ := 5612884887029935736520349002971843948466125196455413991137685969776151089294468143051129485661351817168043715259433168229202221818071060
  ⟨n / 2^450, (n+17) / 2^450⟩

def parameterBox : Box :=
  let n : ℚ := 2243833958224411588296011440029229668483548767826945762513150
  ⟨(n-1)/2^198, (n+2)/2^198⟩

private def reciprocalTest (u : ℝ) : ℝ :=
  13*(u^6+u^14) + 12*(u^7+u^13) - u^20

private theorem reciprocal_mono : StrictMonoOn reciprocalTest (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (by unfold reciprocalTest; fun_prop)
  intro u hu
  obtain ⟨h₀,h₁⟩ := interior_subset hu
  have D := (((((hasDerivAt_pow 6 u).add (hasDerivAt_pow 14 u)).const_mul 13).add
    (((hasDerivAt_pow 7 u).add (hasDerivAt_pow 13 u)).const_mul 12)).sub
    (hasDerivAt_pow 20 u)).deriv
  unfold reciprocalTest
  rw [show deriv (fun u : ℝ => 13*(u^6+u^14)+12*(u^7+u^13)-u^20) u = _ from D]
  have le : u^19 ≤ u^13 := pow_le_pow_of_le_one h₀.le h₁.le (by decide)
  norm_num1
  linarith [pow_pos h₀ 5, pow_pos h₀ 6, pow_pos h₀ 12, pow_pos h₀ 13]

private theorem reciprocal_eq {v : ℝ} (hv : 1 < v) (e : seedEq v = 0) :
    reciprocalTest v⁻¹ = 1 := by
  have nz : v ≠ 0 := (lt_trans zero_lt_one hv).ne'
  unfold reciprocalTest
  field_simp
  unfold seedEq at e
  linarith only [e]

theorem seed_unique_above_one {v w : ℝ} (hv : 1 < v) (hw : 1 < w)
    (ev : seedEq v = 0) (ew : seedEq w = 0) : v = w := by
  have inside (x : ℝ) (h : 1 < x) : x⁻¹ ∈ Ioo 0 1 :=
    ⟨inv_pos.mpr (zero_lt_one.trans h), inv_lt_one_of_one_lt₀ h⟩
  exact inv_injective (reciprocal_mono.injOn (inside v hv) (inside w hw)
    ((reciprocal_eq hv ev).trans (reciprocal_eq hw ew).symm))

@[simp] private theorem cast_seedEq (x : ℚ) : ((seedEq x : ℚ) : ℝ) = seedEq (x : ℝ) := by
  simp [seedEq]

set_option maxRecDepth 10000 in
theorem exists_seed : ∃ v : ℝ, vBox.Contains v ∧ seedEq v = 0 := by
  have order : (vBox.lo : ℝ) ≤ vBox.hi := by exact_mod_cast (by decide +kernel : vBox.lo ≤ vBox.hi)
  have lo : seedEq (vBox.lo : ℝ) ≤ 0 := by
    rw [← cast_seedEq]
    exact_mod_cast (by decide +kernel : seedEq vBox.lo ≤ 0)
  have hi : 0 ≤ seedEq (vBox.hi : ℝ) := by
    rw [← cast_seedEq]
    exact_mod_cast (by decide +kernel : 0 ≤ seedEq vBox.hi)
  exact intermediate_value_Icc order (f := seedEq) (by unfold seedEq; fun_prop) ⟨lo,hi⟩

def v : ℝ := exists_seed.choose
theorem v_mem : vBox.Contains v := exists_seed.choose_spec.1
theorem v_root : seedEq v = 0 := exists_seed.choose_spec.2
theorem v_gt_one : 1 < v := lt_of_lt_of_le
  (by exact_mod_cast (by decide +kernel : 1 < vBox.lo)) v_mem.1

def B : ℝ := 14*(v^7+1)/(13*(v^6-1))

set_option maxRecDepth 10000 in
theorem B_mem : bBox.Contains B := by
  have pos : 0 < (vBox.lo : ℝ) := by exact_mod_cast (by decide +kernel : 0 < vBox.lo)
  have hv : 0 ≤ v := (zero_lt_one.trans v_gt_one).le
  have hB : 0 ≤ (bBox.lo : ℝ) := by exact_mod_cast (by decide +kernel : 0 ≤ bBox.lo)
  have hB' : 0 ≤ (bBox.hi : ℝ) := by exact_mod_cast (by decide +kernel : 0 ≤ bBox.hi)
  have den : 0 < 13*(v^6-1) := by nlinarith [one_lt_pow₀ v_gt_one (by decide : 6 ≠ 0)]
  have lo : (bBox.lo : ℝ)*(13*((vBox.hi : ℝ)^6-1)) ≤ 14*((vBox.lo : ℝ)^7+1) := by
    exact_mod_cast (by decide +kernel : bBox.lo*(13*(vBox.hi^6-1)) ≤ 14*(vBox.lo^7+1))
  have hi : 14*((vBox.hi : ℝ)^7+1) ≤ (bBox.hi : ℝ)*(13*((vBox.lo : ℝ)^6-1)) := by
    exact_mod_cast (by decide +kernel : 14*(vBox.hi^7+1) ≤ bBox.hi*(13*(vBox.lo^6-1)))
  constructor
  · apply (le_div_iff₀ den).mpr
    calc
      _ ≤ (bBox.lo : ℝ)*(13*((vBox.hi : ℝ)^6-1)) := by gcongr; exact v_mem.2
      _ ≤ _ := lo
      _ ≤ _ := by gcongr; exact v_mem.1
  · apply (div_le_iff₀ den).mpr
    calc
      _ ≤ 14*((vBox.hi : ℝ)^7+1) := by gcongr; exact v_mem.2
      _ ≤ _ := hi
      _ ≤ _ := by gcongr; exact v_mem.1

theorem B_bounds : 1 < B ∧ B < 2 := by
  exact ⟨lt_of_lt_of_le (by exact_mod_cast (by decide +kernel : 1 < bBox.lo)) B_mem.1,
    lt_of_le_of_lt B_mem.2 (by exact_mod_cast (by decide +kernel : bBox.hi < 2))⟩

theorem parameter_bounds {α : ℝ} (h : parameterBox.Contains α) : 0 < α ∧ α < 6 := by
  exact ⟨lt_of_lt_of_le (by exact_mod_cast (by decide +kernel : 0 < parameterBox.lo)) h.1,
    lt_of_le_of_lt h.2 (by exact_mod_cast (by decide +kernel : parameterBox.hi < 6))⟩

end SparseLienard.Portrait26
