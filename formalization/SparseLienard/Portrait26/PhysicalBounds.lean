import SparseLienard.Envelope
import SparseLienard.Portrait26.Minimum
import SparseLienard.Portrait26.Tail

noncomputable section
namespace SparseLienard.Portrait26
open Certificate Set

def seedField (α : ℝ) := field (profile 1 true α) (1/(C:ℝ)^2)

theorem reflected_value (right : Bool) (α x : ℝ) :
    (profile 1 true α).eval ((halfSign right : ℝ)*x) =
      quantity .value (halfSign right) true α x := by
  change _ = (profile _ true _).eval _
  cases right <;> simp only [halfSign,Bool.false_eq_true,↓reduceIte,Rat.cast_neg,Rat.cast_one,
    one_mul,neg_mul,seed_profile,literal_profile]
  ring

/-- The published outer radius is a strict barrier at every admissible coefficient. -/
theorem outer_radius_test (right : Bool) {α : ℝ} (ha : parameterBox.Contains α) :
    ((D*N^14 : ℚ):ℝ) < (profile 1 true α).eval ((halfSign right : ℝ) * ((R:ℝ)*N)) := by
  rw [reflected_value]
  have cert : D*N^14 < (evaluate .value (halfSign right) true parameterBox (.point (R*N))).lo := by
    cases right <;> decide +kernel
  have e := (evaluate_sound ha (Box.mem_point (R*N)) .value (halfSign right) true).1
  push_cast at e
  exact ((Rat.cast_lt (K := ℝ)).mpr cert).trans_le e

private theorem seed_radius_bounds {α ρ : ℝ} (right : Bool) (ha : parameterBox.Contains α)
    (hr : (seedMinBox right).Contains ρ) :
    0 < ρ ∧ ρ < 4 ∧ quantity .value (halfSign right) true α ρ < -2 := by
  have cert : 0 < (seedMinBox right).lo ∧ (seedMinBox right).hi < 4 ∧
      (evaluate .value (halfSign right) true parameterBox (seedMinBox right)).hi < -2 := by
    cases right <;> decide +kernel
  exact ⟨lt_of_lt_of_le (by exact_mod_cast cert.1) hr.1,
    hr.2.trans_lt (by exact_mod_cast cert.2.1),
    (evaluate_sound ha hr .value _ true).2.trans_lt (by exact_mod_cast cert.2.2)⟩

theorem unique_seed_minimum (right : Bool) {α : ℝ} (ha : parameterBox.Contains α) :
    ∃ ρ, (seedMinBox right).Contains ρ ∧ quantity .slope (halfSign right) true α ρ = 0 ∧
      0 < ρ ∧ ρ < 4 ∧ quantity .value (halfSign right) true α ρ < -2 ∧
      ∀ x ∈ Icc 0 ((R:ℝ)*N), x ≠ ρ →
        quantity .value (halfSign right) true α ρ < quantity .value (halfSign right) true α x := by
  have cert : rootCheck .slope (halfSign right) true true parameterBox (seedMinBox right) (.point 0)
      = true := by cases right; exact seed_radii_checked.2; exact seed_radii_checked.1
  obtain ⟨ρ,hr,d⟩ := rootCheck_sound cert ha (Box.mem_point 0)
  have st : quantity .slope (halfSign right) true α ρ = 0 := by simpa using d
  obtain ⟨pos,lt4,neg⟩ := seed_radius_bounds right ha hr
  refine ⟨ρ,hr,st,pos,lt4,neg,?_⟩
  intro x hx ne
  by_cases h : x ≤ 4
  · have bar := quadratic_barrier right ha hr st ⟨hx.1,h⟩
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  · have tail := seed_tail right ha (le_of_not_ge h) hx.2
    change _ ≤ quantity .value (halfSign right) true α x at tail
    linarith [pow_nonneg hx.1 14]

set_option maxRecDepth 10000 in
/-- In seed units each actual half-flight in the stated launch range
passes the inner minimum and stays within the published radius bound. -/
theorem physical_seed_envelope (right : Bool) {α W b ρ : ℝ} (ha : parameterBox.Contains α)
    (hr : (seedMinBox right).Contains ρ) (st : quantity .slope (halfSign right) true α ρ = 0)
    (H : HalfFlight (seedField α) (halfSign right) W b)
    (low : 2^100 ≤ W) (high : W ≤ ((D*N^14 : ℚ):ℝ)) :
    0 ≤ quantity .value (halfSign right) true α ρ - b ∧
      quantity .value (halfSign right) true α ρ - b ≤ ((R*N/C : ℚ):ℝ) := by
  let σ : ℝ := halfSign right
  have unit : σ*σ = 1 := by cases right <;> norm_num [σ,halfSign]
  have absSign : |σ| = 1 := by cases right <;> norm_num [σ,halfSign]
  have eps0 : 0 ≤ 1/(C:ℝ)^2 := by positivity
  have root : Real.sqrt (1/(C:ℝ)^2) = 1/(C:ℝ) := by
    rw [Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_sq (by norm_num [C])]
  obtain ⟨r0,r4,mneg⟩ := seed_radius_bounds right ha hr
  let r := fun t => σ * H.path t 0
  have nonneg (t : ℝ) (ht : t ∈ Icc 0 H.time) : 0 ≤ r t := by
    rcases ht.1.eq_or_lt with e|h₀
    · subst t; simp [r,H.start]
    rcases ht.2.eq_or_lt with e|hT
    · subst t; simp [r,H.finish]
    exact (H.side t ⟨h₀,hT⟩).le
  have rabs (t : ℝ) (ht : t ∈ Icc 0 H.time) : |H.path t 0| = r t := by
    have e := abs_of_nonneg (nonneg t ht)
    simpa [r,abs_mul,absSign] using e
  have value (t : ℝ) : (profile 1 true α).eval (H.path t 0) =
      quantity .value (halfSign right) true α (r t) := by
    rw [← reflected_value]
    simp [r,← mul_assoc,show (halfSign right : ℝ)*σ = 1 from unit]
  have outer : W < (profile 1 true α).eval (σ * ((R:ℝ)*N)) := high.trans_lt (outer_radius_test right ha)
  have limit (t : ℝ) (ht : t ∈ Icc 0 H.time) : r t ≤ (R:ℝ)*N := by
    by_contra! tooFar
    exact outer.not_ge (passed_value_le_upper_hit (P := profile 1 true α) H eps0 unit
      (by norm_num [R,N]) ⟨t,ht,tooFar⟩)
  have pass : ∃ t ∈ Icc 0 H.time, 4 < r t := by
    by_contra! short
    have bound (t : ℝ) (ht : t ∈ Icc 0 H.time) : (profile 1 true α).eval (H.path t 0) ≤ 2^90 := by
      rw [value]
      have encl := (evaluate_sound ha (show (⟨0,4⟩ : Box).Contains (r t) from
        ⟨by simpa using nonneg t ht,by simpa using short t ht⟩) .value (halfSign right) true).2
      have cert : (evaluate .value (halfSign right) true parameterBox ⟨0,4⟩).hi ≤ 2^90 := by
        cases right <;> decide +kernel
      exact encl.trans (by exact_mod_cast cert)
    have ceil := upper_hit_ceiling H eps0 (show (0:ℝ) ≤ 4 by norm_num)
      (H.lower_neg.le.trans (by positivity : (0:ℝ) ≤ 2^90))
      (fun t ht => (rabs t ht).trans_le (short t ht)) bound
    rw [root] at ceil
    exact (show (2:ℝ)^90+1/(C:ℝ)*4 < 2^100 by norm_num [C]).not_ge (low.trans ceil)
  obtain ⟨t,ht,vis⟩ := pass
  have above := lower_hit_le_passed_value H eps0 unit r0 ⟨t,ht,r4.trans vis⟩
  rw [reflected_value] at above
  have floorBound (t : ℝ) (ht : t ∈ Icc 0 H.time) : quantity .value (halfSign right) true α ρ ≤
      (profile 1 true α).eval (H.path t 0) := by
    rw [value]
    by_cases small : r t ≤ 4
    · have cmp := quadratic_barrier right ha hr st ⟨nonneg t ht,small⟩
      linarith [sq_nonneg (r t-ρ)]
    · have tail := seed_tail right ha (le_of_not_ge small) (limit t ht)
      change _ ≤ quantity .value (halfSign right) true α (r t) at tail
      linarith [pow_nonneg (nonneg t ht) 14]
  have below := lower_hit_barrier H eps0 (show 0 ≤ (R:ℝ)*N by norm_num [R,N])
    (show quantity .value (halfSign right) true α ρ ≤ W by linarith [H.upper_pos])
    (fun t ht => (rabs t ht).trans_le (limit t ht)) floorBound
  rw [root] at below
  refine ⟨sub_nonneg.mpr above,?_⟩
  push_cast
  linarith [show (1/(C:ℝ))*((R:ℝ)*N) = (R:ℝ)*N/C by ring]

/-- For each of the two binary controls, the physical lower-hit gap has
the strict signed margin throughout the large launch range. -/
theorem physical_control_gap {s : ControlTest} (hs : s ∈ controls)
    (budget : R*N/C ≤ s.errorBound) {W br bl : ℝ}
    (r : HalfFlight (seedField s.α) 1 W br) (l : HalfFlight (seedField s.α) (-1) W bl)
    (low : 2^100 ≤ W) (high : W ≤ ((D*N^14 : ℚ):ℝ)) :
    if s.positive then (s.margin : ℝ) < br-bl else br-bl < -(s.margin : ℝ) := by
  obtain ⟨ρr,ρl,hr,hl,dr,dl,gap⟩ := control_stationary_gaps hs
  have cert := List.all_eq_true.mp controls_checked s hs
  simp only [checkControl,Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨_,pa,qa,r₀,r₁,l₀,l₁⟩,_⟩ := cert
  have ha : parameterBox.Contains s.α := ⟨by exact_mod_cast pa,by exact_mod_cast qa⟩
  have rb : seedRight.Contains ρr := ⟨le_trans (by exact_mod_cast r₀) hr.1,hr.2.trans (by exact_mod_cast r₁)⟩
  have lb : seedLeft.Contains ρl := ⟨le_trans (by exact_mod_cast l₀) hl.1,hl.2.trans (by exact_mod_cast l₁)⟩
  have er := physical_seed_envelope true ha rb dr r low high
  have el := physical_seed_envelope false ha lb dl l low high
  have cap : ((R*N/C : ℚ):ℝ) ≤ s.errorBound := by exact_mod_cast budget
  simpa only [halfSign,↓reduceIte,Bool.false_eq_true,sub_sub_cancel] using gap _ _ er.1 (er.2.trans cap) el.1 (el.2.trans cap)

set_option maxRecDepth 10000 in
theorem binary_endpoint_margins {W br bl : ℝ} (low : 2^100 ≤ W) (high : W ≤ ((D*N^14 : ℚ):ℝ)) :
    (HalfFlight (seedField parameterBox.lo) 1 W br →
     HalfFlight (seedField parameterBox.lo) (-1) W bl → (137/10^60:ℝ) < br-bl) ∧
    (HalfFlight (seedField parameterBox.hi) 1 W br →
     HalfFlight (seedField parameterBox.hi) (-1) W bl → br-bl < -(128/10^60:ℝ)) := by
  constructor
  · intro r l
    have h := physical_control_gap (s := controls[0]) (List.getElem_mem ..) (by decide +kernel) r l low high
    change (((137/10^60:ℚ):ℝ)) < br-bl at h
    push_cast at h
    exact h
  · intro r l
    have h := physical_control_gap (s := controls[1]) (List.getElem_mem ..) (by decide +kernel) r l low high
    change br-bl < -(((128/10^60:ℚ):ℝ)) at h
    push_cast at h
    exact h

end SparseLienard.Portrait26
