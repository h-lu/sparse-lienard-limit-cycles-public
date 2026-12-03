import SparseLienard.Portrait26.Reference
import SparseLienard.ProfileOrder

noncomputable section
namespace SparseLienard.Portrait26
open Set Hilbert16Target

def balancedReference (α : ℝ) : Prop :=
  ∃ b, Nonempty (HalfFlight (seedField α) 1 ((D*N^14:ℚ):ℝ) b) ∧
    Nonempty (HalfFlight (seedField α) (-1) ((D*N^14:ℚ):ℝ) b)

theorem seed_parameter_difference (a c x : ℝ) :
    (profile 1 true c).eval x-(profile 1 true a).eval x = -(c-a)*x^7 := by
  simp only [seed_profile,literal_profile,Rat.cast_one,one_mul]
  have hn : (N:ℝ) ≠ 0 := by norm_num [N]
  field_simp
  ring

theorem seed_canonical_flight {α W σ : ℝ} (ha : parameterBox.Contains α) (pos : 0 < W)
    (high : W ≤ ((D*N^14:ℚ):ℝ)) (side : σ ∈ ({(1:ℝ),-1}:Set ℝ)) :
    Nonempty (HalfFlight (seedField α) σ W (lowerHit (seedField α) σ W)) := by
  obtain ⟨b,⟨H⟩⟩ := seed_halfFlight ha pos high side
  rw [lowerHit_eq H]; exact ⟨H⟩

/-- Both seed profiles have the same strictly positive degree-26 leading
coefficient even when the seventh-power coefficient is arbitrary. -/
theorem seed_coercive (a : ℝ) (right : Bool) :
    Filter.Tendsto (fun x => (profile 1 true a).eval ((halfSign right:ℝ)*x)) Filter.atTop Filter.atTop := by
  let p := profile (halfSign right) true a
  have lead : 0 < p.coeff 26 := by
    norm_num [p,profile,terms,Certificate.Terms.polynomial,input,N]
  have top : p.natDegree ≤ 26 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have ne (j : ℕ) (hj : j ≤ 26) : j ≠ k := (hj.trans_lt hk).ne
    simp [p,profile,terms,Certificate.Terms.polynomial,ne _ (by decide : 7 ≤ 26),
      ne _ (by decide : 13 ≤ 26),ne _ (by decide : 14 ≤ 26),ne _ (by decide : 15 ≤ 26),
      ne _ (by decide : 24 ≤ 26),ne _ (by decide : 25 ≤ 26),ne _ (by decide : 26 ≤ 26)]
  have degree : p.natDegree = 26 := le_antisymm top (Polynomial.le_natDegree_of_ne_zero lead.ne')
  have coeff : 0 ≤ p.leadingCoeff := by change 0 ≤ p.coeff p.natDegree; rw [degree]; exact lead.le
  have grow := p.tendsto_atTop_of_leadingCoeff_nonneg
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [degree]; decide)) coeff
  simpa only [reflected_value,quantity,p] using grow

theorem seed_all_flights (a : ℝ) {W σ : ℝ} (pos : 0 < W) (side : σ ∈ ({(1:ℝ),-1}:Set ℝ)) :
    Nonempty (HalfFlight (seedField a) σ W (lowerHit (seedField a) σ W)) := by
  have go (right : Bool) := halfFlight_of_coercive (seed_divisible a) (by norm_num [C] : 0 < 1/(C:ℝ)^2)
    (by cases right <;> norm_num [halfSign] : (halfSign right:ℝ)*(halfSign right:ℝ)=1) pos
    (seed_coercive a right)
  have ex : ∃ b, Nonempty (HalfFlight (seedField a) σ W b) := by
    rcases side with e|e
    · subst σ; exact go true
    · change σ = -1 at e; subst σ; exact go false
  obtain ⟨b,⟨H⟩⟩ := ex
  rw [lowerHit_eq H]; exact ⟨H⟩

/-- Increasing the one coefficient decreases every right lower hit and
increases every reflected left lower hit at the same finite launch. -/
theorem seed_parameter_order {a c W : ℝ} (ac : a < c) (pos : 0 < W) :
    lowerHit (seedField c) 1 W < lowerHit (seedField a) 1 W ∧
      lowerHit (seedField a) (-1) W < lowerHit (seedField c) (-1) W := by
  have he : 0 < 1/(C:ℝ)^2 := by norm_num [C]
  constructor
  · let H := (seed_all_flights c pos (σ := 1) (by simp)).some
    let G := (seed_all_flights a pos (σ := 1) (by simp)).some
    apply H.lower_lt_of_profile G he (by norm_num) (by norm_num) (seed_divisible a)
    intro t ht
    have r := H.side t ht
    simp only [one_mul] at r ⊢
    have eq := seed_parameter_difference a c (H.path t 0)
    linarith [mul_pos (sub_pos.mpr ac) (pow_pos r 7)]
  · let H := (seed_all_flights a pos (σ := -1) (by simp)).some
    let G := (seed_all_flights c pos (σ := -1) (by simp)).some
    apply H.lower_lt_of_profile G he (by norm_num) (by norm_num) (seed_divisible c)
    intro t ht
    have r := H.side t ht
    simp only [neg_one_mul,neg_neg] at r ⊢
    have eq := seed_parameter_difference a c (H.path t 0)
    have p := mul_pos (sub_pos.mpr ac) (pow_pos r 7)
    simp only [neg_pow,Odd.neg_one_pow (by decide : Odd 7),neg_one_mul] at p
    linarith

theorem seed_gap_strictAnti {W : ℝ} (pos : 0 < W) :
    StrictAnti (fun a => lowerHit (seedField a) 1 W-lowerHit (seedField a) (-1) W) := by
  intro a c lt
  obtain ⟨r,l⟩ := seed_parameter_order lt pos
  exact sub_lt_sub r l

/-- The paper's exact balance is attained by a unique coefficient in the
full closed dyadic interval; the attaining point lies in its interior. -/
theorem reference_balance_unique :
    ∃ α ∈ Ioo (parameterBox.lo:ℝ) (parameterBox.hi:ℝ), balancedReference α ∧
      ∀ a, parameterBox.Contains a → balancedReference a → a = α := by
  obtain ⟨α,hα,b,r,l,_⟩ := reference_balance
  refine ⟨α,hα,⟨b,r,l⟩,?_⟩
  intro a ha bal
  obtain ⟨z,⟨A⟩,⟨B⟩⟩ := bal
  apply (seed_gap_strictAnti (W := ((D*N^14:ℚ):ℝ)) (by norm_num [D,N])).injective
  simp only [lowerHit_eq A,lowerHit_eq B,lowerHit_eq r.some,lowerHit_eq l.some,sub_self]

end SparseLienard.Portrait26
