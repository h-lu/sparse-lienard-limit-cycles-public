module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.SeedOrdinaryCost
public import SparseLienard.R48Valley.SeedIncomingHits
public import SparseLienard.LocalSeedSign

public section

/-! Strict compact ordinary and incoming tests on one exactly balanced,
unit-strength polynomial of the growing trinomial family. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Filter Set
open scoped Topology
attribute [local irreducible] field balanceCoefficient ordinaryLimit incomingHit lowerHit

theorem balanced_seed_tests : ∀ᶠ m : ℕ in atTop, Odd m →
    ∃ b>0, let B := trinomialBase m b
           let W := B+C (balanceCoefficient B 1 m)*X^m
           ordinaryGap W 1=0 ∧ (∃ x>0, ∃ y>x, SignedOrdinaryHits W x 1 ∧ SignedOrdinaryHits W y (-1)) ∧
             ∃ k₁<0, SignedIncomingHits W k₁ (-1) ∧ ∃ k₂<k₁, SignedIncomingHits W k₂ 1 := by
  filter_upwards [seed_middle_action,eventually_ge_atTop 128] with m middle hm
  intro odd
  let v := seedRadius m
  let b := seedB m v
  let a := seedA m b
  let P := seedProfile m b a 1
  let Q := seedProfile m b a (-1)
  let h := seedMiddleHeight m
  let w := seedOuterRadius m
  have two : 2 ≤ m := by omega
  obtain ⟨hv,eq⟩ := seedRadius_spec (m := m) (by omega)
  obtain ⟨bp,ap,pc,qc,depth,neg,lp,lq,curv,strict⟩ := seed_equal_minima_at hm hv eq
  have vp : 0<v := zero_lt_one.trans hv.1
  obtain ⟨k,km,mass⟩ := minima_negative_mass_test two vp pc qc depth neg lp lq curv strict
  have incoming := seed_near_incoming two odd vp depth neg lp lq km mass
  obtain ⟨hp,vw,left,right,u,up,hit,action⟩ := middle
  have least {q : ℝ[X]} {s : ℝ} (minim : ∀ x≥(0:ℝ), x≠s → q.eval s<q.eval x) :
      ∀ x∈Icc 0 s, q.eval s≤q.eval x := by
    intro x hx; by_cases eq : x=s
    · rw [eq]
    · exact (minim x hx.1 eq).le
  have plus := seed_ordinary_cost two odd ap (.inl rfl) hp zero_le_one up hit (least lp) right (fun _ => seed_right_rise two bp) incoming.1
  have minus := seed_ordinary_cost two odd ap (.inr rfl) hp vp.le vw (show Q.eval w=h from rfl) (least lq) left
    (seed_left_rise two ap vp qc (depth ▸ neg)) incoming.1
  have compare := plus.eventually_lt minus action
  obtain ⟨A,⟨near,order⟩,apos⟩ := (((preparation_strength_tendsto two).eventually (incoming.2.and compare)).and (eventually_gt_atTop (0:ℝ))).exists
  let V := A^(2*m)
  let ε := (A/V)^2
  let E := trinomialBase m b
  let lam := balanceCoefficient E ε m
  let S := E+C lam*X^m
  let D := trinomialBase m (A*b)
  let W := D+C (balanceCoefficient D 1 m)*X^m
  have Vp : 0<V := pow_pos apos _
  have ep : 0<ε := sq_pos_of_pos (div_pos apos Vp)
  have un : ε*(V/A)^2=1 := by dsimp [ε]; field_simp
  obtain ⟨monic,zero,marks⟩ := monic_seed_dilation two odd b k apos
  change rescaled S A V=W at monic
  have sub : (m:ℝ)<((2*m:ℕ):ℝ) := by exact_mod_cast (show m<2*m by omega)
  have dp : (2:ℝ)<((2*m:ℕ):ℝ) := by exact_mod_cast (show 2<2*m by omega)
  obtain ⟨K,tail⟩ := trinomialBase_tails two odd b
  have dvd : X^2∣S := add_monomial_double_zero (trinomialBase_double two b) two _
  have halves (σ : ℝ) (side : σ=1 ∨ σ= -1) :
      Nonempty (HalfFlight (field S ε) σ h (lowerHit (field S ε) σ h)) ∧ ordinaryLimit S ε σ<lowerHit (field S ε) σ h := by
    have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
    obtain ⟨T,grow⟩ := power_tail_add_monomial unit (by norm_num : (0:ℝ)<1/2) sub (tail σ side) |lam|
    have facts := ordinary_return_limit dvd ep unit (by norm_num : (0:ℝ)<(1/2)/2) dp.le (fun x hx => grow x hx lam le_rfl)
    exact ⟨facts.1 h hp,facts.2.2.2 h hp⟩
  obtain ⟨⟨F⟩,positive⟩ := halves 1 (.inl rfl)
  obtain ⟨⟨G⟩,negative⟩ := halves (-1) (.inr rfl)
  change -ε*Real.log (lowerHit (field S ε) 1 h-ordinaryLimit S ε 1)< -ε*Real.log (lowerHit (field S ε) (-1) h-ordinaryLimit S ε (-1)) at order
  obtain ⟨balance,close⟩ := near
  change ordinaryLimit S ε 1-ordinaryLimit S ε (-1)=0 at balance
  have lower := (Real.log_lt_log_iff (sub_pos.mpr negative) (sub_pos.mpr positive)).mp
    ((mul_lt_mul_left_of_neg (neg_lt_zero.mpr ep)).mp order)
  have middleMark : SignedOrdinaryHits W (V*h) (-1) := by
    have f := F.rescale apos Vp
    have g := G.rescale apos Vp
    rw [un,monic] at f g
    refine ⟨_,_,⟨g⟩,⟨f⟩,?_⟩
    nlinarith only [mul_pos Vp (show 0<lowerHit (field S ε) 1 h-lowerHit (field S ε) (-1) h by linarith only [lower,balance])]
  have nearZero := balanced_trinomial_small_sign two odd (a := 1) zero_lt_one (mul_pos apos bp)
  obtain ⟨x,⟨small,xh⟩,xp⟩ := ((nearZero.and ((eventually_lt_nhds (mul_pos Vp hp)).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  have first : SignedOrdinaryHits W x 1 := by simpa [W,D,trinomialBase] using small
  have deep := trinomial_deep_incoming two odd (mul_pos apos bp) (balanceCoefficient D 1 m)
  have beyond := (tendsto_pow_atTop (α := ℝ) (show 2*m≠0 by omega)).eventually_gt_atTop (V*(-k))
  obtain ⟨X,far,below⟩ := (deep.and beyond).exists
  refine ⟨A*b,mul_pos apos bp,zero,⟨x,xp,V*h,xh,first,middleMark⟩,V*k,mul_neg_of_pos_of_neg Vp (km.trans neg),?_, -(X^(2*m)),by linarith only [below],far⟩
  refine ⟨_,_,marks 1 (.inl rfl),marks (-1) (.inr rfl),?_⟩
  change incomingHit S ε 1 k < incomingHit S ε (-1) k at close
  nlinarith only [mul_pos Vp (sub_pos.mpr close)]

end SparseLienard.R48Valley
