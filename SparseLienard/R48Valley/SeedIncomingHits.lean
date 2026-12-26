module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.TrinomialProfiles
public import SparseLienard.MovingIncomingMass
public import SparseLienard.TrinomialDeepHit
public import SparseLienard.PreparedIncomingRate

public section

/-! Both compact incoming tests in the very same exactly balanced monic
trinomial, before the separated-valley preparation. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology
attribute [local irreducible] balanceCoefficient ordinaryLimit incomingHit

/-- At every sufficiently small strength, the physical hit at the
fixed near-bottom terminal level has the required orientation. -/
theorem seed_near_incoming {m : ℕ} (hm : 2 ≤ m) (odd : Odd m) {b a v k : ℝ} (vp : 0<v)
    (eq : (seedProfile m b a 1).eval 1=(seedProfile m b a (-1)).eval v)
    (neg : (seedProfile m b a 1).eval 1<0)
    (leastP : ∀ r≥(0:ℝ), r≠1 → (seedProfile m b a 1).eval 1<(seedProfile m b a 1).eval r)
    (leastQ : ∀ r≥(0:ℝ), r≠v → (seedProfile m b a (-1)).eval v<(seedProfile m b a (-1)).eval r)
    (km : k<(seedProfile m b a 1).eval 1)
    (mass : radialMass (seedProfile m b a (-1)).eval k<radialMass (seedProfile m b a 1).eval k) :
    let P := trinomialBase m b
    let z := fun ε => balanceCoefficient P ε m
    Tendsto z (𝓝[>] 0) (𝓝 (-a)) ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let W := P+C (z ε)*X^m
      ordinaryGap W ε=0 ∧ incomingHit W ε 1 k < incomingHit W ε (-1) k := by
  let B := trinomialBase m b
  let z := fun ε => balanceCoefficient B ε m
  let μ := (seedProfile m b a 1).eval 1
  let Q := B+C (-a)*X^m
  have same := seed_radial_eval hm odd b a
  have plus (r : ℝ) : Q.eval r=(seedProfile m b a 1).eval r := by simpa [Q,B] using same 1 r (.inl rfl)
  have minus (r : ℝ) : Q.eval (-r)=(seedProfile m b a (-1)).eval r := by simpa [Q,B] using same (-1) r (.inr rfl)
  have lower (r : ℝ) : μ≤Q.eval r := by
    rcases le_or_gt 0 r with rp|rn
    · rw [plus]; by_cases h : r=1
      · subst r; exact le_rfl
      · exact (leastP r rp h).le
    · rw [← neg_neg r,minus,show μ=(seedProfile m b a (-1)).eval v from eq]
      by_cases h : -r=v
      · rw [h]
      · exact (leastQ _ (neg_pos.mpr rn).le h).le
  have dvd := trinomialBase_double hm b
  obtain ⟨R,tail⟩ := trinomialBase_tails hm odd b
  have sub : (m:ℝ)<((2*m:ℕ):ℝ) := by exact_mod_cast (show m<2*m by omega)
  have dp : (2:ℝ)<((2*m:ℕ):ℝ) := by exact_mod_cast (show 2<2*m by omega)
  have cp : (0:ℝ)<1/2 := by norm_num
  have lim := balance_tendsto_equal_minima dvd hm odd sub cp dp tail zero_lt_one vp neg.le
    (plus 1) ((minus v).trans eq.symm) lower
  refine ⟨lim,?_⟩
  have action (σ : ℝ) (side : σ=1 ∨ σ= -1) :
      Tendsto (fun ε => (k-incomingHit (B+C (z ε)*X^m) ε σ k)/ε) (𝓝[>] 0)
        (𝓝 (radialMass (seedProfile m b a σ).eval k)) := by
    have un : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
    have h := incomingHit_monomial_mass dvd hm sub un cp dp (tail σ side) (km.trans neg).le km
      (fun r _ => lower (σ*r)) lim (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin
    have shapes : (fun r => Q.eval (σ*r))=(seedProfile m b a σ).eval := funext fun r => same σ r side
    rw [← shapes]
    exact h
  filter_upwards [(action (-1) (.inr rfl)).eventually_lt (action 1 (.inl rfl)) mass,self_mem_nhdsWithin] with ε comp ep
  have root := unique_ordinary_balance dvd ep cp dp hm sub odd (by simpa using tail 1 (.inl rfl)) (by simpa using tail (-1) (.inr rfl))
  exact ⟨root.2.2.1,by linarith only [(div_lt_div_iff_of_pos_right ep).mp comp]⟩

/-- Exact rescaling to the monic classical primitive. Both incoming hits
and the ordinary balance transform on their physical clocks. -/
theorem monic_seed_dilation {m : ℕ} (hm : 2 ≤ m) (odd : Odd m) (b k : ℝ) {A : ℝ} (ap : 0<A) :
    let V := A^(2*m)
    let ε := (A/V)^2
    let B := trinomialBase m b
    let W := B+C (balanceCoefficient B ε m)*X^m
    let P := trinomialBase m (A*b)
    let Z := P+C (balanceCoefficient P 1 m)*X^m
    rescaled W A V=Z ∧ ordinaryGap Z 1=0 ∧
      ∀ σ : ℝ, σ=1 ∨ σ= -1 → PhysicalIncomingMark Z σ (V*k) (V*incomingHit W ε σ k) := by
  let V := A^(2*m)
  let ε := (A/V)^2
  let B := trinomialBase m b
  let lam := balanceCoefficient B ε m
  let W := B+C lam*X^m
  let P := trinomialBase m (A*b)
  have vp : 0<V := pow_pos ap _
  have ep : 0<ε := sq_pos_of_pos (div_pos ap vp)
  have dbl := trinomialBase_double hm b
  have dvd := add_monomial_double_zero dbl hm lam
  obtain ⟨R,tails⟩ := trinomialBase_tails hm odd b
  obtain ⟨R',tails'⟩ := trinomialBase_tails hm odd (A*b)
  have sub : (m:ℝ)<((2*m:ℕ):ℝ) := by exact_mod_cast (show m<2*m by omega)
  have dp : (2:ℝ)<((2*m:ℕ):ℝ) := by exact_mod_cast (show 2<2*m by omega)
  have cp : (0:ℝ)<1/2 := by norm_num
  have root := (unique_ordinary_balance dbl ep cp dp hm sub odd (by simpa using tails 1 (.inl rfl)) (by simpa using tails (-1) (.inr rfl))).2.2.1
  have grow (σ : ℝ) (side : σ=1 ∨ σ= -1) : ∃ S : ℝ, ∀ r≥S, (1/2:ℝ)/2*r^((2*m:ℕ):ℝ)≤W.eval (σ*r) := by
    have un : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
    obtain ⟨S,all⟩ := power_tail_add_monomial un cp sub (tails σ side) |lam|
    exact ⟨S,fun r hr => all r hr lam le_rfl⟩
  have strength : ε*(V/A)^2=1 := by dsimp [ε]; field_simp
  have ord (σ : ℝ) (side : σ=1 ∨ σ= -1) :
      ordinaryLimit (rescaled W A V) 1 σ=V*ordinaryLimit W ε σ := by
    have un : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
    obtain ⟨S,tail⟩ := grow σ side
    simpa only [strength] using ordinaryLimit_rescale dvd ep un (half_pos cp) dp.le tail ap vp
  have monic : rescaled W A V=P+C (lam*V/A^m)*X^m := by
    apply Polynomial.funext; intro x
    simp only [W,B,P,trinomialBase,eval_rescaled,eval_add,eval_C_mul,eval_pow,eval_X,div_pow]
    have pred : A^(2*m-1)*A=V := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    dsimp only [V] at *
    field_simp
    linear_combination -b*x^(2*m-1)*A^m*pred
  have zero : ordinaryGap (rescaled W A V) 1=0 := by
    change ordinaryLimit _ 1 1-ordinaryLimit _ 1 (-1)=0
    rw [ord 1 (.inl rfl),ord (-1) (.inr rfl),← mul_sub,show ordinaryLimit W ε 1-ordinaryLimit W ε (-1)=0 from root,mul_zero]
  have unique := (unique_ordinary_balance (trinomialBase_double hm (A*b)) zero_lt_one cp dp hm sub odd
    (by simpa using tails' 1 (.inl rfl)) (by simpa using tails' (-1) (.inr rfl))).2.2.2.1
  have z0 : ordinaryGap (P+C (lam*V/A^m)*X^m) 1=0 := by rw [← monic]; exact zero
  have coeff := (unique (lam*V/A^m)).mp z0
  rw [coeff] at monic
  refine ⟨monic,monic ▸ zero,fun σ side => ?_⟩
  obtain ⟨S,tail⟩ := grow σ side
  have un : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  obtain ⟨y,Y⟩ := incoming_graph_exists dvd ep un (half_pos cp) dp tail k
  rw [← monic,Y.incomingHit_eq ep.le]
  exact Y.unit_mark_under_scaling ap vp un (half_pos cp) (by linarith only [dp]) tail

theorem balanced_seed_incoming_hits {m : ℕ} (hm : 128 ≤ m) (odd : Odd m) :
    ∃ b>0, let B := trinomialBase m b
           let W := B+C (balanceCoefficient B 1 m)*X^m
           ordinaryGap W 1=0 ∧ ∃ k₁<0, SignedIncomingHits W k₁ (-1) ∧
             ∃ k₂<k₁, SignedIncomingHits W k₂ 1 := by
  obtain ⟨b,bp,a,_,v,hv,pc,qc,eq,neg,lp,lq,hp,curv⟩ := seed_equal_minima hm
  have vp := zero_lt_one.trans hv.1
  have two : 2 ≤ m := by omega
  obtain ⟨k,km,mass⟩ := minima_negative_mass_test two vp pc qc eq neg lp lq hp curv
  have both := seed_near_incoming two odd vp eq neg lp lq km mass
  obtain ⟨A,test,ap⟩ := (((preparation_strength_tendsto two).eventually both.2).and (eventually_gt_atTop (0:ℝ))).exists
  let V := A^(2*m)
  have Vp : 0<V := pow_pos ap _
  obtain ⟨_,zero,marks⟩ := monic_seed_dilation two odd b k ap
  let z := balanceCoefficient (trinomialBase m (A*b)) 1 m
  have deep := trinomial_deep_incoming two odd (mul_pos ap bp) z
  have far : ∀ᶠ X : ℝ in atTop, V*(-k)<X^(2*m) :=
    (tendsto_pow_atTop (α := ℝ) (show 2*m≠0 by omega)).eventually_gt_atTop _
  obtain ⟨X,hit,order⟩ := (deep.and far).exists
  refine ⟨A*b,mul_pos ap bp,zero,V*k,mul_neg_of_pos_of_neg Vp (km.trans neg),?_, -(X^(2*m)),by linarith only [order],hit⟩
  exact ⟨_,_,marks 1 (.inl rfl),marks (-1) (.inr rfl),by linarith only [mul_lt_mul_of_pos_left test.2 Vp]⟩

end SparseLienard.R48Valley
