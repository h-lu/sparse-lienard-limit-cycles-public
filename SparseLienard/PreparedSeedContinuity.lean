module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PreparedValleyTests
public import SparseLienard.MovingSeedMarks
public import SparseLienard.IncomingMarkUniqueness
public import SparseLienard.BalancedDepthTests
public import SparseLienard.OrdinaryCoefficientInterval

public section

/-! Fixed seed ordinates under the final dilation of an arbitrary finite
valley preparation, always evaluated at its actual ordinary balance. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology
attribute [local irreducible] incomingHit lowerHit field balanceCoefficient

theorem PreparationProfile.fixed_balanced_marks {E Q : ℝ[X]} {m : ℕ} (P : PreparationProfile E Q m)
    (b σ : ℝ) (side : σ=1 ∨ σ= -1) {h : ℝ} (hp : 0<h) (v : ℝ) :
    let B := C (E.coeff (2*m))*X^(2*m)+C (b*Q.coeff (2*m-1))*X^(2*m-1)
    let Z := B+C (balanceCoefficient B 1 m)*X^m
    let W := fun T => preparedPolynomial E Q m T b (preparedBalance E Q m T b)
    (∀ᶠ T : ℝ in atTop, Nonempty (HalfFlight (field (W T) 1) σ h (lowerHit (field (W T) 1) σ h)) ∧
      PhysicalIncomingMark (W T) σ v (incomingHit (W T) 1 σ v)) ∧
    Tendsto (fun T => lowerHit (field (W T) 1) σ h) atTop (𝓝 (lowerHit (field Z 1) σ h)) ∧
    Tendsto (fun T => incomingHit (W T) 1 σ v) atTop (𝓝 (incomingHit Z 1 σ v)) := by
  let F := preparedFieldFamily E Q m b
  let S := fun T : ℝ => max 1 T
  have sp T : 0<S T := zero_lt_one.trans_le (le_max_left ..)
  have same : ∀ᶠ T : ℝ in atTop, S T=T := (eventually_ge_atTop (1:ℝ)).mono fun _ ht => max_eq_right ht
  have ul : Tendsto (fun T => (S T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.congr' (same.mono fun _ eq => congrArg Inv.inv eq.symm)
  have atT (T : ℝ) : specialize F (S T)⁻¹=preparedPolynomial E Q m (S T) b 0 := by
    simpa only [map_zero,zero_mul,add_zero] using preparedFieldFamily_at P.even_low P.odd_low (sp T) b 0
  have base := preparedFieldFamily_zero P.even_low P.odd_low b
  have hm := P.seed_min
  have dbl (T : ℝ) : X^2∣specialize F (S T)⁻¹ := by
    rw [atT,preparedPolynomial,map_zero,zero_mul,add_zero]
    exact dvd_add (rescaled_double_zero P.double_zero.1 ..) (rescaled_double_zero P.double_zero.2 ..)
  have axis : X^2∣specialize F 0 := by
    rw [show specialize F 0=_ from base]
    exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _) (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)
  obtain ⟨c,cp,K,_,tail⟩ := prepared_common_power_tail hm P.even_low P.odd_low P.coefficient P.positive
    P.degree P.even_eval P.odd_eval b
  have marks := balanced_physical_marks F ul cp (by omega : 2<2*m) hm (by omega) P.seed_odd axis dbl
    (fun σ side T x hx => by rw [atT]; exact tail (S T) (sp T) σ side x hx) side hp v
  let W := fun T => preparedPolynomial E Q m T b (preparedBalance E Q m T b)
  have eqT (T : ℝ) : specialize F (S T)⁻¹+C (balanceCoefficient (specialize F (S T)⁻¹) 1 m)*X^m=W (S T) := by
    rw [atT]; simp [W,preparedBalance,preparedPolynomial]
  obtain ⟨_,_,actual,lo,hi⟩ := marks
  simp only [eqT,show specialize F 0=_ from base] at actual lo hi
  refine ⟨?_,lo.congr' (same.mono fun _ e => by rw [e]),hi.congr' (same.mono fun _ e => by rw [e])⟩
  filter_upwards [same,actual] with T e hit
  simpa only [e,W] using hit

/-- A strict incoming seed comparison persists at its original finite
ordinate. The two witnesses at every large scale are actual time rays. -/
theorem PreparationProfile.fixed_incoming_sign {E Q : ℝ[X]} {m : ℕ} (P : PreparationProfile E Q m)
    {b v s : ℝ} (unitE : E.coeff (2*m)=1) (unitQ : Q.coeff (2*m-1)=1)
    (seed : let B : ℝ[X] := X^(2*m)+C b*X^(2*m-1)
            SignedIncomingHits (B+C (balanceCoefficient B 1 m)*X^m) v s) :
    ∀ᶠ T : ℝ in atTop, SignedIncomingHits (preparedPolynomial E Q m T b (preparedBalance E Q m T b)) v s := by
  let B : ℝ[X] := X^(2*m)+C b*X^(2*m-1)
  let Z := B+C (balanceCoefficient B 1 m)*X^m
  have hm := P.seed_min
  have dp : (2:ℝ)<((2*m:ℕ):ℝ) := by exact_mod_cast (show 2<2*m by omega)
  have side (σ : ℝ) (orientation : σ=1 ∨ σ= -1) {w : ℝ} (mark : PhysicalIncomingMark Z σ v w) :
      w=incomingHit Z 1 σ v := by
    have un : σ*σ=1 := by rcases orientation with rfl|rfl <;> norm_num
    have even := even_two_mul m
    have tail0 (x : ℝ) (_ : 1≤x) : (1:ℝ)*x^((2*m:ℕ):ℝ)≤(X^(2*m) : ℝ[X]).eval (σ*x) := by
      rw [Real.rpow_natCast]
      rcases orientation with rfl|rfl <;> simp [even.neg_pow]
    have cp : (0:ℝ)<1/2 := by norm_num
    obtain ⟨R,hR⟩ := power_tail_add_monomial (m := 2*m-1) un zero_lt_one
      (show ((2*m-1:ℕ):ℝ)<((2*m:ℕ):ℝ) by exact_mod_cast (show 2*m-1<2*m by omega)) tail0 |b|
    obtain ⟨K,grow⟩ := power_tail_add_monomial (P := B) un cp
      (show (m:ℝ)<((2*m:ℕ):ℝ) by exact_mod_cast (show m<2*m by omega)) (fun x hx => hR x hx b le_rfl) |balanceCoefficient B 1 m|
    have dvd : X^2∣Z := add_monomial_double_zero (dvd_add (pow_dvd_pow X (by omega)) (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)) hm _
    exact mark.eq_incomingHit un dvd (half_pos cp) dp (fun x hx => grow x hx _ le_rfl)
  obtain ⟨r,l,R,L,gt⟩ := seed
  rw [side 1 (.inl rfl) R,side (-1) (.inr rfl) L] at gt
  have plus := P.fixed_balanced_marks b 1 (.inl rfl) zero_lt_one v
  have minus := P.fixed_balanced_marks b (-1) (.inr rfl) zero_lt_one v
  simp only [unitE,unitQ,map_one,one_mul,mul_one] at plus minus
  filter_upwards [plus.1,minus.1,((plus.2.2.sub minus.2.2).const_mul s).eventually_const_lt gt] with T pos neg test
  exact ⟨_,_,pos.2,neg.2,test⟩

theorem PreparationProfile.fixed_ordinary_sign {E Q : ℝ[X]} {m : ℕ} (P : PreparationProfile E Q m)
    {b h s : ℝ} (unitE : E.coeff (2*m)=1) (unitQ : Q.coeff (2*m-1)=1)
    (seed : let B : ℝ[X] := X^(2*m)+C b*X^(2*m-1)
            SignedOrdinaryHits (B+C (balanceCoefficient B 1 m)*X^m) h s) :
    ∀ᶠ T : ℝ in atTop, SignedOrdinaryHits (preparedPolynomial E Q m T b (preparedBalance E Q m T b)) h s := by
  obtain ⟨_,_,⟨L⟩,⟨R⟩,gt⟩ := seed
  have plus := P.fixed_balanced_marks b 1 (.inl rfl) R.upper_pos 0
  have minus := P.fixed_balanced_marks b (-1) (.inr rfl) L.upper_pos 0
  simp only [unitE,unitQ,map_one,one_mul,mul_one] at plus minus
  rw [← lowerHit_eq L,← lowerHit_eq R] at gt
  filter_upwards [plus.1,minus.1,((minus.2.1.sub plus.2.1).const_mul s).eventually_const_lt gt] with T pos neg test
  exact ⟨_,_,neg.1,pos.1,test⟩

end SparseLienard
