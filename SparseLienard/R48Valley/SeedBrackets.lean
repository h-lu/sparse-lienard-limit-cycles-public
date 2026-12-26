module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.BalancedSeed
public import SparseLienard.TrinomialPositiveTail

public section

/-! Lemma 3.1 in physical coordinates. Both closed ordinary brackets
remain disjoint throughout one compact coefficient interval about the
unique balance. The incoming signs use precisely its balanced polynomial. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Filter Set
open scoped Topology
attribute [local irreducible] field balanceCoefficient ordinaryLimit incomingHit lowerHit

theorem balanced_seed_brackets : ∀ᶠ m : ℕ in atTop, Odd m →
    ∃ b>0, let B := trinomialBase m b
           let F := fun q => B+C q*X^m
           let lam := balanceCoefficient B 1 m
           (∀ q, ordinaryGap (F q) 1=0 ↔ q=lam) ∧
           (∃ x>0, ∃ p>x, ∃ q>p, ∃ z>q, OrdinaryCoefficientBracket F lam ![x,p,q,z] ![1,-1,-1,1]) ∧
             ∃ k₁<0, SignedIncomingHits (F lam) k₁ (-1) ∧ ∃ k₂<k₁, SignedIncomingHits (F lam) k₂ 1 := by
  filter_upwards [balanced_seed_tests,eventually_ge_atTop 2] with m seed hm
  intro odd
  obtain ⟨b,bp,root,⟨x,xp,y,xy,small,middle⟩,incoming⟩ := seed odd
  let B := trinomialBase m b
  let F := fun q => B+C q*X^m
  let lam := balanceCoefficient B 1 m
  have balance : ordinaryLimit (F lam) 1 1=ordinaryLimit (F lam) 1 (-1) := sub_eq_zero.mp root
  obtain ⟨K,tails⟩ := trinomialBase_tails hm odd b
  have power : (2:ℝ)<((2*m:ℕ):ℝ) := by exact_mod_cast (show 2<2*m by omega)
  have sub : (m:ℝ)<((2*m:ℕ):ℝ) := by exact_mod_cast (show m<2*m by omega)
  have unique := (unique_ordinary_balance (trinomialBase_double hm b) zero_lt_one (by norm_num : (0:ℝ)<1/2) power hm sub odd
    (by simpa using tails 1 (.inl rfl)) (by simpa using tails (-1) (.inr rfl))).2.2.2.1
  have neg : lam<0 := by
    simpa [lam,B,trinomialBase] using trinomial_balance_negative hm odd (a := 1) zero_lt_one bp zero_lt_one
  obtain ⟨A,late,yA⟩ := ((trinomial_late_ordinary hm odd bp lam root).and ((tendsto_pow_atTop (α := ℝ) (show 2*m≠0 by omega)).eventually_gt_atTop y)).exists
  let z := A^(2*m)
  let M := monomial_preparation_profile hm odd
  let prepare := preparedPolynomial (X^(2*m)) (X^(2*m-1)) m 1 b
  have ident : prepare=F := funext (monomial_preparation_eq m zero_lt_one b)
  have all := prepared_all_flights M.seed_min M.even_low M.odd_low M.coefficient M.positive M.degree M.even_eval M.odd_eval zero_lt_one b lam
  change X^2∣prepare lam ∧ ∀ t>0, ∀ σ : ℝ, σ=1 ∨ σ= -1 → Nonempty (HalfFlight (field (prepare lam) 1) σ t (lowerHit (field (prepare lam) 1) σ t)) at all
  rw [ident] at all
  have p0 := ((double_zero_iff _).mp all.1).1
  obtain ⟨l,r,⟨L⟩,⟨R⟩,sgn⟩ := middle
  have lc := (analytic_lowerHit p0 (by norm_num : (-1:ℝ)≠0) L).continuousAt
  have rc := (analytic_lowerHit p0 one_ne_zero R).continuousAt
  rw [← lowerHit_eq L,← lowerHit_eq R] at sgn
  have around : ∀ᶠ t : ℝ in 𝓝 y, SignedOrdinaryHits (F lam) t (-1) := by
    filter_upwards [((lc.sub rc).const_mul (-1:ℝ)).tendsto.eventually_const_lt sgn,eventually_gt_nhds (xp.trans xy)] with t sign tp
    exact ⟨_,_,all.2 t tp _ (.inr rfl),all.2 t tp _ (.inl rfl),sign⟩
  obtain ⟨p,⟨left,xp'⟩,py⟩ := (((around.and (eventually_gt_nhds xy)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio y))).exists
  obtain ⟨q,⟨right,qz⟩,yq⟩ := (((around.and (eventually_lt_nhds yA)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi y))).exists
  have pos (i : Fin 4) : 0<(![x,p,q,z] : Fin 4 → ℝ) i := by
    fin_cases i
    exacts [xp,xp.trans xp', (xp.trans xy).trans yq,(xp.trans xy).trans yA]
  have samples (i : Fin 4) : SignedOrdinaryHits (F lam) (![x,p,q,z] i) (![1,-1,-1,1] i) := by
    fin_cases i
    exacts [small,left,right,late]
  have interval := M.ordinary_signed_interval zero_lt_one bp neg (by rw [show preparedPolynomial _ _ m 1 b=F from ident]; exact balance)
    ![x,p,q,z] ![1,-1,-1,1] pos (by rw [show preparedPolynomial _ _ m 1 b=F from ident]; exact samples)
  change OrdinaryCoefficientBracket prepare lam ![x,p,q,z] ![1,-1,-1,1] at interval
  rw [ident] at interval
  exact ⟨b,bp,unique,⟨x,xp,p,xp',q,lt_trans py yq,z,qz,interval⟩,incoming⟩

end SparseLienard.R48Valley
