module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldMovingBalance
public import SparseLienard.ShiftedIncomingTests
public import SparseLienard.IncomingMarkUniqueness

public section

/-! Strict incoming tests at balance survive as actual lower-hit
inequalities on the moving polynomial at exact M1. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Filter Polynomial
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential
set_option maxHeartbeats 900000

theorem incoming_test_at_m1 {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (deg : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1) (odd : Odd m)
    (lo hi M : ℝ) {h s sign H a l r : ℝ} (ap : 0<a) (ar : a≤r) (rr : r≤1)
    (D : DescendingCuts (crest d P.leadingCoeff) H)
    (test : ShiftedIncomingHits (P+C (balanceCoefficient P 1 m)*X^m) h s sign) :
    ∃ δ>0, ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M, ∀ x∈Ioo D.left D.right, ∀ y∈Ioo D.left D.right,
      let W := literal P d m R w
      ∀ (A : AscendingMark W 1 (R*a) (R*l) (R*r))
        (S : DescendingMark W 1 1 (R^d*H) (R*x)) (T : DescendingMark W 1 (-1) (R^d*H) (R*y)),
        ascentResidual A=0 → S.flight.path S.time 1=h → |T.flight.path T.time 1-(h+s)|<δ →
          0<sign*(S.lower-T.lower) := by
  by_contra no
  simp only [eventually_atTop] at no
  push Not at no
  let δ := fun n : ℕ => (1:ℝ)/((n:ℝ)+1)
  have dp (n : ℕ) : 0<δ n := by dsimp [δ]; positivity
  choose R high w hw x hx y hy A S T m1 hit near bad using fun n : ℕ => no (δ n) (dp n) (n:ℝ)
  obtain ⟨q,_,φ,mono,conv⟩ := (isCompact_Icc (a := lo) (b := hi)).tendsto_subseq
    (x := fun n => (w n).1) (fun n => (hw n).1)
  have large := (tendsto_atTop_mono high tendsto_natCast_atTop_atTop).comp mono.tendsto_atTop
  have boxed : ∀ᶠ n : ℕ in atTop, w (φ n)∈controlBox lo hi M := .of_forall fun n => hw _
  have equal := inner_limit_of_m1 dvd deg cp ed mm md odd large boxed conv ap ar rr (fun n => A (φ n)) (.of_forall fun n => m1 _)
  let Q := P+C q*X^m
  have limit₁ := descending_lower_tendsto dvd deg cp ed mm md large boxed conv (.inl rfl) D
    (.of_forall fun n => hx (φ n)) (fun n => S (φ n)) (tendsto_const_nhds.congr (fun n => (hit (φ n)).symm))
  have tol : Tendsto (fun n => δ (φ n)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp mono.tendsto_atTop
  have leftHeight : Tendsto (fun n => (T (φ n)).flight.path (T (φ n)).time 1) atTop (𝓝 (h+s)) := by
    apply Metric.tendsto_nhds.mpr
    intro η ep
    filter_upwards [tol.eventually_lt_const ep] with n small
    rw [Real.dist_eq]; exact (near (φ n)).trans small
  have limit₂ := descending_lower_tendsto dvd deg cp ed mm md large boxed conv (.inr rfl) D
    (.of_forall fun n => hy (φ n)) (fun n => T (φ n)) leftHeight
  obtain ⟨v₁,v₂,mark₁,mark₂,gt⟩ := test
  rw [← equal] at mark₁ mark₂
  obtain ⟨c,pc,K,base⟩ := inner_power_tail deg cp ed (by omega : 2≤d) (by omega : m<d) q
  have div := dvd_add dvd (dvd_mul_of_dvd_right (pow_dvd_pow X mm) (C q))
  have realD : 2<(d:ℝ) := by exact_mod_cast (show 2<d by omega)
  rw [mark₁.eq_incomingHit (by norm_num) div pc realD (fun u hu => base u hu 1 (.inl rfl)),
    mark₂.eq_incomingHit (by norm_num) div pc realD (fun u hu => base u hu (-1) (.inr rfl))] at gt
  obtain ⟨n,strict⟩ := (((limit₁.sub limit₂).const_mul sign).eventually (Ioi_mem_nhds gt)).exists
  exact strict.not_ge (bad (φ n))

end SparseLienard.R48Fold
