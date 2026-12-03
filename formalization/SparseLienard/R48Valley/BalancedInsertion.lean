import SparseLienard.MovingSeedMarks
import SparseLienard.R48Valley.OldPhysicalLimits

/-! Retuning the odd coefficient to its exact balance after a genuine
four-power insertion preserves old physical ordinates and strict brackets. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Filter
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 900000
attribute [local irreducible] boundedFieldFamily lowerHit incomingHit ordinaryLimit ordinaryGap balanceCoefficient PhysicalIncomingMark field specialize

theorem balanced_insertion_marks {P Q R : ℝ[X]} {n m : ℕ} (hn : 0<n)
    (de : P.natDegree<e n+2) (dq : Q.natDegree<e n+1) (dr : R.natDegree<e n+2)
    (pd : X^2∣P) (qd : X^2∣Q) (rd : X^2∣R) (hm : 2 ≤ m) (sub : m<e n+2) (odd : Odd m)
    {α : ℝ} (ap : 0<α) (β t : ℝ) {h σ : ℝ} (side : σ=1 ∨ σ= -1) (hp : 0<h) (v : ℝ) :
    let F := boundedFieldFamily P Q R α β t n 0
    let W := fun u => specialize F u+C (balanceCoefficient (specialize F u) 1 m)*X^m
    ordinaryGap (W 0) 1=0 ∧ (∀ᶠ S : ℝ in atTop, ordinaryGap (W S⁻¹) 1=0 ∧
      Nonempty (HalfFlight (field (W S⁻¹) 1) σ h (lowerHit (field (W S⁻¹) 1) σ h)) ∧
      PhysicalIncomingMark (W S⁻¹) σ v (incomingHit (W S⁻¹) 1 σ v)) ∧
    Tendsto (fun S : ℝ => lowerHit (field (W S⁻¹) 1) σ h) atTop (𝓝 (lowerHit (field (W 0) 1) σ h)) ∧
    Tendsto (fun S : ℝ => incomingHit (W S⁻¹) 1 σ v) atTop (𝓝 (incomingHit (W 0) 1 σ v)) := by
  let F := boundedFieldFamily P Q R α β t n 0
  obtain ⟨cr,rp,Kr,_,right⟩ := inserted_field_power_tail hn de dq dr ap β t (Or.inl rfl)
  obtain ⟨cl,lp,Kl,_,left⟩ := inserted_field_power_tail hn de dq dr ap β t (Or.inr rfl)
  let s := fun S : ℝ => max 1 S
  have sp (S : ℝ) : 0<s S := zero_lt_one.trans_le (le_max_left ..)
  have same : ∀ᶠ S in atTop, s S=S := (eventually_ge_atTop (1:ℝ)).mono fun _ le => max_eq_right le
  have ul := tendsto_inv_atTop_zero.congr' (same.mono fun S eq => congrArg Inv.inv eq.symm)
  let K := max 1 (max Kr Kl)
  have tail (q : ℝ) (qs : q=1 ∨ q= -1) (S x : ℝ) (kx : K≤x) :
      min cl cr*x^(e n+2)≤(specialize F (s S)⁻¹).eval (q*x) := by
    have xp := zero_le_one.trans ((le_max_left ..).trans kx)
    dsimp only [F]
    rw [boundedFieldFamily_at]
    rcases qs with rfl|rfl
    · exact (mul_le_mul_of_nonneg_right (min_le_right ..) (pow_nonneg xp _)).trans
        (right x ((le_max_left Kr Kl).trans ((le_max_right ..).trans kx)) _ (sp S))
    · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (pow_nonneg xp _)).trans
        (left x ((le_max_right Kr Kl).trans ((le_max_right ..).trans kx)) _ (sp S))
  obtain ⟨old,balanced,marks,finite,inc⟩ := balanced_physical_marks (m := m) F ul (lt_min lp rp)
    (show 2<e n+2 by dsimp [e]; omega) hm sub odd (boundedField_double_zero pd qd rd α β t hn 0)
    (fun S => boundedField_double_zero pd qd rd α β t hn _) tail side hp v
  refine ⟨old,?_,finite.congr' ?_,inc.congr' ?_⟩
  · filter_upwards [same,marks] with S eq mark
    exact eq ▸ And.intro (balanced S) mark
  · exact same.mono fun S eq => by dsimp only; rw [eq]
  · exact same.mono fun S eq => by dsimp only; rw [eq]

/-- Each strict test at the old balanced field has the same raw sign at
the new balanced field. A single insertion scale serves the two entire
finite lists, with actual first flights and prescribed-height rays. -/
theorem balanced_old_signs_after_insertion {ι : Type*} [Finite ι] {P Q R : ℝ[X]} {n m : ℕ} (hn : 0<n)
    (de : P.natDegree<e n+2) (dq : Q.natDegree<e n+1) (dr : R.natDegree<e n+2)
    (pd : X^2∣P) (qd : X^2∣Q) (rd : X^2∣R) (hm : 2 ≤ m) (sub : m<e n+2) (odd : Odd m)
    {α : ℝ} (ap : 0<α) (β t : ℝ) (h v so si : ι → ℝ) (hp : ∀ i, 0<h i) :
    let F := boundedFieldFamily P Q R α β t n 0
    let W := fun u => specialize F u+C (balanceCoefficient (specialize F u) 1 m)*X^m
    let O := fun u σ i => lowerHit (field (W u) 1) σ (h i)
    let I := fun u σ i => incomingHit (W u) 1 σ (v i)
    (∀ i, 0<so i*(O 0 (-1) i-O 0 1 i) ∧ 0<si i*(I 0 1 i-I 0 (-1) i)) →
      ∀ᶠ S : ℝ in atTop, ordinaryGap (W S⁻¹) 1=0 ∧ ∀ i,
        (∀ σ, σ=1 ∨ σ= -1 → Nonempty (HalfFlight (field (W S⁻¹) 1) σ (h i) (O S⁻¹ σ i)) ∧
          PhysicalIncomingMark (W S⁻¹) σ (v i) (I S⁻¹ σ i)) ∧
        0<so i*(O S⁻¹ (-1) i-O S⁻¹ 1 i) ∧ 0<si i*(I S⁻¹ 1 i-I S⁻¹ (-1) i) := by
  dsimp only
  intro old
  have balance := (balanced_insertion_marks hn de dq dr pd qd rd hm sub odd ap β t (.inl rfl) zero_lt_one 0).2.1
  apply (balance.mono fun _ b => b.1).and
  apply eventually_all.mpr
  intro i
  obtain ⟨_,right,ro,ri⟩ := balanced_insertion_marks hn de dq dr pd qd rd hm sub odd ap β t (.inl rfl) (hp i) (v i)
  obtain ⟨_,left,lo,li⟩ := balanced_insertion_marks hn de dq dr pd qd rd hm sub odd ap β t (.inr rfl) (hp i) (v i)
  filter_upwards [right,left,((lo.sub ro).const_mul (so i)).eventually_const_lt (old i).1,
    ((ri.sub li).const_mul (si i)).eventually_const_lt (old i).2] with S R L o a
  exact ⟨fun σ q => q.elim (fun eq => eq ▸ R.2) (fun eq => eq ▸ L.2),o,a⟩

end SparseLienard.R48Valley
