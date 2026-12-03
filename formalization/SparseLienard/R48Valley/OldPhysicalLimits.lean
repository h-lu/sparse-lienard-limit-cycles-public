import SparseLienard.PhysicalScaleLimits
import SparseLienard.R48Valley.InsertionPowerTail
import SparseLienard.TailCoefficient

/-! Every insertion with subleading odd degree preserves the old physical
marks and limits at fixed field strength. Both sides use the same scale;
balance is required only to convert relative comparisons to raw differences. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Filter
open scoped Topology
set_option maxRecDepth 12000

theorem boundedField_double_zero {P Q R : ℝ[X]} (pd : X^2∣P) (qd : X^2∣Q) (rd : X^2∣R)
    (α β t : ℝ) {n : ℕ} (hn : 0<n) (u : ℝ) :
    X^2∣specialize (boundedFieldFamily P Q R α β t n 0) u := by
  have ev : X^2∣specialize (oldEvenFamily P α n) u := by
    rw [oldEvenFamily,specialize_twoPowerFamily]
    exact add_monomial_double_zero (add_monomial_double_zero (add_monomial_double_zero pd (by omega) _) (by omega) _)
      (by omega) _
  have od : X^2∣specialize (oldOddFamily Q β n 0) u := by
    rw [oldOddFamily,specialize_twoPowerFamily]
    have hd : 2≤e n+1 := by dsimp [e]; omega
    exact add_monomial_double_zero (add_monomial_double_zero (add_monomial_double_zero qd (by omega) _) (by omega) _)
      (by omega) _
  simp only [boundedFieldFamily,specialize_add,specialize_mul,specialize_constant,Fin.val_zero]
  exact dvd_add (dvd_add ev (dvd_mul_of_dvd_right od _)) rd

attribute [local irreducible] boundedFieldFamily insertedEvenPoly insertedOddPoly incomingHit
set_option maxHeartbeats 950000

theorem subleading_old_physical_limits {P Q R : ℝ[X]} {n : ℕ} (hn : 0<n)
    (de : P.natDegree<e n+2) (dq : Q.natDegree<e n+1) (dr : R.natDegree<e n+2)
    (pd : X^2∣P) (qd : X^2∣Q) (rd : X^2∣R) {α : ℝ} (ap : 0<α) (β t : ℝ)
    {σ : ℝ} (side : σ=1 ∨ σ= -1) {h : ℝ} (launch : 0<h) (v : ℝ) :
    let F := boundedFieldFamily P Q R α β t n 0
    let W := fun S : ℝ => specialize F S⁻¹
    let E := specialize F 0
    PhysicalIncomingMark E σ v (incomingHit E 1 σ v) ∧
    Tendsto (fun S => ordinaryLimit (W S) 1 σ) atTop (𝓝 (ordinaryLimit E 1 σ)) ∧
    Tendsto (fun S => lowerHit (field (W S) 1) σ h) atTop (𝓝 (lowerHit (field E 1) σ h)) ∧
    Tendsto (fun S => incomingHit (W S) 1 σ v) atTop (𝓝 (incomingHit E 1 σ v)) ∧
    ∀ᶠ S in atTop, Nonempty (HalfFlight (field (W S) 1) σ h (lowerHit (field (W S) 1) σ h)) ∧
      PhysicalIncomingMark (W S) σ v (incomingHit (W S) 1 σ v) := by
  let F := boundedFieldFamily P Q R α β t n 0
  obtain ⟨c,cp,K,_,tails⟩ := inserted_field_power_tail hn de dq dr ap β t side
  let s := fun S : ℝ => max 1 S
  have sp (S : ℝ) : 0<s S := zero_lt_one.trans_le (le_max_left ..)
  have same : ∀ᶠ S in atTop, s S=S := (eventually_ge_atTop (1:ℝ)).mono fun _ lt => max_eq_right lt
  have ul : Tendsto (fun S => (s S)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.congr' (same.mono fun _ h => congrArg Inv.inv h.symm)
  let d : ℕ := e n+2
  have tail (S : ℝ) (x : ℝ) (kx : K≤x) : c*x^(d:ℝ)≤(specialize F (s S)⁻¹).eval (σ*x) := by
    simpa only [F,boundedFieldFamily_at,Real.rpow_natCast,Fin.val_zero] using tails x kx (s S) (sp S)
  have base (x : ℝ) (kx : K≤x) : c*x^(d:ℝ)≤(specialize F 0).eval (σ*x) :=
    ge_of_tendsto (specialize_limit F ul (tendsto_const_nhds (x := σ*x))) (Eventually.of_forall fun S => tail S x kx)
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have gt : 2<(d:ℝ) := by exact_mod_cast (show 2<d by dsimp [d,e]; omega)
  obtain ⟨reference,ordinary,finite,flights,marks,incoming⟩ := polynomial_family_physical_limits F (v := v) ul unit cp gt
    launch (boundedField_double_zero pd qd rd α β t hn 0) (fun S => boundedField_double_zero pd qd rd α β t hn (s S)⁻¹)
    base tail
  refine ⟨reference,ordinary.congr' ?_,finite.congr' ?_,incoming.congr' ?_,?_⟩
  · exact same.mono fun S eq => by dsimp only; rw [eq]
  · exact same.mono fun S eq => by dsimp only; rw [eq]
  · exact same.mono fun S eq => by dsimp only; rw [eq]
  · filter_upwards [same,flights] with S eq flight
    exact eq ▸ And.intro flight (marks S)

/-- All previously strict relative ordinary and incoming signs persist
simultaneously at a fixed strength. The raw positive comparisons follow at
any scale for which the two ordinary limits agree. -/
theorem finite_old_physical_signs {ι : Type*} [Finite ι] {P Q R : ℝ[X]} {n : ℕ} (hn : 0<n)
    (de : P.natDegree<e n+2) (dq : Q.natDegree<e n+1) (dr : R.natDegree<e n+2)
    (pd : X^2∣P) (qd : X^2∣Q) (rd : X^2∣R) {α : ℝ} (ap : 0<α) (β t : ℝ)
    (h v signO signI : ι → ℝ) (hp : ∀ i, 0<h i) :
    let F := boundedFieldFamily P Q R α β t n 0
    let E := specialize F 0
    let O := fun (W : ℝ[X]) σ i => lowerHit (field W 1) σ (h i)-ordinaryLimit W 1 σ
    let I := fun (W : ℝ[X]) σ i => incomingHit W 1 σ (v i)-ordinaryLimit W 1 σ
    (∀ i, 0<signO i*(O E (-1) i-O E 1 i) ∧ 0<signI i*(I E 1 i-I E (-1) i)) →
    ∀ᶠ S in atTop, let W := specialize F S⁻¹
      ∀ i, (∀ σ, σ=1 ∨ σ= -1 →
        Nonempty (HalfFlight (field W 1) σ (h i) (lowerHit (field W 1) σ (h i))) ∧
        PhysicalIncomingMark W σ (v i) (incomingHit W 1 σ (v i))) ∧
        0<signO i*(O W (-1) i-O W 1 i) ∧ 0<signI i*(I W 1 i-I W (-1) i) ∧
        (ordinaryLimit W 1 1=ordinaryLimit W 1 (-1) →
          0<signO i*(lowerHit (field W 1) (-1) (h i)-lowerHit (field W 1) 1 (h i)) ∧
          0<signI i*(incomingHit W 1 1 (v i)-incomingHit W 1 (-1) (v i))) := by
  dsimp only
  intro prev
  apply eventually_all.mpr
  intro i
  have pos := subleading_old_physical_limits hn de dq dr pd qd rd ap β t (Or.inl rfl) (hp i) (v i)
  have neg := subleading_old_physical_limits hn de dq dr pd qd rd ap β t (Or.inr rfl) (hp i) (v i)
  obtain ⟨_,lPos,oPos,iPos,pPos⟩ := pos
  obtain ⟨_,lNeg,oNeg,iNeg,pNeg⟩ := neg
  have ord := (((oNeg.sub lNeg).sub (oPos.sub lPos)).const_mul (signO i)).eventually_const_lt (prev i).1
  have inc := (((iPos.sub lPos).sub (iNeg.sub lNeg)).const_mul (signI i)).eventually_const_lt (prev i).2
  filter_upwards [ord,inc,pPos,pNeg] with S o g a b
  exact ⟨fun σ side => side.elim (fun eq => eq ▸ a) (fun eq => eq ▸ b),o,g,fun balance => by
    rw [balance,sub_sub_sub_cancel_right] at o g
    exact ⟨o,g⟩⟩

end SparseLienard.R48Valley
