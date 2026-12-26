module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldResidual
public import SparseLienard.CompactSignedHits

@[expose] public section

/-! A single outer scale preserves the old finite ordinary signs and all
two-sided half-flights over a compact launch set, throughout the coefficient box. -/
noncomputable section
namespace SparseLienard.R48Fold
open Filter Set Polynomial Hilbert16Target
open scoped Topology ContDiff

def inverseExtension (P : ℝ[X]) (m d : ℕ) (c : ℝ) (z : ℝ × (ℝ × ℝ × ℝ)) : ℝ[X] :=
  P+C z.2.1*X^m + C (z.2.2.1*z.1^2)*X^(d+1) + C (z.2.2.2*z.1^4)*X^(d+3)
    - C (c*(d/(d+8:ℝ))*z.1^8)*X^(d+8)

theorem inverseExtension_smooth (P : ℝ[X]) (m d : ℕ) (c : ℝ) :
    ContDiff ℝ ∞ (fun z : (ℝ × (ℝ × ℝ × ℝ)) × Plane => fieldValue (field (inverseExtension P m d c z.1) 1) z.2) := by
  have ev : ContDiff ℝ ∞ (fun z : (ℝ × (ℝ × ℝ × ℝ)) × Plane => P.eval (z.2 0)) :=
    (by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) P ∞ : ContDiff ℝ ∞ P.eval).comp (by fun_prop)
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun z : (ℝ × (ℝ × ℝ × ℝ)) × Plane => fieldValue (field (inverseExtension P m d c z.1) 1) z.2 0)
    simp only [field_x,inverseExtension,eval_sub,eval_add,eval_C_mul,eval_pow,eval_X]
    fun_prop
  · change ContDiff ℝ ∞ (fun z : (ℝ × (ℝ × ℝ × ℝ)) × Plane => fieldValue (field (inverseExtension P m d c z.1) 1) z.2 1)
    simp only [field_y]; fun_prop

def TwoSidedFlightDomain (P : ℝ[X]) (K : Set ℝ) : Prop :=
  ∀ h∈K, ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∃ b, Nonempty (HalfFlight (field P 1) σ h b)

theorem retained_ordinary_box {ι : Type*} [Finite ι] (P : ℝ[X]) (m d : ℕ) (c M lo hi : ℝ)
    (H sign : ι → ℝ) (K : Set ℝ) (compact : IsCompact K)
    (zero : ∀ a∈Icc lo hi, (P+C a*X^m).eval 0=0)
    (old : ∀ a∈Icc lo hi, (∀ i, SignedOrdinaryHits (P+C a*X^m) (H i) (sign i)) ∧ TwoSidedFlightDomain (P+C a*X^m) K) :
    ∀ᶠ R : ℝ in atTop, ∀ a∈Icc lo hi, ∀ u∈Icc (-M) M, ∀ v∈Icc (-M) M,
      let F := extension (P+C a*X^m) d c R u v
      (∀ i, SignedOrdinaryHits F (H i) (sign i)) ∧ TwoSidedFlightDomain F K := by
  let S := Icc lo hi ×ˢ (Icc (-M) M ×ˢ Icc (-M) M)
  let F := inverseExtension P m d c
  have sc : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have base (z : ℝ × ℝ × ℝ) : F (0,z)=P+C z.1*X^m := by simp [F,inverseExtension]
  have smooth := inverseExtension_smooth P m d c
  have close : ∀ᶠ t : ℝ in 𝓝 0, ∀ z∈S,
      (∀ i, SignedOrdinaryHits (F (t,z)) (H i) (sign i)) ∧ TwoSidedFlightDomain (F (t,z)) K := by
    apply sc.eventually_forall_of_forall_eventually
    intro z inside
    have data := old z.1 inside.1
    have axis : (F (0,z)).eval 0=0 := by rw [base]; exact zero _ inside.1
    have marks (i) := SignedOrdinaryHits.eventually F smooth axis (base z ▸ data.1 i)
    have half (σ : ℝ) (side : σ=1 ∨ σ= -1) : ∀ᶠ q in 𝓝 (0,z), ∀ y∈K, ∃ b, Nonempty (HalfFlight (field (F q) 1) σ y b) := by
      apply compact_flight_neighborhood F 1 smooth (0,z) axis compact (by rcases side with rfl|rfl <;> norm_num)
      rw [base]
      exact fun h loc => data.2 h loc σ side
    filter_upwards [eventually_all.mpr marks,half 1 (.inl rfl),half (-1) (.inr rfl)] with q signs right left
    exact ⟨signs,fun y hy σ side => by rcases side with rfl|rfl; exact right y hy; exact left y hy⟩
  filter_upwards [tendsto_inv_atTop_zero.eventually close] with R box
  intro a ha u hu v hv
  simpa only [F,inverseExtension,extension,div_eq_mul_inv,← inv_pow] using box (a,u,v) ⟨ha,hu,hv⟩

end SparseLienard.R48Fold

