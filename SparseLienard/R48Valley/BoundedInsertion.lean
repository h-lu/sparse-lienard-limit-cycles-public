module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PhysicalPolynomialFamily
public import SparseLienard.VanishingPowers
public import SparseLienard.R48Valley.InsertionArcs

@[expose] public section

/-! In the old radial coordinate the four literal coefficients are a smooth
polynomial family at zero inverse scale. This also continues the first hit
of an actual bounded reference arc for any fixed odd strength and seed. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Polynomial
open scoped Topology
set_option maxRecDepth 10000

def oldEvenFamily (P : ℝ[X]) (α : ℝ) (n : ℕ) : ℝ[X][X] :=
  let d := e n+2
  twoPowerFamily (P+C α*X^d) (α*(η n-3)) (α*2) 516 774 (d+516) (d+774)

def oldOddFamily (Q : ℝ[X]) (β : ℝ) (n j : ℕ) : ℝ[X][X] :=
  let p := e n+(1+2*j)
  twoPowerFamily (Q+C β*X^p) (β*(-(9/8+q n))) (β*(1/8)) 258 (774-2*j) (p+258) (p+(774-2*j))

theorem oldEvenFamily_at (P : ℝ[X]) (α : ℝ) (n : ℕ) (S : ℝ) :
    specialize (oldEvenFamily P α n) S⁻¹=insertedEvenPoly P α n S := by
  rw [inserted_even_expansion,oldEvenFamily,specialize_twoPowerFamily]
  simp [perturbedPolynomial,div_eq_mul_inv,inv_pow]

theorem oldOddFamily_at (Q : ℝ[X]) (β : ℝ) (n j : ℕ) (S : ℝ) :
    specialize (oldOddFamily Q β n j) S⁻¹=insertedOddPoly Q β n j S := by
  rw [inserted_odd_expansion,oldOddFamily,specialize_twoPowerFamily]
  simp [perturbedPolynomial,div_eq_mul_inv,inv_pow]

@[simp] theorem oldEvenFamily_zero (P : ℝ[X]) (α : ℝ) (n : ℕ) :
    specialize (oldEvenFamily P α n) 0=P+C α*X^(e n+2) :=
  twoPowerFamily_zero _ _ _ (by decide : 516≠0) (by decide : 774≠0) _ _

@[simp] theorem oldOddFamily_zero (Q : ℝ[X]) (β : ℝ) (n : ℕ) (j : Fin 4) :
    specialize (oldOddFamily Q β n j.val) 0=Q+C β*X^(e n+(1+2*j.val)) :=
  twoPowerFamily_zero _ _ _ (by decide : 258≠0) (show 774-2*j.val≠0 by have := j.isLt; omega) _ _

def boundedFieldFamily (P Q R : ℝ[X]) (α β t : ℝ) (n : ℕ) (j : Fin 4) : ℝ[X][X] :=
  oldEvenFamily P α n+(C t : ℝ[X]).map C*oldOddFamily Q β n j.val+R.map C

@[simp] theorem boundedFieldFamily_zero (P Q R : ℝ[X]) (α β t : ℝ) (n : ℕ) (j : Fin 4) :
    specialize (boundedFieldFamily P Q R α β t n j) 0=(P+C α*X^(e n+2))+C t*(Q+C β*X^(e n+(1+2*j.val)))+R := by
  simp only [boundedFieldFamily,specialize_add,specialize_mul,specialize_constant,oldEvenFamily_zero,oldOddFamily_zero]

@[simp] theorem boundedFieldFamily_at (P Q R : ℝ[X]) (α β t : ℝ) (n : ℕ) (j : Fin 4) (S : ℝ) :
    specialize (boundedFieldFamily P Q R α β t n j) S⁻¹=insertedEvenPoly P α n S+C t*insertedOddPoly Q β n j.val S+R := by
  simp only [boundedFieldFamily,specialize_add,specialize_mul,specialize_constant,oldEvenFamily_at,oldOddFamily_at]

/-- A physical first half-return persists at the very same launch, side
and damping. The fixed polynomial R may include the seed. -/
theorem old_physical_half_return (P Q R : ℝ[X]) (α β t ε : ℝ) (n : ℕ) (j : Fin 4) {σ h b : ℝ} :
    let E := P+C α*X^(e n+2)
    let O := Q+C β*X^(e n+(1+2*j.val))
    let F := fun S => insertedEvenPoly P α n S+C t*insertedOddPoly Q β n j.val S+R
    (E+C t*O+R).eval 0=0 → σ≠0 → HalfFlight (field (E+C t*O+R) ε) σ h b →
      Tendsto (fun S => lowerHit (field (F S) ε) σ h) atTop (𝓝 b) ∧
      ∀ᶠ S in atTop, Nonempty (HalfFlight (field (F S) ε) σ h (lowerHit (field (F S) ε) σ h)) := by
  dsimp only
  intro axis sn flight
  have result := continued_physical_hit (boundedFieldFamily P Q R α β t n j) (by rwa [boundedFieldFamily_zero]) sn
    (by rw [boundedFieldFamily_zero]; exact flight) tendsto_inv_atTop_zero (tendsto_const_nhds (x := h))
  simpa only [boundedFieldFamily_at] using result

end SparseLienard.R48Valley
