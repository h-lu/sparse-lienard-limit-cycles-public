module
public import Mathlib
public import SparseLienard.R48Valley.GeneralTheorem
public import SparseLienard.R48Valley.Asymptotic
public import SparseLienard.Counts

/-!
# Hyperbolic limit cycles at fixed term count

Here k counts nonzero terms in the primitive P of the damping polynomial.
The constructed support excludes both constants and linear terms. The
two suprema use all k-term primitives vanishing at zero, of arbitrary degree.
-/

@[expose] public section
noncomputable section

namespace LienardTerms

open Set Filter Polynomial
open scoped ENNReal

/-- The two real coordinates are indexed by 0 and 1. -/
abbrev Plane := Fin 2 → ℝ

/-- Components of a polynomial vector field in the plane. -/
abbrev VectorField := Fin 2 → MvPolynomial (Fin 2) ℝ

/-- The field with components y − P(x) and −x. -/
def field (P : ℝ[X]) : VectorField :=
  ![MvPolynomial.X 1 - P.eval₂ MvPolynomial.C (MvPolynomial.X 0),
    -MvPolynomial.C (1 : ℝ) * MvPolynomial.X 0]

/-- Evaluate the vector field at a real point. -/
def velocity (X : VectorField) (z : Plane) : Plane :=
  fun i => MvPolynomial.eval z (X i)

/-- The trace of the Jacobian, equal to −P'(x) for the field above. -/
def divergence (X : VectorField) (z : Plane) : ℝ :=
  ∑ i : Fin 2, MvPolynomial.eval z (MvPolynomial.pderiv i (X i))

/-- A nonconstant solution in physical time on all of ℝ with positive period T. -/
def PeriodicSolution (X : VectorField) (γ : ℝ → Plane) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧
  (∀ t, HasDerivAt γ (velocity X (γ t)) t) ∧ ∃ s t, γ s ≠ γ t

/-- An orbit is the image of a periodic trajectory. -/
def PeriodicOrbit (X : VectorField) (O : Set Plane) : Prop :=
  ∃ (γ : ℝ → Plane) (T : ℝ), PeriodicSolution X γ T ∧ Set.range γ = O

/-- Some open neighborhood contains no other entire periodic orbit of this field. -/
def Isolated (X : VectorField) (O : Set Plane) : Prop :=
  ∃ V : Set Plane, IsOpen V ∧ O ⊆ V ∧
    ∀ O' : Set Plane, PeriodicOrbit X O' → O' ⊆ V → O' = O

/-- An isolated periodic orbit with nonzero integral of divergence over a period.
The exponential of this integral is the transverse multiplier. -/
def Hyperbolic (X : VectorField) (O : Set Plane) : Prop :=
  Isolated X O ∧ ∃ (γ : ℝ → Plane) (T : ℝ),
    PeriodicSolution X γ T ∧ Set.range γ = O ∧
    (∫ t in (0 : ℝ)..T, divergence X (γ t)) ≠ 0

/-- The same cycle condition written out in the physical Liénard coordinates. -/
def PhysicalCycle (P : ℝ[X]) (O : Set Plane) : Prop :=
  Isolated (field P) O ∧
  ∃ (γ : ℝ → Plane) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
    (∀ t, HasDerivAt γ ![γ t 1 - P.eval (γ t 0), -(γ t 0)] t) ∧
    (∃ s t, γ s ≠ γ t) ∧ Set.range γ = O ∧
    Real.exp (∫ t in (0 : ℝ)..T, -P.derivative.eval (γ t 0)) ≠ 1

/-- The polynomial whose coefficient at each selected exponent is the given coordinate. -/
def primitive (S : Finset ℕ) (c : S → ℝ) : ℝ[X] :=
  ∑ i : S, monomial (i : ℕ) (c i)

/-- Supremum of sizes of finite families of distinct orbits in a single field.
The primitive has exactly k terms, with a linear term allowed. The flag selects
hyperbolic cycles (true) or all isolated periodic orbits (false). -/
def cycleSup (k : ℕ) (hyper : Bool) : ℝ≥0∞ :=
  ⨆ (P : ℝ[X]) (_ : P.support.card = k) (_ : P.eval 0 = 0)
     (n : ℕ) (_ : ∃ O : Fin n → Set Plane, Function.Injective O ∧
       ∀ i, if hyper then Hyperbolic (field P) (O i)
         else PeriodicOrbit (field P) (O i) ∧ Isolated (field P) (O i)), (n : ℝ≥0∞)

/-- Theorem 1.1. For each term count the exponents work throughout one open
coefficient set. Injectivity distinguishes cycles by their images in the plane. -/
theorem theorem_1_1 :
    (∀ k : ℕ, 10 ≤ k → ∃ (L : ℕ) (j : Fin 4), 1 ≤ L ∧ k = 4 * L + 6 + j.val ∧
      (∃ S : Finset ℕ, S.card = k ∧ (∀ m ∈ S, 2 ≤ m) ∧
        ∃ U : Set (S → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ c ∈ U,
          let P := primitive S c
          P.support = S ∧ (∀ i, c i ≠ 0) ∧
            ∃ O : Fin (16 * L + 10 + 3 * j.val) → Set Plane,
              Function.Injective O ∧ ∀ i, PhysicalCycle P (O i)) ∧
      cycleSup k true ≤ cycleSup k false ∧
      ((4 * k - 14 - j.val : ℕ) : ℝ≥0∞) ≤ cycleSup k true ∧
      4 * k - 17 ≤ 4 * k - 14 - j.val) ∧
    (4 : ℝ≥0∞) ≤ liminf (fun k : ℕ => cycleSup k true / k) atTop := by
  refine ⟨?_, SparseLienard.R48Valley.asymptotic_bounds.1⟩
  intro k hk
  -- Use the all-k theorem for the split only. Keep the full family from general_realization.
  obtain ⟨_, L, j, _, hL, split, _⟩ := SparseLienard.R48Valley.general_family_for_k k hk
  have hj : j.val ≤ 3 := by omega
  obtain ⟨n, hn, _, family⟩ := SparseLienard.R48Valley.general_realization L j.val hL hj
  obtain ⟨_, card, exponents, _⟩ := SparseLienard.general_support hn hL hj
  refine ⟨L, j, hL, split, ?_, SparseLienard.hyper_le_isolated k, ?_, by omega⟩
  · refine ⟨(SparseLienard.allDegrees n j.val L).toFinset, card.trans split.symm, ?_,
      SparseLienard.openRealization.classical_family family⟩
    exact fun m hm => (exponents m (List.mem_toFinset.mp hm)).1
  · have bound := SparseLienard.count_of_realization SparseLienard.R48Valley.general_realization hL hj
    rw [← split] at bound
    rw [show 4 * k - 14 - j.val = 16 * L + 10 + 3 * j.val by omega]
    exact bound

end LienardTerms
