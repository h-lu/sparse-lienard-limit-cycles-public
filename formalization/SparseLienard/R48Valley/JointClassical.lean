import SparseLienard.R48Valley.JointWindows
import SparseLienard.ClassicalDivergence

/-! Classical coordinate form of the joint eleven-coefficient open realization. -/

open Set Filter Polynomial Hilbert16Target
open scoped Topology
noncomputable section
namespace SparseLienard.R48Valley
set_option maxRecDepth 14000
set_option maxHeartbeats 500000
attribute [local irreducible] secondInsertionSupport

theorem second_classical_twelve : ∀ᶠ n : ℕ in atTop, Odd n → ∀ j : Fin 4,
    let S := secondInsertionSupport n j
    S.card=11 ∧ ∃ U : Set (S → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ c∈U,
      let P := primitive S c
      P.support=S ∧ (∀ i, c i≠0) ∧ P.natDegree=258*n+1548 ∧
        ∃ O : Fin 12 → Set Plane, Function.Injective O ∧ ∀ i,
          (∃ V : Set Plane, IsOpen V ∧ O i⊆V ∧ ∀ O', PeriodicOrbit (field P 1) O' → O'⊆V → O'=O i) ∧
          ∃ (γ : ℝ → Plane) (T : ℝ), 0<T ∧ Function.Periodic γ T ∧
            (∀ t, HasDerivAt γ ![γ t 1-P.eval (γ t 0),-(γ t 0)] t) ∧ (∃ s t, γ s≠γ t) ∧
            range γ=O i ∧ Real.exp (∫ t in (0:ℝ)..T, -P.derivative.eval (γ t 0))≠1 := by
  filter_upwards [second_insertion_open_twelve,eventually_gt_atTop (0:ℕ)] with n family hn
  intro odd j
  dsimp only
  obtain ⟨U,op,nemp,good⟩ := family odd j
  refine ⟨secondInsertionSupport_card hn j,U,op,nemp,?_⟩
  intro c inside
  let S := secondInsertionSupport n j
  let P := primitive S c
  obtain ⟨sp,O,inj,each⟩ := good c inside
  refine ⟨sp,?_,secondInsertionSupport_degree j sp,O,inj,?_⟩
  · intro i
    have nz := mem_support_iff.mp (show i.val∈P.support by rw [show P.support=S from sp]; exact i.property)
    change (primitive S c).coeff i.val≠0 at nz
    rw [coeff_primitive,dite_eq_left (show i.val∈S from i.property)] at nz
    exact nz
  · intro i
    obtain ⟨isol,γ,T,sol,image,nonzero⟩ := each i
    refine ⟨isol,γ,T,sol.1,sol.2.1,?_,sol.2.2.2,image,fun eq => nonzero (by simpa only [divergence_field] using Real.exp_injective (eq.trans Real.exp_zero.symm))⟩
    intro t
    have coords : fieldValue (field P 1) (γ t)=![γ t 1-P.eval (γ t 0),-(γ t 0)] := by
      funext i; fin_cases i <;> simp
    exact coords ▸ sol.2.2.1 t

end SparseLienard.R48Valley
