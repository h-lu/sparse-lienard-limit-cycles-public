import SparseLienard.R48Valley.InsertedPortrait

/-! Finite iteration of the geometric part of Lemma 4.1 on the manuscript's
degree progression. The insertion scales can exceed arbitrary prescribed bounds. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Filter
open scoped Topology
set_option maxRecDepth 12000

inductive EvenInsertions (n₀ : ℕ) (bound : ℕ → ℝ) : ℕ → ℝ[X] → Prop
  | start : EvenInsertions n₀ bound 0 (X^(e n₀+2))
  | step {i : ℕ} {E : ℝ[X]} (old : EvenInsertions n₀ bound i E) {S : ℝ} (sp : 0<S) (large : bound i<S) :
      EvenInsertions n₀ bound (i+1) (insertedEvenPoly E.eraseLead E.leadingCoeff (n₀+3*i) S)

/-- A single starting-degree threshold works for all finite lengths.
At each selected scale the polynomial is positive on the open ray;
the final list exhausts its derivative, including multiplicity. -/
theorem iterated_even_portrait : ∀ᶠ n₀ : ℕ in atTop, ∀ (L : ℕ) (bound : ℕ → ℝ),
    ∃ E : ℝ[X], EvenInsertions n₀ bound L E ∧ E.natDegree=e (n₀+3*L)+2 ∧ 0<E.leadingCoeff ∧
      E.eval 0=0 ∧ (∀ x>0, 0<E.eval x) ∧ ∃ T : CriticalPortrait E (2*L),
        E.derivative.roots.countP (0<·)=2*L ∧ ∀ x>0, E.derivative.eval x=0 ↔ ∃ i, T.radius i=x := by
  obtain ⟨threshold,large⟩ := physical_landing.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop threshold,eventually_gt_atTop (0:ℕ)] with n₀ hn pos
  intro L bound
  induction L with
  | zero =>
    let d := e n₀+2
    have D : CriticalPortrait (X^d : ℝ[X]) 0 := by simpa using monomialPortrait 1 d
    have nz : (X^d : ℝ[X]).derivative≠0 := by
      rw [derivative_X_pow]
      exact mul_ne_zero (C_ne_zero.mpr (by exact_mod_cast (show d≠0 by dsimp [d]; omega))) (pow_ne_zero _ X_ne_zero)
    obtain ⟨count,all⟩ := D.exhausts nz
    exact ⟨_,.start,by simp,by simp,by simp,fun x xp => by simpa using pow_pos xp d,D,count,all⟩
  | succ i ih =>
    obtain ⟨E,history,degree,ap,axis,_,O,_,_⟩ := ih
    let n := n₀+3*i
    let d := e n+2
    have deg : E.eraseLead.natDegree<d := by
      have lower := E.eraseLead_natDegree_le
      rw [degree] at lower
      dsimp only [d,n]; omega
    have base : E.eraseLead+C E.leadingCoeff*X^d=E := by dsimp only [d,n]; rw [← degree,E.eraseLead_add_C_mul_X_pow]
    obtain ⟨D⟩ := large n (hn.trans (Nat.le_add_right ..))
    have O' : CriticalPortrait (E.eraseLead+C E.leadingCoeff*X^d) (2*i) := by rw [base]; exact O
    obtain ⟨B⟩ := D.insertion_branches (show 0<n by dsimp [n]; omega) deg ap O'
    obtain ⟨S,⟨T,_,count,all,_⟩,sp,big⟩ := (B.portrait.and
      ((eventually_gt_atTop (0:ℝ)).and (eventually_gt_atTop (bound i)))).exists
    let F := insertedEvenPoly E.eraseLead E.leadingCoeff n S
    have data := inserted_even_leading deg ap sp
    have degF : F.natDegree=e (n₀+3*(i+1))+2 := data.1.trans (by dsimp [e,n]; omega)
    have leadF : 0<F.leadingCoeff := data.2.1 ▸ div_pos (mul_pos ap (by norm_num)) (pow_pos sp 774)
    have base0 := congrArg (Polynomial.eval 0) base
    have zeroF : F.eval 0=0 := data.2.2.trans (by simpa [d,axis] using base0)
    have grow : Tendsto F.eval atTop atTop := F.tendsto_atTop_of_leadingCoeff_nonneg
      (natDegree_pos_iff_degree_pos.mp (degF ▸ (by omega))) leadF.le
    have positive := positive_of_positive_critical_values zeroF grow (fun x xp hx => by
      obtain ⟨l,rfl⟩ := (all x xp).mp hx
      exact T.height_pos l)
    rw [Nat.mul_succ]
    exact ⟨F,.step history sp big,degF,leadF,zeroF,positive,T,count,all⟩

end SparseLienard.R48Valley
