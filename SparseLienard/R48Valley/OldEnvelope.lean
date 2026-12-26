module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CriticalEnvelope
public import SparseLienard.R48Valley.InsertedPortrait
public import SparseLienard.R48Valley.BoundedInsertion

public section

/-! Exact selection of all values available to the updated bounded-height cap.
Both escaping critical values eventually exceed the entire old height interval. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology
set_option maxRecDepth 12000
attribute [local irreducible] evenPoly

theorem InsertionBranches.old_cap {n N : ℕ} {D : Landing n} {P : ℝ[X]} {α : ℝ}
    {O : CriticalPortrait (P+C α*X^(e n+2)) N} (B : InsertionBranches D P α O)
    (deg : P.natDegree<e n+2) (ap : 0<α) (H : ℝ) :
    ∀ᶠ S in atTop, let F := insertedEvenPoly P α n S
      ∀ x≥0, ∀ h≤H, ∀ a, a≤cappedTailMinimum F.eval h x ↔
        a≤h ∧ a≤F.eval x ∧ ∀ i, x<(B.old i).point S → a≤F.eval ((B.old i).point S) := by
  filter_upwards [B.portrait,B.peak.height_top.eventually_gt_atTop H,B.floor.height_top.eventually_gt_atTop H,
    eventually_gt_atTop (0:ℝ),eventually_all.mpr (fun i => (B.old i).critical)] with S data hp hc sp old
  obtain ⟨T,points,_,exhaust,_⟩ := data
  let F := insertedEvenPoly P α n S
  have top := inserted_even_leading deg ap sp
  have grow : Tendsto F.eval atTop atTop := F.tendsto_atTop_of_leadingCoeff_nonneg
    (natDegree_pos_iff_degree_pos.mp (top.1 ▸ (by omega))) (top.2.1 ▸ (by positivity))
  dsimp only
  intro x xp h hh a
  rw [le_cappedTailMinimum_iff grow]
  constructor
  · rintro ⟨cap,axis,all⟩
    exact ⟨cap,axis,fun i xi => all _ xi (old i).1⟩
  · rintro ⟨cap,axis,previous⟩
    refine ⟨cap,axis,?_⟩
    intro y xy root
    obtain ⟨i,rfl⟩ := (exhaust y (xp.trans_lt xy)).mp root
    rw [points] at xy ⊢
    let ok := fun r : ℝ => x<r → a≤F.eval r
    have pk : ok (B.peak.point S) := fun _ => (cap.trans hh).trans hp.le
    have fl : ok (B.floor.point S) := fun _ => (cap.trans hh).trans hc.le
    exact forall_snoc_value (p := ok) (forall_snoc_value previous pk) fl i xy

/-- A single finite radius works for every sufficiently distant insertion and
every bounded old height. After fixing such an insertion it also works in a
whole parameter neighborhood for any two lower-degree perturbation profiles. -/
theorem InsertionBranches.shared_old_cut {n N : ℕ} {D : Landing n} {P : ℝ[X]} {α : ℝ}
    {O : CriticalPortrait (P+C α*X^(e n+2)) N} (B : InsertionBranches D P α O)
    (deg : P.natDegree<e n+2) (ap : 0<α) (H minCut : ℝ) :
    ∃ K≥max 1 minCut, ∀ᶠ S in atTop, let F := insertedEvenPoly P α n S
      (∀ x≥K, H<F.eval x) ∧ ∀ Q R : ℝ[X], Q.natDegree<F.natDegree → R.natDegree<F.natDegree →
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ x≥K, H<perturbedProfile F Q R z x := by
  let E := P+C α*X^(e n+2)
  have top := natDegree_C_mul_X_pow (e n+2) α ap.ne'
  have sep : P.natDegree<(C α*X^(e n+2)).natDegree := by rw [top]; exact deg
  have dE : E.natDegree=e n+2 := (natDegree_add_eq_right_of_natDegree_lt sep).trans top
  have lE : E.leadingCoeff=α := (leadingCoeff_add_of_degree_lt (degree_lt_degree sep)).trans (leadingCoeff_C_mul_X_pow ..)
  have grow : Tendsto E.eval atTop atTop := E.tendsto_atTop_of_leadingCoeff_nonneg
    (natDegree_pos_iff_degree_pos.mp (dE ▸ (by omega))) (lE ▸ ap.le)
  obtain ⟨K,kbig,tall,apart⟩ := ((eventually_ge_atTop (max 1 minCut)).and
    ((grow.eventually_gt_atTop (H+1)).and (eventually_all.mpr fun i => eventually_gt_atTop (O.radius i)))).exists
  have limit := specialize_limit (oldEvenFamily P α n) tendsto_inv_atTop_zero (tendsto_const_nhds (x := K))
  simp only [oldEvenFamily_at,oldEvenFamily_zero] at limit
  refine ⟨K,kbig,?_⟩
  filter_upwards [B.old_cap deg ap (H+1), limit.eventually_const_lt tall,eventually_gt_atTop (0:ℝ),
    eventually_all.mpr (fun i => (B.old i).radius_limit.eventually_lt_const (apart i))] with S cap value sp all
  let F := insertedEvenPoly P α n S
  have low : H+1≤cappedTailMinimum F.eval (H+1) K :=
    (cap K (zero_le_one.trans ((le_max_left ..).trans kbig)) (H+1) le_rfl (H+1)).mpr
      ⟨le_rfl,value.le,fun i hi => (hi.asymm (all i)).elim⟩
  have data := inserted_even_leading deg ap sp
  have lp : 0<F.leadingCoeff := data.2.1 ▸ (by positivity)
  have dp : 0<F.natDegree := data.1 ▸ (by omega)
  have growth := F.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp dp) lp.le
  obtain ⟨_,start,stat⟩ := (le_cappedTailMinimum_iff growth K (H+1) (H+1)).mp low
  have strict (x : ℝ) (kx : K≤x) := (lt_add_one H).trans_le (lower_on_ray_of_critical growth start stat x kx)
  exact ⟨strict,fun Q R dq dr => stable_old_cut lp dp dq dr strict⟩

end SparseLienard.R48Valley
