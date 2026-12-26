module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.IteratedPositiveTests
public import SparseLienard.BalancedDepthTests
public import SparseLienard.JoinedOrdinaryWindows

public section

/-! Lemma 4.1 and its transfer to all three lists of actual physical hits on one
pre-fold balanced classical field. Every ordinary window persists at a common
regular perturbation of the seed coefficient and on a full-dimensional open set. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set Polynomial
open scoped Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 600000

theorem iterated_balanced_sign_lists : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    ∃ (E Q : ℝ[X]) (H : Fin (j.val+6*L+1) → ℝ) (D : Fin (j.val+4*L+1) → ℝ),
      DepthStage n j L E Q ∧ StrictMono H ∧ (∀ i, 0<H i) ∧
      (∀ i, SignedArcMark E Q (H i) ((-1:ℝ)^i.val)) ∧ StrictMono D ∧ (∀ i, 0<D i) ∧
      (∀ i, 0<(-1:ℝ)^i.val*depthIntegral E.eval Q.eval (D i)) ∧
      ∀ b : ℝ, 0<b → ∀ᶠ T : ℝ in atTop,
        let m := 129*n
        let lam := preparedBalance E Q m T b
        let W := preparedPolynomial E Q m T b lam
        let y := fun i => T^(2*m)*H i
        lam<0 ∧ W.support=(preparedDegrees n j L).toFinset ∧
        (∀ a, ordinaryLimit (preparedPolynomial E Q m T b a) 1 1=ordinaryLimit (preparedPolynomial E Q m T b a) 1 (-1)
          ↔ a=lam) ∧ ordinaryLimit W 1 1=ordinaryLimit W 1 (-1) ∧
        (∀ i, SignedPositiveHits W (y i) ((-1:ℝ)^i.val) ((-1:ℝ)^i.val)) ∧
        (∀ i, SignedIncomingHits W (-(T^(2*m)*D i)) ((-1:ℝ)^i.val)) ∧
        OrdinaryWindowRealization W m (fun i : Fin (j.val+6*L) => y i.castSucc) (fun i => y i.succ) := by
  filter_upwards [iterated_signed_stages] with n stages
  intro on j L hl
  obtain ⟨E,Q,stage,tests⟩ := stages on j L hl
  obtain ⟨H,ho,hp,marks⟩ := tests.heights
  obtain ⟨D,ord,pos,signed⟩ := stage.depths
  refine ⟨E,Q,H,D,stage,ho,hp,marks,ord,pos,signed,fun b bp => ?_⟩
  let P := stage.profile
  obtain ⟨_,ez,qz⟩ := P.axis_data
  have gd (x : ℝ) : E.derivative.eval x=x*E.derivative.divX.eval x := by
    simpa only [ez,sub_zero] using (divX_eval_sub_axis E.derivative x).symm
  have positive := P.balanced_hits gd H (fun i => (-1:ℝ)^i.val) _ hp (fun i => (marks i).action_test ez qz) bp
  have support := P.balanced_support (stage.unit_odd.symm ▸ zero_lt_one) bp
  have negative := P.balanced_depth_list D _ pos signed bp
  filter_upwards [support,positive,negative,eventually_gt_atTop (0:ℝ)] with T supp hits neg tp
  let m := 129*n
  let lam := preparedBalance E Q m T b
  let W := preparedPolynomial E Q m T b lam
  let y := fun i => T^(2*m)*H i
  refine ⟨supp.1,supp.2.trans stage.support,hits.1,(hits.1 _).mpr rfl,hits.2,neg,?_⟩
  obtain ⟨dvd,flights⟩ := prepared_all_flights P.seed_min P.even_low P.odd_low P.coefficient
    P.positive P.degree P.even_eval P.odd_eval tp b lam
  exact ordinary_windows_of_alternation dvd P.seed_min P.seed_odd y
    (fun i j lt => mul_lt_mul_of_pos_left (ho lt) (pow_pos tp _)) (fun i => mul_pos (pow_pos tp _) (hp i))
    flights 1 (fun i => by simpa only [one_mul] using (hits.2 i).ordinary_sign)

/-- All ordinary valley brackets give simultaneous hyperbolic cycles on the
specified pre-fold support of (4.1). -/
theorem iterated_prefold_open_cycles : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    openRealization (preparedDegrees n j L).toFinset (6*L+j.val) := by
  filter_upwards [iterated_balanced_sign_lists] with n all
  intro on j L hl
  obtain ⟨E,Q,_,_,stage,_,_,_,_,_,_,each⟩ := all on j L hl
  obtain ⟨T,d⟩ := (each 1 zero_lt_one).exists
  obtain ⟨_,supp,_,_,_,_,windows⟩ := d
  have family := windows.open_family
  have mem : 129*n∈(preparedDegrees n j L).toFinset := stage.support ▸ Finset.mem_insert_self _ _
  rwa [supp,Finset.insert_eq_of_mem mem,Nat.add_comm j.val] at family

end SparseLienard.R48Valley
