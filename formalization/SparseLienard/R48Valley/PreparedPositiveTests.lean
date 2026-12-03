import SparseLienard.PreparedOrdinaryRate
import SparseLienard.R48Valley.PositiveIncoming
import SparseLienard.R48Valley.PhysicalDepth

/-! One prepared classical field and one scale for the seven positive
tests on both sectors and all five negative-depth tests. The ordinary
minimum is over the turns following the actual launch. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology
set_option maxRecDepth 16000
attribute [local irreducible] evenPoly oddPoly slopePoly

theorem prepared_isolated_tests :
    ∀ᶠ n : ℕ in atTop, Odd n → ∃ D : Landing n, ∀ j : Fin 4,
      let E := evenPoly n
      let Q := oddPoly n j
      let m := 129*n
      ∃ H : Fin 7 → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧
        (∀ i, let U := oneValleyVariations E (slopePoly n) Q D.p D.c (H i)
              0<(-1:ℝ)^i.val*U.1 ∧ 0<(-1:ℝ)^i.val*U.2) ∧
        ∀ b B : ℝ, 0<b → 0≤B →
        ∃ k w : ℝ[X], (∀ x, x*k.eval x=Q.derivative.eval x) ∧ (∀ x, x*w.eval x=(X^m : ℝ[X]).derivative.eval x) ∧
        ∃ C>0, ∀ᶠ S : ℝ in atTop, ∀ lam : ℝ, |lam|≤B →
          let P := preparedPolynomial E Q m S b lam
          let V := S^(258*n)
          (∃ yp ym : Fin 7 → ℝ, ∀ i, PhysicalIncomingMark P 1 (V*H i) (yp i) ∧
            PhysicalIncomingMark P (-1) (V*H i) (ym i) ∧
            0<(-1:ℝ)^i.val*((yp i-ordinaryLimit P 1 1)-(ym i-ordinaryLimit P 1 (-1))) ∧
            (ordinaryLimit P 1 1=ordinaryLimit P 1 (-1) → 0<(-1:ℝ)^i.val*(yp i-ym i))) ∧
          (∀ σ : ℝ, σ=1 ∨ σ= -1 → ∀ i : Fin 7,
            let z := (σ*(b/S),σ*(lam/S^m))
            let I := turnInwardAction (perturbedProfile E Q (X^m) z) (perturbedPolynomial (slopePoly n) k w z)
            let start := turnPotential P 1 σ (V*H i)/S^2
            ∃ y : ℝ, Nonempty (HalfFlight (field P 1) σ (V*H i) y) ∧ ordinaryLimit P 1 σ<y ∧
              ∃ u≥start, (∀ v≥start, I u ≤ I v) ∧
                (∀ A≥Real.sqrt (2*start), I u=cappedInwardAction (perturbedProfile E Q (X^m) z)
                  (perturbedPolynomial (slopePoly n) k w z) (postTurnHeight (perturbedProfile E Q (X^m) z) (Real.sqrt (2*start))) A) ∧
                |-(S/V)^2*Real.log ((y-ordinaryLimit P 1 σ)/V)-I u|≤C/S^2) ∧
          ∀ i : Fin 5, ∃ yp ym : ℝ, PhysicalIncomingMark P 1 (-(V*(depthNode i)^n)) yp ∧
            PhysicalIncomingMark P (-1) (-(V*(depthNode i)^n)) ym ∧ 0<(-1:ℝ)^i.val*(yp-ym) := by
  filter_upwards [prepared_isolated_incoming_signs,prepared_isolated_depth_signs,eventually_gt_atTop (0:ℕ)] with n inc dep hn
  intro odd
  obtain ⟨D,tests⟩ := inc odd
  refine ⟨D,fun j => ?_⟩
  obtain ⟨H,ord,pos,signs,marks⟩ := tests j
  refine ⟨H,ord,pos,signs,fun b B bp bn => ?_⟩
  have hj : j.val≤3 := by omega
  obtain ⟨de,lp⟩ := isolated_even_degree_leading hn
  obtain ⟨dq,e2,q2,_⟩ := isolated_depth_data hn hj
  obtain ⟨ee,oq⟩ := isolated_parity hn hj
  obtain ⟨k,kd⟩ := exists_radial_slope q2 1
  obtain ⟨w,wd⟩ := exists_radial_slope (P := (X^(129*n) : ℝ[X])) (pow_dvd_pow X (by omega)) 1
  simp only [one_mul] at kd wd
  obtain ⟨C,cp,ordinary⟩ := prepared_positive_ordinary_rate (b := b) (B := B) (m := 129*n) (pos (Fin.last 6)).le
    (by omega) ((by decide : Odd 129).mul odd) lp (by omega) (dq.trans_eq de.symm) (by omega) e2 q2 ee oq
    (fun x => (slopePoly_spec n x).symm) kd wd
  refine ⟨k,w,kd,wd,C,cp,?_⟩
  filter_upwards [marks b B bp bn,ordinary,dep odd j b B bp bn] with S incoming rate negative
  intro lam small
  refine ⟨incoming lam small,fun σ unit i => ?_,negative lam small⟩
  simpa only [show 2*(129*n)=258*n by omega] using
    rate lam small σ unit (H i) ⟨pos i,ord.monotone (Fin.le_last i)⟩

end SparseLienard.R48Valley
