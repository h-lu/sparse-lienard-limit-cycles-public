module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.OldEnvelope
public import SparseLienard.R48Valley.NewArcLimits
public import SparseLienard.TrackedValleyArcs
public import SparseLienard.R48Valley.PositiveRate

public section

/-! The regular old-to-new landing and the new test inverse lie on the
specified rising segments of the exhausted physical critical portrait. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Filter Set
open scoped Topology
set_option maxRecDepth 12000
attribute [local irreducible] evenPoly oddPoly slopePoly

theorem normalized_radius_lt {R T : ℝ → ℝ} {r t : ℝ} (rl : Tendsto (fun S => R S/S) atTop (𝓝 r))
    (tl : Tendsto (fun S => T S/S) atTop (𝓝 t)) (lt : r<t) : ∀ᶠ S in atTop, R S<T S := by
  filter_upwards [rl.eventually_lt tl lt,eventually_gt_atTop (0:ℝ)] with S ord sp
  exact (div_lt_div_iff_of_pos_right sp).mp ord

theorem Landing.new_arc_points {n N : ℕ} (D : Landing n) (hn : 0<n) {P : ℝ[X]} {α : ℝ}
    {O : CriticalPortrait (P+C α*X^(e n+2)) N} (B : InsertionBranches D P α O)
    (de : P.natDegree<e n+2) (ap : 0<α) {h : ℝ} (hp : 0<h)
    (hc : h≠(evenPoly n).eval D.c) (hm : h≠(evenPoly n).eval D.p) :
    let E := evenPoly n
    let F := insertedEvenPoly P α n
    let A := fun S : ℝ => α*S^(e n+2)
    ∃ v>0, E.eval v=h ∧ (h<E.eval D.c → v∈Icc 0 D.p) ∧ (¬h<E.eval D.c → D.c<v) ∧
    ∃ land test : ℝ → ℝ, Tendsto (fun S => land S/S) atTop (𝓝 D.a) ∧ Tendsto (fun S => test S/S) atTop (𝓝 v) ∧
      ∀ᶠ S in atTop, (F S).eval (land S)=(F S).eval (B.floor.point S) ∧ (F S).eval (test S)=A S*h ∧
        (∀ i, (B.old i).point S<land S ∧ (B.old i).point S<test S) ∧
        land S<B.peak.point S ∧
        (h<E.eval D.c → test S<B.peak.point S) ∧ (¬h<E.eval D.c → B.floor.point S<test S) := by
  let F := scaleFamily P (evenPoly n) (e n+2) α
  let A := fun S : ℝ => α*S^(e n+2)
  have base : specialize F 0=evenPoly n := scaleFamily_zero de ..
  have apos : ∀ᶠ S in atTop, 0<A S := (eventually_gt_atTop (0:ℝ)).mono fun S sp => mul_pos ap (pow_pos sp _)
  have tail : Tendsto (evenPoly n).eval atTop atTop := by
    obtain ⟨deg,lead⟩ := isolated_even_degree_leading hn
    exact (evenPoly n).tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp (deg ▸ (by omega))) lead.le
  obtain ⟨v,vp,vh,low,high⟩ := D.shape.positive_test_radius hp (by simp [evenPoly_eval]) hc tail
  have roots := (D.simple_extrema hn).1
  have rega : (specialize F 0).derivative.eval D.a≠0 := by
    rw [base]; intro eq
    exact ((roots D.a D.a_pos).mp eq).elim D.a_lt_p.ne (D.a_lt_p.trans D.shape.crest_lt_floor).ne
  have regv : (specialize F 0).derivative.eval v≠0 := by
    rw [base]; intro eq
    rcases (roots v vp).mp eq with e|e
    · exact hm (vh ▸ congrArg (evenPoly n).eval e)
    · exact hc (vh ▸ congrArg (evenPoly n).eval e)
  have dil := fun S (sp : 0<S) => inserted_even_dilation de ap sp
  obtain ⟨land,ll,landed⟩ := inverse_after_dilation F (insertedEvenPoly P α n) A dil apos
    (by rw [base]; exact D.attained) rega B.floor.height_limit
  have testL : Tendsto (fun S => A S*h/A S) atTop (𝓝 h) := tendsto_const_nhds.congr'
    (apos.mono fun _ pos => (mul_div_cancel_left₀ h pos.ne').symm)
  obtain ⟨test,vl,tested⟩ := inverse_after_dilation F (insertedEvenPoly P α n) A dil apos
    (by rw [base]; exact vh) regv testL
  have previous (i : Fin N) : ∀ᶠ S in atTop, (B.old i).point S<land S ∧ (B.old i).point S<test S := by
    have ol := (B.old i).radius_limit.div_atTop (tendsto_id (x := atTop (α := ℝ)))
    exact (normalized_radius_lt ol ll D.a_pos).and (normalized_radius_lt ol vl vp)
  have side : ∀ᶠ S in atTop, (h<(evenPoly n).eval D.c → test S<B.peak.point S) ∧
      (¬h<(evenPoly n).eval D.c → B.floor.point S<test S) := by
    by_cases l : h<(evenPoly n).eval D.c
    · have lt : v<D.p := lt_of_le_of_ne (low l).2 (fun eq => hm (vh ▸ congrArg (evenPoly n).eval eq))
      exact (normalized_radius_lt vl B.peak.radius_limit lt).mono fun _ h => ⟨fun _ => h,fun q => (q l).elim⟩
    · exact (normalized_radius_lt B.floor.radius_limit vl (high l)).mono fun _ h => ⟨fun q => (l q).elim,fun _ => h⟩
  refine ⟨v,vp,vh,low,high,land,test,ll,vl,?_⟩
  filter_upwards [landed,tested,eventually_all.mpr previous,normalized_radius_lt ll B.peak.radius_limit D.a_lt_p,side]
    with S a t o p st
  exact ⟨a,t,o,p,st⟩

end SparseLienard.R48Valley
