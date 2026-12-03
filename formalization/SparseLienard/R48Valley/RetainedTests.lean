import SparseLienard.RetainedValley
import SparseLienard.R48Valley.ContinuedBends
import SparseLienard.R48Valley.SecondNewCycles

/-! Old positive tests for the undilated literal second insertion. After
the insertion these are derivatives on the entire updated two-valley profile. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 500000
attribute [local irreducible] evenPoly oddPoly slopePoly

theorem second_retained_action_tests :
    ∀ᶠ n : ℕ in atTop, Odd n → ∀ j : Fin 4,
      let E := evenPoly n
      let Q := oddPoly n j
      ∃ H : Fin 7 → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧
      (∀ b : ℝ, 0<b → ∀ᶠ T : ℝ in atTop,
        let m := 129*n
        let W := preparedPolynomial E Q m T b (preparedBalance E Q m T b)
        ordinaryLimit W 1 1=ordinaryLimit W 1 (-1) ∧
          ∀ i, SignedPositiveHits W (T^(2*m)*H i) ((-1:ℝ)^i.val) ((-1:ℝ)^i.val)) ∧
      ∀ᶠ S : ℝ in atTop, let F := insertedEvenPoly E.eraseLead E.leadingCoeff (n+3) S
        let G := insertedOddPoly Q.eraseLead Q.leadingCoeff (n+3) 0 S
        F.derivative.eval 0=0 → G.eval 0=0 → ∀ i, ∃ vo vi : ℝ,
          Nonempty (PositiveActionTest F G F.derivative.divX (H i) vo vi) ∧
          0<(-1:ℝ)^i.val*vo ∧ 0<(-1:ℝ)^i.val*vi := by
  obtain ⟨N,newShape⟩ := physical_landing.exists_forall_of_atTop
  filter_upwards [six_six_regular_variation_changes,eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n oldTests large hn
  intro on j
  obtain ⟨D,old⟩ := oldTests
  obtain ⟨H,inc,pos,avoid,signed⟩ := old j
  obtain ⟨D'⟩ := newShape (n+3) (by omega)
  obtain ⟨O,pts⟩ := D.first_portrait hn
  obtain ⟨prep,de,dq⟩ := isolated_preparation_profile hn on j
  let E := evenPoly n
  let Q := oddPoly n j
  let F := oldEvenFamily E.eraseLead E.leadingCoeff (n+3)
  let G := oldOddFamily Q.eraseLead Q.leadingCoeff (n+3) 0
  have er : E.eraseLead.natDegree<e (n+3)+2 := by have := E.eraseLead_natDegree_le; change E.natDegree=_ at de; omega
  have eqE : E.eraseLead+C E.leadingCoeff*X^(e (n+3)+2)=E := by rw [← de]; exact E.eraseLead_add_C_mul_X_pow
  have ef : specialize F 0=E := (oldEvenFamily_zero ..).trans eqE
  have qf : specialize G 0=Q := by
    have z := oldOddFamily_zero Q.eraseLead Q.leadingCoeff (n+3) (0:Fin 4)
    simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero] at z
    exact z.trans (by rw [← dq]; exact Q.eraseLead_add_C_mul_X_pow)
  let T := O.changePolynomial eqE.symm
  obtain ⟨B⟩ := D'.insertion_branches (by omega) er prep.leading T
  have p0 : T.radius 0=D.p := by change O.radius 0=D.p; rw [pts]; rfl
  have c0 : T.radius 1=D.c := by change O.radius 1=D.c; rw [pts]; rfl
  have zero : E.eval 0=0 := by simp [E,evenPoly_eval]
  have axis : E.eraseLead.eval 0=0 := by
    have eq := congrArg (Polynomial.eval (0:ℝ)) eqE
    simpa [zero] using eq
  have gap := D.shape.descent (left_mem_Icc.mpr D.shape.crest_lt_floor.le)
    (right_mem_Icc.mpr D.shape.crest_lt_floor.le) D.shape.crest_lt_floor
  have geometry := B.two_valleys er prep.leading axis (by rw [p0,c0,eqE]; exact gap)
  have inner := B.old_bend 0 1 (by decide) none (by rfl) (by
    change (E.eraseLead+C E.leadingCoeff*X^(e (n+3)+2)).eval 0<_
    rw [p0,eqE,zero]
    exact evenPoly_pos n D.shape.crest_pos) (by rw [p0,c0,eqE]; exact gap)
  have both := geometry.and (inner.mono fun _ shape => shape.first_regular)
  simp only [Option.elim_none] at both
  have grow : Tendsto E.eval atTop atTop := E.tendsto_atTop_of_leadingCoeff_nonneg
    (natDegree_pos_iff_degree_pos.mp (de ▸ (by omega))) prep.leading.le
  have shape : OneValley (specialize F 0).eval D.p D.c := ef ▸ D.shape
  have E' : E.derivative.divX=slopePoly n := radialWeight_eq (slopePoly_spec n)
  have pl : Tendsto (B.old 0).point atTop (𝓝 D.p) := by simpa only [p0] using (B.old 0).radius_limit
  have cl : Tendsto (B.old 1).point atTop (𝓝 D.c) := by simpa only [c0] using (B.old 1).radius_limit
  have each (i : Fin 7) := retained_first_action_test F G (d := B.floor.point) tendsto_inv_atTop_zero
    pl cl B.peak.radius_top
    (by simpa only [F,oldEvenFamily_at] using B.floor.height_top)
    (by simpa only [F,oldEvenFamily_at] using both) shape (ef ▸ zero) (ef ▸ grow)
    (fun x xp eq => ((D.simple_extrema hn).1 x xp).mp (by simpa only [ef] using eq))
    ⟨D.a_pos,D.a_lt_p⟩ (by rw [ef]; exact D.attained) (pos i)
    (by rw [ef]; exact (avoid i).1) (by rw [ef]; exact (avoid i).2)
    (so := (-1:ℝ)^i.val) (si := (-1:ℝ)^i.val) (by dsimp only; rw [ef,qf,E']; exact signed i)
  refine ⟨H,inc,pos,?_,?_⟩
  · intro b bp
    have actions (i) := D.shape.action_test_at_height zero grow (D.simple_extrema hn).1
      ⟨D.a_pos,D.a_lt_p⟩ D.attained (pos i) (avoid i).1 (avoid i).2 prep.axis_data.2.2 (slopePoly_spec n)
    have actual := prep.balanced_hits (slopePoly_spec n) H (fun i => (-1:ℝ)^i.val) (fun i => (-1:ℝ)^i.val)
      pos (fun i => ⟨_,_,actions i,signed i⟩) bp
    exact actual.mono fun _ marks => ⟨(marks.1 _).mpr rfl,marks.2⟩
  filter_upwards [eventually_all.mpr each] with S good
  dsimp only
  intro ez qz i
  simpa only [F,G,oldEvenFamily_at,oldOddFamily_at] using
    good i (by simpa only [F,oldEvenFamily_at] using ez) (by simpa only [G,oldOddFamily_at] using qz)

end SparseLienard.R48Valley
