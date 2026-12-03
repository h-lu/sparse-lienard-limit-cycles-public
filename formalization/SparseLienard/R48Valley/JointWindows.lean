import SparseLienard.JoinedOrdinaryWindows
import SparseLienard.R48Valley.BalancedCoordinates
import SparseLienard.R48Valley.SecondHyperbolicSupport
import SparseLienard.R48Valley.RetainedTests
import SparseLienard.R48Valley.SecondDepthTests

/-! Two consecutive six-window blocks on the same literal two-valley
field at its unique ordinary-limit balance. The old ordinates are also
tested on the balanced one-valley reference, at the same final dilation. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
attribute [local irreducible] evenPoly oddPoly slopePoly field preparedPolynomial preparedBalance ordinaryLimit

theorem second_insertion_joint_windows :
    ∀ᶠ n : ℕ in atTop, Odd n → ∀ j : Fin 4,
      let E := evenPoly n
      let Q := oddPoly n j
      let m := 129*n
      let ω := Q.leadingCoeff/|Q.leadingCoeff|
      ∃ H K : Fin 7 → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧ StrictMono K ∧ (∀ i, 0<K i) ∧
      ∀ᶠ S : ℝ in atTop, let F := insertedEvenPoly E.eraseLead E.leadingCoeff (n+3) S
        let G := insertedOddPoly Q.eraseLead Q.leadingCoeff (n+3) 0 S
        let h := fun i => E.leadingCoeff*S^(e (n+3)+2)*K i
        let D := fun i => (depthNode i)^n
        let V := fun i => S^(e (n+3)+2)*(E.leadingCoeff*(depthNode i)^(n+3))
        (∀ i l, H i<h l) ∧ (∀ i l, D i<V l) ∧ StrictMono V ∧
        ∀ b : ℝ, 0<b → ∀ᶠ T : ℝ in atTop,
          let Y := fun i => T^(2*m)*H i
          let Z := fun i => T^(2*m)*h i
          let W₀ := preparedPolynomial E Q m T b (preparedBalance E Q m T b)
          let W := preparedPolynomial F G m T b (preparedBalance F G m T b)
          (∀ a, ordinaryLimit (preparedPolynomial F G m T b a) 1 1=ordinaryLimit (preparedPolynomial F G m T b a) 1 (-1)
            ↔ a=preparedBalance F G m T b) ∧
          W=nextBalancedField (rescaled E T (T^(2*m))) (rescaled Q T (b*T^(2*m-1))) (n+3) m (T*S) ∧
          ordinaryLimit W 1 1=ordinaryLimit W 1 (-1) ∧ ordinaryLimit W₀ 1 1=ordinaryLimit W₀ 1 (-1) ∧
          (∀ i, SignedPositiveHits W₀ (Y i) ((-1:ℝ)^i.val) ((-1:ℝ)^i.val)) ∧
          (∀ i, SignedPositiveHits W (Y i) ((-1:ℝ)^i.val) ((-1:ℝ)^i.val)) ∧
          (∀ i, SignedPositiveHits W (Z i) ((-1:ℝ)^i.val*ω) ((-1:ℝ)^i.val*ω)) ∧
          (∀ i, SignedIncomingHits W (-(T^(2*m)*D i)) ((-1:ℝ)^i.val)) ∧
          (∀ i, SignedIncomingHits W (-(T^(2*m)*V i)) ((-1:ℝ)^i.val*ω)) ∧
          OrdinaryWindowRealization W m
            (Fin.append (fun i : Fin 6 => Y i.castSucc) (fun i : Fin 6 => Z i.castSucc))
            (Fin.append (fun i : Fin 6 => Y i.succ) (fun i : Fin 6 => Z i.succ)) := by
  obtain ⟨N,step⟩ := second_signed_action_tests.exists_forall_of_atTop
  filter_upwards [second_retained_action_tests,second_depth_integral_tests,physical_landing,
    eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n retained depths landing large hn
  intro on j
  let E := evenPoly n
  let Q := oddPoly n j
  let m := 129*n
  let ω := Q.leadingCoeff/|Q.leadingCoeff|
  obtain ⟨H,hord,hpos,reference,old⟩ := retained on j
  obtain ⟨D₀⟩ := landing
  obtain ⟨O,points⟩ := D₀.first_portrait hn
  obtain ⟨prep,de,dq⟩ := isolated_preparation_profile hn on j
  have fall := D₀.shape.descent (left_mem_Icc.mpr D₀.shape.crest_lt_floor.le)
    (right_mem_Icc.mpr D₀.shape.crest_lt_floor.le) D₀.shape.crest_lt_floor
  obtain ⟨K,kord,kpos,newTests⟩ := step (n+3) (by omega) E Q prep de dq O (by simpa [points] using fall)
  have huge := tendsto_const_nhds.pos_mul_atTop prep.leading (tendsto_pow_atTop (α := ℝ) (show e (n+3)+2≠0 by omega))
  have sep (i l : Fin 7) := (huge.atTop_mul_const (kpos l)).eventually_gt_atTop (H i)
  refine ⟨H,K,hord,hpos,kord,kpos,?_⟩
  filter_upwards [old,newTests,depths on j,eventually_all.mpr (fun i => eventually_all.mpr (sep i)),
    eventually_gt_atTop (0:ℝ)] with S first second depth apart sp
  let F := insertedEvenPoly E.eraseLead E.leadingCoeff (n+3) S
  let G := insertedOddPoly Q.eraseLead Q.leadingCoeff (n+3) 0 S
  let h := fun i => E.leadingCoeff*S^(e (n+3)+2)*K i
  let D := fun i => (depthNode i)^n
  let V := fun i => S^(e (n+3)+2)*(E.leadingCoeff*(depthNode i)^(n+3))
  obtain ⟨profile,ord,above,each⟩ := second
  obtain ⟨axis,ez,qz⟩ := profile.axis_data
  have hp (i) : 0<h i := axis ▸ above i
  change F.derivative.eval 0=0 at ez
  have gd (x : ℝ) : F.derivative.eval x=x*F.derivative.divX.eval x := by
    simpa only [ez,sub_zero] using (divX_eval_sub_axis F.derivative x).symm
  refine ⟨apart,depth.1,depth.2.1,fun b bp => ?_⟩
  have oldHits := profile.balanced_hits gd H (fun i => (-1:ℝ)^i.val) _ hpos (first ez qz) bp
  have newHits := profile.balanced_hits gd h (fun i => (-1:ℝ)^i.val*ω) _ hp each bp
  have oldDepth := profile.balanced_depth_list D _ (fun i => pow_pos (depthNode_positive i) _) depth.2.2.1 bp
  have newDepth := profile.balanced_depth_list V _ (fun i =>
    mul_pos (pow_pos sp _) (mul_pos prep.leading (pow_pos (depthNode_positive i) _))) depth.2.2.2 bp
  filter_upwards [reference b bp,oldHits,newHits,oldDepth,newDepth,eventually_gt_atTop (0:ℝ)] with T base firstHits lastHits neg neg' tp
  let lam := preparedBalance F G m T b
  let W := preparedPolynomial F G m T b lam
  have scale : 0<T^(2*m) := pow_pos tp _
  obtain ⟨dvd,flights⟩ := prepared_all_flights profile.seed_min profile.even_low profile.odd_low profile.coefficient
    profile.positive profile.degree profile.even_eval profile.odd_eval tp b lam
  refine ⟨firstHits.1,joint_balance_coordinates de dq tp bp S,(firstHits.1 _).mpr rfl,base.1,base.2,firstHits.2,lastHits.2,neg,neg',?_⟩
  apply joined_ordinary_windows dvd profile.seed_min profile.seed_odd flights
    (fun i => T^(2*m)*H i) (fun i => T^(2*m)*h i)
    (fun i l lt => mul_lt_mul_of_pos_left (hord lt) scale)
    (fun i l lt => mul_lt_mul_of_pos_left (ord lt) scale)
    (fun i => mul_pos scale (hpos i)) (fun i => mul_pos scale (hp i))
    (fun i l => mul_lt_mul_of_pos_left (apart i l) scale) 1 ω
  · intro i
    simpa only [one_mul] using (firstHits.2 i).ordinary_sign
  · intro i
    rw [← mul_assoc ((-1:ℝ)^i.val) ω]
    exact (lastHits.2 i).ordinary_sign

/-- On the exact eleven-power support a single nonempty open set of
coefficient vectors realizes all twelve ordinary windows hyperbolically. -/
theorem second_insertion_open_twelve :
    ∀ᶠ n : ℕ in atTop, Odd n → ∀ j : Fin 4, openRealization (secondInsertionSupport n j) 12 := by
  filter_upwards [second_insertion_joint_windows,eventually_gt_atTop (0:ℕ)] with n both hn
  intro on j
  obtain ⟨_,_,_,_,_,_,scales⟩ := both on j
  obtain ⟨S,step,sp⟩ := (scales.and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨T,marks,tp⟩ := ((step.2.2.2 1 zero_lt_one).and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨_,_,_,_,_,_,_,_,_,windows⟩ := marks
  have openSet := windows.open_family
  rwa [second_prepared_support hn on j sp tp zero_lt_one] at openSet

end SparseLienard.R48Valley
