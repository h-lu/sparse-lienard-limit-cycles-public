module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.SecondValleyTests
public import SparseLienard.R48Valley.BalancedIsolated
public import SparseLienard.PreparationDilation
public import SparseLienard.PreparedHyperbolicity

public section

/-! The new seven positive tests after a second insertion, on the same
finite, exactly balanced preparation. The six ordinary brackets give
six isolated periodic images, with no multiplier assertion. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial Hilbert16Target
open scoped Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 480000
attribute [local irreducible] evenPoly oddPoly slopePoly field preparedBalance preparedPolynomial ordinaryLimit

theorem Landing.first_portrait {n : ℕ} (D : Landing n) (hn : 0<n) :
    ∃ O : CriticalPortrait (evenPoly n) 2, O.radius= ![D.p,D.c] := by
  obtain ⟨roots,peak,floor⟩ := D.simple_extrema hn
  have pp := D.shape.crest_pos
  have cp := pp.trans D.shape.crest_lt_floor
  refine ⟨⟨![D.p,D.c],?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exact D.shape.crest_lt_floor
  · intro i; fin_cases i
    · exact pp
    · exact cp
  · intro i; fin_cases i
    · exact (roots _ pp).mpr (.inl rfl)
    · exact (roots _ cp).mpr (.inr rfl)
  · intro i; fin_cases i
    · exact peak.ne
    · exact floor.ne'
  · intro i; fin_cases i
    · exact evenPoly_pos n pp
    · exact evenPoly_pos n cp
  · rw [(isolated_support (j := 0) (by decide) hn).1]
    exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))

theorem isolated_preparation_profile {n : ℕ} (hn : 0<n) (on : Odd n) (j : Fin 4) :
    PreparationProfile (evenPoly n) (oddPoly n j) (129*n) ∧
    (evenPoly n).natDegree=e (n+3)+2 ∧ (oddPoly n j).natDegree=e (n+3)+1 := by
  obtain ⟨el,ql,ec⟩ := isolated_low_data hn j
  have hj : j.val ≤ 3 := by omega
  obtain ⟨d,lead⟩ := isolated_even_degree_leading hn
  obtain ⟨dq,_,_,_⟩ := isolated_depth_data hn hj
  obtain ⟨even,odd⟩ := isolated_parity hn hj
  have qtop : (oddPoly n j).natDegree=258*n+774-1 := by
    apply eq_natDegree_of_le_mem_support (by omega : (oddPoly n j).natDegree ≤ 258*n+774-1)
    rw [(isolated_support hj hn).2]; simp
  refine ⟨⟨by omega,(by decide : Odd 129).mul on,el,ql,ec.symm ▸ zero_lt_one,fun x => evenPoly_pos n,
    dq.trans_eq d.symm,lead,even,odd⟩,d.trans ?_,qtop.trans ?_⟩ <;> dsimp [e] <;> omega

/-- Any positive dilation of the frozen first block can be used as the
base. At every sufficiently distant second insertion, reprepare once:
one bounded low coefficient balances both sides at all seven new
launches. Their ordinary and incoming gaps alternate. -/
theorem second_insertion_new_cycles :
    ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (A b₀ : ℝ), 0<A → 0<b₀ →
      let m := 129*n
      let E := rescaled (evenPoly n) A (A^(258*n))
      let Q := rescaled (oddPoly n j) A (b₀*A^(258*n-1))
      let ω := Q.leadingCoeff/|Q.leadingCoeff|
      ∃ H : Fin 7 → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧
      ∀ᶠ S : ℝ in atTop, let F := insertedEvenPoly E.eraseLead E.leadingCoeff (n+3) S
        let G := insertedOddPoly Q.eraseLead Q.leadingCoeff (n+3) 0 S
        let h := fun i => E.leadingCoeff*S^(e (n+3)+2)*H i
        ∀ b : ℝ, 0<b → ∀ᶠ T : ℝ in atTop,
          let W := preparedPolynomial F G m T b (preparedBalance F G m T b)
          let y := fun i => T^(2*m)*h i
          ordinaryLimit W 1 1=ordinaryLimit W 1 (-1) ∧
          (∀ i, SignedPositiveHits W (y i) ((-1:ℝ)^i.val*ω) ((-1:ℝ)^i.val*ω)) ∧
          openRealization (insert m W.support) 6 ∧
          ∃ O : Fin 6 → Set Plane, Function.Injective O ∧ ∀ i, PeriodicOrbit (field W 1) (O i) ∧
            IsolatedOrbit (field W 1) (O i) ∧ ∃ v∈Ioo (y i.castSucc) (y i.succ), O i∩upperAxis={axis v} := by
  obtain ⟨N,next⟩ := second_signed_action_tests.exists_forall_of_atTop
  filter_upwards [physical_landing,eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n landing hnlarge hn
  intro on j A b₀ ap b₀p
  obtain ⟨D⟩ := landing
  obtain ⟨O,pts⟩ := D.first_portrait hn
  obtain ⟨old,de,dq⟩ := isolated_preparation_profile hn on j
  let d := 258*n
  let E := rescaled (evenPoly n) A (A^d)
  let Q := rescaled (oddPoly n j) A (b₀*A^(d-1))
  have tp : 0<A^d := pow_pos ap _
  have qp : 0<b₀*A^(d-1) := mul_pos b₀p (pow_pos ap _)
  let C := O.dilate ap tp
  have data := old.dilate ap tp qp.ne'
  have fall := D.shape.descent (left_mem_Icc.mpr D.shape.crest_lt_floor.le) (right_mem_Icc.mpr D.shape.crest_lt_floor.le) D.shape.crest_lt_floor
  have gap : E.eval (C.radius 1)<E.eval (C.radius 0) := by
    change E.eval (A*O.radius 1)<E.eval (A*O.radius 0)
    simpa [E,pts,mul_div_cancel_left₀ _ ap.ne'] using mul_lt_mul_of_pos_left fall tp
  obtain ⟨H,inc,pos,tests⟩ := next (n+3) (by omega) E Q data
    ((natDegree_rescaled _ ap.ne' tp.ne').trans de) ((natDegree_rescaled _ ap.ne' qp.ne').trans dq) C gap
  refine ⟨H,inc,pos,?_⟩
  filter_upwards [tests] with S step
  dsimp only
  let F := insertedEvenPoly E.eraseLead E.leadingCoeff (n+3) S
  let G := insertedOddPoly Q.eraseLead Q.leadingCoeff (n+3) 0 S
  let h := fun i => E.leadingCoeff*S^(e (n+3)+2)*H i
  let ω := Q.leadingCoeff/|Q.leadingCoeff|
  obtain ⟨profile,order,above,each⟩ := step
  have hm := profile.seed_min
  have ed := (pow_dvd_pow X (by omega : 2 ≤ 2*(129*n))).trans (dvd_X_pow_of_support_lower profile.even_low)
  obtain ⟨axis,der⟩ : F.eval 0=0 ∧ F.derivative.eval 0=0 := (double_zero_iff _).mp ed
  have gd (x : ℝ) : F.derivative.eval x=x*F.derivative.divX.eval x := by
    simpa only [der,sub_zero] using (divX_eval_sub_axis F.derivative x).symm
  choose vo vi actions signs using each
  intro b bp
  have pos' (i : Fin 7) : 0<h i := axis ▸ above i
  have various := profile.balanced_positive_list gd h vo vi (fun i => (-1:ℝ)^i.val*ω) ω order pos' actions signs bp
  filter_upwards [various,eventually_gt_atTop (0:ℝ)] with T marks tp
  refine ⟨marks.1,marks.2.1,?_,marks.2.2⟩
  exact profile.open_of_hits tp (fun i => T^(2*(129*n))*h i) (fun i k ik => mul_lt_mul_of_pos_left (order ik) (pow_pos tp _))
    (fun i => mul_pos (pow_pos tp _) (pos' i)) ω _ marks.2.1

end SparseLienard.R48Valley
