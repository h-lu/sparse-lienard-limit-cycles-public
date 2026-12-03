import SparseLienard.ContinuedValleyHistory
import SparseLienard.CriticalPortrait
import SparseLienard.PreparedValleyTests
import SparseLienard.TranslationVariation
import SparseLienard.AmplitudeArcMotion
import SparseLienard.MarkedValleyStage
import SparseLienard.PreparationDilation

/-! An independent even polynomial of degree fourteen with four
specified critical radii. A positive launch between the outer floor
and crest gives two strictly signed physical hit differences. -/
noncomputable section
namespace SparseLienard.Examples
open Set Filter Polynomial
open scoped Topology
set_option maxHeartbeats 650000

def twoValleyEven : ℝ[X] := C 5*X^14-C 1085*X^12+C 80703*X^10-C 2367260*X^8+C 24192000*X^6
def twoValleyWeight : ℝ[X] := C 70*X^4*(X^2-C 16)*(X^2-C 25)*(X^2-C 64)*(X^2-C 81)

private theorem slope (x : ℝ) : twoValleyEven.derivative.eval x=x*twoValleyWeight.eval x := by
  norm_num [twoValleyEven,twoValleyWeight,derivative_C_mul_X_pow]; ring

private theorem critical (x : ℝ) (xp : 0<x) :
    twoValleyEven.derivative.eval x=0 ↔ x=4 ∨ x=5 ∨ x=8 ∨ x=9 := by
  have ne (z : ℝ) (zp : 0<z) : x^2-z^2=0 ↔ x=z := by
    rw [sq_sub_sq,mul_eq_zero,or_iff_right (add_pos xp zp).ne',sub_eq_zero]
  have n4 := ne 4 (by norm_num)
  have n5 := ne 5 (by norm_num)
  have n8 := ne 8 (by norm_num)
  have n9 := ne 9 (by norm_num)
  norm_num at n4 n5 n8 n9
  rw [slope]
  simp only [twoValleyWeight,eval_mul,eval_sub,eval_pow,eval_X,eval_C,mul_eq_zero,pow_eq_zero_iff (by decide : 4≠0)]
  norm_num [xp.ne',n4,n5,n8,n9,or_assoc]

private theorem shape : TwoValleys twoValleyEven 4 5 8 9 := by
  have deg : twoValleyEven.natDegree=14 := by unfold twoValleyEven; compute_degree!
  have lc : twoValleyEven.leadingCoeff=5 := by rw [leadingCoeff,deg]; unfold twoValleyEven; compute_degree!
  apply twoValleys_of_critical_data (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [twoValleyEven]) (by norm_num [twoValleyEven]) (by norm_num [twoValleyEven]) (by norm_num [twoValleyEven])
    (twoValleyEven.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp (by omega)) (by rw [lc]; norm_num)) critical

private theorem preparation : PreparationProfile twoValleyEven (X*twoValleyWeight) 3 := by
  let E := twoValleyEven
  let g := twoValleyWeight
  have ed : X^6∣E := ⟨C 5*X^8-C 1085*X^6+C 80703*X^4-C 2367260*X^2+C 24192000,by dsimp [E,twoValleyEven]; ring⟩
  have odd : X^5∣X*g := ⟨C 70*(X^2-C 16)*(X^2-C 25)*(X^2-C 64)*(X^2-C 81),by dsimp [g,twoValleyWeight]; ring⟩
  have deg : E.natDegree=14 := by dsimp [E,twoValleyEven]; compute_degree!
  have lc : E.leadingCoeff=5 := by change twoValleyEven.leadingCoeff=5; rw [leadingCoeff,show twoValleyEven.natDegree=14 from deg]; unfold twoValleyEven; compute_degree!
  have tail := E.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp (by omega)) (by rw [lc]; norm_num)
  have lo {P : ℝ[X]} {d : ℕ} (dvd : X^d∣P) (i : ℕ) (hi : i∈P.support) : d ≤ i :=
    le_of_not_gt fun no => (mem_support_iff.mp hi) (X_pow_dvd_iff.mp dvd i no)
  refine ⟨by decide,by decide,lo ed,lo odd,?_,?_,?_,by rw [show twoValleyEven.leadingCoeff=5 from lc]; norm_num,?_,?_⟩
  · norm_num [twoValleyEven,C_mul_X_pow_eq_monomial,coeff_monomial]
  · apply positive_of_positive_critical_values (by norm_num [E,twoValleyEven]) tail
    intro x xp root
    rcases (critical x xp).mp root with rfl|rfl|rfl|rfl <;> norm_num [E,twoValleyEven]
  · rw [show twoValleyEven.natDegree=14 from deg]; unfold twoValleyWeight; compute_degree!
  · intro x; simp only [twoValleyEven,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C]; ring
  · intro x; simp only [twoValleyWeight,eval_sub,eval_mul,eval_pow,eval_X,eval_C]; ring

/-- A two-valley witness retains the visit to the first floor and the
moving landing used to reach the second one. -/
theorem two_valley_outer_mark : SignedArcMark twoValleyEven (X*twoValleyWeight) 500000000000 1 := by
  let E := twoValleyEven
  let g := twoValleyWeight
  let Q := X*g
  let h : ℝ := 500000000000
  obtain ⟨a,al,old⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ)≤4) E.continuous.continuousOn
    (show E.eval 5∈Ioo (E.eval 0) (E.eval 4) by norm_num [E,twoValleyEven])
  obtain ⟨l,ll,land⟩ := intermediate_value_Ioo (by norm_num : (5:ℝ)≤8) E.continuous.continuousOn
    (show E.eval 9∈Ioo (E.eval 5) (E.eval 8) by norm_num [E,twoValleyEven])
  obtain ⟨v,vl,hit⟩ := intermediate_value_Ioo (by norm_num : (9:ℝ)≤10) E.continuous.continuousOn
    (show h∈Ioo (E.eval 9) (E.eval 10) by norm_num [h,E,twoValleyEven])
  have mid : h<E.eval 8 := by norm_num [h,E,twoValleyEven]
  have above : E.eval 9<h := by norm_num [h,E,twoValleyEven]
  have no_first (x : ℝ) (hx : x∈Ioo 0 4) : E.derivative.eval x≠0 := by
    intro root
    rcases (critical x hx.1).mp root with rfl|rfl|rfl|rfl <;> norm_num at hx
  have descent (p c : ℝ) (pair : (p=4 ∧ c=5) ∨ (p=8 ∧ c=9)) (x : ℝ) (hx : x∈Ioo p c) :
      E.derivative.eval x≠0 := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      have xp : 0<x := lt_trans (by norm_num) hx.1 <;> intro root <;>
      rcases (critical x xp).mp root with rfl|rfl|rfl|rfl <;> norm_num at hx
  let bend : ValleyBend E 0 4 5 := ⟨shape.first_pos,shape.first_lt,shape.first_rise,shape.first_fall,shape.first_critical,no_first⟩
  let H : RegularValleyHistory E 5 := .snoc .axis bend (descent 4 5 (.inl ⟨rfl,rfl⟩)) a al old
  let M := shape.outer.mark H (descent 8 9 (.inr ⟨rfl,rfl⟩)) ll land hit
    (shape.before (by norm_num [h,twoValleyEven])) above.ne' mid.ne (fun no => (above.not_gt no).elim) (fun _ => vl.1)
  have gn : g≠0 := by intro zero; have eq := congrArg (Polynomial.eval (1:ℝ)) zero; norm_num [g,twoValleyWeight] at eq
  have inc := strictMono_translation_variation gn
  have u0 : radialVariation g Q 0=0 := by simp [radialVariation]
  have extra : 0<radialVariation g Q a := u0 ▸ inc al.1
  have skip := inc ll.1
  have finalRise := inc vl.1
  have A : Q.eval 5=0 := by norm_num [Q,g,twoValleyWeight]
  have C : Q.eval 9=0 := by norm_num [Q,g,twoValleyWeight]
  have weight : E.derivative.divX=g := radialWeight_eq slope
  have ur : H.actual.offset g Q=radialVariation g Q a-radialVariation g Q 5 := by
    simp [H,RegularValleyHistory.actual,ValleyBend.complete,ValleyHistory.offset,A]
  refine Or.inr ⟨M,?_⟩
  have values : M.values Q=(radialVariation g Q a-radialVariation g Q 5+radialVariation g Q l,
      radialVariation g Q a-radialVariation g Q 5+radialVariation g Q l+radialVariation g Q v-radialVariation g Q 9) := by
    change lastValleyValues h (E.eval 9) (E.eval 8) (H.actual.offset E.derivative.divX Q)
      (radialVariation E.derivative.divX Q v)
      (radialVariation E.derivative.divX Q l+E.derivative.divX.eval l*Q.eval 9)
      (radialVariation E.derivative.divX Q 9)=_
    simp only [weight,lastValleyValues,above.not_gt,mid,ite_false,ite_true,ur,C,mul_zero,add_zero]
  change 0<1*(M.values Q).1 ∧ 0<1*(M.values Q).2
  rw [values]
  dsimp only [Q] at *
  constructor <;> linarith only [extra,skip,finalRise]

/-- Moving both floor heights in the independent degree-fourteen profile
preserves its outer fixed-height test. Each perturbed preparation gives
both strict physical signs at its own exact ordinary balance. -/
theorem two_valley_moving_amplitude :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ b : ℝ, 0<b → ∀ᶠ T : ℝ in atTop,
      let E := C (1+t)*twoValleyEven
      let Q := X*twoValleyWeight
      let P := preparedPolynomial E Q 3 T b (preparedBalance E Q 3 T b)
      ordinaryLimit P 1 1=ordinaryLimit P 1 (-1) ∧ SignedPositiveHits P (T^6*500000000000) 1 1 := by
  have deg : twoValleyEven.natDegree=14 := by unfold twoValleyEven; compute_degree!
  have grow := twoValleyEven.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp (by omega)) preparation.leading.le
  filter_upwards [amplitude_signed_mark grow two_valley_outer_mark,lt_mem_nhds (by norm_num : (-1:ℝ)<0)]
    with t mark lt
  intro b bp
  have P : PreparationProfile (C (1+t)*twoValleyEven) (X*twoValleyWeight) 3 := by
    simpa [rescaled] using preparation.dilate (A := 1) (B := 1+t) (C := 1) zero_lt_one (by linarith) one_ne_zero
  obtain ⟨_,ez,qz⟩ := P.axis_data
  have gd (x : ℝ) : (C (1+t)*twoValleyEven).derivative.eval x=x*(C (1+t)*twoValleyEven).derivative.divX.eval x := by
    simpa only [ez,sub_zero] using (divX_eval_sub_axis (C (1+t)*twoValleyEven).derivative x).symm
  have actual := P.balanced_hits gd (fun _ : Unit => 500000000000) (fun _ => 1) (fun _ => 1)
    (fun _ => by norm_num) (fun _ => mark.action_test ez qz) bp
  exact actual.mono fun _ hits => ⟨(hits.1 _).mpr rfl,hits.2 ()⟩

/-- At ordinary launch and incoming height `500000000000*T⁶`, the two
balanced half-flight and incoming differences have strict opposite
right-minus-left signs. All comparisons concern actual trajectories. -/
theorem two_valley_balanced_translation {b : ℝ} (bp : 0<b) :
    ∀ᶠ T : ℝ in atTop,
      let E := twoValleyEven
      let Q := X*twoValleyWeight
      let F := preparedPolynomial E Q 3 T b (preparedBalance E Q 3 T b)
      ordinaryLimit F 1 1=ordinaryLimit F 1 (-1) ∧ SignedPositiveHits F (T^6*500000000000) 1 1 := by
  have data := preparation
  obtain ⟨_,ez,qz⟩ := data.axis_data
  have signed := two_valley_outer_mark.action_test ez qz
  have gd (x : ℝ) : twoValleyEven.derivative.eval x=x*twoValleyEven.derivative.divX.eval x := by
    simpa only [ez,sub_zero] using (divX_eval_sub_axis twoValleyEven.derivative x).symm
  have actual := data.balanced_hits gd (fun _ : Unit => 500000000000) (fun _ => 1) (fun _ => 1)
    (fun _ => by norm_num) (fun _ => signed) bp
  exact actual.mono fun _ hits => ⟨(hits.1 _).mpr rfl,hits.2 ()⟩

/-- The first middle chamber and the second middle chamber have signed
physical transfers on exactly the same balanced degree-fourteen preparation. -/
theorem two_valley_inner_outer_translation {b : ℝ} (bp : 0<b) :
    ∀ᶠ T : ℝ in atTop, let E := twoValleyEven
      let Q := X*twoValleyWeight
      let P := preparedPolynomial E Q 3 T b (preparedBalance E Q 3 T b)
      ordinaryLimit P 1 1=ordinaryLimit P 1 (-1) ∧
        SignedPositiveHits P (T^6*10000000000) 1 1 ∧ SignedPositiveHits P (T^6*500000000000) 1 1 := by
  let E := twoValleyEven
  let g := twoValleyWeight
  let Q := X*g
  let h : ℝ := 10000000000
  obtain ⟨a,al,land⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ)≤4) E.continuous.continuousOn
    (show E.eval 5∈Ioo (E.eval 0) (E.eval 4) by norm_num [E,twoValleyEven])
  obtain ⟨v,vl,hit⟩ := intermediate_value_Ioo (by norm_num : (5:ℝ)≤6) E.continuous.continuousOn
    (show h∈Ioo (E.eval 5) (E.eval 6) by norm_num [h,E,twoValleyEven])
  have regular (x : ℝ) (hx : x∈Ioo 0 4) : E.derivative.eval x≠0 := by
    intro eq
    rcases (critical x hx.1).mp eq with rfl|rfl|rfl|rfl <;> norm_num at hx
  have lo : E.eval 5<h := by norm_num [E,h,twoValleyEven]
  have hi : h<E.eval 4 := by norm_num [E,h,twoValleyEven]
  have t := shape.inner_action_test (g := g) (Q := Q) regular al land hit
    (by norm_num [h,twoValleyEven]) (vl.2.trans (by norm_num)) (by norm_num [h,twoValleyEven])
    lo.ne' hi.ne (fun bad => (lo.not_gt bad).elim) (fun _ => vl.1) (by simp [Q]) slope
  have gn : g≠0 := by intro eq; have test := congrArg (Polynomial.eval (1:ℝ)) eq; norm_num [g,twoValleyWeight] at test
  have inc := strictMono_translation_variation gn
  have u0 : radialVariation g Q 0=0 := by simp [radialVariation]
  have apos : 0<radialVariation g Q a := u0 ▸ inc al.1
  have gain : radialVariation g Q 5<radialVariation g Q v := inc vl.1
  have q5 : Q.eval 5=0 := by norm_num [Q,g,twoValleyWeight]
  change twoValleyEven.eval 5<h at lo
  change h<twoValleyEven.eval 4 at hi
  dsimp only at t
  simp only [lastValleyValues,lo.not_gt,hi,ite_false,ite_true,q5,mul_zero,add_zero,zero_add] at t
  have inner := preparation.balanced_hits slope (fun _ : Unit => h) (fun _ => 1) (fun _ => 1)
    (fun _ => by norm_num [h]) (fun _ => ⟨_,_,t,by linarith only [apos],by linarith only [apos,gain]⟩) bp
  filter_upwards [inner,two_valley_balanced_translation bp] with T inside outside
  exact ⟨outside.1,inside.2 (),outside.2⟩

/-- The first completed offset stays strictly negative when the odd
profile acquires a fifth-power term. The history ends at the actual
first floor; its moving-level endpoint term is included in the limit. -/
theorem two_valley_continued_offset :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ H : ValleyHistory twoValleyEven 5,
      H.offset twoValleyWeight (X*twoValleyWeight+C t*X^5)<0 := by
  let E := twoValleyEven
  let g := twoValleyWeight
  let Q := X*g
  let F := E.map C
  let W := Q.map C+C X*X^5
  have fe (t : ℝ) : specialize F t=E := specialize_constant ..
  have we (t : ℝ) : specialize W t=Q+C t*X^5 := by
    rw [show W=Q.map C+C X*X^5 from rfl,specialize_add,specialize_constant]
    simp [specialize]
  have wz : specialize W 0=Q := by simp [we]
  obtain ⟨a,loc,land⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ)≤4) E.continuous.continuousOn
    (show E.eval 5∈Ioo (E.eval 0) (E.eval 4) by norm_num [E,twoValleyEven])
  have regular (x : ℝ) (hx : x∈Ioo 0 4) : E.derivative.eval x≠0 := by
    intro eq
    rcases (critical x hx.1).mp eq with rfl|rfl|rfl|rfl <;> norm_num at hx
  let bend : ValleyBend E 0 4 5 := ⟨shape.first_pos,shape.first_lt,shape.first_rise,shape.first_fall,shape.first_critical,regular⟩
  let base : ValleyBend (specialize F 0) 0 4 5 := fe 0 ▸ bend
  let hist := ContinuedValleyHistory.axis (𝓝 (0:ℝ)) F W id
  obtain ⟨K⟩ := hist.snoc tendsto_id (tendsto_const_nhds (x := (4:ℝ))) (tendsto_const_nhds (x := (5:ℝ))) base loc
    (by simpa only [fe] using land) (.of_forall fun t => by simpa only [fe] using bend)
  have weight : E.derivative.divX=g := radialWeight_eq slope
  have q5 : Q.eval 5=0 := by norm_num [Q,g,twoValleyWeight]
  have gn : g≠0 := by intro eq; have ev := congrArg (Polynomial.eval (1:ℝ)) eq; norm_num [g,twoValleyWeight] at ev
  have neg : radialVariation g Q a-radialVariation g Q 5<0 := sub_neg.mpr
    (strictMono_translation_variation gn (loc.2.trans (by norm_num)))
  have limit := K.offset_limit
  dsimp only [ValleyBend.complete,ValleyHistory.offset] at limit
  simp only [fe,wz,weight,q5,mul_zero,add_zero,zero_add] at limit
  filter_upwards [K.realized,limit.eventually_lt_const neg] with t realHit before
  have result : ∃ H : ValleyHistory (specialize F t) 5,
      H.offset (specialize F t).derivative.divX (specialize W t)<0 := by
    obtain ⟨H,eq⟩ := realHit
    exact ⟨H,eq.trans_lt before⟩
  rw [fe t,we t,weight] at result
  exact result

end SparseLienard.Examples
