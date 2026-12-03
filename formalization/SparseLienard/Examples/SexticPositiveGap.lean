import SparseLienard.PreparedIncomingSigns
import SparseLienard.PreparedOrdinarySigns
import SparseLienard.OldArcContinuation

/-! A separate sextic with crest one and floor three halves. There is a strict
incoming gap comparison below the floor and a strict ordinary gap
comparison between floor and crest for bounded seed coefficients. -/
noncomputable section
namespace SparseLienard.Examples
open Set Filter Polynomial MeasureTheory
open scoped Topology

def sexticValley : ℝ[X] := C 8*X^6-C 39*X^4+C 54*X^2
private def weight : ℝ[X] := C 48*X^4-C 156*X^2+C 108

private theorem formula (x : ℝ) : sexticValley.eval x=8*x^6-39*x^4+54*x^2 := by simp [sexticValley]
private theorem slope (x : ℝ) : sexticValley.derivative.eval x=x*weight.eval x := by
  simp [sexticValley,weight,derivative_sub,derivative_add]; ring
private theorem factor (x : ℝ) : deriv sexticValley.eval x=12*x*(x^2-1)*(4*x^2-9) := by
  rw [(sexticValley.hasDerivAt x).deriv,slope]; simp [weight]; ring

private theorem shape : OneValley sexticValley.eval 1 (3/2) := by
  refine oneValley_of_derivative_signs (by norm_num) (by norm_num) sexticValley.continuous ?_ ?_ ?_
  · intro x hx; rw [factor]; have bnd : x^2<1 := by nlinarith only [mul_pos (sub_pos.mpr hx.2) (show 0<1+x by linarith [hx.1])]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity [hx.1]) (by linarith)) (by linarith)
  · intro x hx; rw [factor]
    have lo : 1<x^2 := by nlinarith only [mul_pos (sub_pos.mpr hx.1) (show 0<x+1 by linarith [hx.1])]
    have hi := mul_pos (sub_pos.mpr hx.2) (show 0<3/2+x by linarith [hx.1])
    exact mul_neg_of_pos_of_neg (mul_pos (by positivity [show 0<x by linarith [hx.1]]) (by linarith)) (by nlinarith)
  · intro x hx; rw [factor]
    have lo := mul_pos (sub_pos.mpr hx) (show 0<x+3/2 by linarith)
    exact mul_pos (mul_pos (by positivity [show 0<x by linarith]) (by nlinarith)) (by nlinarith)

private theorem positive_arc {v : ℝ} (vp : 0<v) (v1 : v≤1) : 0<radialVariation weight (X^3) v := by
  unfold radialVariation
  apply intervalIntegral.intervalIntegral_pos_of_pos_on ((weight*(X^3).derivative-weight.derivative*X^3).continuous.intervalIntegrable _ _) _ vp
  intro x hx
  have b1 : x^2<1 := by nlinarith only [mul_pos (show 0<1-x by linarith only [hx.2,v1]) (show 0<1+x by linarith [hx.1])]
  have b2 : x^4<1 := by nlinarith only [mul_pos (sub_pos.mpr b1) (show 0<1+x^2 by positivity)]
  have val : (weight*(X^3).derivative-weight.derivative*X^3).eval x=x^2*(324-156*x^2-48*x^4) := by
    simp [weight,derivative_sub,derivative_add]; ring
  rw [val]; exact mul_pos (sq_pos_of_pos hx.1) (by linarith)

private theorem deg : sexticValley.natDegree=6 := by unfold sexticValley; compute_degree!
private theorem lc : sexticValley.leadingCoeff=8 := by rw [leadingCoeff,deg]; unfold sexticValley; compute_degree!
private theorem e2 : X^2∣sexticValley := ⟨C 8*X^4-C 39*X^2+C 54,by unfold sexticValley; ring⟩

set_option maxHeartbeats 800000 in
theorem sextic_positive_incoming_gap (b B : ℝ) (bp : 0<b) (bn : 0≤B) :
    ∀ᶠ T : ℝ in atTop, ∀ lam : ℝ, |lam|≤B →
      let P := preparedPolynomial sexticValley (X^3) 5 T b lam
      ∃ yp ym : ℝ, PhysicalIncomingMark P 1 (T^10*(179/16)) yp ∧
        PhysicalIncomingMark P (-1) (T^10*(179/16)) ym ∧
        ordinaryLimit P 1 1-yp < ordinaryLimit P 1 (-1)-ym := by
  have floor : sexticValley.eval (3/2)=243/16 := by norm_num [formula]
  have node : sexticValley.eval (1/2)=179/16 := by norm_num [formula]
  obtain ⟨a,aa,land⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ)≤1) sexticValley.continuous.continuousOn
    (show sexticValley.eval (3/2)∈Ioo (sexticValley.eval 0) (sexticValley.eval 1) by norm_num [formula])
  have U := positive_arc (v := (1/2:ℝ)) (by norm_num) (by norm_num)
  have f := shape.initial_values (g := weight) (Q := X^3) (show (1/2:ℝ)∈Icc 0 1 by norm_num) (by rw [node,floor]; norm_num)
  rw [node] at f
  have actual := shape.prepared_incoming_sign (Q := X^3) (m := 5) (sign := 1) aa land slope
    (by rw [slope]; norm_num [weight]) (by decide) (by decide) (by rw [lc]; norm_num)
    (by rw [deg]; decide) (by simp [deg]) (by rw [deg]; decide) e2 (pow_dvd_pow X (by decide))
    (fun r => by simp [formula]; ring) (fun r => by simp; ring) (h := (179/16:ℝ)) (by norm_num)
    (by rw [floor]; norm_num) (by simpa only [f,one_mul] using U) bp bn
  filter_upwards [actual] with T all lam small
  obtain ⟨yp,ym,Y,M,less⟩ := all lam small
  refine ⟨yp,ym,Y,M,?_⟩
  rw [one_mul] at less; linarith only [less]


private theorem initial_slope_pos {a : ℝ} (aa : a∈Ioo (0:ℝ) 1) : 0<weight.eval a := by
  have small : a^2<1 := by nlinarith only [mul_pos (sub_pos.mpr aa.2) (show 0<1+a by linarith [aa.1])]
  have d := mul_pos_of_neg_of_neg (show a^2-1<0 by linarith) (show 4*a^2-9<0 by linarith)
  simp [weight]; nlinarith only [d]

private theorem critical (x : ℝ) (xp : 0<x) :
    sexticValley.derivative.eval x=0 ↔ x=1 ∨ x=3/2 := by
  rw [← (sexticValley.hasDerivAt x).deriv,factor]
  constructor
  · intro zero
    rcases mul_eq_zero.mp zero with z|z
    · rcases mul_eq_zero.mp z with z|z
      · exact False.elim ((mul_pos (by norm_num) xp).ne' z)
      · rcases mul_eq_zero.mp (show (x-1)*(x+1)=0 by nlinarith only [z]) with a|b
        · left; linarith
        · linarith
    · right
      rcases mul_eq_zero.mp (show (x-3/2)*(x+3/2)=0 by nlinarith only [z]) with a|b
      · linarith
      · linarith
  · rintro (rfl|rfl) <;> norm_num

/-- At normalized height 20 the actual turn precedes the deeper floor.
The ordinary gap is strictly smaller on the right throughout the seed
interval. -/
theorem sextic_middle_ordinary_gap (b B : ℝ) (bp : 0<b) (bn : 0≤B) :
    ∀ᶠ T : ℝ in atTop, ∀ lam : ℝ, |lam|≤B →
      let P := preparedPolynomial sexticValley (X^3) 5 T b lam
      ∃ yp ym : ℝ, Nonempty (HalfFlight (field P 1) 1 (T^10*20) yp) ∧
        Nonempty (HalfFlight (field P 1) (-1) (T^10*20) ym) ∧
        yp-ordinaryLimit P 1 1 < ym-ordinaryLimit P 1 (-1) := by
  obtain ⟨a,aa,land⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ)≤1) sexticValley.continuous.continuousOn
    (show sexticValley.eval (3/2)∈Ioo (sexticValley.eval 0) (sexticValley.eval 1) by norm_num [formula])
  have ua := positive_arc aa.1 aa.2.le
  have ga := initial_slope_pos aa
  have band : 0<(oneValleyVariations sexticValley weight (X^3) 1 (3/2) 20).1 := by
    have inv := branchInverse_at shape.firstRise.injOn (show a∈Icc (0:ℝ) 1 from ⟨aa.1.le,aa.2.le⟩)
    change sexticValley.eval a=sexticValley.eval (3/2) at land
    rw [land] at inv
    have floor : ¬(20:ℝ)<sexticValley.eval (3/2) := by norm_num [formula]
    have top : (20:ℝ)<sexticValley.eval 1 := by norm_num [formula]
    simpa only [oneValleyVariations,floor,top,ite_false,ite_true,inv] using
      add_pos ua (mul_pos ga (by norm_num : (0:ℝ)<(X^3 : ℝ[X]).eval (3/2)))
  have actual := shape.prepared_ordinary_sign (Q := X^3) (m := 5) (sign := 1) aa land slope critical
    (by decide) (by decide) (by rw [lc]; norm_num) (by rw [deg]; decide) (by simp [deg])
    (by rw [deg]; decide) e2 (pow_dvd_pow X (by decide)) (fun r => by simp [formula]; ring)
    (fun r => by simp; ring) (h := (20:ℝ)) (by norm_num) (by norm_num [formula]) (by norm_num [formula])
    (by simpa only [one_mul] using band) bp bn
  filter_upwards [actual] with T test lam small
  obtain ⟨yp,ym,Y,M,ord⟩ := test lam small
  rw [one_mul] at ord
  exact ⟨yp,ym,Y,M,sub_pos.mp ord⟩


/-- Two additional even powers and two odd powers preserve a strict old
completed-arc sign at the continued sextic landing and floor. -/
theorem sextic_old_arc_persists :
    ∃ a∈Ioo (0:ℝ) 1, ∃ C A : ℝ → ℝ, Tendsto C (𝓝 0) (𝓝 (3/2)) ∧ Tendsto A (𝓝 0) (𝓝 a) ∧
      ∀ᶠ t : ℝ in 𝓝 0, let z := (t,t^2)
        let E := perturbedPolynomial sexticValley (X^8) (X^10) z
        let Q := perturbedPolynomial (X^3) (X^5) (X^7) z
        let G := perturbedPolynomial weight (Polynomial.C 8*X^6) (Polynomial.C 10*X^8) z
        (∀ x, x*G.eval x=E.derivative.eval x) ∧ E.derivative.eval (C t)=0 ∧
        E.eval (A t)=E.eval (C t) ∧ 0<radialVariation G Q (A t)+G.eval (A t)*Q.eval (C t) := by
  obtain ⟨a,aa,land⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ)≤1) sexticValley.continuous.continuousOn
    (show sexticValley.eval (3/2)∈Ioo (sexticValley.eval 0) (sexticValley.eval 1) by norm_num [formula])
  let z := fun t : ℝ => (t,t^2)
  have zl : Tendsto z (𝓝 0) (𝓝 0) := tendsto_id.prodMk_nhds (by simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).pow 2)
  have reg : sexticValley.derivative.eval a≠0 := by rw [slope]; exact (mul_pos aa.1 (initial_slope_pos aa)).ne'
  have node : sexticValley.eval (1/2)=179/16 := by norm_num [formula]
  have vr : sexticValley.derivative.eval (1/2)≠0 := by rw [slope]; norm_num [weight]
  have simple : sexticValley.derivative.derivative.eval (3/2)≠0 := by
    norm_num [sexticValley,derivative_add,derivative_sub,derivative_mul,derivative_pow]
  obtain ⟨C,A,V,cl,al,_,roots,_,_,cost⟩ := continued_old_arc sexticValley (X^8) (X^10) weight
    (Polynomial.C 8*X^6) (Polynomial.C 10*X^8) (X^3) (X^5) (X^7) zl zl
    ((critical (3/2) (by norm_num)).2 (.inr rfl)) simple land reg node vr
  have pos := add_pos (positive_arc aa.1 aa.2.le)
    (mul_pos (initial_slope_pos aa) (by norm_num : (0:ℝ)<(X^3 : ℝ[X]).eval (3/2)))
  refine ⟨a,aa,C,A,cl,al,?_⟩
  filter_upwards [roots,cost.eventually_const_lt pos] with t rr strict
  refine ⟨?_,rr.1,rr.2.2.1,strict⟩
  intro x
  simp [perturbedPolynomial,derivative_add,derivative_mul,derivative_pow,slope]
  ring

end SparseLienard.Examples
