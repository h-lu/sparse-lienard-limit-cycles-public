module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.RescaledDepth
public import SparseLienard.R48Valley.ShapeBounds

@[expose] public section

/-! The old and rescaled new depth integrals in Lemma 4.1 for the
published four-power block. Both limits hold along the full scale filter. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Filter Set
open scoped Topology

set_option maxRecDepth 8000
set_option maxHeartbeats 650000

def insertedEven (P : ℝ[X]) (α : ℝ) (n : ℕ) (S : ℝ) :=
  insertedProfile P α (e n+2) (fun x => evenShape (η n) (x^258)) S

def insertedOdd (Q : ℝ[X]) (β : ℝ) (n j : ℕ) (S : ℝ) :=
  insertedProfile Q β (e n+(1+2*j)) (oddShape (q n) j) S

/-- In the original units the old integrals converge to those of the
old pair. At depth `α S^d H` the indicated normalization converges to
the *signed* actual integral of the isolated block. -/
theorem insertion_depth_limits (n j : ℕ) (hn : 0<n) (hj : j≤3) {P Q : ℝ[X]} {α β : ℝ}
    (de : P.natDegree<e n+2) (dq : Q.natDegree<e n+(1+2*j)) (ap : 0<α) (bn : β≠0)
    (old : ∀ x≥0, 0≤P.eval x+α*x^(e n+2)) (H : ℝ) (hp : 0<H) :
    let d := e n+2
    let p := e n+(1+2*j)
    let J := fun S => depthIntegral (insertedEven P α n S) (insertedOdd Q β n j S)
    Tendsto (fun S => J S H) atTop
      (𝓝 (depthIntegral (fun x => P.eval x+α*x^d) (fun x => Q.eval x+β*x^p) H)) ∧
    Tendsto (fun S : ℝ => α^2/|β| *((S^d)^2/(S^p*S^2))*J S (S^d*(α*H))) atTop
      (𝓝 (β/|β| *depthIntegral (evenPoly n).eval (oddPoly n j).eval H)) := by
  let m := η n/36
  have ηp : 0<η n := pow_pos (by norm_num : (0:ℝ)<2/3) n
  have η1 : η n≤1 := pow_le_one₀ (by norm_num : (0:ℝ)≤2/3) (by norm_num)
  have q0 : 0≤q n := pow_nonneg (by norm_num : (0:ℝ)≤3/4) _
  have q1 : q n≤1 := pow_le_one₀ (by norm_num : (0:ℝ)≤3/4) (by norm_num)
  have mp : 0 < m := div_pos ηp (by norm_num)
  have strong (x : ℝ) (hx : 0≤x) : m*(1+x^774)≤evenShape (η n) (x^258) := by
    simpa only [← pow_mul] using evenShape_lower ηp η1 (pow_nonneg hx 258)
  have floor (x : ℝ) (hx : 0≤x) : m≤evenShape (η n) (x^258) :=
    (le_mul_of_one_le_right mp.le (by linarith [pow_nonneg hx 774])).trans (strong x hx)
  have bound (x : ℝ) (hx : 0≤x) : |oddShape (q n) j x|≤(5/m)*evenShape (η n) (x^258) := by
    apply (oddShape_upper q0 q1 j hx).trans
    have ord := (le_div_iff₀ mp).mpr ((mul_comm _ _).trans_le (strong x hx))
    exact (mul_le_mul_of_nonneg_left ord (by norm_num : (0:ℝ)≤5)).trans_eq (by ring)
  have ac0 : Continuous (evenShape (η n)) :=
    (((continuous_const.sub continuous_id).pow 2).mul (continuous_const.add (continuous_const.mul continuous_id))).add
      (continuous_const.mul (continuous_id.pow 2))
  have ac : Continuous (fun x : ℝ => evenShape (η n) (x^258)) := ac0.comp (continuous_id.pow 258)
  have bc : Continuous (oddShape (q n) j) :=
    (continuous_const.sub (continuous_const.mul (continuous_id.pow 258))).add ((continuous_id.pow _).div_const 8)
  have bz : oddShape (q n) j 0=1 := by
    simp [oddShape,zero_pow (show 774-2*j≠0 by omega)]
  have deg : e n+(1+2*j)+2<2*(e n+2) := by dsimp [e]; omega
  refine ⟨inserted_old_depth de dq deg ap mp (by positivity) hp ac bc (by simp [evenShape]) bz floor bound old,?_⟩
  have lim := (inserted_new_depth (β := β) de dq deg ap mp (by positivity) (mul_pos ap hp)
    ac bc floor bound).const_mul (α^2/|β|)
  have vertical := depthIntegral_vertical (evenPoly n).eval (oddPoly n j).eval α β H
  have ev : (fun x => α*x^(e n+2)*evenShape (η n) (x^258))=(fun x => α*(evenPoly n).eval x) := by
    funext x; rw [evenPoly_eval,mul_assoc]
  have ov : (fun x => β*x^(e n+(1+2*j))*oddShape (q n) j x)=(fun x => β*(oddPoly n j).eval x) := by
    funext x; rw [oddPoly_eval,mul_assoc]
  rw [ev,ov,vertical] at lim
  have factor : α^2/|β| *(β/α^2)=β/|β| := by field_simp
  simpa only [insertedEven,insertedOdd,← mul_assoc,factor] using lim

end SparseLienard.R48Valley
