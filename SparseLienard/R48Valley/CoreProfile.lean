module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.QuadraticDepth
public import SparseLienard.R48Valley.DepthExterior

@[expose] public section

/-! Center the valley at radius one. Its even shape is a square times
a positive polynomial plus the small floor. The unperturbed odd shape
has a simple linear factor there. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set Polynomial MeasureTheory
open scoped Topology
set_option maxRecDepth 8000

def powerSum (k : ℕ) : ℝ[X] := ∑ i ∈ Finset.range k, X^i
def floorFactor : ℝ[X] := (powerSum 258)^2*(1+C 2*X^258)
def oddFactor (j : ℕ) : ℝ[X] := -C (9/8)*powerSum 258+C (1/8)*powerSum (774-2*j)

theorem powerSum_identity (k : ℕ) (r : ℝ) : (r-1)*(powerSum k).eval r=r^k-1 := by
  simpa [powerSum,eval_finsetSum] using mul_geom_sum r k

theorem floorFactor_ge_one {r : ℝ} (rp : 0≤r) : 1≤floorFactor.eval r := by
  have s : 1≤(powerSum 258).eval r := by
    simp only [powerSum,eval_finsetSum,eval_pow,eval_X]
    exact (show (1:ℝ)≤r^0 by simp).trans (Finset.single_le_sum (f := fun i => r^i)
      (fun i _ => pow_nonneg rp i) (by decide : 0∈Finset.range 258))
  simp only [floorFactor,eval_mul,eval_add,eval_one,eval_C,eval_pow,eval_X]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ s) (le_add_of_nonneg_right (by positivity))

theorem core_even_identity {n : ℕ} (hn : 0<n) (r : ℝ) :
    (evenPoly n).eval r=(r-1)^2*r^(258*n)*floorFactor.eval r+η n*r^(258*n+516) := by
  rw [evenPoly_eval,show e n+2=258*n by dsimp [e]; omega]
  have sq := congrArg (fun x : ℝ => x^2) (powerSum_identity 258 r)
  rw [mul_pow] at sq
  simp only [evenShape,floorFactor,eval_mul,eval_pow,eval_add,eval_C,eval_one,eval_X,pow_add]
  have split : r^516=(r^258)^2 := (pow_mul r 258 2)
  rw [split]
  linear_combination -(r^(258*n)*(1+2*r^258))*sq

theorem core_odd_identity (j : ℕ) (r : ℝ) : oddShape 0 j r=(r-1)*(oddFactor j).eval r := by
  simp only [oddShape,oddFactor,eval_add,eval_mul,eval_neg,eval_C]
  linear_combination 9/8*powerSum_identity 258 r-1/8*powerSum_identity (774-2*j) r

theorem coreWidth_pos (n : ℕ) : 0<coreWidth n := by unfold coreWidth; positivity

attribute [local irreducible] powerSum floorFactor oddFactor oddPoly evenPoly

set_option maxHeartbeats 320000
private theorem core_window {n k : ℕ} (hk : k≤258*n+774) {x : ℝ} (hx : |x|≤coreWidth n) :
    1/2≤(1+x)^k ∧ (1+x)^k≤2 ∧ |(1+x)^k-1|≤2064*((n:ℝ)+1)*|x| := by
  have rt : |1+x-1|≤coreWidth n := by simpa using hx
  have den : 0<4096*((n:ℝ)+1) := by positivity
  have t1 : coreWidth n≤1/2 := by unfold coreWidth; rw [inv_eq_one_div,div_le_iff₀ den]; linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)]
  have kr : (k:ℝ)≤258*(n:ℝ)+774 := by exact_mod_cast hk
  have kt : (k:ℝ)*coreWidth n≤1/2 := by
    unfold coreWidth; rw [← div_eq_mul_inv,div_le_iff₀ den]; linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)]
  have bounds := power_window_bounds rt t1 kt
  have err := power_window_error rt t1 kt
  rw [add_sub_cancel_left] at err
  exact ⟨bounds.1,bounds.2,err.trans (mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)]) (abs_nonneg x))⟩

private theorem local_floor_algebra {H y x L K B p f o q₀ g g₀ b b₀ : ℝ}
    (hp : 0<H) (ηp : 0<y) (lp : 1≤L) (k1 : 1≤K) (b1 : 1≤B)
    (P : 1/2≤p ∧ p≤2 ∧ |p-1|≤2064*L*|x|)
    (F : 1/2≤f ∧ f≤2 ∧ |f-1|≤2064*L*|x|)
    (O : |o-1|≤2064*L*|x|) (Q : 1/2≤q₀ ∧ q₀≤2)
    (fact : |g-g₀|≤K*|x| ∧ |g|≤K) (odd : |b-b₀|≤B*|x| ∧ |b|≤B)
    (babs : |b₀|≤B) (kl : 1≤g) (kl1 : 1≤g₀) :
    let C := 3000*(K+B+1)
    let A := 4*C+16*C^2+2*C^2+8
    let V := H+y+x^2
    let D := H+x^2*(p*g)+y*f
    let D₀ := H+y+g₀*x^2
    |x*(o*b)/D^2-x*b₀/D₀^2|≤A*L*x^2/V^2 ∧
    1/(A*V^2)≤q₀/D^2 ∧ q₀/D^2≤A/V^2 := by
  let C := 3000*(K+B+1)
  let a := H+y
  let V := a+x^2
  let D := H+x^2*(p*g)+y*f
  let D₀ := a+g₀*x^2
  have idD : D=H+x^2*(p*g)+y*f := rfl
  have cp : 1≤C := by dsimp only [C]; linarith only [k1,b1]
  have vp : 0<V := by dsimp only [V,a]; positivity
  have pl : 0≤p := by linarith only [P.1]
  have denlo : V/2≤D := by
    rw [idD]; dsimp only [V,a]
    nlinarith only [hp,mul_le_mul_of_nonneg_left F.1 ηp.le,
      mul_le_mul_of_nonneg_left (mul_le_mul P.1 kl zero_le_one (pl)) (sq_nonneg x)]
  have den0 : V/2≤D₀ := by
    dsimp only [D₀,V,a]; nlinarith only [hp,ηp,sq_nonneg x,mul_le_mul_of_nonneg_right kl1 (sq_nonneg x)]
  have denhi : D≤C*V := by
    rw [idD]; dsimp only [V,a,C]
    have bound := mul_le_mul P.2.1 (le_abs_self _ |>.trans fact.2) (zero_le_one.trans kl) (by norm_num : (0:ℝ)≤2)
    nlinarith only [mul_le_mul_of_nonneg_right bound (sq_nonneg x),mul_le_mul_of_nonneg_left F.2.1 ηp.le,
      mul_le_mul_of_nonneg_right k1 (by positivity : 0≤H+y+x^2),
      mul_le_mul_of_nonneg_right b1 (by positivity : 0≤H+y+x^2),hp,ηp,sq_nonneg x]
  have prod {u v v₀ M : ℝ} (m1 : 1≤M) (uv : |u-1|≤2064*L*|x|) (cap : |v|≤M)
      (diff : |v-v₀|≤M*|x|) : |u*v-v₀|≤2065*M*L*|x| := by
    rw [show u*v-v₀=(u-1)*v+(v-v₀) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    nlinarith only [mul_le_mul uv cap (abs_nonneg _) (by positivity : 0≤2064*L*|x|),diff,
      mul_le_mul_of_nonneg_right lp (show 0≤M*|x| by positivity)]
  have oddDiff := prod b1 O odd.2 odd.1
  have evenDiff := prod k1 P.2.2 fact.2 fact.1
  have cf : 2065*K≤C := by dsimp only [C]; linarith
  have cb : 2065*B≤C := by dsimp only [C]; linarith
  have cmp := mul_nonneg (show 0≤L by linarith) (abs_nonneg x)
  have errden : |D-D₀|≤C*L*|x| *V := by
    rw [idD,show H+x^2*(p*g)+y*f-D₀=
      x^2*(p*g-g₀)+y*(f-1) by dsimp only [D₀,a]; ring]
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_of_nonneg (sq_nonneg x),abs_of_pos ηp]
    have e1 := mul_le_mul_of_nonneg_right cf cmp
    have e2 := mul_le_mul_of_nonneg_right (show 2064≤C by dsimp only [C]; linarith only [k1,b1]) cmp
    dsimp only [V,a]
    nlinarith only [mul_le_mul_of_nonneg_left (evenDiff.trans (show 2065*K*L*|x|≤C*L*|x| by simpa only [mul_assoc] using e1)) (sq_nonneg x),
      mul_le_mul_of_nonneg_left (F.2.2.trans (show 2064*L*|x|≤C*L*|x| by simpa only [mul_assoc] using e2)) ηp.le,
      mul_nonneg (mul_nonneg (by linarith : 0≤C) cmp) hp.le]
  have est := quadratic_odd_error vp (by linarith : 0≤L) (by linarith : 0≤C) denlo den0
    (oddDiff.trans (show 2065*B*L*|x|≤C*L*|x| by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right cb cmp)) (babs.trans (by dsimp only [C]; linarith only [k1,b1])) errden
  have dp : 0<D := by linarith
  have Cpos := zero_lt_one.trans_le cp
  have small : (4*C+16*C^2)≤4*C+16*C^2+2*C^2+8 := by nlinarith only [sq_nonneg C]
  refine ⟨est.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right small (by linarith)) (sq_nonneg x)) (sq_nonneg V)),?_,?_⟩
  · change 1/((4*C+16*C^2+2*C^2+8)*V^2)≤q₀/D^2
    rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos dp)]
    have cap := pow_le_pow_left₀ dp.le denhi 2
    nlinarith only [cap,mul_le_mul_of_nonneg_right Q.1 (show 0≤(4*C+16*C^2+2*C^2+8)*V^2 by positivity),
      mul_nonneg (show 0≤4*C+16*C^2+8 by positivity) (sq_nonneg V)]
  · change q₀/D^2≤(4*C+16*C^2+2*C^2+8)/V^2
    rw [div_le_div_iff₀ (sq_pos_of_pos dp) (sq_pos_of_pos vp)]
    have half := pow_le_pow_left₀ (half_pos vp).le denlo 2
    nlinarith only [mul_le_mul_of_nonneg_right Q.2 (sq_nonneg V),half,
      mul_nonneg (show 0≤4*C+16*C^2+2*C^2 by positivity) (sq_nonneg D)]


/-- At every point in the symmetric interval, the odd part differs
from an exactly odd rational function by an integrable quadratic error.
The unsigned singular term is controlled on both sides at the same cut. -/
theorem central_profile_estimates {j : ℕ} (hj : j≤3) : ∃ C≥(1:ℝ), ∀ (n : ℕ), 0<n →
    ∀ H>0, ∀ x : ℝ, |x|≤coreWidth n →
      let r := 1+x
      let a := H+η n
      let D := H+(evenPoly n).eval r
      let V := a+x^2
      let b := (oddFactor j).eval 1
      |x*(r^(258*n+2*j)*(oddFactor j).eval r)/D^2-x*b/(a+floorFactor.eval 1*x^2)^2|≤
        C*((n:ℝ)+1)*x^2/V^2 ∧
      1/(C*V^2)≤r^(258*n+2*j+258)/D^2 ∧ r^(258*n+2*j+258)/D^2≤C/V^2 := by
  obtain ⟨K,k1,kb⟩ := polynomial_difference_at_one floorFactor
  obtain ⟨B,b1,bb⟩ := polynomial_difference_at_one (oddFactor j)
  let C := 3000*(K+B+1)
  have cp : 1≤C := by dsimp only [C]; linarith
  refine ⟨4*C+16*C^2+2*C^2+8,by nlinarith only [sq_nonneg C,cp],?_⟩
  intro n hn H hp x hx
  dsimp only
  let r := 1+x
  let a := H+η n
  let V := a+x^2
  let D := H+(evenPoly n).eval r
  let D₀ := a+floorFactor.eval 1*x^2
  let b := (oddFactor j).eval 1
  let L := (n:ℝ)+1
  have lp : 1≤L := by dsimp only [L]; linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)]
  have ηp : 0<η n := pow_pos (by norm_num : (0:ℝ)<2/3) _
  have vp : 0<V := by dsimp only [V,a]; positivity
  have tw : coreWidth n≤1/2 := by
    unfold coreWidth; rw [inv_eq_one_div,div_le_iff₀ (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)]
  have rm : r∈Icc (0:ℝ) 2 := by
    obtain ⟨lo,hi⟩ := abs_le.mp (hx.trans tw); dsimp only [r]; constructor <;> linarith
  have rr : r-1=x := by simp [r]
  have cut (k : ℕ) (hk : k≤258*n+774) : 1/2≤r^k ∧ r^k≤2 ∧ |r^k-1|≤2064*L*|x| := core_window hk hx
  have P := cut (258*n) (by omega)
  have F := cut (258*n+516) (by omega)
  have O := cut (258*n+2*j) (by omega)
  have Q := cut (258*n+2*j+258) (by omega)
  have fact := kb r rm
  have odd := bb r rm
  rw [rr] at fact odd
  have babs : |b|≤B := (bb 1 (by constructor <;> norm_num)).2
  have kabs : |floorFactor.eval 1|≤K := (kb 1 (by constructor <;> norm_num)).2
  have kl := floorFactor_ge_one rm.1
  have kl1 := floorFactor_ge_one (zero_le_one : (0:ℝ)≤1)
  have idD : D=H+x^2*(r^(258*n)*floorFactor.eval r)+η n*r^(258*n+516) := by
    dsimp only [D]; rw [core_even_identity hn,rr]; ring
  change |x*(r^(258*n+2*j)*(oddFactor j).eval r)/D^2-x*b/D₀^2|≤_*L*x^2/V^2 ∧
    1/(_*V^2)≤r^(258*n+2*j+258)/D^2 ∧ r^(258*n+2*j+258)/D^2≤_/V^2
  rw [idD]
  exact local_floor_algebra hp ηp lp k1 b1 P F O.2.2 ⟨Q.1,Q.2.1⟩ fact odd babs kl kl1

end SparseLienard.R48Valley
