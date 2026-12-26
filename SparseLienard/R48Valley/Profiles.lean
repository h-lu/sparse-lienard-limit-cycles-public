module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ShiftedVariation

@[expose] public section

/-! The frozen four-power insertion in Lemma 3.3. The even primitive and
its odd perturbation are literal polynomials in radius, including the
nonzero shift at the first valley. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Filter Set
open scoped Topology

set_option maxRecDepth 4000

def η (n : ℕ) : ℝ := (2/3:ℝ)^n
def q (n : ℕ) : ℝ := (3/4:ℝ)^(n/2)
def e (n : ℕ) := 258*n-2
def evenOffset : Fin 3 → ℕ := ![0,516,774]
def oddOffset (j : ℕ) : Fin 3 → ℕ := ![0,258,774-2*j]
def evenCoeff (v : ℝ) : Fin 3 → ℝ := ![1,v-3,2]
def oddCoeff (v : ℝ) : Fin 3 → ℝ := ![1,-(9/8+v),1/8]

def evenPoly (n : ℕ) : ℝ[X] := shiftedProfile (e n+2) evenOffset (evenCoeff (η n))
def oddPoly (n j : ℕ) : ℝ[X] := shiftedProfile (e n+(1+2*j)) (oddOffset j) (oddCoeff (q n))
def slopePoly (n : ℕ) : ℝ[X] := shiftedSlope (e n) evenOffset (evenCoeff (η n))
def U (n j : ℕ) (r : ℝ) := radialVariation (slopePoly n) (oddPoly n j) r

def evenShape (v z : ℝ) := (1-z)^2*(1+2*z)+v*z^2
def oddShape (v : ℝ) (j : ℕ) (r : ℝ) := 1-(9/8+v)*r^258+r^(774-2*j)/8

theorem evenPoly_eval (n : ℕ) (r : ℝ) : (evenPoly n).eval r=r^(e n+2)*evenShape (η n) (r^258) := by
  rw [evenPoly,shiftedProfile_eval]
  apply congrArg (r^(e n+2)*·)
  simp [evenShape,evenCoeff,evenOffset,Fin.sum_univ_three]
  ring

theorem oddPoly_eval (n j : ℕ) (r : ℝ) : (oddPoly n j).eval r=r^(e n+(1+2*j))*oddShape (q n) j r := by
  rw [oddPoly,shiftedProfile_eval]; apply congrArg (r^(e n+(1+2*j))*·); simp [oddShape,oddCoeff,oddOffset,Fin.sum_univ_three]; ring

theorem slopePoly_spec (n : ℕ) (r : ℝ) :
    (evenPoly n).derivative.eval r=r*(slopePoly n).eval r := shiftedSlope_spec _ _ _ _

theorem evenShape_pos {v z : ℝ} (hp : 0<v) (nonneg : 0≤z) : 0<evenShape v z := by
  rcases nonneg.eq_or_lt with eq|lt
  · simp [← eq,evenShape]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (by linarith)) (mul_pos hp (sq_pos_of_pos lt))

theorem evenPoly_pos {r : ℝ} (n : ℕ) (hr : 0<r) : 0<(evenPoly n).eval r := by
  rw [evenPoly_eval]
  have ep : 0<η n := pow_pos (by norm_num : (0:ℝ)<2/3) n
  exact mul_pos (pow_pos hr _) (evenShape_pos ep (pow_nonneg hr.le 258))

theorem η_limit : Tendsto η atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem q_limit : Tendsto q atTop (𝓝 0) := by
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)).comp
    (tendsto_atTop.mpr fun N => (eventually_ge_atTop (2*N)).mono fun n hn => by omega)

theorem e_large : Tendsto (fun n => (e n:ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  exact tendsto_atTop.mpr fun N => (eventually_ge_atTop (N+2)).mono fun n hn => by dsimp [e]; omega

/-- Normalized action polynomial before taking the large-degree limit. -/
def reduced (n j : ℕ) (r : ℝ) := ∑ i, ∑ k,
  variationFactor (e n) (1+2*j) (evenOffset i) (oddOffset j k)*
    evenCoeff (η n) i*oddCoeff (q n) k*r^(evenOffset i+oddOffset j k)

def limiting (j : ℕ) (r : ℝ) := ∑ i, ∑ k,
  (((1+2*j:ℕ):ℝ)+oddOffset j k-evenOffset i)*evenCoeff 0 i*oddCoeff 0 k*r^(evenOffset i+oddOffset j k)

theorem U_exact {n : ℕ} (hn : 0<n) (j : ℕ) (r : ℝ) :
    U n j r=((e n:ℝ)+2)/(2*e n+(1+2*j:ℕ))*r^(2*e n+(1+2*j))*reduced n j r :=
  shiftedVariation_exact (e := e n) (by dsimp [e]; omega) _ _ _ _ _ _

theorem reduced_limit {r : ℕ → ℝ} {v : ℝ} (j : ℕ) (conv : Tendsto r atTop (𝓝 v)) :
    Tendsto (fun n => reduced n j (r n)) atTop (𝓝 (limiting j v)) := by
  apply shiftedVariation_limit e_large _ _ _ _ _ conv
  · intro i; fin_cases i <;> simp [evenCoeff]
    simpa using η_limit.sub_const 3
  · intro i; fin_cases i <;> simp [oddCoeff]
    simpa using (q_limit.const_add (9/8:ℝ)).neg

/-- The affine expression printed in the certificate table is eight times
the limiting normalized integral, with `z=r^258` and `ξ=r^(-2j)`. -/
def eightW (l ξ z : ℝ) : ℝ :=
  let C := evenShape 0 z
  (8-9*z)*((1+l)*C-258*z*(6*z*(z-1)))-9*258*z*C + ξ*z^3*(C+3*258*(1-z^2))

theorem limiting_eq_eightW {j : ℕ} (hj : j≤3) {r : ℝ} (rp : 0<r) :
    8*limiting j r=eightW (2*j) (r^(2*j))⁻¹ (r^258) := by
  have powEq : r^(774-2*j)= (r^258)^3*(r^(2*j))⁻¹ := by
    rw [← pow_mul,show 258*3=(774-2*j)+(2*j) by omega,pow_add]
    field_simp
  simp [limiting,Fin.sum_univ_three,evenOffset,oddOffset,evenCoeff,oddCoeff,pow_add,
    eightW,evenShape,powEq]
  push_cast [Nat.cast_sub (show 2*j≤774 by omega)]
  ring

end SparseLienard.R48Valley
