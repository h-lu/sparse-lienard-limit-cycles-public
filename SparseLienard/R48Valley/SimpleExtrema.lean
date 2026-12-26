module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.Landing

public section

/-! The simple cubic roots in the power coordinate give exactly the
two critical radii of the literal polynomial, with nonzero curvature. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Set
set_option maxRecDepth 8000
set_option maxHeartbeats 380000
attribute [local irreducible] evenPoly

private theorem cubic_exhausts {a b g p c r : ℝ} (pp : 0<p) (pc : p<c) (gp : 0<g) (rp : 0<r)
    (hp : criticalCubic a b g p=0) (hc : criticalCubic a b g c=0) :
    criticalCubic a b g r=0 ↔ r=p ∨ r=c := by
  constructor
  · intro root
    unfold criticalCubic at hp hc root
    have eq : (c-p)*(b*(p+c)-g*(p^2+p*c+c^2))=0 := by linarith only [hp,hc]
    have s := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr pc.ne')
    have fac : (r-p)*(r-c)*g*((p+c)*r+p*c)=0 := by
      linear_combination (p+c)*root-(p+c)*hp+(r^2-p^2)*s
    have nz : (p+c)*r+p*c≠0 := (add_pos (mul_pos (by linarith) rp) (mul_pos pp (pp.trans pc))).ne'
    have pair := (mul_eq_zero.mp ((mul_eq_zero.mp fac).resolve_right nz)).resolve_right gp.ne'
    simpa only [mul_eq_zero,sub_eq_zero] using pair
  · rintro (rfl|rfl) <;> assumption

-- Public for module compatibility: SparseLienard.R48Valley.criticalWeight.
def criticalWeight (n : ℕ) (r : ℝ) := (r^258)^(n-1)*(258*r^257)

theorem literal_slope {n : ℕ} (hn : 0<n) (r : ℝ) :
    (evenPoly n).derivative.eval r=criticalWeight n r*critical n (r^258) := by
  have chain := (level_hasDerivAt hn (r^258)).comp r (hasDerivAt_pow 258 r)
  have eq : (evenPoly n).eval=(fun x : ℝ => level n (x^258)) := by funext x; exact level_at_radius hn x
  have slope := ((evenPoly n).hasDerivAt r)
  rw [eq] at slope
  have val := slope.unique chain
  simpa only [criticalWeight,Nat.cast_ofNat,Nat.reduceSub,mul_assoc,mul_comm,mul_left_comm] using val

private theorem critical_slope (n : ℕ) (z : ℝ) :
    HasDerivAt (critical n) (-2*(((n:ℝ)+2)*(3-η n))*z+3*(2*((n:ℝ)+3))*z^2) z := by
  change HasDerivAt (fun x : ℝ => (n:ℝ)-(((n:ℝ)+2)*(3-η n))*x^2+(2*((n:ℝ)+3))*x^3) _ z
  convert! (((hasDerivAt_const z (n:ℝ)).sub ((hasDerivAt_pow 2 z).const_mul (((n:ℝ)+2)*(3-η n)))).add
    ((hasDerivAt_pow 3 z).const_mul (2*((n:ℝ)+3)))) using 1
  norm_num; ring

private theorem literal_curvature {n : ℕ} (hn : 0<n) {r : ℝ} (root : critical n (r^258)=0) :
    (evenPoly n).derivative.derivative.eval r=criticalWeight n r*
      ((-2*(((n:ℝ)+2)*(3-η n))*(r^258)+3*(2*((n:ℝ)+3))*(r^258)^2)*(258*r^257)) := by
  have weight : Differentiable ℝ (criticalWeight n) := by unfold criticalWeight; fun_prop
  have d := (weight r).hasDerivAt.mul ((critical_slope n (r^258)).comp r (hasDerivAt_pow 258 r))
  have eq : (evenPoly n).derivative.eval=(fun x => criticalWeight n x*critical n (x^258)) := funext (literal_slope hn)
  have der := (evenPoly n).derivative.hasDerivAt r
  rw [eq] at der
  have val := der.unique d
  simpa only [Function.comp_apply,root,mul_zero,zero_mul,zero_add,Nat.cast_ofNat,Nat.reduceSub,mul_comm,mul_left_comm,mul_assoc] using val

theorem Landing.simple_extrema {n : ℕ} (hn : 0<n) (D : Landing n) :
    (∀ r>0, (evenPoly n).derivative.eval r=0 ↔ r=D.p ∨ r=D.c) ∧
    (evenPoly n).derivative.derivative.eval D.p<0 ∧ 0<(evenPoly n).derivative.derivative.eval D.c := by
  have pp := D.shape.crest_pos
  have pc := D.shape.crest_lt_floor
  have cp := pp.trans pc
  have wp (r : ℝ) (rp : 0<r) : 0<criticalWeight n r := by unfold criticalWeight; positivity
  constructor
  · intro r rp; rw [literal_slope hn,mul_eq_zero,or_iff_right (wp r rp).ne']
    have h := cubic_exhausts (pow_pos pp 258) (pow_lt_pow_left₀ pc pp.le (by decide : 258≠0))
      (by positivity : 0<2*((n:ℝ)+3)) (pow_pos rp 258) D.crest_root D.floor_root
    have inj {x y : ℝ} (xp : 0<x) (yp : 0<y) : x^258=y^258 ↔ x=y := by
      constructor
      · intro e; rcases lt_trichotomy x y with l|l|l
        · exact ((pow_lt_pow_left₀ l xp.le (by decide : 258≠0)).ne e).elim
        · exact l
        · exact ((pow_lt_pow_left₀ l yp.le (by decide : 258≠0)).ne e.symm).elim
      · rintro rfl; rfl
    simpa only [critical,inj rp pp,inj rp cp] using h
  · rw [literal_curvature hn D.crest_root,literal_curvature hn D.floor_root]
    exact ⟨mul_neg_of_pos_of_neg (wp _ pp) (mul_neg_of_neg_of_pos D.crest_simple (by positivity)),
      mul_pos (wp _ cp) (mul_pos D.floor_simple (by positivity))⟩

end SparseLienard.R48Valley
