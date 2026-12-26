module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldDescent

public section

/-! Simultaneous ascending shooting over the entire seed and shape box. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Filter Polynomial
open scoped Topology

theorem whole_box_ascending_mark {P : ℝ[X]} {d m : ℕ} (hd : 2≤d) (ed : Even d) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (dvd : X^2∣P) {l a r : ℝ} (lp : 0<l) (la : l<a) (ar : a<r) (rr : r≤1)
    (mm : 2 ≤ m) (md : m<d-1) (lo hi M : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M,
      Nonempty (AscendingMark (literal P d m R w) 1 (R*a) (R*l) (R*r)) := by
  let E := crest d P.leadingCoeff
  have rise := crest_rises (by omega : 1≤d) cp
  have ap := lp.trans la
  have rp := ap.trans ar
  have at_l : l∈Icc 0 1 := ⟨lp.le,(la.trans ar).le.trans rr⟩
  have at_a : a∈Icc 0 1 := ⟨ap.le,ar.le.trans rr⟩
  have zero : E 0=0 := by simp [E,crest,show d≠0 by omega]
  have pos : 0<E a := zero ▸ rise (left_mem_Icc.mpr zero_le_one) at_a ap
  have left : 0<E a-E l := sub_pos.mpr (rise at_l at_a la)
  have right : 0<E r-E a := sub_pos.mpr (rise at_a ⟨rp.le,rr⟩ ar)
  obtain ⟨δ,dp,small⟩ := exists_between (lt_min (lt_min pos (show 0<(E a-E l)/3 by positivity))
    (show 0<(E r-E a)/3 by positivity))
  obtain ⟨⟨base,first⟩,second⟩ := lt_min_iff.mp small |>.imp_left lt_min_iff.mp
  have slow : Tendsto (fun R : ℝ => r/R^(d-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  filter_upwards [normalized_uniform degree md ed lo hi M r dp,slow.eventually_lt_const dp,
    eventually_gt_atTop (0:ℝ)] with R uniform time radial
  intro w hw
  have time' := (div_lt_iff₀ (pow_pos radial (d-1))).mp time
  have eq : R^d=R^(d-1)*R := by rw [← pow_succ]; congr 1; omega
  have clock : R*r<R^d*δ := by rw [eq]; nlinarith only [mul_lt_mul_of_pos_left time' radial]
  obtain ⟨A,_,_⟩ := ascending_mark_of_scaled_error (literal_double_zero dvd hd mm R w) radial (pow_pos radial d)
    lp la ar (rise.monotoneOn.mono (Icc_subset_Icc_right rr)) base (by linarith) (by linarith) clock
    (fun σ side t loc => by
      have approx := uniform w hw σ side t loc
      rw [normalized,eval_rescaled,div_inv_eq_mul,show σ*t*R=σ*(R*t) by ring,← div_eq_inv_mul] at approx
      exact approx)
  exact ⟨A⟩

end SparseLienard.R48Fold
