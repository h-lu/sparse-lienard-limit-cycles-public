module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.SparseCriticalCount

public section

/-! A nondegenerate negative well of a coercive trinomial is the unique
global minimum on the positive half-line. Four crossings of a horizontal
level would exceed the positive-root bound for its four-term translate. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem strict_minimum_on_ray_of_three_terms {P : ℝ[X]} (terms : P.support.card≤3)
    (tail : Tendsto P.eval atTop atTop) {r : ℝ} (rp : 0<r) (axis : P.eval r<P.eval 0)
    (crit : P.derivative.eval r=0) (simple : 0<P.derivative.derivative.eval r) :
    ∀ x≥(0:ℝ), x≠r → P.eval r<P.eval x := by
  classical
  have nonconstant (h : ℝ) : P-C h≠0 := by
    intro eq; have const := sub_eq_zero.mp eq
    simp [const] at simple
  have der (Q : ℝ[X]) : deriv Q.eval=Q.derivative.eval := funext fun x => (Q.hasDerivAt x).deriv
  have localMin := isLocalMin_of_deriv_deriv_pos (f := P.eval)
    (by rw [der,der]; exact simple) (by rw [der]; exact crit) P.continuous.continuousAt
  have strict : ∀ᶠ v : ℝ in 𝓝[≠] r, P.eval r<P.eval v := by
    filter_upwards [localMin.filter_mono nhdsWithin_le_nhds,
      (Polynomial.eventually_cofinite_not_isRoot (nonconstant (P.eval r))).filter_mono (nhdsNE_le_cofinite r)] with v le ne
    exact lt_of_le_of_ne le fun eq => ne (by simp [Polynomial.IsRoot,eq])
  intro x xp distinct
  by_contra! bad
  have positive : 0<x := lt_of_le_of_ne xp (fun eq => axis.not_ge (eq ▸ bad))
  let u := min x r
  let v := max x r
  have mid : ∃ y∈Ioo u v, P.eval r<P.eval y := by
    rcases lt_or_gt_of_ne distinct with lt|gt
    · obtain ⟨y,⟨better,yr⟩,xy⟩ := (((strict.filter_mono (nhdsLT_le_nhdsNE r)).and self_mem_nhdsWithin).and
        ((eventually_gt_nhds lt).filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨y,by simpa only [Set.mem_Ioo,u,v,min_eq_left lt.le,max_eq_right lt.le] using And.intro xy yr,better⟩
    · obtain ⟨y,⟨better,ry⟩,yx⟩ := (((strict.filter_mono (nhdsGT_le_nhdsNE r)).and self_mem_nhdsWithin).and
        ((eventually_lt_nhds gt).filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨y,by simpa only [Set.mem_Ioo,u,v,min_eq_right gt.le,max_eq_left gt.le] using And.intro ry yx,better⟩
  obtain ⟨y,hy,high⟩ := mid
  obtain ⟨z,vz,far⟩ := ((eventually_gt_atTop v).and (tail.eventually_gt_atTop (P.eval r))).exists
  obtain ⟨h,above,below⟩ := exists_between (lt_min axis (lt_min high far))
  have low : P.eval u<h ∧ P.eval v<h := by
    rcases le_total x r with le|le <;> simp only [u,v,min_eq_left le,max_eq_right le,min_eq_right le,max_eq_left le]
    exacts [⟨bad.trans_lt above,above⟩,⟨above,bad.trans_lt above⟩]
  have up := lt_min positive rp
  obtain ⟨a,ha,ea⟩ := intermediate_value_Ioo' up.le P.continuous.continuousOn
    (show h∈Ioo (P.eval u) (P.eval 0) from ⟨low.1,below.trans_le (min_le_left ..)⟩)
  have bh : h<P.eval y := below.trans_le ((min_le_right ..).trans (min_le_left ..))
  obtain ⟨b,hb,eb⟩ := intermediate_value_Ioo hy.1.le P.continuous.continuousOn (show h∈Ioo (P.eval u) (P.eval y) from ⟨low.1,bh⟩)
  obtain ⟨c,hc,ec⟩ := intermediate_value_Ioo' hy.2.le P.continuous.continuousOn (show h∈Ioo (P.eval v) (P.eval y) from ⟨low.2,bh⟩)
  obtain ⟨d,hd,ed⟩ := intermediate_value_Ioo vz.le P.continuous.continuousOn
    (show h∈Ioo (P.eval v) (P.eval z) from ⟨low.2,below.trans_le ((min_le_right ..).trans (min_le_right ..))⟩)
  let Q := P-C h
  have root {w : ℝ} (eq : P.eval w=h) : Q.IsRoot w := by simp [Q,Polynomial.IsRoot,eq]
  have support : Q.support⊆insert 0 P.support := by
    intro i hi; by_contra non
    simp only [Finset.mem_insert,not_or] at non
    exact (mem_support_iff.mp hi) (by simp [Q,coeff_C,non.1,notMem_support_iff.mp non.2])
  have sv := signVariations_lt_terms Q (nonconstant h)
  have total := Q.roots_countP_pos_le_signVariations
  have size := (Finset.card_le_card support).trans (Finset.card_insert_le ..)
  have ab := ha.2.trans hb.1
  have bc := hb.2.trans hc.1
  have cd := hc.2.trans hd.1
  let S : Finset ℝ := {a,b,c}
  have card : S.card=3 := by simp [S,ab.ne,bc.ne,(ab.trans bc).ne]
  have exhaust := Certificate.exhaust_positive_roots Q (nonconstant h) S (by
    intro w mem
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl
    exacts [⟨ha.1,root ea⟩,⟨up.trans hb.1,root eb⟩,⟨(up.trans hy.1).trans hc.1,root ec⟩]) (by omega)
  have last := exhaust d (((ha.1.trans ab).trans bc).trans cd) (root ed)
  simp [S,cd.ne',(bc.trans cd).ne',((ab.trans bc).trans cd).ne'] at last

end SparseLienard
