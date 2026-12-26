module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CriticalPortrait
public import SparseLienard.PhysicalPolynomialFamily
public import SparseLienard.PreparedOrdinarySigns

public section

/-! Global height-capped envelopes can be read from the endpoint and
the critical values on its right. A strict tail cutoff persists under
sufficiently small lower-degree perturbations. -/
noncomputable section
namespace SparseLienard
open Polynomial Set Filter
open scoped Topology

theorem lower_on_ray_of_critical {P : ℝ[X]} (grow : Tendsto P.eval atTop atTop) {x h : ℝ}
    (start : h≤P.eval x) (stationary : ∀ y>x, P.derivative.eval y=0 → h≤P.eval y) :
    ∀ v≥x, h≤P.eval v := by
  intro v xv
  obtain ⟨A,vA,high⟩ := ((eventually_gt_atTop v).and (grow.eventually_gt_atTop h)).exists
  obtain ⟨y,hy,least⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (xv.trans vA.le)) P.continuous.continuousOn
  apply le_trans _ (least (show v∈Icc x A from ⟨xv,vA.le⟩))
  rcases hy.1.eq_or_lt with eq|xy
  · rwa [← eq]
  rcases hy.2.eq_or_lt with eq|yA
  · rw [eq]; exact high.le
  exact stationary y xy ((P.hasDerivAt y).deriv.symm.trans (least.isLocalMin (Icc_mem_nhds xy yA)).deriv_eq_zero)

/-- Pointwise specification of the global cap. Critical points above the
height ceiling can be removed from the test using the second implication. -/
theorem le_cappedTailMinimum_iff {P : ℝ[X]} (grow : Tendsto P.eval atTop atTop) (x h a : ℝ) :
    a≤cappedTailMinimum P.eval h x ↔ a≤h ∧ a≤P.eval x ∧ ∀ y>x, P.derivative.eval y=0 → a≤P.eval y := by
  obtain ⟨v,hv⟩ := (grow.eventually_ge_atTop 0).exists_forall_of_atTop
  let K := max x v
  obtain ⟨z,_,least⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (le_max_left x v)) P.continuous.continuousOn
  have bounded : BddBelow (P.eval '' Ici x) := by
    refine ⟨min 0 (P.eval z),?_⟩
    rintro _ ⟨t,xt,rfl⟩
    rcases le_total t K with tk|kt
    · exact (min_le_right ..).trans (least (show t∈Icc x (max x v) from ⟨xt,tk⟩))
    · exact (min_le_left ..).trans (hv t ((le_max_right x v).trans kt))
  change a ≤ min h (sInf (P.eval '' Ici x)) ↔ _
  rw [le_min_iff]
  constructor
  · rintro ⟨cap,inf⟩
    have value (t : ℝ) (xt : x≤t) := inf.trans (csInf_le bounded (show P.eval t∈P.eval '' Ici x from ⟨t,xt,rfl⟩))
    exact ⟨cap,value x le_rfl,fun t xt _ => value t xt.le⟩
  · rintro ⟨cap,start,crit⟩
    refine ⟨cap,le_csInf (nonempty_Ici.image _) ?_⟩
    rintro _ ⟨t,xt,rfl⟩
    exact lower_on_ray_of_critical grow start crit t xt

theorem stable_old_cut {E Q R : ℝ[X]} (lp : 0<E.leadingCoeff) (dp : 0<E.natDegree)
    (dq : Q.natDegree<E.natDegree) (dr : R.natDegree<E.natDegree) {h K : ℝ}
    (strict : ∀ x≥K, h<E.eval x) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ x≥K, h<perturbedProfile E Q R z x := by
  obtain ⟨A,_,cut⟩ := exists_above_height_cut (Q := Q) (R := R) lp dp dq dr h K
  have compact := (perturbed_compact_comparison (E := E) (Q := Q) (R := R) (K := Icc K A) isCompact_Icc).2
    (fun x hx => strict x hx.1)
  have small : ∀ᶠ z : ℝ × ℝ in 𝓝 0, |z.1|<1 ∧ |z.2|<1 :=
    (continuous_fst.continuousAt.abs.eventually_lt continuousAt_const (by norm_num)).and
      (continuous_snd.continuousAt.abs.eventually_lt continuousAt_const (by norm_num))
  filter_upwards [compact,small] with z core size
  intro x kx
  rcases le_total x A with xa|ax
  · exact core x ⟨kx,xa⟩
  · exact cut.2 z size.1.le size.2.le x ax

end SparseLienard
