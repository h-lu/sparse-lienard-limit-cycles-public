module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.SparseCriticalCount
public import SparseLienard.FirstCrossingWindow
public import SparseLienard.MovingDescentAction
public import SparseLienard.OrdinaryMinimum

public section

/-! Last rises of sparse wells, their first regular crossing and the exact
value of the capped action at a cut after that crossing. -/
noncomputable section
namespace SparseLienard
open Polynomial Set Filter MeasureTheory
open scoped Topology

theorem positive_derivative_after_sparse_well {P : ℝ[X]} (terms : P.support.card≤3)
    (grow : Tendsto P.eval atTop atTop) {r v : ℝ} (rp : 0<r) (rv : r<v)
    (high : P.eval 0<P.eval r) (deep : P.eval v<P.eval r) (stationary : P.derivative.eval v=0) :
    ∀ x>v, 0<P.derivative.eval x := by
  classical
  obtain ⟨p,hp,best⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (rp.trans rv).le) P.continuous.continuousOn
  have great : P.eval r≤P.eval p := best ⟨rp.le,rv.le⟩
  have pp : 0<p := lt_of_le_of_ne hp.1 (fun eq => high.not_ge (eq ▸ great))
  have pv : p<v := lt_of_le_of_ne hp.2 (fun eq => deep.not_ge (eq ▸ great))
  have atP := (P.hasDerivAt p).deriv.symm.trans (best.isLocalMax (Icc_mem_nhds pp pv)).deriv_eq_zero
  have witness (x : ℝ) : ∃ t>x, 0<P.derivative.eval t := by
    obtain ⟨y,xy,tall⟩ := ((eventually_gt_atTop x).and (grow.eventually_gt_atTop (P.eval x))).exists
    obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope P.eval P.derivative.eval xy P.continuous.continuousOn (fun t _ => P.hasDerivAt t)
    exact ⟨s,hs.1,eq ▸ div_pos (sub_pos.mpr tall) (sub_pos.mpr xy)⟩
  obtain ⟨s,_,sp⟩ := witness v
  have nz : P.derivative≠0 := by intro bad; simp [bad] at sp
  let roots : Fin 2 → ℝ := ![p,v]
  have inj : Function.Injective roots := by intro i j eq; fin_cases i <;> fin_cases j <;> simp_all [roots,pv.ne,pv.ne']
  have all := (sparse_critical_exhaustion nz terms roots inj (by
    intro i; fin_cases i
    exacts [⟨pp,atP⟩,⟨pp.trans pv,stationary⟩])).2
  have nonzero (x : ℝ) (vx : v<x) : P.derivative.eval x≠0 := by
    intro eq
    obtain ⟨i,hit⟩ := (all x ((pp.trans pv).trans vx)).mp eq
    fin_cases i <;> simp [roots] at hit <;> linarith
  intro x vx
  by_contra! bad
  have neg := lt_of_le_of_ne bad (nonzero x vx)
  obtain ⟨y,xy,pos⟩ := witness x
  obtain ⟨t,ht,eq⟩ := intermediate_value_Ioo xy.le P.derivative.continuous.continuousOn (show (0:ℝ)∈Ioo (P.derivative.eval x) (P.derivative.eval y) from ⟨neg,pos⟩)
  exact nonzero t (vx.trans ht.1) eq

theorem final_rise_window_action {P g : ℝ[X]} (jet : ∀ r, r*g.eval r=P.derivative.eval r)
    {v u d h : ℝ} (vp : 0≤v) (vu : v<u) (ud : u<d) (hit : P.eval u=h)
    (least : ∀ x∈Icc 0 v, P.eval v≤P.eval x) (before : ∀ x∈Icc 0 v, P.eval x<h)
    (rise : ∀ x>v, 0<P.derivative.eval x) :
    ∃ W : FirstCrossingWindow P h, W.right=d ∧
      cappedInwardAction P.eval g h d=slopeIntegral g g v u := by
  have inc : StrictMonoOn P.eval (Ici v) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) P.continuous.continuousOn
    rw [interior_Ici]
    intro x hx; rw [(P.hasDerivAt x).deriv]; exact rise x hx
  let a := (v+u)/2
  have va : v<a := by dsimp [a]; linarith only [vu]
  have au : a<u := by dsimp [a]; linarith only [vu]
  let W : FirstCrossingWindow P h := ⟨a,d,vp.trans va.le,au.trans ud,by
    intro x hx; rcases le_or_gt x v with xv|vx
    · exact before x ⟨hx.1,xv⟩
    · exact (inc vx.le vu.le (hx.2.trans_lt au)).trans_eq hit,
    hit ▸ inc vu.le (vu.trans ud).le ud,fun x hx => rise x (va.trans_le hx.1)⟩
  refine ⟨W,rfl,?_⟩
  have tail (x : ℝ) (ux : u≤x) : P.eval u≤P.eval x := inc.monotoneOn vu.le (vu.le.trans ux) ux
  have sm : ContDiff ℝ 1 P.eval := Polynomial.contDiff_aeval (𝕜 := ℝ) _ 1
  have der (x : ℝ) : HasDerivAt P.eval (x*g.eval x) x := jet x ▸ P.hasDerivAt x
  have base := (ordinary_minimum_eq_capped g sm der (vp.trans vu.le) (le_refl u) tail).1
  have arc := inwardAction_rise P g vp vu.le (inc.monotoneOn.mono (fun _ hx => hx.1))
  rw [inwardAction_at_minimum P g vp least,sub_zero] at arc
  rw [← hit,capped_action_cut g sm (vp.trans vu.le) ud.le tail,← base,arc]
  apply intervalIntegral.integral_congr
  intro x _; dsimp [slopeIntegral]; rw [jet]

end SparseLienard
