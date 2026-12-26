module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.MarkedTestMotion
public import SparseLienard.OrderedSignLists

@[expose] public section

/-! A finite stage records the terminal completed history and the geometric
witness for each signed height. The last outward branch stays regular. -/
noncomputable section
namespace SparseLienard
open Set Polynomial Filter
open scoped Topology

structure PositiveValleyStage (E Q : ℝ[X]) (k : ℕ) : Prop where
  completed : ∃ u : ℝ, Nonempty (RegularValleyHistory E u) ∧ ∀ x>u, E.derivative.eval x≠0
  heights : ∃ H : Fin (k+1) → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧
    ∀ i, SignedArcMark E Q (H i) ((-1:ℝ)^i.val)

/-- An exhaustive root test beyond the last old floor gives the two monotone
branches and the exterior rise, including regularity on each open interval. -/
theorem last_valley_of_outer_roots {E : ℝ[X]} {u p c : ℝ} (up : u<p) (pc : p<c)
    (increase : E.eval u<E.eval p) (decrease : E.eval c<E.eval p) (crit : E.derivative.eval c=0)
    (roots : ∀ x>u, E.derivative.eval x=0 → x=p ∨ x=c) (grow : Tendsto E.eval atTop atTop) :
    LastValley E u p c ∧ ∀ x∈Ioo p c, E.derivative.eval x≠0 := by
  have first (x : ℝ) (hx : x∈Ioo u p) : E.derivative.eval x≠0 :=
    fun eq => (roots x hx.1 eq).elim hx.2.ne (hx.2.trans pc).ne
  have down (x : ℝ) (hx : x∈Ioo p c) : E.derivative.eval x≠0 :=
    fun eq => (roots x (up.trans hx.1) eq).elim hx.1.ne' hx.2.ne
  have last (x : ℝ) (cx : c<x) : E.derivative.eval x≠0 :=
    fun eq => (roots x ((up.trans pc).trans cx) eq).elim (pc.trans cx).ne' cx.ne'
  exact ⟨⟨up,pc,rising_on_regular_interval up.le increase.le first,
    falling_on_regular_interval pc.le decrease.le down,rising_on_regular_tail grow last,crit,first,last⟩,down⟩

/-- Tests on the final bend acquire a regular finite cutoff. That same cutoff
can be retained when a later valley is inserted. -/
def LastValley.mark {E : ℝ[X]} {u p c a v h : ℝ} (S : LastValley E u p c) (H : RegularValleyHistory E u)
    (descent : ∀ x∈Ioo p c, E.derivative.eval x≠0) (loc : a∈Ioo u p) (land : E.eval a=E.eval c)
    (hit : E.eval v=h) (early : ∀ x∈Icc 0 u, E.eval x<h)
    (hc : h≠E.eval c) (hp : h≠E.eval p) (low : h<E.eval c → v∈Ioo u p)
    (high : ¬h<E.eval c → c<v) : TerminalValleyMark E h := by
  let b := max c v+1
  have cb : c<b := (le_max_left ..).trans_lt (lt_add_one _)
  have vb : v<b := (le_max_right ..).trans_lt (lt_add_one _)
  refine ⟨u,p,c,a,v,b,H,S.bend,descent,loc,land,hit,early,hc,hp,low,high,cb,vb,
    S.tail.mono Icc_subset_Ici_self,fun x hx => S.last_regular x hx.1,S.last_regular b cb,?_⟩
  intro y by'
  have cy := cb.trans_le by'
  have floor := S.tail (Set.mem_Ici.mpr (le_refl c)) cy.le cy
  refine max_lt ?_ floor
  by_cases lo : h<E.eval c
  · exact lo.trans floor
  · exact hit.symm.trans_lt (S.tail (high lo).le cy.le (vb.trans_le by'))

end SparseLienard
