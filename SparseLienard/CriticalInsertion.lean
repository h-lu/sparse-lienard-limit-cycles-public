module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CriticalPortrait
public import SparseLienard.EscapingCritical

@[expose] public section

/-! Joining a finite ordered portrait to two escaping simple extrema. The
number of available monomials certifies the resulting list with multiplicity. -/
noncomputable section
namespace SparseLienard
open Filter Polynomial
open scoped Topology

theorem forall_snoc_value {N : ℕ} {v : Fin N → ℝ} {x : ℝ} {p : ℝ → Prop}
    (old : ∀ i, p (v i)) (last : p x) (i : Fin (N+1)) : p (Fin.snoc (α := fun _ => ℝ) v x i) := by
  by_cases hi : i=Fin.last N
  · subst i; simpa using last
  obtain ⟨j,rfl⟩ := i.eq_castSucc_of_ne_last hi
  simpa using old j

structure CriticalBranches {N : ℕ} {E : ℝ[X]} (O : CriticalPortrait E N) (W : ℝ → ℝ[X])
    (A : ℝ → ℝ) (p b k c m j : ℝ) where
  old : (i : Fin N) → ContinuedCritical W E (O.radius i)
  peak : EscapingCritical W A p b k
  floor : EscapingCritical W A c m j

theorem CriticalPortrait.insert_pair {N : ℕ} {E : ℝ[X]} (D : CriticalPortrait E N)
    {W : ℝ → ℝ[X]} {A : ℝ → ℝ} {p c b m k j : ℝ}
    (old : ∀ i, ContinuedCritical W E (D.radius i))
    (peak : EscapingCritical W A p b k) (floor : EscapingCritical W A c m j)
    (pc : p<c) (terms : ∀ᶠ S in atTop, (W S).support.card≤N+3) :
    ∀ᶠ S in atTop, ∃ T : CriticalPortrait (W S) (N+2),
      T.radius=Fin.snoc (Fin.snoc (fun i => (old i).point S) (peak.point S)) (floor.point S) ∧
      (W S).derivative.roots.countP (0<·)=N+2 ∧
      (∀ x>0, (W S).derivative.eval x=0 ↔ ∃ i, T.radius i=x) ∧
      ∀ i, (W S).eval ((old i).point S)<(W S).eval (floor.point S) := by
  have ord (i l : Fin N) : ∀ᶠ S in atTop, i<l → (old i).point S<(old l).point S := by
    by_cases lt : i<l
    · exact ((old i).radius_limit.eventually_lt (old l).radius_limit (D.ordered lt)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (lt h).elim
  have before (i : Fin N) : ∀ᶠ S in atTop, (old i).point S<peak.point S :=
    (((old i).radius_limit.eventually_lt_const (lt_add_one _)).and
      (peak.radius_top.eventually_gt_atTop (D.radius i+1))).mono fun _ h => h.1.trans h.2
  have valid (i : Fin N) : ∀ᶠ S in atTop, 0<(old i).point S ∧ (W S).derivative.eval ((old i).point S)=0 ∧
      (W S).derivative.derivative.eval ((old i).point S)≠0 ∧ 0<(W S).eval ((old i).point S) := by
    filter_upwards [(old i).radius_limit.eventually_const_lt (D.positive i),(old i).critical,
        (old i).height_limit.eventually_const_lt (D.height_pos i)] with S pos roots hv
    exact ⟨pos,roots.1,(mul_ne_zero_iff.mp roots.2.ne').1,hv⟩
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (ord i)),eventually_all.mpr before,
    eventually_all.mpr valid,peak.eventually_ordered floor pc,peak.radius_top.eventually_gt_atTop 0,
    peak.critical,floor.critical,peak.height_top.eventually_gt_atTop 0,floor.height_top.eventually_gt_atTop 0,
    terms,floor.above_finite (fun i => (old i).height_limit)] with S sorted pre facts order pos cp cc hp hc count higher
  let v := fun i => (old i).point S
  let u : Fin (N+2) → ℝ := Fin.snoc (Fin.snoc v (peak.point S)) (floor.point S)
  have a : StrictMono v := fun i l lt => sorted i l lt
  have sorted' : StrictMono u := strictMono_snoc_of_forall_lt (strictMono_snoc_of_forall_lt a pre)
    (forall_snoc_value (p := fun x => x<floor.point S) (fun i => (pre i).trans order) order)
  let valid' := fun x : ℝ => 0<x ∧ (W S).derivative.eval x=0 ∧ (W S).derivative.derivative.eval x≠0 ∧ 0<(W S).eval x
  have peak_ok : valid' (peak.point S) := ⟨pos,cp.1,(mul_ne_zero_iff.mp cp.2.ne').1,hp⟩
  have floor_ok : valid' (floor.point S) := ⟨pos.trans order,cc.1,(mul_ne_zero_iff.mp cc.2.ne').1,hc⟩
  have all (i) : valid' (u i) := forall_snoc_value (p := valid') (forall_snoc_value facts peak_ok) floor_ok i
  let T : CriticalPortrait (W S) (N+2) := ⟨u,sorted',fun i => (all i).1,fun i => (all i).2.1,
    fun i => (all i).2.2.1,fun i => (all i).2.2.2,count⟩
  have nz : (W S).derivative≠0 := by
    intro z
    have := floor_ok.2.2.1
    simp only [z,derivative_zero,eval_zero,ne_eq,not_true_eq_false] at this
  obtain ⟨number,exhaust⟩ := T.exhausts nz
  exact ⟨T,rfl,number,exhaust,higher⟩

end SparseLienard
