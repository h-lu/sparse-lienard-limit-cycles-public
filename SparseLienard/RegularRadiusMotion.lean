module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CriticalValleyBend
public import SparseLienard.ValleyVariationLimits

@[expose] public section

/-! Motion of bounded radial intervals when finitely many critical points continue
and two additional critical points escape. Ordinary points, in particular any
regular cutoff chosen before an insertion, keep their radial coordinate. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

structure RegularRadiusMotion {ι : Type*} (l : Filter ι) (E : ℝ[X]) (F : ι → ℝ[X]) where
  radius : ℝ → ι → ℝ
  limit : ∀ r, Tendsto (radius r) l (𝓝 r)
  zero : radius 0=fun _ => 0
  fixed : ∀ r, E.derivative.eval r≠0 → radius r=fun _ => r
  critical : ∀ r>0, E.derivative.eval r=0 → ∀ᶠ i in l, (F i).derivative.eval (radius r i)=0
  regular : ∀ a b, 0≤a → a<b → (∀ x∈Ioo a b, E.derivative.eval x≠0) →
    ∀ᶠ i in l, ∀ x∈Ioo (radius a i) (radius b i), (F i).derivative.eval x≠0

/-- A radially ordered complete list of old critical points determines the motions
of all bounded regular intervals, even if either endpoint is itself critical. -/
def criticalRadiusMotion {ι : Type*} {l : Filter ι} {E : ℝ[X]} {F : ι → ℝ[X]} {N : ℕ}
    (O : CriticalPortrait E N) (old : Fin N → ι → ℝ) (lim : ∀ k, Tendsto (old k) l (𝓝 (O.radius k)))
    (root : ∀ x>0, E.derivative.eval x=0 → ∃ k, O.radius k=x)
    (p c : ι → ℝ) (pl : Tendsto p l atTop) (cl : Tendsto c l atTop)
    (roots : ∀ᶠ i in l, ∀ x>0, (F i).derivative.eval x=0 ↔ (∃ k, old k i=x) ∨ p i=x ∨ c i=x) :
    RegularRadiusMotion l E F := by
  classical
  let move (r : ℝ) : ι → ℝ := if h : ∃ k, O.radius k=r then old h.choose else fun _ => r
  have exact_move (k : Fin N) : move (O.radius k)=old k := by
    have h : ∃ v, O.radius v=O.radius k := ⟨k,rfl⟩
    simp only [move,dite_eq_left h,O.ordered.injective h.choose_spec]
  have limits (r : ℝ) : Tendsto (move r) l (𝓝 r) := by
    by_cases h : ∃ k, O.radius k=r
    · obtain ⟨k,rfl⟩ := h; rw [exact_move]; exact lim k
    · simp only [move,dite_eq_right h]; exact tendsto_const_nhds
  have atZero : move 0=fun _ => 0 := dite_eq_right (fun ⟨k,h⟩ => (O.positive k).ne' h)
  refine ⟨move,limits,atZero,fun r reg => dite_eq_right (fun ⟨k,eq⟩ => reg (eq ▸ O.critical k)),?_,?_⟩
  · intro r rp hc
    obtain ⟨k,rfl⟩ := root r rp hc
    rw [exact_move]
    filter_upwards [roots,(lim k).eventually_const_lt rp] with i all pos
    exact (all _ pos).mpr (.inl ⟨k,rfl⟩)
  · intro a b an ab noncrit
    have each (k : Fin N) : ∀ᶠ i in l, old k i≤ move a i ∨ move b i≤old k i := by
      rcases lt_trichotomy (O.radius k) a with left|eq|right
      · exact ((lim k).eventually_lt (limits a) left).mono fun _ lt => Or.inl lt.le
      · rw [← eq,exact_move]; exact .of_forall fun _ => Or.inl le_rfl
      rcases lt_trichotomy (O.radius k) b with inside|eq|after
      · exact (noncrit _ ⟨right,inside⟩ (O.critical k)).elim
      · rw [← eq,exact_move]; exact .of_forall fun _ => Or.inr le_rfl
      · exact ((limits b).eventually_lt (lim k) after).mono fun _ lt => Or.inr lt.le
    have nonneg : ∀ᶠ i in l, 0≤ move a i := by
      rcases an.eq_or_lt with rfl|pos
      · rw [atZero]; exact .of_forall fun _ => le_rfl
      · exact ((limits a).eventually_const_lt pos).mono fun _ x => x.le
    filter_upwards [roots,eventually_all.mpr each,nonneg,
      (limits b).eventually_lt_const (lt_add_one b),pl.eventually_gt_atTop (b+1),cl.eventually_gt_atTop (b+1)]
      with i all separated left upper pp cc
    intro x hx bad
    rcases (all _ (left.trans_lt hx.1)).mp bad with ⟨k,rfl⟩|rfl|rfl
    · exact (separated k).elim hx.1.not_ge hx.2.not_ge
    · exact (hx.2.trans upper).asymm pp
    · exact (hx.2.trans upper).asymm cc

/-- A strict bound on the whole old prefix continues through its moving endpoint. -/
theorem moving_prefix_below {ι : Type*} {l : Filter ι} (F : ℝ[X][X]) {t v : ι → ℝ} {u h : ℝ}
    (tl : Tendsto t l (𝓝 0)) (vl : Tendsto v l (𝓝 u)) (un : 0≤u)
    (early : ∀ x∈Icc 0 u, (specialize F 0).eval x<h) :
    ∀ᶠ i in l, ∀ x∈Icc 0 (v i), (specialize F (t i)).eval x<h := by
  have cont : Continuous (fun z : (ℝ × ℝ) × ℝ => (specialize F z.1.1).eval (z.1.2*z.2)) :=
    (specialize_smooth F).continuous.comp (show Continuous (fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.1.2*z.2)) by fun_prop)
  have near : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,u), ∀ x∈Icc (0:ℝ) 1, (specialize F z.1).eval (z.2*x)<h := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    exact cont.continuousAt.eventually_lt continuousAt_const (early _ ⟨mul_nonneg un hx.1,mul_le_of_le_one_right un hx.2⟩)
  filter_upwards [(tl.prodMk_nhds vl).eventually near] with i good
  intro x hx
  rcases (hx.1.trans hx.2).eq_or_lt with zero|pos
  · have xz := le_antisymm (hx.2.trans zero.ge) hx.1
    simpa only [xz,mul_zero] using good 0 (left_mem_Icc.mpr zero_le_one)
  · simpa only [mul_div_cancel₀ _ pos.ne'] using good (x/v i) ⟨div_nonneg hx.1 pos.le,(div_le_one pos).mpr hx.2⟩

end SparseLienard
