module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.InsertedArcMotion
public import SparseLienard.R48Valley.InsertedActionTests

public section

/-! One insertion preserves all marked positive tests and realizes six new changes
of each action variation on the same polynomial pair. The terminal history and
every signed mark are retained for the next step. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
attribute [local irreducible] evenPoly oddPoly slopePoly

private theorem leading_orientation {k : ℕ} {β : ℝ} (s : 0<(-1:ℝ)^k*β) : β/|β|=(-1:ℝ)^k := by
  rcases Nat.even_or_odd k with even|odd
  · rw [even.neg_one_pow,one_mul] at s
    rw [even.neg_one_pow,abs_of_pos s,div_self s.ne']
  · rw [odd.neg_one_pow,neg_one_mul,neg_pos] at s
    rw [odd.neg_one_pow,abs_of_neg s,div_neg,div_self s.ne]

theorem positive_stage_insertion : ∀ᶠ n : ℕ in atTop, ∀ (j : Fin 4) (P Z : ℝ[X]) (α β : ℝ) {N k : ℕ},
    P.natDegree<e n+2 → Z.natDegree<e n+(1+2*j.val) → 0<α → 0<(-1:ℝ)^k*β →
    Nonempty (CriticalPortrait (P+C α*X^(e n+2)) N) →
    PositiveValleyStage (P+C α*X^(e n+2)) (Z+C β*X^(e n+(1+2*j.val))) k →
    ∀ᶠ S in atTop, PositiveValleyStage (insertedEvenPoly P α n S) (insertedOddPoly Z β n j.val S) (k+6) := by
  filter_upwards [new_offset_six_six_signs] with n ⟨D,signs⟩
  intro j P Z α β N k de dq ap orient ⟨O⟩ stage
  have bn : β≠0 := fun eq => by simp [eq] at orient
  obtain ⟨B,K,ko,kp,avoid,localTests⟩ := signs j P Z α β de dq ap bn O
  let F := oldEvenFamily P α n
  let Q := oldOddFamily Z β n j.val
  let E := specialize F 0
  let W := specialize Q 0
  let f := fun S : ℝ => specialize F S⁻¹
  let w := fun S : ℝ => specialize Q S⁻¹
  have base : PositiveValleyStage E W k := by simpa only [E,W,F,Q,oldEvenFamily_zero,oldOddFamily_zero] using stage
  obtain ⟨u,⟨history⟩,last⟩ := base.completed
  obtain ⟨H,ho,hp,previous⟩ := base.heights
  have motion : ∃ M : RegularRadiusMotion atTop E f, (∀ i, M.radius (O.radius i)=(B.old i).point) ∧
      ∀ᶠ S in atTop, LastValley (f S) (M.radius u S) (B.peak.point S) (B.floor.point S) ∧
        ∀ x∈Ioo (B.peak.point S) (B.floor.point S), (f S).derivative.eval x≠0 := by
    obtain ⟨M,same⟩ := B.radius_motion de ap
    rw [show E=P+C α*X^(e n+2) from oldEvenFamily_zero ..,
      show f=insertedEvenPoly P α n from funext (oldEvenFamily_at P α n)]
    exact ⟨M,same,B.outer_bend de ap M same history.actual.nonneg (by simpa only [E,F,oldEvenFamily_zero] using last)⟩
  obtain ⟨M,same,geometry⟩ := motion
  have cuts : RetainsRadialCuts atTop E f := by simpa only [E,f,F,oldEvenFamily_zero,oldEvenFamily_at] using B.cuts de ap
  obtain ⟨off,ol,continued⟩ := M.history tendsto_inv_atTop_zero Q history
  have retained := eventually_all.mpr (fun i => M.signed_mark tendsto_inv_atTop_zero cuts (previous i))
  obtain ⟨a,v,fresh⟩ := localTests off _ ol
  let A := fun S : ℝ => α*S^(e n+2)
  let Y := fun S i => A S*K i
  have huge : Tendsto A atTop atTop := tendsto_const_nhds.pos_mul_atTop ap (tendsto_pow_atTop (by omega))
  have separate := eventually_all.mpr (fun i => eventually_all.mpr (fun l => (huge.atTop_mul_const (kp l)).eventually_gt_atTop (H i)))
  have scalePos : ∀ᶠ S in atTop, 0<A S := huge.eventually_gt_atTop _
  have heights (i : Fin 7) := (scaled_height_test scalePos B.floor.height_limit (avoid i).1).and
    (scaled_height_test scalePos B.peak.height_limit (avoid i).2)
  obtain ⟨z,_,maximal⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr history.actual.nonneg) E.continuous.continuousOn
  have upper := moving_prefix_below F tendsto_inv_atTop_zero (M.limit u) history.actual.nonneg
    (fun x hx => (maximal hx).trans_lt (lt_add_one (E.eval z)))
  have high := eventually_all.mpr (fun i => (huge.atTop_mul_const (kp i)).eventually_gt_atTop (E.eval z+1))
  have start : u=0 ∨ ∃ i, O.radius i=u := by
    rcases history.last_radius with eq|⟨pos,crit⟩
    · exact Or.inl eq
    · have nonzero : (P+C α*X^(e n+2)).derivative≠0 := by
        have mon := natDegree_C_mul_X_pow (e n+2) α ap.ne'
        have deg := natDegree_add_eq_right_of_natDegree_lt (p := P) (q := C α*X^(e n+2)) (by rw [mon]; exact de)
        intro hz
        have := Polynomial.derivative_eq_zero.mp hz
        omega
      exact Or.inr (((O.exhausts nonzero).2 _ pos).mp (by simpa only [E,F,oldEvenFamily_zero] using crit))
  have ω := leading_orientation orient
  suffices carried : ∀ᶠ S in atTop, PositiveValleyStage (f S) (w S) (k+6) by
    simpa only [f,w,F,Q,oldEvenFamily_at,oldOddFamily_at] using carried
  filter_upwards [geometry,continued,retained,fresh,separate,upper,high,eventually_all.mpr heights] with S geom historyNow old new apart below large chambers
  obtain ⟨J,offset⟩ := historyNow
  have each (i : Fin 7) : ∃ M' : TerminalValleyMark (f S) (Y S i),
      M'.floor=B.floor.point S ∧ 0<(-1:ℝ)^(k+i.val)*(M'.values (w S)).1 ∧ 0<(-1:ℝ)^(k+i.val)*(M'.values (w S)).2 := by
    obtain ⟨ap',vp',land,hit,after,inside,lo,hi,so,si⟩ := new.2 i
    have before : M.radius u S<a i S ∧ M.radius u S<v i S := by
      rcases start with rfl|⟨idx,eq⟩
      · rw [M.zero]; exact ⟨ap',vp'⟩
      · rw [← eq,same]; exact after idx
    have land' : (f S).eval (a i S)=(f S).eval (B.floor.point S) := by simpa only [f,F,oldEvenFamily_at] using land
    have hit' : (f S).eval (v i S)=Y S i := by simpa only [f,F,oldEvenFamily_at,A,Y] using hit
    have fc : (Y S i<(f S).eval (B.floor.point S) ↔ K i<(evenPoly n).eval D.c) ∧ Y S i≠(f S).eval (B.floor.point S) := by
      simpa only [f,F,oldEvenFamily_at,Y] using (chambers i).1
    have pc : Y S i≠(f S).eval (B.peak.point S) := by simpa only [f,F,oldEvenFamily_at,Y] using (chambers i).2.2
    let V := geom.1.mark J geom.2 ⟨before.1,inside⟩ land' hit' (fun x hx => (below x hx).trans (large i))
      fc.2 pc (fun less => ⟨before.2,lo (fc.1.mp less)⟩) (fun no => hi (fun low => no (fc.1.mpr low)))
    have eq : V.values (w S)=insertionArcValues (f S) (w S) (B.peak.point S) (B.floor.point S) (a i S) (v i S) (Y S i) (off S) := by
      change lastValleyValues _ _ _ (J.actual.offset _ _) _ _ _=_
      rw [offset]; rfl
    refine ⟨V,rfl,?_⟩
    rw [eq,pow_add,mul_comm ((-1:ℝ)^k),← ω]
    simpa only [f,w,F,Q,oldEvenFamily_at,oldOddFamily_at,Y,A] using And.intro so si
  obtain ⟨V,vc,_,_⟩ := each 0
  refine ⟨⟨B.floor.point S,?_,geom.1.last_regular⟩,?_⟩
  · rw [← vc]; exact ⟨V.prior.snoc V.bend V.descent V.landing V.landing_loc V.level⟩
  · apply splice_ordered_marks (P := fun i h => SignedArcMark (f S) (w S) h ((-1:ℝ)^i)) ho new.1 hp apart old
    intro i
    obtain ⟨V,_,so,si⟩ := each i
    exact .inr ⟨V,so,si⟩

end SparseLienard.R48Valley
