module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ValleyVariationLimits

@[expose] public section

/-! Finite geometric witnesses for both positive-height action variations.
An initial rising test also applies to a profile without any positive critical points.
Completed valleys retain their crests and their regular descending intervals so that
later insertions can transport the same witnesses. -/
noncomputable section
namespace SparseLienard
open Set Polynomial

inductive RegularValleyHistory (E : ℝ[X]) : ℝ → Type where
  | axis : RegularValleyHistory E 0
  | snoc {u p c : ℝ} (prior : RegularValleyHistory E u) (bend : ValleyBend E u p c)
      (descent : ∀ x∈Ioo p c, E.derivative.eval x≠0)
      (a : ℝ) (loc : a∈Ioo u p) (landing : E.eval a=E.eval c) : RegularValleyHistory E c

def RegularValleyHistory.actual {E : ℝ[X]} : {u : ℝ} → RegularValleyHistory E u → ValleyHistory E u
  | _, .axis => .axis
  | _, .snoc prior bend _ _ loc landing => bend.complete prior.actual loc landing

theorem RegularValleyHistory.last_radius {E : ℝ[X]} {u : ℝ} (H : RegularValleyHistory E u) :
    u=0 ∨ (0<u ∧ E.derivative.eval u=0) := by
  cases H with
  | axis => exact Or.inl rfl
  | snoc K bend _ a loc _ => exact Or.inr ⟨K.actual.nonneg.trans_lt (bend.start_lt.trans bend.peak_lt),bend.critical⟩

structure InitialRiseMark (E : ℝ[X]) (h : ℝ) where
  radius : ℝ
  cut : ℝ
  positive : 0<radius
  before_cut : radius<cut
  hit : E.eval radius=h
  rise : StrictMonoOn E.eval (Icc 0 cut)
  regular : ∀ x∈Ioo 0 cut, E.derivative.eval x≠0
  cut_regular : E.derivative.eval cut≠0
  after_cut : ∀ x≥cut, h<E.eval x

structure TerminalValleyMark (E : ℝ[X]) (h : ℝ) where
  start : ℝ
  peak : ℝ
  floor : ℝ
  landing : ℝ
  radius : ℝ
  cut : ℝ
  prior : RegularValleyHistory E start
  bend : ValleyBend E start peak floor
  descent : ∀ x∈Ioo peak floor, E.derivative.eval x≠0
  landing_loc : landing∈Ioo start peak
  level : E.eval landing=E.eval floor
  hit : E.eval radius=h
  early : ∀ x∈Icc 0 start, E.eval x<h
  away_floor : h≠E.eval floor
  away_peak : h≠E.eval peak
  low : h<E.eval floor → radius∈Ioo start peak
  high : ¬h<E.eval floor → floor<radius
  floor_cut : floor<cut
  radius_cut : radius<cut
  rise : StrictMonoOn E.eval (Icc floor cut)
  regular : ∀ x∈Ioo floor cut, E.derivative.eval x≠0
  cut_regular : E.derivative.eval cut≠0
  after_cut : ∀ x≥cut, max h (E.eval floor)<E.eval x

def TerminalValleyMark.values {E : ℝ[X]} {h : ℝ} (M : TerminalValleyMark E h) (Q : ℝ[X]) : ℝ × ℝ :=
  let g := E.derivative.divX
  let U := radialVariation g Q
  lastValleyValues h (E.eval M.floor) (E.eval M.peak) (M.prior.actual.offset g Q)
    (U M.radius) (U M.landing+g.eval M.landing*Q.eval M.floor) (U M.floor)

def SignedArcMark (E Q : ℝ[X]) (h s : ℝ) : Prop :=
  (∃ M : InitialRiseMark E h, 0<s*radialVariation E.derivative.divX Q M.radius) ∨
    ∃ M : TerminalValleyMark E h, 0<s*(M.values Q).1 ∧ 0<s*(M.values Q).2

theorem InitialRiseMark.action_test {E Q g : ℝ[X]} {h : ℝ} (M : InitialRiseMark E h)
    (qz : Q.eval 0=0) (gd : ∀ x, E.derivative.eval x=x*g.eval x) :
    Nonempty (PositiveActionTest E Q g h (radialVariation g Q M.radius) (radialVariation g Q M.radius)) := by
  have span := M.positive.trans M.before_cut
  have early : E.eval 0<h := (M.rise (left_mem_Icc.mpr span.le) ⟨M.positive.le,M.before_cut.le⟩ M.positive).trans_eq M.hit
  obtain ⟨W,vd,_⟩ := window_on_regular_rise le_rfl M.positive M.before_cut M.hit
    (fun x hx => (le_antisymm hx.2 hx.1) ▸ early) M.rise M.regular
  have after (x : ℝ) (vx : M.radius<x) : h<E.eval x := by
    rcases le_total x M.cut with small|outside
    · exact M.hit.symm.trans_lt (M.rise ⟨M.positive.le,M.before_cut.le⟩ ⟨(M.positive.trans vx).le,small⟩ vx)
    · exact M.after_cut x outside
  have rise := M.rise.mono (Icc_subset_Icc_right M.before_cut.le)
  let K : ValleyHistory E 0 := .axis
  refine ⟨⟨W,fun R k w A cut dA kd s sd sz => ?_,fun R k w A cut kd s sd sz => ?_⟩⟩
  · simpa only [K,ValleyHistory.offset,zero_add] using
      K.rising_variation (R := R) (w := w) M.positive vd dA rise M.hit after qz gd kd sd sz
  · exact (K.rising_variation (R := R) (w := w) M.positive (cut.right_of_le M.hit.le) le_rfl rise M.hit after qz gd kd sd sz).congr_deriv (zero_add _)

theorem SignedArcMark.action_test {E Q : ℝ[X]} {h s : ℝ} (mark : SignedArcMark E Q h s)
    (ez : E.derivative.eval 0=0) (qz : Q.eval 0=0) :
    ∃ vo vi : ℝ, Nonempty (PositiveActionTest E Q E.derivative.divX h vo vi) ∧ 0<s*vo ∧ 0<s*vi := by
  have gd (x : ℝ) : E.derivative.eval x=x*E.derivative.divX.eval x := by
    simpa only [ez,sub_zero] using (divX_eval_sub_axis E.derivative x).symm
  rcases mark with ⟨M,strict⟩|⟨M,so,si⟩
  · exact ⟨_,_,M.action_test qz gd,strict,strict⟩
  · exact ⟨_,_,M.bend.action_test_before M.floor_cut M.radius_cut M.rise M.regular
      (fun y hy => M.after_cut y hy.le) M.prior.actual M.landing_loc M.level M.hit M.early
      M.away_floor M.away_peak M.low M.high qz gd,so,si⟩

end SparseLienard
