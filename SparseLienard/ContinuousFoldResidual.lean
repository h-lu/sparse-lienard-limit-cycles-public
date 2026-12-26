module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldSelection
public import SparseLienard.ThreeMatches

@[expose] public section

/-! Continuity of all three measured residuals on a closed coefficient
box, including coefficients on its boundary. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Polynomial Filter
open scoped Topology ContDiff
attribute [local irreducible] field lowerHit turnPotential markedLaunch
set_option maxHeartbeats 800000

def physicalResidual (W F : ℝ[X]) (ε R H a l r k : ℝ) : Triple :=
  (ascentValue W a,referenceResidual F ε R H,selectedLog F ε R H l r k)

theorem continuous_physical_residual {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {W F : A → ℝ[X]} (ws : ContDiff ℝ ∞ (fun z : A × ℝ => (W z.1).eval z.2))
    (fs : ContDiff ℝ ∞ (fun z : A × ℝ => (F z.1).eval z.2)) (w0 : ∀ q, (W q).eval 0=0)
    (f0 : ∀ q, (F q).eval 0=0) {ε R H a l r k l₁ r₁ : ℝ} (ep : 0<ε) {K : Set A}
    (marks : ∀ q∈K, Nonempty (AscendingMark (W q) 1 a l₁ r₁) ∧ ∃ B : OuterPair (F q) ε H k, B.RegularOn l r) :
    ContinuousOn (fun q => physicalResidual (W q) (F q) ε R H a l r k) K := by
  have rev : ContDiff ℝ ∞ (fun z : A × ℝ => (-F z.1).eval z.2) := by simpa only [eval_neg] using fs.neg
  have reflect := smooth_parameter_field (P := fun p : A => -F p) rev ε
  intro p hp
  obtain ⟨⟨asc⟩,B,reg⟩ := marks p hp
  have refs {σ h : ℝ} (sn : σ≠0) (G : HalfFlight (field (F p) ε) σ h (-H)) :
      ContinuousAt (fun q => upperReference (F q) ε σ H) p := by
    obtain ⟨V,_⟩ := G.exists_flip
    have T : HalfFlight (field (-F p) ε) σ H (-h) := by simpa only [neg_neg] using V
    exact (continuous_lowerHit_parameter (fun q : A => field (-F q) ε) reflect T sn
      (by simp [f0,T.upper_pos.ne']) (by simp [f0,G.upper_pos.ne'])).neg
  have plus := refs one_ne_zero B.plus.refFlight
  have minus := refs (by norm_num : (-1:ℝ)≠0) B.minus.refFlight
  have fallP (q : A) (hq : q∈K) := (Exists.choose_spec (marks q hq).2).plus_fall
  have fallM (q : A) (hq : q∈K) := (Exists.choose_spec (marks q hq).2).minus_fall
  have u := upperAtLevel_continuousWithinAt fs f0 ep (by norm_num) hp fallP B.plus reg.plus_loc B.plusTurn
  have v := upperAtLevel_continuousWithinAt fs f0 ep (by norm_num) hp fallM B.minus reg.minus_loc B.minusTurn
  have x : ContinuousWithinAt (fun q => selectedDeficit (F q) ε 1 H l r 0) K p :=
    ((plus.continuousWithinAt.pow 2).sub (u.pow 2)).div_const 2
  have y : ContinuousWithinAt (fun q => selectedDeficit (F q) ε (-1) H l r k) K p :=
    ((minus.continuousWithinAt.pow 2).sub (v.pow 2)).div_const 2
  have xp : 0<selectedDeficit (F p) ε 1 H l r 0 :=
    (selectedDeficit_eq B.plus (by norm_num) reg.plus_fall reg.plus_loc B.plusTurn) ▸ deficit_pos B.plus
  have yp : 0<selectedDeficit (F p) ε (-1) H l r k :=
    (selectedDeficit_eq B.minus (by norm_num) reg.minus_fall reg.minus_loc B.minusTurn) ▸ deficit_pos B.minus
  have m1 := (ascentValue_continuousAt ws w0 asc).continuousWithinAt (s := K)
  have m2 := ((plus.sub minus).mul_const R |>.div_const 2).continuousWithinAt (s := K)
  have m3 : ContinuousWithinAt (fun q => selectedLog (F q) ε R H l r k) K p :=
    ((x.div y yp.ne').log (div_pos xp yp).ne').const_mul _
  exact m1.prodMk (m2.prodMk m3)

end SparseLienard.R48Fold
