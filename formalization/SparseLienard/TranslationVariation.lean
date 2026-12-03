import SparseLienard.ValleyTerminalVariation

/-! The infinitesimal translation of an even profile is its derivative.
For this direction the Wronskian density on every retained rise is a
square, and the landing correction vanishes at each stationary floor. -/
noncomputable section
namespace SparseLienard
open Set Polynomial MeasureTheory

theorem translation_variation (g : ℝ[X]) (v : ℝ) :
    radialVariation g (X*g) v=∫ x in (0:ℝ)..v, (g.eval x)^2 := by
  apply intervalIntegral.integral_congr
  intro x _
  simp only [eval_sub,eval_mul,derivative_mul,derivative_X,one_mul,eval_add,eval_X]
  ring

theorem strictMono_translation_variation {g : ℝ[X]} (nz : g≠0) : StrictMono (radialVariation g (X*g)) := by
  intro a b ab
  obtain ⟨z,loc,regular⟩ := (Ioo_infinite ab).exists_notMem_finite (finite_setOfPred_isRoot nz)
  have pos := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (f := fun _ => (0:ℝ))
    (g := fun x => (g.eval x)^2) ab continuousOn_const (g.continuous.pow 2).continuousOn
    (fun x _ => sq_nonneg _) ⟨z,⟨loc.1.le,loc.2.le⟩,sq_pos_of_ne_zero (show g.eval z≠0 from regular)⟩
  rw [intervalIntegral.integral_zero] at pos
  have add := intervalIntegral.integral_add_adjacent_intervals (a := (0:ℝ)) (b := a) (c := b)
    ((g.continuous.pow 2).intervalIntegrable (μ := volume) _ _) ((g.continuous.pow 2).intervalIntegrable _ _)
  rw [translation_variation,translation_variation]
  simpa only [Pi.pow_apply] using (lt_add_of_pos_right (∫ x in (0:ℝ)..a, ((fun r => g.eval r)^2) x) pos).trans_eq add

end SparseLienard
