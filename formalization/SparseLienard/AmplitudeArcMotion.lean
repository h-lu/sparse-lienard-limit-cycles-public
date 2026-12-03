import SparseLienard.MarkedTestMotion

/-! A vertical rescaling changes the floor levels and the inverse of a fixed
test height. It preserves marked tests for any coercive polynomial profile. -/
noncomputable section
namespace SparseLienard
open Filter Set Polynomial
open scoped Topology

theorem amplitude_signed_mark {E Q : ℝ[X]} {h s : ℝ} (grow : Tendsto E.eval atTop atTop)
    (mark : SignedArcMark E Q h s) : ∀ᶠ t : ℝ in 𝓝 0, SignedArcMark (C (1+t)*E) Q h s := by
  let F : ℝ[X][X] := C (1+X)*E.map C
  have form (t : ℝ) : specialize F t=C (1+t)*E := by
    rw [show F=C (1+X)*E.map C from rfl,specialize_mul,specialize_constant]
    simp [specialize]
  have base : specialize F 0=E := by simp [form]
  have positive : ∀ᶠ t : ℝ in 𝓝 0, 1/2<1+t := by
    filter_upwards [lt_mem_nhds (by norm_num : -(1/2:ℝ)<0)] with t lt
    linarith
  let M : RegularRadiusMotion (𝓝 0) (specialize F 0) (fun t => specialize F t) := by
    refine ⟨fun r _ => r,fun _ => tendsto_const_nhds,rfl,fun _ _ => rfl,?_,?_⟩
    · intro r _ root
      rw [base] at root
      exact .of_forall fun t => by simp [form,root]
    · intro a b _ _ reg
      rw [base] at reg
      filter_upwards [positive] with t pos
      intro x hx
      simpa only [form,derivative_C_mul,eval_mul,eval_C] using mul_ne_zero
        (show 1+t≠0 by linarith) (reg x hx)
  have cuts : RetainsRadialCuts (𝓝 0) (specialize F 0) (fun t => specialize F t) := by
    intro b z w limit above
    apply specialized_ray_above_cap F tendsto_id limit above
    obtain ⟨R,far⟩ := (eventually_atTop.1 (grow.eventually_gt_atTop (2*(|z|+2))))
    refine ⟨R,?_⟩
    filter_upwards [positive] with t tp
    intro x xr
    have large := far x xr
    have prod := mul_lt_mul_of_pos_right tp (show 0<E.eval x by linarith [abs_nonneg z])
    simp only [form,eval_mul,eval_C,id_eq]
    linarith [le_abs_self z]
  have transported := M.signed_mark (Q := Q.map C) tendsto_id cuts
    (show SignedArcMark (specialize F 0) (specialize (Q.map C) 0) h s by simpa only [base,specialize_constant] using mark)
  simpa only [form,specialize_constant,id_eq] using transported

end SparseLienard

