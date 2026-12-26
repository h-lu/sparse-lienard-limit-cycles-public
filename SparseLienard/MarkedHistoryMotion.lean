module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.MarkedValleyTests
public import SparseLienard.RegularRadiusMotion

public section

/-! Continuation of an arbitrary finite completed history, retaining enough regular
geometry to repeat the construction. Each moving landing solves the equation at
the new floor height. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

namespace RegularRadiusMotion
variable {ι : Type*} {l : Filter ι} {F : ℝ[X][X]} {t : ι → ℝ}
variable (M : RegularRadiusMotion l (specialize F 0) (fun i => specialize F (t i))) (tl : Tendsto t l (𝓝 0))
include M tl

theorem rise {a b : ℝ} (an : 0≤a) (ab : a<b) (up : StrictMonoOn (specialize F 0).eval (Icc a b))
    (reg : ∀ x∈Ioo a b, (specialize F 0).derivative.eval x≠0) :
    ∀ᶠ i in l, StrictMonoOn (specialize F (t i)).eval (Icc (M.radius a i) (M.radius b i)) ∧
      ∀ x∈Ioo (M.radius a i) (M.radius b i), (specialize F (t i)).derivative.eval x≠0 := by
  have ord := up (left_mem_Icc.mpr ab.le) (right_mem_Icc.mpr ab.le) ab
  filter_upwards [(M.limit a).eventually_lt (M.limit b) ab,M.regular a b an ab reg,
    (specialize_limit F tl (M.limit a)).eventually_lt (specialize_limit F tl (M.limit b)) ord] with i sep regular high
  exact ⟨rising_on_regular_interval sep.le high.le regular,regular⟩

theorem bend {u p c : ℝ} (un : 0≤u) (S : ValleyBend (specialize F 0) u p c)
    (reg : ∀ x∈Ioo p c, (specialize F 0).derivative.eval x≠0) :
    ∀ᶠ i in l, ValleyBend (specialize F (t i)) (M.radius u i) (M.radius p i) (M.radius c i) ∧
      ∀ x∈Ioo (M.radius p i) (M.radius c i), (specialize F (t i)).derivative.eval x≠0 := by
  have pc := S.peak_lt
  have ord := S.fall (left_mem_Icc.mpr pc.le) (right_mem_Icc.mpr pc.le) pc
  have pp := un.trans_lt S.start_lt
  filter_upwards [M.rise tl un S.start_lt S.rise S.first_regular,(M.limit u).eventually_lt (M.limit p) S.start_lt,
    (M.limit p).eventually_lt (M.limit c) pc,M.regular p c pp.le pc reg,
    M.critical c (pp.trans pc) S.critical,
    (specialize_limit F tl (M.limit c)).eventually_lt (specialize_limit F tl (M.limit p)) ord]
      with i up first last regular crit down
  exact ⟨⟨first,last,up.1,falling_on_regular_interval last.le down.le regular,crit,up.2⟩,regular⟩

theorem history (Q : ℝ[X][X]) {u : ℝ} (H : RegularValleyHistory (specialize F 0) u) :
    ∃ off : ι → ℝ, Tendsto off l (𝓝 (H.actual.offset (specialize F 0).derivative.divX (specialize Q 0))) ∧
      ∀ᶠ i in l, ∃ K : RegularValleyHistory (specialize F (t i)) (M.radius u i),
        K.actual.offset (specialize F (t i)).derivative.divX (specialize Q (t i))=off i := by
  induction H with
  | axis =>
    refine ⟨fun _ => 0,tendsto_const_nhds,?_⟩
    rw [M.zero]
    exact .of_forall fun _ => ⟨.axis,rfl⟩
  | @snoc u p c prior S descent a loc landing ih =>
    obtain ⟨off,ol,valid⟩ := ih
    obtain ⟨land,al,levels⟩ := regular_inverse_along F landing (S.first_regular a loc) tl
      (specialize_limit F tl (M.limit c))
    let G := F.derivative.divX
    let U := fun i => radialVariation (specialize G (t i)) (specialize Q (t i))
    let step := fun i => U i (land i)-U i (M.radius c i)+(specialize G (t i)).eval (land i)*(specialize Q (t i)).eval (M.radius c i)
    have inc := ((specialized_radialVariation_limit G Q tl al).sub (specialized_radialVariation_limit G Q tl (M.limit c))).add
      ((specialize_limit G tl al).mul (specialize_limit Q tl (M.limit c)))
    refine ⟨fun i => off i+step i,?_,?_⟩
    · simpa only [step,U,G,RegularValleyHistory.actual,ValleyBend.complete,ValleyHistory.offset,specialize_derivative,specialize_divX] using ol.add inc
    filter_upwards [valid,M.bend tl prior.actual.nonneg S descent,levels,
      (M.limit u).eventually_lt al loc.1,al.eventually_lt (M.limit p) loc.2] with i hist geom eq lo hi
    obtain ⟨K,koff⟩ := hist
    simp only [specialize_derivative,specialize_divX] at koff
    exact ⟨K.snoc geom.1 geom.2 (land i) ⟨lo,hi⟩ eq,by
      simp only [RegularValleyHistory.actual,ValleyBend.complete,ValleyHistory.offset,koff,step,U,G,specialize_derivative,specialize_divX]⟩

end RegularRadiusMotion
end SparseLienard
