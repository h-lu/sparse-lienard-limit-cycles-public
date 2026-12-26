module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OrdinaryCoefficientInterval

public section

/-! Strict lower-hit signs and a compact interval of admissible launches
are jointly open in a smooth finite-dimensional family of physical fields. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target
open scoped Topology ContDiff

theorem SignedOrdinaryHits.eventually {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (P : A → ℝ[X]) (smooth : ContDiff ℝ ∞ (fun z : A × Plane => fieldValue (field (P z.1) 1) z.2))
    {p : A} (zero : (P p).eval 0=0) {h s : ℝ} (mark : SignedOrdinaryHits (P p) h s) :
    ∀ᶠ q in 𝓝 p, SignedOrdinaryHits (P q) h s := by
  obtain ⟨bl,br,⟨L⟩,⟨R⟩,strict⟩ := mark
  let Xf := fun a => field (P a) 1
  have each {σ b : ℝ} (H : HalfFlight (Xf p) σ h b) (sn : σ≠0) :
      ContinuousAt (fun q => lowerHit (Xf q) σ h) p ∧
      ∀ᶠ q in 𝓝 p, Nonempty (HalfFlight (Xf q) σ h (lowerHit (Xf q) σ h)) := by
    refine ⟨continuous_lowerHit_parameter Xf smooth H sn (by simp [Xf,zero,H.upper_pos.ne']) (by simp [Xf,zero,H.lower_neg.ne]),?_⟩
    have domain := compact_flight_neighborhood P 1 smooth p zero (isCompact_singleton (x := h)) sn
      (fun y eq => (mem_singleton_iff.mp eq).symm ▸ ⟨b,⟨H⟩⟩)
    filter_upwards [domain] with q base
    obtain ⟨_,⟨G⟩⟩ := base h rfl
    exact lowerHit_eq G ▸ Nonempty.intro G
  have left := each L (by norm_num)
  have right := each R one_ne_zero
  have signed : 0<s*(lowerHit (Xf p) (-1) h-lowerHit (Xf p) 1 h) := by rw [lowerHit_eq L,lowerHit_eq R]; exact strict
  filter_upwards [((left.1.sub right.1).tendsto.const_mul s).eventually_const_lt signed,left.2,right.2] with q gap l r
  exact ⟨_,_,l,r,gap⟩

end SparseLienard

