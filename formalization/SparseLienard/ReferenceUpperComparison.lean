import SparseLienard.DescendingReference
import SparseLienard.SuffixVariation
import SparseLienard.SymmetricVariation

/-! Finite comparison of the two upper references used by the second
matching equation. The crest error is controlled on each physical shot. -/
noncomputable section
namespace SparseLienard
open Set Polynomial

/-- Compact geometry for shooting from lower height `-H` through a
crest. The upper bound is required only on the finite radial interval. -/
structure ReferenceCrest (P : ℝ[X]) (σ H R K : ℝ) where
  radius : ℝ
  pos : 0<radius
  lt_cut : radius<R
  before : ∀ x∈Icc 0 radius, -P.eval (σ*x)≤K
  barrier : P.eval (σ*R)< -H
  maximum : ∀ x∈Icc 0 R, P.eval (σ*x)≤P.eval (σ*radius)

/-- Finite M2 estimate in upper-axis ordinates, with no assumption about
the existence of the two reference flights. Their lower ordinates are
exactly the same prescribed number. -/
theorem finite_upper_reference_difference {P : ℝ[X]} {ε H R K : ℝ} (dvd : X^2∣P) (ep : 0<ε)
    (hp : 0<H) (right : ReferenceCrest P 1 H R K) (left : ReferenceCrest P (-1) H R K)
    (room : K+Real.sqrt ε*R<H) :
    ∃ u v : ℝ, Nonempty (HalfFlight (field P ε) 1 u (-H)) ∧
      Nonempty (HalfFlight (field P ε) (-1) v (-H)) ∧
      |(u-v)-(P.eval right.radius-P.eval (-left.radius))|≤Real.sqrt ε*R := by
  have atCrest {σ : ℝ} (side : σ*σ=1) (C : ReferenceCrest P σ H R K) :=
    descending_reference_flight dvd ep side hp C.pos C.lt_cut C.barrier C.before
      ((add_le_add_right (mul_le_mul_of_nonneg_left C.lt_cut.le (Real.sqrt_nonneg ε)) K).trans_lt
        (by simpa only [add_comm K] using room)) rfl C.maximum
  obtain ⟨u,F,_,_,lo₁,hi₁⟩ := atCrest (by norm_num : (1:ℝ)*1=1) right
  obtain ⟨v,G,_,_,lo₂,hi₂⟩ := atCrest (by norm_num : (-1:ℝ)*(-1)=1) left
  simp only [one_mul,neg_one_mul] at lo₁ hi₁ lo₂ hi₂
  exact ⟨u,v,⟨F⟩,⟨G⟩,abs_le.mpr ⟨by linarith only [lo₁,hi₂],by linarith only [hi₁,lo₂]⟩⟩

/-- First variation of the compact crest height at a unique (possibly
moving) maximizer. This functional is the comparison term in the finite
upper-reference estimate. -/
theorem compact_crest_variation {E Q R : ℝ → ℝ} (ec : Continuous E) (qc : Continuous Q) (rc : Continuous R)
    {a b p : ℝ} (inCrest : p∈Icc a b) (peak : ∀ x∈Icc a b, x≠p → E x<E p) {s : ℝ → ℝ}
    (flat : HasDerivAt s 0 0) (zero : s 0=0) :
    HasDerivAt (fun t => -suffixMin (fun x => -(E x+t*Q x+s t*R x)) b a) (Q p) 0 := by
  have least (x : ℝ) (hx : x∈Icc a b) : -E p ≤ -E x := by
    rcases eq_or_ne x p with rfl|ne
    · rfl
    · exact neg_le_neg (peak x hx ne).le
  have unique (x : ℝ) (hx : x∈Icc a b) (eq : -E x= -E p) : x=p := by
    by_contra ne
    exact (peak x hx ne).ne (neg_inj.mp eq)
  have d := suffixMin_variation ec.neg qc.neg rc.neg inCrest least unique flat zero
  simpa only [Pi.neg_def,neg_neg,mul_neg,neg_add_rev,add_assoc,add_comm,add_left_comm] using d.neg

end SparseLienard
