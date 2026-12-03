import SparseLienard.Portrait26.SeedDeficit
import SparseLienard.Portrait26.ValleyOrbits

noncomputable section
namespace SparseLienard.Portrait26
open Set Certificate Hilbert16Target

/-- Signed normalized logarithmic separation at W=21,22,32768.
The common positive multiplier converts to seed units. -/
theorem seed_physical_log_separation (s : SeedTest) (mem : s ∈ seedTests) {a : ℝ} (ha : parameterBox.Contains a) :
    let cost := fun right => -(ε:ℝ)*Real.log (tableDeficit right a (seedEndpoint s).height/ε)
    let difference := (N:ℝ)^26*(cost false-cost true)
    if s.positive then 1000 < difference else difference < -1000 := by
  let r : Shape (halfSign true) a (shapeBoxes true) := (checkShape_sound right_shape_checked ha).some
  let l : Shape (halfSign false) a (shapeBoxes false) := (checkShape_sound left_shape_checked ha).some
  let t := (N:ℝ)*seedTurnRadius s true a
  let u := (N:ℝ)*seedTurnRadius s false a
  let rr := (N:ℝ)*r.ρ
  let ll := (N:ℝ)*l.ρ
  let A := fun σ => quantity .action σ true a
  let sr := A 1 t-A 1 rr
  let sl := A (-1) u-A (-1) ll
  let cost := fun side => -(ε:ℝ)*Real.log (tableDeficit side a (seedEndpoint s).height/ε)
  let n := (N:ℝ)^26
  have ⟨_,_,ht,hr,_⟩ := seed_turn_geometry s mem true ha r
  have ⟨_,_,hu,hl,_⟩ := seed_turn_geometry s mem false ha l
  have er : |n*cost true-sr| < 4 := seed_endpoint_physical_cost s mem true ha r
  have el : |n*cost false-sl| < 4 := seed_endpoint_physical_cost s mem false ha l
  have separate := seed_cost_separation mem ha ht hu hr hl er.le el.le
  change (if s.positive then 1000 < sl+(n*cost false-sl)-(sr+(n*cost true-sr))
    else sl+(n*cost false-sl)-(sr+(n*cost true-sr)) < -1000) at separate
  rwa [show sl+(n*cost false-sl)-(sr+(n*cost true-sr))=n*(cost false-cost true) by ring] at separate

theorem seed_classical_sign (s : SeedTest) (mem : s ∈ seedTests) {a : ℝ} (ha : parameterBox.Contains a)
    (bal : balancedReference a) :
    let X := field (classicalPrimitive a) 1
    let Y := ((C*s.height:ℚ):ℝ)
    let gap := lowerHit X 1 Y-lowerHit X (-1) Y
    if s.positive then 0 < gap else gap < 0 := by
  let h := (seedEndpoint s).height
  have checked : seedTests.all (fun f => decide (0 < (seedEndpoint f).height ∧ (seedEndpoint f).height < D)) =
    true := by decide +kernel
  have ⟨hp,hD⟩ := of_decide_eq_true (List.all_eq_true.mp checked s mem)
  have order := balanced_classical_log_order hp hD ha bal
  have phys := seed_physical_log_separation s mem ha
  have id : N^14*h=s.height := by change N^14*(s.height/N^14)=_; rw [mul_div_cancel₀ _ (by norm_num [N] : N^14 ≠ 0)]
  change N^14*(seedEndpoint s).height=_ at id
  dsimp only at phys order ⊢
  rw [id] at order
  have positive : 0 < (N:ℝ)^26 := by norm_num [N]
  split <;> rename_i yes
  · rw [ite_eq_left yes] at phys
    exact order.1.mpr ((mul_pos_iff_of_pos_left positive).mp (lt_trans (by norm_num) phys))
  · rw [ite_eq_right yes] at phys
    exact order.2.mpr (neg_of_mul_neg_right (lt_trans phys (by norm_num)) positive.le)

/-- All sixteen signs of the eight physical return brackets for one exact parameter. -/
theorem all_classical_window_signs {a : ℝ} (ha : parameterBox.Contains a) (bal : balancedReference a) :
    let X := field (classicalPrimitive a) 1
    let d := fun y => lowerHit X 1 y-lowerHit X (-1) y
    ∀ i, let W := classicalWindow i
      (d W.lo < 0 ∧ 0 < d W.hi) ∨ (0 < d W.lo ∧ d W.hi < 0) := by
  let X := field (classicalPrimitive a) 1
  let d := fun h => lowerHit X 1 h-lowerHit X (-1) h
  dsimp only
  intro i
  by_cases outer : 2 ≤ i.val
  · let j : Fin 6 := ⟨i.val-2,by omega⟩
    have eq : valleyWindowIndex j=i := Fin.ext (by change i.val-2+2=i.val; omega)
    rw [← eq]; exact valley_window_signs ha bal j
  have first : d ((1/(100*C):ℚ):ℝ) < 0 := first_classical_gap_negative ha
  have s0 : 0 < d ((C*21:ℚ):ℝ) := seed_classical_sign seedTests[0] (List.getElem_mem ..) ha bal
  have s1 : 0 < d ((C*22:ℚ):ℝ) := seed_classical_sign seedTests[1] (List.getElem_mem ..) ha bal
  have s2 : d ((C*32768:ℚ):ℝ) < 0 := seed_classical_sign seedTests[2] (List.getElem_mem ..) ha bal
  have cases : i=0 ∨ i=1 := by omega
  rcases cases with rfl|rfl
  · exact Or.inl ⟨by rwa [show (classicalWindow 0).lo=1/(100*C) by decide +kernel],s0⟩
  · exact Or.inr ⟨s1,s2⟩

/-- Eight simultaneous, distinct, marked nonconstant periodic orbit images of
the exact seven-term degree-26 classical field. Isolation is a further claim. -/
theorem balanced_eight_periodic_orbits :
    ∃ a ∈ Ioo (parameterBox.lo:ℝ) (parameterBox.hi:ℝ), balancedReference a ∧
      (∀ v, parameterBox.Contains v → balancedReference v → v=a) ∧
      (classicalPrimitive a).support=support26 ∧ (classicalPrimitive a).support.card=7 ∧
      (classicalPrimitive a).natDegree=26 ∧
      ∃ O : Fin 8 → Set Plane, Function.Injective O ∧ ∀ i, markedOrbit a i (O i) := by
  obtain ⟨a,h,bal,unique⟩ := reference_balance_unique
  have ha : parameterBox.Contains a := ⟨h.1.le,h.2.le⟩
  have support := classical_support ha
  refine ⟨a,h,bal,unique,support,by rw [support]; decide +kernel,?_,eight_periodic_of_endpoint_signs ha (all_classical_window_signs ha bal)⟩
  have same : (classicalPrimitive a).support=(profile 1 false a).support := support.trans (exact_support ha).symm
  simpa only [Polynomial.natDegree,Polynomial.degree,same] using (cardinal_degree ha).2

end SparseLienard.Portrait26
