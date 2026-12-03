import SparseLienard.R48Valley.BalancedIsolated
import SparseLienard.R48Valley.BalancedInsertion
import SparseLienard.IncomingMarkUniqueness

/-! The balanced one-valley field supplies the old physical tests for a
second literal insertion. Its old heights survive retuning on the same
field for the two positive lists and all five negative incoming marks. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Filter Set Hilbert16Target
open scoped Topology
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
attribute [local irreducible] evenPoly oddPoly incomingHit lowerHit balanceCoefficient field preparedPolynomial preparedBalance rescaled boundedFieldFamily specialize ordinaryLimit

/-- Append the frozen high powers to the previous even/odd pair in
physical coordinates, then take its exact common low-coefficient balance. -/
def nextBalancedField (E Q : ℝ[X]) (n m : ℕ) (S : ℝ) : ℝ[X] :=
  let U := insertedEvenPoly E.eraseLead E.leadingCoeff n S+insertedOddPoly Q.eraseLead Q.leadingCoeff n 0 S
  U+C (balanceCoefficient U 1 m)*X^m

/-- The first six ordinary and six incoming changes at positive heights and
four incoming changes at negative heights survive an actual extra insertion.
The six ordinary intervals still contain distinct isolated periodic images. -/
theorem second_insertion_old_cycles :
    ∀ᶠ n : ℕ in atTop, Odd n → ∀ j : Fin 4, ∃ H : Fin 7 → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧
      ∀ b : ℝ, 0<b → ∀ᶠ A : ℝ in atTop,
        let d := 258*n
        let m := 129*n
        let E := rescaled (evenPoly n) A (A^d)
        let Q := rescaled (oddPoly n j) A (b*A^(d-1))
        let y := fun i => A^d*H i
        ∀ᶠ S : ℝ in atTop, let W := nextBalancedField E Q (n+3) m S
          ordinaryLimit W 1 1=ordinaryLimit W 1 (-1) ∧
          (∀ i, (∀ σ, σ=1 ∨ σ= -1 → Nonempty (HalfFlight (field W 1) σ (y i) (lowerHit (field W 1) σ (y i))) ∧
            PhysicalIncomingMark W σ (y i) (incomingHit W 1 σ (y i))) ∧
            0<(-1:ℝ)^i.val*(lowerHit (field W 1) (-1) (y i)-lowerHit (field W 1) 1 (y i)) ∧
            0<(-1:ℝ)^i.val*(incomingHit W 1 1 (y i)-incomingHit W 1 (-1) (y i))) ∧
          (∀ i : Fin 5, let v := -(A^d*(depthNode i)^n)
            PhysicalIncomingMark W 1 v (incomingHit W 1 1 v) ∧ PhysicalIncomingMark W (-1) v (incomingHit W 1 (-1) v) ∧
            0<(-1:ℝ)^i.val*(incomingHit W 1 1 v-incomingHit W 1 (-1) v)) ∧
          ∃ O : Fin 6 → Set Plane, Function.Injective O ∧ ∀ i, PeriodicOrbit (field W 1) (O i) ∧
            IsolatedOrbit (field W 1) (O i) ∧ ∃ v∈Ioo (y i.castSucc) (y i.succ), O i∩upperAxis={axis v} := by
  filter_upwards [balanced_isolated_six_six_four,eventually_gt_atTop (0:ℕ)] with n block hn
  intro odd j
  obtain ⟨H,inc,pos,give⟩ := block odd j
  refine ⟨H,inc,pos,fun b bp => ?_⟩
  obtain ⟨B,_,old⟩ := give b bp
  filter_upwards [old,eventually_gt_atTop (0:ℝ)] with A data ap
  let d := 258*n
  let m := 129*n
  let E := rescaled (evenPoly n) A (A^d)
  let Q := rescaled (oddPoly n j) A (b*A^(d-1))
  let y := fun i => A^d*H i
  let v := fun i => -(A^d*(depthNode i)^n)
  let F := boundedFieldFamily E.eraseLead Q.eraseLead 0 E.leadingCoeff Q.leadingCoeff 1 (n+3) 0
  let W := fun u => specialize F u+C (balanceCoefficient (specialize F u) 1 m)*X^m
  let P := preparedPolynomial (evenPoly n) (oddPoly n j) m A b (preparedBalance (evenPoly n) (oddPoly n j) m A b)
  obtain ⟨el,ql,ec⟩ := isolated_low_data hn j
  have hj : j.val≤3 := by omega
  obtain ⟨de,lp⟩ := isolated_even_degree_leading hn
  obtain ⟨dq,ed,qd,_⟩ := isolated_depth_data hn hj
  obtain ⟨even,oddQ⟩ := isolated_parity hn hj
  have hm : 2 ≤ m := by dsimp [m]; omega
  have on : Odd m := (by decide : Odd 129).mul odd
  have scaleQ : 0<b*A^(d-1) := mul_pos bp (pow_pos ap _)
  have dE : E.natDegree=e (n+3)+2 := (natDegree_rescaled _ ap.ne' (pow_ne_zero _ ap.ne')).trans (de.trans (by dsimp [e]; omega))
  have qtop : (oddPoly n j).natDegree=258*n+774-1 := by
    apply eq_natDegree_of_le_mem_support (by omega : (oddPoly n j).natDegree≤258*n+774-1)
    rw [(isolated_support hj hn).2]; simp
  have dQ : Q.natDegree=e (n+3)+1 := (natDegree_rescaled _ ap.ne' scaleQ.ne').trans (qtop.trans (by dsimp [e]; omega))
  have lead : 0<E.leadingCoeff := by
    change 0<E.coeff E.natDegree
    rw [natDegree_rescaled _ ap.ne' (pow_ne_zero d ap.ne'),coeff_rescaled]
    exact mul_pos (pow_pos ap _) (mul_pos lp (pow_pos (inv_pos.mpr ap) _))
  have er : E.eraseLead.natDegree<e (n+3)+2 := by have := E.eraseLead_natDegree_le; omega
  have qr : Q.eraseLead.natDegree<e (n+3)+1 := by have := Q.eraseLead_natDegree_le; omega
  have e2 : X^2∣E.eraseLead := eraseLead_preserves_zero_order (rescaled_double_zero ed ..)
  have q2 : X^2∣Q.eraseLead := eraseLead_preserves_zero_order (rescaled_double_zero qd ..)
  have zdeg : (0:ℝ[X]).natDegree<e (n+3)+2 := by simp
  have z2 : (X:ℝ[X])^2∣0 := dvd_zero _
  have md : m<e (n+3)+2 := by dsimp [e,m]; omega
  have ref : specialize F 0=E+Q := by
    simp only [F,boundedFieldFamily_zero,Fin.val_zero,Nat.mul_zero,map_one,one_mul,add_zero,← dE,← dQ,
      eraseLead_add_C_mul_X_pow]
  have oldField : W 0=P := by
    have powers : 2*m=d := by dsimp [d,m]; omega
    simp only [W,ref,P,preparedBalance,preparedPolynomial,powers,map_zero,zero_mul,add_zero,E,Q]
  have newField (S : ℝ) : W S⁻¹=nextBalancedField E Q (n+3) m S := by
    simp only [W,F,boundedFieldFamily_at,Fin.val_zero,map_one,one_mul,add_zero,nextBalancedField]
  have cp : 0<(evenPoly n).coeff (2*m) := ec.symm ▸ zero_lt_one
  obtain ⟨p2,tails⟩ := prepared_side_tails hm el ql cp (fun _ => evenPoly_pos n) (dq.trans_eq de.symm) even oddQ ap b
    (preparedBalance (evenPoly n) (oddPoly n j) m A b)
  have markEq {σ w t : ℝ} (side : σ=1 ∨ σ= -1) (mark : PhysicalIncomingMark P σ w t) : t=incomingHit P 1 σ w := by
    have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
    obtain ⟨c,cp',K,power⟩ := tails σ side
    exact mark.eq_incomingHit unit p2 cp' (by exact_mod_cast (show 2<2*m by omega)) power
  have yp (i) : 0<y i := mul_pos (pow_pos ap _) (pos i)
  have transfer {ι : Type} [Finite ι] (h v so si : ι → ℝ) (hp : ∀ i, 0<h i) :=
    balanced_old_signs_after_insertion (by omega : 0<n+3) er qr zdeg e2 q2 z2 hm md on lead Q.leadingCoeff 1 h v so si hp
  have tests := transfer y y (fun i => (-1:ℝ)^i.val) (fun i => (-1:ℝ)^i.val) yp (by
    intro i
    obtain ⟨op,om,ip,im,OP,OM,IP,IM,o,k⟩ := data.2.2.2.1 i
    change 0<(-1:ℝ)^i.val*(lowerHit (field (W 0) 1) (-1) (y i)-lowerHit (field (W 0) 1) 1 (y i)) ∧
      0<(-1:ℝ)^i.val*(incomingHit (W 0) 1 1 (y i)-incomingHit (W 0) 1 (-1) (y i))
    rw [oldField,lowerHit_eq OM.some,lowerHit_eq OP.some,← markEq (.inl rfl) IP,← markEq (.inr rfl) IM]
    exact ⟨o,k⟩)
  have depths := transfer (fun _ : Fin 5 => y 0) v (fun _ => 1) (fun i => (-1:ℝ)^i.val) (fun _ => yp 0) (by
    intro i
    obtain ⟨ip,im,IP,IM,k⟩ := data.2.2.2.2.1 i
    obtain ⟨op,om,_,_,OP,OM,_,_,o,_⟩ := data.2.2.2.1 0
    change 0<1*(lowerHit (field (W 0) 1) (-1) (y 0)-lowerHit (field (W 0) 1) 1 (y 0)) ∧
      0<(-1:ℝ)^i.val*(incomingHit (W 0) 1 1 (v i)-incomingHit (W 0) 1 (-1) (v i))
    rw [oldField,lowerHit_eq OM.some,lowerHit_eq OP.some,← markEq (.inl rfl) IP,← markEq (.inr rfl) IM]
    exact ⟨by simpa only [Fin.val_zero,pow_zero,one_mul] using o,k⟩)
  filter_upwards [tests,depths,eventually_gt_atTop (0:ℝ)] with S good neg sp
  change ordinaryLimit (nextBalancedField E Q (n+3) m S) 1 1=_ ∧ _
  rw [← newField]
  have divs := add_monomial_double_zero (boundedField_double_zero e2 q2 z2 E.leadingCoeff Q.leadingCoeff 1 (by omega : 0<n+3) S⁻¹)
    hm (balanceCoefficient (specialize F S⁻¹) 1 m)
  have flights (h : ℝ) (hp : 0<h) (σ : ℝ) (side : σ=1 ∨ σ= -1) :
      Nonempty (HalfFlight (field (W S⁻¹) 1) σ h (lowerHit (field (W S⁻¹) 1) σ h)) := by
    obtain ⟨c,cp,K,_,all⟩ := inserted_field_power_tail (by omega : 0<n+3) er qr zdeg lead Q.leadingCoeff 1 side
    have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
    have pwr (x : ℝ) (kx : K≤x) : c*x^((e (n+3)+2:ℕ):ℝ)≤(specialize F S⁻¹).eval (σ*x) := by
      simpa only [F,boundedFieldFamily_at,Fin.val_zero,Real.rpow_natCast] using all x kx S sp
    let z := balanceCoefficient (specialize F S⁻¹) 1 m
    obtain ⟨R,grow⟩ := power_tail_add_monomial (m := m) unit cp (by exact_mod_cast md) pwr |z|
    exact (ordinary_return_limit divs zero_lt_one unit (half_pos cp) (by exact_mod_cast (show 2≤e (n+3)+2 by omega))
      (fun x hx => grow x hx z le_rfl)).1 h hp
  exact ⟨sub_eq_zero.mp good.1,good.2,fun i => ⟨((neg.2 i).1 1 (.inl rfl)).2,((neg.2 i).1 (-1) (.inr rfl)).2,(neg.2 i).2.2⟩,
    isolated_cycles_of_alternating divs zero_lt_one y (fun i j ij => mul_lt_mul_of_pos_left (inc ij) (pow_pos ap _)) yp flights
      (fun i => (good.2 i).2.1)⟩

end SparseLienard.R48Valley
