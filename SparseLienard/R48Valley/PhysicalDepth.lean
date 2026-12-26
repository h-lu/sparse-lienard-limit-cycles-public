module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PreparedDepth
public import SparseLienard.R48Valley.PolynomialData

public section

/-! The five local depth signs on incoming physical trajectories of one
unit-restoring classical field, including a bounded lower odd seed. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set Polynomial
open scoped Topology
set_option maxRecDepth 12000
attribute [local irreducible] evenPoly oddPoly

/-- At all five prescribed negative ordinates the two physical intercepts
have the signed difference of Lemma 3.2. One field works for the entire
list, for every sufficiently small t, every 0<v≤t and the entire bounded
interval of the seed coefficient. -/
theorem isolated_physical_depth_signs : ∀ᶠ n : ℕ in atTop, ∀ j : Fin 4, ∀ m : ℕ,
    2 ≤ m → Odd m → m<258*n+774 → ∀ B : ℝ, 0≤B →
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v∈Ioc (0:ℝ) t, ∀ b : ℝ, |b|≤B →
      let P := depthTestPolynomial (evenPoly n) (oddPoly n j) (X^m) t v b
      ∀ i : Fin 5, ∃ bp bm : ℝ,
        PhysicalIncomingMark P 1 (-(depthNode i)^n/v) bp ∧
        PhysicalIncomingMark P (-1) (-(depthNode i)^n/v) bm ∧ 0<(-1:ℝ)^i.val*(bp-bm) := by
  filter_upwards [local_depth_sign_list,eventually_gt_atTop (0:ℕ)] with n tests hn
  intro j m ml mo md B bn
  have hj : j.val≤3 := by omega
  obtain ⟨dQ,ed,qd,nonneg⟩ := isolated_depth_data hn hj
  obtain ⟨ee,qo⟩ := isolated_parity hn hj
  let P := fun t v b => depthTestPolynomial (evenPoly n) (oddPoly n j) (X^m) t v b
  let test := fun (t : ℝ) (i : Fin 5) => ∀ v∈Ioc (0:ℝ) t, ∀ b : ℝ, |b|≤B →
    ∃ bp bm : ℝ,
      PhysicalIncomingMark (P t v b) 1 (-(depthNode i)^n/v) bp ∧
      PhysicalIncomingMark (P t v b) (-1) (-(depthNode i)^n/v) bm ∧ 0<(-1:ℝ)^i.val*(bp-bm)
  have every (i : Fin 5) : ∀ᶠ t : ℝ in 𝓝[>] 0, test t i := by
    let H := (depthNode i)^n
    let J := depthIntegral (evenPoly n).eval (oddPoly n j).eval H
    have sign : 0<(-1:ℝ)^i.val*J := tests j i
    have nz : J≠0 := fun h => by rw [h,mul_zero] at sign; exact sign.false
    obtain ⟨T,tp,all⟩ := classical_negative_depth_sign (d := 258*n+774) (by omega)
      (pow_pos (depthNode_positive i) n) bn (div_pos (η_pos n) (by norm_num)) nonneg
      (isolated_tail hn) dQ (show (X^m : ℝ[X]).natDegree<258*n+774 by simpa using md)
      ee qo (fun r => by simp only [eval_pow,eval_X,mo.neg_pow]) ed qd (pow_dvd_pow X ml) nz
    have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t<T := (eventually_lt_nhds tp).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,small] with t pos below
    intro v hv b hb
    obtain ⟨bp,bm,yp,ym,gap⟩ := all t ⟨pos,below⟩ v hv b hb
    refine ⟨bp,bm,yp,ym,?_⟩
    apply pos_of_mul_pos_right (a := J^2) _ (sq_nonneg J)
    change 0<J*(bp-bm) at gap
    linarith only [mul_pos sign gap]
  filter_upwards [eventually_all.mpr every] with t all
  exact fun v hv b hb i => all i v hv b hb

/-- With the frozen seed exponent 129n, the five signed tests take
place at the original ordinates -A^(258n) w^n of the prepared classical
field. One A works for the whole coefficient interval and every node. -/
theorem prepared_isolated_depth_signs : ∀ᶠ n : ℕ in atTop, Odd n → ∀ j : Fin 4, ∀ b B : ℝ,
    0<b → 0≤B → ∀ᶠ A : ℝ in atTop, ∀ lam : ℝ, |lam|≤B → ∀ i : Fin 5,
      let P := preparedPolynomial (evenPoly n) (oddPoly n j) (129*n) A b lam
      let h := -(A^(258*n)*(depthNode i)^n)
      ∃ yp ym : ℝ, PhysicalIncomingMark P 1 h yp ∧ PhysicalIncomingMark P (-1) h ym ∧
        0<(-1:ℝ)^i.val*(yp-ym) := by
  filter_upwards [local_depth_sign_list,eventually_gt_atTop (0:ℕ)] with n list hn
  intro no j b B bp bn
  have hj : j.val≤3 := by omega
  obtain ⟨dq,ed,qd,ep⟩ := isolated_depth_data hn hj
  obtain ⟨ee,oq⟩ := isolated_parity hn hj
  let H := fun i => (depthNode i)^n
  have nz (i : Fin 5) : depthIntegral (evenPoly n).eval (oddPoly n j).eval (H i)≠0 := by
    intro ne
    have s := list j i; change 0<(-1:ℝ)^i.val*depthIntegral (evenPoly n).eval (oddPoly n j).eval (H i) at s
    rw [ne,mul_zero] at s; exact s.false
  have prep := prepared_negative_depth_signs (m := 129*n) (by omega) ((by decide : Odd 129).mul no)
    (by omega : 129*n<258*n+774) bp bn (div_pos (η_pos n) (by norm_num)) ep (isolated_tail hn)
    dq ee oq ed qd H (fun i => pow_pos (depthNode_positive i) n) nz
  filter_upwards [prep] with A measured
  intro lam l i
  obtain ⟨yp,ym,Y,Z,good⟩ := measured lam l i
  rw [show 2*(129*n)=258*n by omega] at Y Z
  refine ⟨yp,ym,Y,Z,?_⟩
  let J := depthIntegral (evenPoly n).eval (oddPoly n j).eval (H i)
  have plus : 0<(-1:ℝ)^i.val*J := list j i
  change 0<J*(yp-ym) at good
  apply pos_of_mul_pos_right (a := J^2) _ (sq_nonneg J)
  linarith only [mul_pos plus good]

end SparseLienard.R48Valley
