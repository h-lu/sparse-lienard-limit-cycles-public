import SparseLienard.OrderedSignLists
import SparseLienard.PreparedSupport
import SparseLienard.R48Valley.FirstDepthBlock

/-! The prefix and inserted depths as one physical sign list for the
same prepared polynomial, including its full pre-terminal support. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial Finset
open scoped Topology

private theorem first_even_lower {n : ℕ} {S : ℝ} (sp : 0<S) (hn : 0<n) :
    ∃ c : ℝ, 0<c ∧ (∀ r≥0, 0≤(insertedEvenPoly 0 1 n S).eval r) ∧
      ∀ r≥1, c*r^(258*n+774)≤(insertedEvenPoly 0 1 n S).eval r := by
  let c := η n/36/S^774
  have eta := η_pos n
  have η1 : η n≤1 := pow_le_one₀ (by norm_num : (0:ℝ)≤2/3) (by norm_num)
  have formula (r : ℝ) : (insertedEvenPoly 0 1 n S).eval r=
      r^(258*n)*evenShape (η n) ((r/S)^258) := by
    rw [congrFun (insertedEvenPoly_eval 0 1 n S) r]; simp [insertedEven,insertedProfile,show e n+2=258*n by dsimp [e]; omega]
  refine ⟨c,by dsimp only [c]; positivity,?_,?_⟩
  · intro r rp
    rw [formula]
    exact mul_nonneg (pow_nonneg rp _) (evenShape_pos eta (pow_nonneg (div_nonneg rp sp.le) _)).le
  · intro r hr
    have rp := zero_le_one.trans hr
    have shape := evenShape_lower eta η1 (pow_nonneg (div_nonneg rp sp.le) 258)
    rw [← pow_mul] at shape
    have lo : η n/36*(r/S)^774≤evenShape (η n) ((r/S)^258) := by
      linarith only [shape,eta]
    rw [formula]
    calc
      c*r^(258*n+774) = r^(258*n)*(η n/36*(r/S)^774) := by
        dsimp only [c]; rw [pow_add,div_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lo (pow_nonneg rp _)

/-- All j prefix changes and the four new changes now occur between
physical incoming axis hits, on a single ordered list. For a nonzero
seed coefficient the classical primitive has exactly the displayed
support at every sufficiently large preparation scale. -/
theorem first_prepared_physical_depth_block : ∀ᶠ n : ℕ in atTop, Odd n → ∀ j : Fin 4,
    let d := 258*n
    let m := 129*n
    let evenPowers : Finset ℕ := {d,d+516,d+774}
    let oddPowers := (Finset.univ.image (fun i : Fin (j.val+1) => d-1+2*i.val))∪{d-1+2*j.val+258,d+774-1}
    ∃ (E Q : ℝ[X]) (H : Fin (j.val+4+1) → ℝ),
      E.support=evenPowers ∧ Q.support=oddPowers ∧ StrictMono H ∧ (∀ i, 0<H i) ∧
      (∀ i, 0<(-1:ℝ)^i.val*depthIntegral E.eval Q.eval (H i)) ∧
      ∀ b B : ℝ, 0<b → 0≤B → ∀ᶠ A : ℝ in atTop, ∀ lam : ℝ, |lam|≤B →
        let P := preparedPolynomial E Q m A b lam
        (lam≠0 → P.support=(evenPowers∪oddPowers)∪{m}) ∧
        ∀ i, ∃ y z : ℝ, PhysicalIncomingMark P 1 (-(A^d*H i)) y ∧
          PhysicalIncomingMark P (-1) (-(A^d*H i)) z ∧ 0<(-1:ℝ)^i.val*(y-z) := by
  filter_upwards [first_inserted_depth_block,eventually_gt_atTop (0:ℕ)] with n block hn
  intro odd j
  dsimp only
  obtain ⟨E,Q,h,v,es,qs,⟨S,sp,shape⟩,hi,hp,vi,apart,old,new⟩ := block j
  obtain ⟨H,inc,pos,sign⟩ := splice_alternating_tests (k := 4) hi vi hp apart old new
  have evenData {k : ℕ} (mem : k∈E.support) : k%2=0 ∧ 129*n<k := by
    rw [es] at mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    omega
  have oddData {k : ℕ} (mem : k∈Q.support) : k%2=1 ∧ 129*n<k ∧ k<258*n+774 := by
    rw [qs] at mem
    simp only [Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,
      Finset.mem_insert,Finset.mem_singleton] at mem
    have jj := j.isLt
    rcases mem with ⟨i,eq⟩ | eq | eq
    · have ii := i.isLt; omega
    · omega
    · omega
  have ep (r : ℝ) : E.eval (-r)=E.eval r := by
    simpa only [one_mul] using eval_neg_of_support_sign (s := 1)
      (fun k mem => (Nat.even_iff.mpr (evenData mem).1).neg_one_pow) r
  have oq (r : ℝ) : Q.eval (-r)= -Q.eval r := by
    simpa only [neg_one_mul] using eval_neg_of_support_sign (s := -1)
      (fun k mem => (Nat.odd_iff.mpr (oddData mem).1).neg_one_pow) r
  have de : X^2∣E := X_pow_dvd_iff.mpr (by
    intro k hk; by_contra nz; have le := (evenData (mem_support_iff.mpr nz)).2; omega)
  have dq : X^2∣Q := X_pow_dvd_iff.mpr (by
    intro k hk; by_contra nz; have le := (oddData (mem_support_iff.mpr nz)).2.1; omega)
  have dQ : Q.natDegree≤258*n+774-1 := natDegree_le_iff_coeff_eq_zero.mpr (by
    intro k hk; by_contra nz; have le := (oddData (mem_support_iff.mpr nz)).2.2; omega)
  have dis : Disjoint E.support Q.support := Finset.disjoint_left.mpr (by
    intro k a b; have el := (evenData a).1; have ol := (oddData b).1; omega)
  have outside : 129*n∉E.support∪Q.support := by
    intro mem
    rcases Finset.mem_union.mp mem with ev|ov
    · exact (Nat.lt_irrefl _ (evenData ev).2)
    · exact (Nat.lt_irrefl _ (oddData ov).2.1)
  obtain ⟨c,cp,nonneg,tail⟩ := first_even_lower sp hn
  rw [← shape] at nonneg tail
  refine ⟨E,Q,H,es,qs,inc,pos,sign,?_⟩
  intro b B bp bn
  have nz (i) : depthIntegral E.eval Q.eval (H i)≠0 := by
    intro eq; have s := sign i; rw [eq,mul_zero] at s; exact s.false
  have phys := prepared_negative_depth_signs (m := 129*n) (by omega) ((by decide : Odd 129).mul odd)
    (by omega : 129*n<258*n+774) bp bn cp nonneg tail (by omega) ep oq de dq H pos nz
  filter_upwards [phys,eventually_gt_atTop (0:ℝ)] with A tests ap
  intro lam l
  refine ⟨fun ne => (preparedPolynomial_support ap.ne' bp.ne' ne dis outside).trans (by rw [es,qs]),?_⟩
  intro i
  obtain ⟨y,z,left,right,gap⟩ := tests lam l i
  rw [show 2*(129*n)=258*n by omega] at left right
  refine ⟨y,z,left,right,?_⟩
  apply pos_of_mul_pos_right (a := (depthIntegral E.eval Q.eval (H i))^2) _ (sq_nonneg _)
  linarith only [mul_pos (sign i) gap]

end SparseLienard.R48Valley
