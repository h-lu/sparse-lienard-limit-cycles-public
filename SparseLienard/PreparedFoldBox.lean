module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldWindows
public import SparseLienard.PreparationDilation

@[expose] public section

/-! Compatibility of bounded ordinary windows with the two M1 signs on
the same terminal fold, allowing an arbitrary finite list of launch heights. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial R48Fold
open scoped Topology

theorem PreparationProfile.prepared_leading {E Q : ℝ[X]} {m : ℕ} (P : PreparationProfile E Q m)
    {T b : ℝ} (tp : 0<T) (bp : 0<b) :
    ∃ c>0, ∀ a : ℝ, (preparedPolynomial E Q m T b a).natDegree=E.natDegree ∧
      (preparedPolynomial E Q m T b a).leadingCoeff=c := by
  let U := rescaled E T (T^(2*m))
  let V := rescaled Q T (b*T^(2*m-1))
  have du : U.natDegree=E.natDegree := natDegree_rescaled _ tp.ne' (pow_pos tp _).ne'
  have dv : V.natDegree=Q.natDegree := natDegree_rescaled _ tp.ne' (mul_pos bp (pow_pos tp _)).ne'
  have small : V.natDegree<U.natDegree := by rw [du,dv]; exact P.degree
  have ds := natDegree_add_eq_left_of_natDegree_lt small
  have pos : 0<U.leadingCoeff := by
    rw [leadingCoeff,du,show U=rescaled E T (T^(2*m)) from rfl,coeff_rescaled]
    exact mul_pos (pow_pos tp _) (mul_pos P.leading (pow_pos (inv_pos.mpr tp) _))
  have hm := P.seed_min
  have low := le_natDegree_of_mem_supp _ (mem_support_iff.mpr P.coefficient.ne')
  refine ⟨_,pos,fun a => ?_⟩
  have dm : (C a*X^m).natDegree<(U+V).natDegree := (natDegree_C_mul_X_pow_le ..).trans_lt (by rw [ds,du]; omega)
  have top := natDegree_add_eq_left_of_natDegree_lt dm
  change ((U+V)+C a*X^m).natDegree=E.natDegree ∧ ((U+V)+C a*X^m).leadingCoeff=U.leadingCoeff
  refine ⟨top.trans (ds.trans du),?_⟩
  simp only [leadingCoeff,top,ds,coeff_add,coeff_eq_zero_of_natDegree_lt small,
    coeff_eq_zero_of_natDegree_lt (dm.trans_eq ds),add_zero]

def OrdinaryFoldBox {ι : Type*} (F : ℝ → ℝ[X]) (d : ℕ) (lam : ℝ) (H sign : ι → ℝ) (K : Set ℝ) : Prop :=
  ∃ lo hi c : ℝ, lo<lam ∧ lam<hi ∧ hi<0 ∧ 0<c ∧ ordinaryGap (F lo) 1<0 ∧ 0<ordinaryGap (F hi) 1 ∧
    (∀ q∈Icc lo hi, (F q).support=(F lam).support ∧ (F q).leadingCoeff=c) ∧
    ∀ (M l a r : ℝ), 0<l → l<a → a<r → r≤1 → ∀ᶠ R : ℝ in atTop,
      (∀ q∈Icc lo hi, ∀ u∈Icc (-M) M, ∀ v∈Icc (-M) M,
        let W := extension (F q) d c R u v
        (∀ i, SignedOrdinaryHits W (H i) (sign i)) ∧ TwoSidedFlightDomain W K) ∧
      ∀ u∈Icc (-M) M, ∀ v∈Icc (-M) M,
        ∃ (L : AscendingMark (extension (F lo) d c R u v) 1 (R*a) (R*l) (R*r))
          (U : AscendingMark (extension (F hi) d c R u v) 1 (R*a) (R*l) (R*r)),
          ascentResidual L<0 ∧ 0<ascentResidual U

set_option maxHeartbeats 600000 in
theorem PreparationProfile.ordinary_fold_box {ι : Type*} [Finite ι] {E Q : ℝ[X]} {m : ℕ}
    (P : PreparationProfile E Q m) {d : ℕ} (hd : 3≤d) (ed : Even d) (degree : E.natDegree=d)
    {T b lam : ℝ} (tp : 0<T) (bp : 0<b) (H sign : ι → ℝ) (K : Set ℝ)
    (compact : IsCompact K) (pos : ∀ x∈K, 0<x)
    (bracket : OrdinaryCoefficientBracket (preparedPolynomial E Q m T b) lam H sign) :
    OrdinaryFoldBox (preparedPolynomial E Q m T b) d lam H sign K := by
  let F := preparedPolynomial E Q m T b
  let P₀ := F 0
  have repr (q : ℝ) : P₀+C q*X^m=F q := by simp [P₀,F,preparedPolynomial]
  obtain ⟨lo,hi,left,right,neg,down,up,old⟩ := bracket
  obtain ⟨c,cp,top⟩ := P.prepared_leading tp bp
  have flights (q : ℝ) := prepared_all_flights P.seed_min P.even_low P.odd_low P.coefficient P.positive
    P.degree P.even_eval P.odd_eval tp b q
  refine ⟨lo,hi,c,left,right,neg,cp,down,up,fun q hq => ⟨(old q hq).1,(top q).2⟩,?_⟩
  intro M l a r lp la ar rr
  have carried := retained_ordinary_box P₀ m d c M lo hi H sign K compact
    (fun q _ => repr q ▸ ((double_zero_iff _).mp (flights q).1).1)
    (fun q inside => by
      rw [repr]
      exact ⟨(old q inside).2,fun x hx σ side => ⟨_,(flights q).2 x (pos x hx) σ side⟩⟩)
  have lc (q : ℝ) : (F q).leadingCoeff=c := (top q).2
  have face (q : ℝ) (nz : ordinaryGap (F q) 1≠0) :
      ∀ᶠ R : ℝ in atTop, ∀ u∈Icc (-M) M, ∀ v∈Icc (-M) M,
        ∃ A : AscendingMark (extension (F q) d c R u v) 1 (R*a) (R*l) (R*r),
          0<ordinaryGap (F q) 1*ascentResidual A := by
    rw [← lc q]
    exact ascent_residual_face hd ed ((top q).1.trans degree) ((lc q).symm ▸ cp) (flights q).1 lp la ar rr M nz
  have faces := (face lo down.ne).and (face hi up.ne')
  filter_upwards [carried,faces] with R signs pair
  refine ⟨fun q hq u hu v hv => by simpa only [repr] using signs q hq u hu v hv,?_⟩
  intro u hu v hv
  obtain ⟨L,sL⟩ := pair.1 u hu v hv
  obtain ⟨U,sU⟩ := pair.2 u hu v hv
  exact ⟨L,U,(mul_pos_iff.mp sL).resolve_left (fun h => down.not_gt h.1) |>.2,
    ((mul_pos_iff.mp sU).resolve_right (fun h => up.not_gt h.1)).2⟩

end SparseLienard

