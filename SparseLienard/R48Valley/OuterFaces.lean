module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.FoldSignInputs
public import SparseLienard.R48FoldCalibrationBox
public import SparseLienard.R48FoldWholeAscent

@[expose] public section

/-! The six terminal face signs and retained ordinary windows at one common
scale for a prepared, iterated valley polynomial. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial R48Fold
open scoped Topology
set_option maxHeartbeats 800000
attribute [local irreducible] field lowerHit turnPotential normalized foldEpsilon

/-- The same shape coordinates are used for M1 at the two seed faces
and for the physical M2/M3 residuals throughout the box. -/
def PhysicalFoldFaces {ι : Type*} (P : ℝ[X]) (d m : ℕ) (lam : ℝ) (y sign : ι → ℝ) (K : Set ℝ) : Prop :=
  ∃ lo hi : ℝ, lo<lam ∧ lam<hi ∧ hi<0 ∧
  ∀ (H s r l a b : ℝ), 0<H → 0<r → 0<l → l<a → a<b → b≤1 →
    ∃ z₀>1, crest d P.leadingCoeff z₀=0 ∧ ∃ δ>0, ∃ l₂ r₂ : ℝ, 1<l₂ ∧ l₂<r₂ ∧ ∀ᶠ R : ℝ in atTop,
      (∀ q∈Icc lo hi, ∀ u∈Icc (-r) r, ∀ v∈Icc (-r) r,
        let w := calibratedControls P d z₀ q u v
        let W := literal P d m R w
        let F := normalized P d m R w
        let ε := foldEpsilon d R
        (∀ i, SignedOrdinaryHits W (y i) (sign i)) ∧ TwoSidedFlightDomain W K ∧
        Nonempty (AscendingMark W 1 (R*a) (R*l) (R*b)) ∧
        ∃ B : OuterPair F ε H (s/R^d), B.RegularOn l₂ r₂ ∧
          δ<turnPotential F ε 1 B.plus.reference-turnPotential F ε 1 B.plus.upper ∧
          δ<turnPotential F ε (-1) B.minus.reference-turnPotential F ε (-1) B.minus.upper ∧
          |(B.plus.reference-B.minus.reference)*R/2-u|<r/2 ∧ |B.logResidual R-v|<r/2) ∧
      ∀ u∈Icc (-r) r, ∀ v∈Icc (-r) r,
        let fieldAt := fun q => literal P d m R (calibratedControls P d z₀ q u v)
        ∃ (L : AscendingMark (fieldAt lo) 1 (R*a) (R*l) (R*b))
          (U : AscendingMark (fieldAt hi) 1 (R*a) (R*l) (R*b)), ascentResidual L<0 ∧ 0<ascentResidual U

theorem PreparationProfile.physical_fold_faces {ι : Type*} {E Q : ℝ[X]} {m d : ℕ} (S : PreparationProfile E Q m)
    (degree : E.natDegree=d) (ed : Even d) {T b lam : ℝ} (tp : 0<T) (bp : 0<b) {y sign : ι → ℝ} {K : Set ℝ}
    (old : OrdinaryFoldBox (preparedPolynomial E Q m T b) d lam y sign K) :
    PhysicalFoldFaces (preparedPolynomial E Q m T b 0) d m lam y sign K := by
  let F := preparedPolynomial E Q m T b
  let P := F 0
  have repr (q : ℝ) : P+C q*X^m=F q := by simp [P,F,preparedPolynomial]
  have hm := S.seed_min
  have lower := le_natDegree_of_mem_supp _ (mem_support_iff.mpr S.coefficient.ne')
  have md : m<d-1 := by omega
  have dvd : X^2∣P := (prepared_all_flights S.seed_min S.even_low S.odd_low S.coefficient S.positive
    S.degree S.even_eval S.odd_eval tp b 0).1
  obtain ⟨c,cp,leading⟩ := S.prepared_leading tp bp
  have deg : P.natDegree=d := (leading 0).1.trans degree
  have coeff : 0<P.leadingCoeff := (leading 0).2 ▸ cp
  obtain ⟨lo,hi,c',left,right,negative,_,_,_,support,box⟩ := old
  have inside : lo∈Icc lo hi := left_mem_Icc.mpr (left.trans right).le
  have lc : P.leadingCoeff=c' := (leading 0).2.trans (((leading lo).2.symm).trans (support lo inside).2)
  refine ⟨lo,hi,left,right,negative,?_⟩
  intro H s r l a b' hp rp lp la ab b1
  obtain ⟨z,zp,zero,δ,dp,M,l₂,r₂,far,ord,physical⟩ := calibrated_physical_box dvd deg coeff ed hm md lo hi s hp rp
  refine ⟨z,zp,zero,δ,dp,l₂,r₂,far,ord,?_⟩
  filter_upwards [box M l a b' lp la ab b1,physical,whole_box_ascending_mark (by omega : 2≤d) ed deg coeff dvd lp la ab b1 hm md lo hi M] with R carried hits asc
  let w := calibratedControls P d z
  have eq (q u v : ℝ) : literal P d m R (w q u v)=extension (F q) d c' R (w q u v).2.1 (w q u v).2.2 := by
    unfold literal; rw [lc]; change extension (P+C q*X^m) _ _ _ _ _=_; rw [repr]
  constructor
  · intro q hq u hu v hv
    obtain ⟨hw,mark⟩ := hits q hq u hu v hv
    have kept := carried.1 q hq _ hw.2.1 _ hw.2.2
    rw [← eq] at kept
    exact ⟨kept.1,kept.2,asc (w q u v) hw,mark⟩
  · intro u hu v hv
    have hw := (hits lo inside u hu v hv).1
    have signs := carried.2 _ hw.2.1 _ hw.2.2
    change ∃ (L : AscendingMark (extension (F lo) d c' R (w lo u v).2.1 (w lo u v).2.2) 1 (R*a) (R*l) (R*b'))
      (U : AscendingMark (extension (F hi) d c' R (w hi u v).2.1 (w hi u v).2.2) 1 (R*a) (R*l) (R*b')),
      ascentResidual L<0 ∧ 0<ascentResidual U at signs
    rw [← eq lo u v,← eq hi u v] at signs
    exact signs

namespace R48Valley

theorem iterated_outer_faces : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    ∃ (E Q : ℝ[X]) (H : Fin (j.val+6*L+1) → ℝ), DepthStage n j L E Q ∧ StrictMono H ∧
      ∀ b : ℝ, 0<b → ∀ᶠ T : ℝ in atTop,
        let m := 129*n
        let F := preparedPolynomial E Q m T b
        let lam := preparedBalance E Q m T b
        let y := fun i => T^(2*m)*H i
        (F lam).support=(preparedDegrees n j L).toFinset ∧ ordinaryLimit (F lam) 1 1=ordinaryLimit (F lam) 1 (-1) ∧
        PhysicalFoldFaces (F 0) (blockDegree n L) m lam y (fun i => (-1:ℝ)^i.val)
          (Icc (y 0) (y (Fin.last (j.val+6*L)))) := by
  filter_upwards [iterated_fold_sign_inputs] with n inputs
  intro odd j L hl
  obtain ⟨E,Q,H,_,stage,hm,_,_,_,each⟩ := inputs odd j L hl
  refine ⟨E,Q,H,stage,hm,?_⟩
  intro b bp
  filter_upwards [each b bp,eventually_gt_atTop (0:ℝ)] with T data tp
  have degree : E.natDegree=blockDegree n L := by rw [stage.even_degree]; dsimp [e,blockDegree]; omega
  have even : Even (blockDegree n L) := ⟨129*(n+3*L),by dsimp [blockDegree]; omega⟩
  exact ⟨data.2.1,data.2.2.1,stage.profile.physical_fold_faces degree even tp bp data.2.2.2.2.2.1⟩

end R48Valley
end SparseLienard
