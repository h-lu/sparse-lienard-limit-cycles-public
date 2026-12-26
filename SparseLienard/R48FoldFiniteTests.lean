module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldIncomingTest
public import SparseLienard.OrdinaryCoefficientInterval

@[expose] public section

/-! A finite collection of strict prescribed-height incoming tests at the
balanced seed becomes actual signed finite returns, in one ordered family
of common launches of the same literal terminal field. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential
set_option maxHeartbeats 800000

def PhysicalHeightTests {ι : Type*} (P : ℝ[X]) (R H s A η : ℝ) (height sign : ι → ℝ) : Prop :=
  ∃ l r : ℝ, R<l ∧ l<r ∧ ∃ β : ℝ → ℝ, PhysicalHeightMap P H s A η l r β ∧
    ∀ i, SignedOrdinaryHits P (β (height i)) (-(sign i))

theorem PhysicalHeightTests.partners {ι : Type*} {P : ℝ[X]} {R H s A η : ℝ} {height sign : ι → ℝ}
    (tests : PhysicalHeightTests P R H s A η height sign) : PhysicalHeightPartners P R H s A η := by
  obtain ⟨l,r,p,q,β,map,_⟩ := tests
  exact ⟨l,r,p,q,β,map⟩

/-- Restricting the tested heights preserves the same physical launch map. -/
theorem PhysicalHeightTests.restrict {ι κ : Type*} {P : ℝ[X]} {R H s A B η : ℝ}
    {h t : ι → ℝ} (V : PhysicalHeightTests P R H s B η h t) (subset : A≤B) (index : κ → ι) :
    PhysicalHeightTests P R H s A η (h ∘ index) (t ∘ index) := by
  obtain ⟨l,r,rl,lr,β,⟨anti,shots⟩,signs⟩ := V
  have incl : Icc (-A) A ⊆ Icc (-B) B := Icc_subset_Icc (neg_le_neg subset) subset
  exact ⟨l,r,rl,lr,β,⟨anti.mono incl,fun x hx => shots x (incl hx)⟩,fun i => signs (index i)⟩

namespace R48Fold

theorem matched_finite_tests {ι : Type*} [Finite ι] {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (deg : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1) (odd : Odd m)
    (lo hi M : ℝ) {H s a l r L U A η : ℝ} (hp : 0<H) (ap : 0<a) (ar : a≤r) (rr : r≤1)
    (past : 1<L) (wide : L<U) (an : 0≤A) (tol : 0<η) (height sign : ι → ℝ)
    (bounded : ∀ i, |height i|≤A) (tests : ∀ i, ShiftedIncomingHits (P+C (balanceCoefficient P 1 m)*X^m) (height i) s (sign i)) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M,
      let W := literal P d m R w
      let F := normalized P d m R w
      ∀ (S : AscendingMark W 1 (R*a) (R*l) (R*r)) (B : OuterPair F (foldEpsilon d R) H (s/R^d)),
        B.RegularOn L U → ascentResidual S=0 → B.plus.reference=B.minus.reference → deficit B.plus=deficit B.minus →
          PhysicalHeightTests W R (R^d*H) s A η height sign := by
  let D := (crest_descending_cuts (by omega : 1≤d) cp hp).some
  choose δ dp signAt using fun i => incoming_test_at_m1 dvd deg cp ed mm md odd lo hi M ap ar rr D (tests i)
  have small : ∀ᶠ v in 𝓝[>] (0:ℝ), ∀ i, v<δ i :=
    eventually_all.mpr (fun i => (gt_mem_nhds (dp i)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨v,allSmall,vη,vp⟩ := (small.and (((gt_mem_nhds tol).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  filter_upwards [matched_height_map dvd deg cp ed mm md lo hi M s A hp vp an past wide D,
    eventually_all.mpr signAt,eventually_gt_atTop (0:ℝ)] with R maps physical rp
  intro w hw
  dsimp only
  intro S B reg m1 m2 m3
  obtain ⟨β,inc,marks⟩ := maps w hw B reg m2 m3
  refine ⟨R*D.left,R*D.right,by simpa using mul_lt_mul_of_pos_left D.beyond rp,
    mul_lt_mul_of_pos_left D.interval rp,β,⟨inc,?_⟩,?_⟩
  · intro h hh
    obtain ⟨x,hx,y,hy,U,V,ur,vr,ref,hit,near⟩ := marks h hh
    exact ⟨x,hx,y,hy,U,V,ur,vr,ref,hit,near.trans vη⟩
  · intro i
    obtain ⟨x,hx,y,hy,J,K,uj,uk,_,hit,near⟩ := marks (height i) (abs_le.mp (bounded i))
    have divide {z : ℝ} (hz : z∈Ioo (R*D.left) (R*D.right)) : z/R∈Ioo D.left D.right :=
      ⟨(lt_div_iff₀ rp).mpr (by simpa only [mul_comm R] using hz.1),
       (div_lt_iff₀ rp).mpr (by simpa only [mul_comm R] using hz.2)⟩
    have atMark := physical i w hw (x/R) (divide hx) (y/R) (divide hy)
    rw [mul_div_cancel₀ x rp.ne',mul_div_cancel₀ y rp.ne'] at atMark
    have value := atMark S J K m1 hit (near.trans (allSmall i))
    refine ⟨K.lower,J.lower,uk ▸ ⟨K.flight⟩,uj ▸ ⟨J.flight⟩,?_⟩
    linarith only [value]

end R48Fold
end SparseLienard
