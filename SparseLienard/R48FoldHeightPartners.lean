module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldPhysicalSlope
public import SparseLienard.DescendingHeightPartner

@[expose] public section

/-! Upper-half transfer at exact simultaneous calibration. Decreasing right
turn heights give increasing common launches. The partner turns and both
flights are actual trajectories of the original, unscaled polynomial. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential
set_option maxHeartbeats 1000000

def PhysicalHeightMap (P : ℝ[X]) (H s A η l r : ℝ) (β : ℝ → ℝ) : Prop :=
  StrictAntiOn β (Icc (-A) A) ∧
    ∀ h∈Icc (-A) A, ∃ x∈Ioo l r, ∃ y∈Ioo l r,
      ∃ (S : DescendingMark P 1 1 H x) (T : DescendingMark P 1 (-1) H y),
        S.upper=β h ∧ T.upper=β h ∧ S.reference=T.reference ∧ S.flight.path S.time 1=h ∧
          |T.flight.path T.time 1-(h+s)|<η

def PhysicalHeightPartners (P : ℝ[X]) (R H s A η : ℝ) : Prop :=
  ∃ l r : ℝ, R<l ∧ l<r ∧ ∃ β : ℝ → ℝ, PhysicalHeightMap P H s A η l r β

namespace R48Fold

/-- Physical turns selected on two different compact exterior cuts agree
at common height once the cuts lie on one strict descent. -/
theorem uniform_exterior_fall {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1) (lo hi M σ : ℝ)
    (side : σ=1 ∨ σ= -1) {l r : ℝ} (far : 1<l) (lr : l≤r) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M, DescendsOn (normalized P d m R w) σ l r := by
  obtain ⟨N,np,falls⟩ := (smooth_radial P d m σ).derivPoly.divXPoly.uniform_falling
    (E := (crestPoly d P.leadingCoeff).derivative.divX) (compact_controlBox lo hi M)
    (fun w => by simp only [radial_zero]) lr (fun x hx => crest_slope_negative (by omega) cp (far.trans_le hx.1))
  filter_upwards [tendsto_inv_atTop_zero.eventually falls,eventually_gt_atTop (0:ℝ)] with R falling rp
  intro w hw x hx
  rw [← radial_slope dvd degree md mm ed rp w σ side]
  exact mul_neg_of_pos_of_neg ((zero_lt_one.trans far).trans_le hx.1) (by linarith only [falling w hw x hx,np])

/-- Arbitrary bounded heights and all controls are handled at one scale.
The two equalities supplied by M2 and M3 use the original calibration
marks, which can have been chosen on a different exterior cut. -/
theorem matched_height_map {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1) (lo hi M s A : ℝ)
    {H η l r : ℝ} (hp : 0<H) (tol : 0<η) (ap : 0≤A) (far : 1<l) (lr : l<r)
    (D : DescendingCuts (crest d P.leadingCoeff) H) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M,
      let F := normalized P d m R w
      let ε := foldEpsilon d R
      ∀ B : OuterPair F ε H (s/R^d), B.RegularOn l r → B.plus.reference=B.minus.reference →
        deficit B.plus=deficit B.minus → ∃ β : ℝ → ℝ,
          PhysicalHeightMap (literal P d m R w) (R^d*H) s A η (R*D.left) (R*D.right) β := by
  obtain ⟨z₀,loc,zero,_⟩ := crest_zero_in_cuts (by omega : 1≤d) cp D
  let V := A+|s|+η
  have vp : 0≤V := add_nonneg (add_nonneg ap (abs_nonneg s)) tol.le
  have rates {σ : ℝ} (side : σ=1 ∨ σ= -1) := physical_deficit_rate dvd degree cp ed mm md lo hi M V σ vp side hp D loc zero
  obtain ⟨np,C,_,plus⟩ := rates (σ := 1) (.inl rfl)
  obtain ⟨_,C',_,minus⟩ := rates (σ := -1) (.inr rfl)
  let n := -(crestPoly d P.leadingCoeff).derivative.divX.eval z₀
  let e := fun R : ℝ => 1/R+1/R^(d-2)
  have decay : Tendsto e atTop (𝓝 0) := by
    simpa only [add_zero] using (tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (fun R : ℝ => R) atTop atTop) :
      Tendsto (fun R : ℝ => 1/R) atTop (𝓝 0)).add
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : d-2≠0)) : Tendsto (fun R : ℝ => 1/R^(d-2)) atTop (𝓝 0))
  have tiny := (tendsto_const_nhds.mul decay : Tendsto (fun R => (C+C')*e R) atTop (𝓝 ((C+C')*0)))
  rw [mul_zero] at tiny
  let L := min l D.left
  let U := max r D.right
  have past : 1<L := lt_min far D.beyond
  have wide : L≤U := (min_le_left ..).trans (lr.le.trans (le_max_left ..))
  filter_upwards [plus,minus,tiny.eventually_lt_const (mul_pos np tol),
    uniform_descending_marks_at dvd degree ed mm md lo hi M V hp D,
    uniform_exterior_fall dvd degree cp ed mm md lo hi M 1 (.inl rfl) past wide,
    uniform_exterior_fall dvd degree cp ed mm md lo hi M (-1) (.inr rfl) past wide,
    eventually_gt_atTop (0:ℝ)] with R rpRate rmRate margin shots ppFall mmFall rp
  intro w hw
  dsimp only
  intro B reg m2 m3
  let F := normalized P d m R w
  let ε := foldEpsilon d R
  let p := R^d
  have pos : 0<p := pow_pos rp _
  have ep : 0<ε := sq_pos_of_pos (div_pos rp pos)
  have zp := ((double_zero_iff _).mp (normalized_double_zero dvd (by omega : 2≤d) mm R w)).1
  let Δ := fun σ v => selectedDeficit F ε σ H D.left D.right (v/p)
  let launch := fun σ v => upperAtLevel F ε σ D.left D.right (v/p)
  have allFall {σ} (side : σ=1 ∨ σ= -1) : DescendsOn F σ L U := by
    rcases side with rfl|rfl
    · exact ppFall w hw
    · exact mmFall w hw
  have sub : Icc D.left D.right⊆Icc L U := Icc_subset_Icc (min_le_right ..) (le_max_right ..)
  have desc {σ} (side : σ=1 ∨ σ= -1) : DescendsOn F σ D.left D.right := fun x hx => allFall side x (sub hx)
  have unit {σ : ℝ} (side : σ=1 ∨ σ= -1) : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have mark {σ v : ℝ} (side : σ=1 ∨ σ= -1) (hv : |v|≤V) :
      ∃ x∈Ioo D.left D.right, ∃ S : DescendingMark F ε σ H x, S.flight.path S.time 1=v/p ∧
        S.upper=launch σ v ∧ Δ σ v=deficit S := by
    obtain ⟨x,hx,S,hit,_,_,_⟩ := shots w hw σ side v hv
    exact ⟨x,hx,S,hit,(S.upperAtLevel_eq (unit side) (desc side) hx hit).symm,
      selectedDeficit_eq S (unit side) (desc side) hx hit⟩
  have calib {σ v z : ℝ} (side : σ=1 ∨ σ= -1) (hv : |v|≤V) (S : DescendingMark F ε σ H z)
      (hz : z∈Ioo l r) (hit : S.flight.path S.time 1=v/p) : Δ σ v=deficit S := by
    obtain ⟨x,hx,T,tval,_,eq⟩ := mark side hv
    have sz : z∈Icc L U := ⟨(min_le_left ..).trans hz.1.le,hz.2.le.trans (le_max_left ..)⟩
    have same := (allFall side).strictAntiOn.injOn (sub (Ioo_subset_Icc_self hx)) sz
      ((T.turning.symm.trans tval).trans (S.turning.symm.trans hit).symm)
    have us := (T.markedLaunch_eq (unit side)).symm.trans
      ((congrArg (markedLaunch F ε σ) same).trans (S.markedLaunch_eq (unit side)))
    rw [eq]; unfold deficit; rw [T.reference_eq,S.reference_eq,us]
  have zs : |(0:ℝ)|≤V := by simpa using vp
  have ss : |s|≤V := by dsimp only [V]; linarith only [ap,tol]
  have same : Δ 1 0=Δ (-1) s :=
    (calib (.inl rfl) zs B.plus reg.plus_loc (by simpa only [zero_div] using B.plusTurn)).trans
      (m3.trans (calib (.inr rfl) ss B.minus reg.minus_loc B.minusTurn).symm)
  have ref {x y} (S : DescendingMark F ε 1 H x) (T : DescendingMark F ε (-1) H y) : S.reference=T.reference :=
    S.reference_eq.trans (B.plus.reference_eq.symm.trans (m2.trans (B.minus.reference_eq.trans T.reference_eq.symm)))
  let β := fun h => p*launch 1 h
  refine ⟨β,?_,?_⟩
  · intro h hh k hk order
    obtain ⟨x,hx,S,vs,us,_⟩ := mark (.inl rfl) ((abs_le.mpr hk).trans (show A≤V by dsimp [V]; linarith only [abs_nonneg s,tol]))
    obtain ⟨y,hy,T,vt,ut,_⟩ := mark (.inl rfl) ((abs_le.mpr hh).trans (show A≤V by dsimp [V]; linarith only [abs_nonneg s,tol]))
    have lower := S.launch_lt_of_height_gt T (normalized_double_zero dvd (by omega : 2≤d) mm R w) ep (by norm_num)
      (desc (.inl rfl)) hx hy vs vt (by exact (div_lt_div_iff_of_pos_right pos).mpr order)
    exact mul_lt_mul_of_pos_left (us ▸ ut ▸ lower) pos
  · intro h hh
    have middle := abs_le.mpr hh
    let a := h+s-η
    let b := h+s+η
    have ab : a<b := by dsimp [a,b]; linarith only [tol]
    have inside {v : ℝ} (hv : v∈Icc a b) : |v|≤V := by
      apply abs_le.mpr
      dsimp only [a,b] at hv
      dsimp only [V]
      constructor <;> linarith only [hv.1,hv.2,hh.1,hh.2,neg_abs_le s,le_abs_self s]
    have hhV := middle.trans (show A≤V by dsimp only [V]; linarith only [abs_nonneg s,tol])
    have ha := inside (left_mem_Icc.mpr ab.le)
    have hb := inside (right_mem_Icc.mpr ab.le)
    obtain ⟨x,hx,S,vs,us,ds⟩ := mark (.inl rfl) hhV
    obtain ⟨y₁,hy₁,T₁,v₁,u₁,d₁⟩ := mark (.inr rfl) ha
    obtain ⟨y₂,hy₂,T₂,v₂,u₂,d₂⟩ := mark (.inr rfl) hb
    obtain ⟨ph,q₀,right⟩ := rpRate w hw h hhV 0 zs
    obtain ⟨pa,qs,left⟩ := rmRate w hw a ha s ss
    obtain ⟨pb,_,last⟩ := rmRate w hw b hb s ss
    change |ε*p*Real.log (Δ 1 h/Δ 1 0)-n*(h-0)|≤C*e R at right
    change |ε*p*Real.log (Δ (-1) a/Δ (-1) s)-n*(a-s)|≤C'*e R at left
    change |ε*p*Real.log (Δ (-1) b/Δ (-1) s)-n*(b-s)|≤C'*e R at last
    rw [same,sub_zero] at right
    have scale := mul_pos ep pos
    have first := deficit_lt_of_log_margin pa ph qs scale left right
      (by dsimp only [a]; linarith only [margin])
    have second := deficit_lt_of_log_margin ph pb qs scale right last
      (by dsimp only [b]; linarith only [margin])
    change Δ (-1) a<Δ 1 h at first
    change Δ 1 h<Δ (-1) b at second
    rw [ds,d₁] at first; rw [ds,d₂] at second
    unfold deficit at first second
    rw [← ref S T₁] at first; rw [← ref S T₂] at second
    have lt₁ := launch_lt_of_deficit_gt T₁.flight.upper_pos first
    have lt₂ := launch_lt_of_deficit_gt S.flight.upper_pos second
    have between (q : ℝ) (hq : q∈Icc (a/p) (b/p)) :
        ∃ z∈Ioo D.left D.right, ∃ G : DescendingMark F ε (-1) H z, G.flight.path G.time 1=q := by
      have mem : q*p∈Icc a b := ⟨(div_le_iff₀ pos).mp hq.1,(le_div_iff₀ pos).mp hq.2⟩
      obtain ⟨z,hz,G,hit,_,_⟩ := mark (.inr rfl) (inside mem)
      exact ⟨z,hz,G,by simpa only [mul_div_cancel_right₀ _ pos.ne'] using hit⟩
    have leftLaunch : upperAtLevel F ε (-1) D.left D.right (b/p)<S.upper := by
      change launch (-1) b<S.upper; rw [← u₂]; exact lt₂
    have rightLaunch : S.upper<upperAtLevel F ε (-1) D.left D.right (a/p) := by
      change S.upper<launch (-1) a; rw [← u₁]; exact lt₁
    have noAxis : F.eval 0=0 := zp
    have leftSide : (-1:ℝ)*(-1)=1 := by norm_num
    have localFall : DescendsOn F (-1) D.left D.right := desc (.inr rfl)
    obtain ⟨v,⟨hv,y,hy,T,upper,vt⟩,_⟩ := exists_unique_descending_partner (P := F) (ε := ε)
      (σ := -1) (H := H) (l := D.left) (r := D.right) (a := a/p) (b := b/p) (h := S.upper)
      ep leftSide noAxis localFall ((div_lt_div_iff_of_pos_right pos).mpr ab) between leftLaunch rightLaunch
    obtain ⟨S',su,sr,_,sh⟩ := unscale_mark dvd (by omega) mm rp (by norm_num) S
    obtain ⟨T',tu,tr,_,th⟩ := unscale_mark dvd (by omega) mm rp (by norm_num) T
    have loc' {q} (hq : q∈Ioo D.left D.right) : R*q∈Ioo (R*D.left) (R*D.right) :=
      ⟨mul_lt_mul_of_pos_left hq.1 rp,mul_lt_mul_of_pos_left hq.2 rp⟩
    refine ⟨R*x,loc' hx,R*y,loc' hy,S',T',su.trans (congrArg (p*·) us),
      tu.trans (congrArg (p*·) (upper.trans us)),sr.trans ((congrArg (p*·) (ref S T)).trans tr.symm),?_,?_⟩
    · rw [sh,vs]; exact mul_div_cancel₀ h pos.ne'
    · rw [th,vt,abs_lt]
      have lo := (div_lt_iff₀ pos).mp hv.1
      have hi := (lt_div_iff₀ pos).mp hv.2
      change -η<p*v-(h+s) ∧ p*v-(h+s)<η
      dsimp only [a,b] at lo hi
      constructor <;> linarith only [lo,hi]

theorem matched_height_partners {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1) (lo hi M s A : ℝ)
    {H η l r : ℝ} (hp : 0<H) (tol : 0<η) (ap : 0≤A) (far : 1<l) (lr : l<r) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M,
      let F := normalized P d m R w
      let ε := foldEpsilon d R
      ∀ B : OuterPair F ε H (s/R^d), B.RegularOn l r → B.plus.reference=B.minus.reference →
        deficit B.plus=deficit B.minus → PhysicalHeightPartners (literal P d m R w) R (R^d*H) s A η := by
  let D := (crest_descending_cuts (by omega : 1≤d) cp hp).some
  filter_upwards [matched_height_map dvd degree cp ed mm md lo hi M s A hp tol ap far lr D,
    eventually_gt_atTop (0:ℝ)] with R maps rp
  intro w hw
  dsimp only
  intro B reg m2 m3
  exact ⟨R*D.left,R*D.right,by simpa using mul_lt_mul_of_pos_left D.beyond rp,
    mul_lt_mul_of_pos_left D.interval rp,maps w hw B reg m2 m3⟩

end R48Fold
end SparseLienard
