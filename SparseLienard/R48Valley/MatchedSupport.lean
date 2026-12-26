module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldOrbitBounds
public import SparseLienard.R48FoldFiniteTests
public import SparseLienard.CompactOrdinaryWindows

@[expose] public section

/-! All three matches on the exact terminal support, with ordinary windows
and the isolated ascending and enclosing reference images on this field. -/
noncomputable section
namespace SparseLienard
open Set Polynomial Filter R48Fold Hilbert16Target
open scoped Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
attribute [local irreducible] field lowerHit turnPotential calibratedControls crest

/-- Original-coordinate data at a single scale and coefficient vector. -/
structure PhysicalOuterPortrait {n : ℕ} (P : ℝ[X]) (m : ℕ) (y : Fin (n+1) → ℝ) (R H s l a b : ℝ) : Prop where
  doubleZero : X^2 ∣ P
  reflectedTail : ∀ σ : ℝ, σ=1 ∨ σ= -1 → Tendsto (fun x => (-P).eval (σ*x)) atTop atTop
  windows : OrdinaryWindowRealization P m (fun i : Fin n => y i.castSucc) (fun i => y i.succ)
  ordinarySigns : ∀ i, SignedOrdinaryHits P (y i) ((-1:ℝ)^i.val)
  marks : ∃ (A : AscendingMark P 1 (R*a) (R*l) (R*b)) (p q : ℝ)
    (S : DescendingMark P 1 1 H p) (T : DescendingMark P 1 (-1) H q),
    R<p ∧ R<q ∧ ascentResidual A=0 ∧ S.reference=T.reference ∧ S.upper=T.upper ∧
    S.flight.path S.time 1=0 ∧ T.flight.path T.time 1=s ∧
    y (Fin.last n)<A.height ∧ y (Fin.last n)<S.reference ∧ ∃ O₁ O₂ : Set Plane, O₁≠O₂ ∧
      (PeriodicOrbit (field P 1) O₁ ∧ IsolatedOrbit (field P 1) O₁ ∧ O₁∩upperAxis={axis A.height}) ∧
      (PeriodicOrbit (field P 1) O₂ ∧ IsolatedOrbit (field P 1) O₂ ∧ O₂∩upperAxis={axis S.reference})

/-- Retain every prescribed finite ordinary test at the same calibrated solution.
The indexed sublist supplies the alternating windows of the outer portrait. -/
theorem MatchedOuter.on_exact_support_with_ordinary {J : Type*} {ι : Type*} [Finite ι] {n d m : ℕ} {P : ℝ[X]} {lam : ℝ} {y : Fin (n+1) → ℝ}
    {sites indicators : J → ℝ} (pick : Fin (n+1) → J)
    (pickSite : ∀ i, sites (pick i)=y i) (pickSign : ∀ i, indicators (pick i)=(-1:ℝ)^i.val)
    (marked : MatchedOuter P d m lam sites indicators (Icc (y 0) (y (Fin.last n))))
    (hd : 2≤d) (deg : P.natDegree=d) (even : Even d) (cp : 0<P.leadingCoeff) (next : P.coeff (d-1)≠0)
    (dvd : X^2∣P) (mm : 2 ≤ m) (odd : Odd m) (md : m<d-1) (inc : StrictMono y)
    {K : Finset ℕ} (supp : ∀ q<0, (P+C q*X^m).support=K) {H l a b : ℝ} (s : ℝ)
    (hp : 0<H) (lp : 0<l) (la : l<a) (ab : a<b) (b1 : b≤1) {heightBound η : ℝ} (nonneg : 0≤heightBound) (tol : 0<η)
    (height signs : ι → ℝ) (boundedHeights : ∀ i, |height i|≤heightBound)
    (tests : ∀ i, ShiftedIncomingHits (P+C (balanceCoefficient P 1 m)*X^m) (height i) s (signs i))
    {z radius : ℝ} (zp : 1<z) (zEq : crest d P.leadingCoeff z=0) (rad : 0<radius)
    (Z : ℝ → Controls → Prop)
    (extra : ∀ lo hi : ℝ, ∀ᶠ R : ℝ in atTop, ∀ q∈Icc lo hi, ∀ u∈Ioo (-radius) radius,
      ∀ v∈Ioo (-radius) radius, Z R (calibratedControls P d z q u v)) :
    ∀ᶠ R : ℝ in atTop, ∃ w : Controls, w.1<0 ∧ Z R w ∧
      let W := literal P d m R w
      W.support=K∪{d+1,d+3,d+8} ∧ W.natDegree=d+8 ∧ (∀ i, SignedOrdinaryHits W (sites i) (indicators i)) ∧ PhysicalOuterPortrait W m y R (R^d*H) s l a b ∧
        PhysicalHeightTests W R (R^d*H) s heightBound η height signs := by
  obtain ⟨lo,hi,ltLo,ltHi,neg,all⟩ := marked
  obtain ⟨rs,rsPos,nonzero⟩ := small_calibrated_support hd cp next zp
  let r := min rs radius
  have rp : 0<r := lt_min rsPos rad
  have incl {c : ℝ} (le : r≤c) : Ioo (-r) r ⊆ Ioo (-c) c := Ioo_subset_Ioo (neg_le_neg le) le
  obtain ⟨z',zp',zEq',δ,dp,l₂,r₂,far,range,events⟩ := all H s r l a b hp rp lp la ab b1
  have same := (crest_falls (by omega : 1≤d) cp).injOn (show z'∈Ici 1 from zp'.le) (show z∈Ici 1 from zp.le) (zEq'.trans zEq.symm)
  subst z'
  obtain ⟨M,bounded⟩ := calibrated_bounded P d z lo hi r
  have ap := lp.trans la
  have a1 := ab.trans_le b1
  filter_upwards [events,ascent_above (by omega : 1≤d) deg md even cp ap a1.le lo hi M (y (Fin.last n)),
    matched_finite_tests dvd deg cp even mm md odd lo hi M hp ap ab.le b1 far range nonneg tol height signs boundedHeights tests,
    extra lo hi,eventually_gt_atTop (0:ℝ)] with R witness high partners extraR large
  obtain ⟨q,hq,u,hu,v,hv,allRetained,domain,A,B,reg,gap,_,m1,m2,calibration,m3⟩ := witness
  let w := calibratedControls P d z q u v
  let W := literal P d m R w
  have cz : w.1=q := by simp [w,calibratedControls]
  have wn := (hq.2.trans neg)
  obtain ⟨un,vn⟩ := nonzero q u v (incl (min_le_left ..) hu) (incl (min_le_left ..) hv)
  have oldDeg : (P+C w.1*X^m).natDegree≤d := natDegree_add_le_of_degree_le deg.le ((natDegree_C_mul_X_pow_le ..).trans (by omega))
  have Wdvd := literal_double_zero dvd hd mm R w
  have support := extension_support (by omega : 0<d) oldDeg cp large un vn
  have lead := extension_leading (by omega : 0<d) oldDeg cp large w.2.1 w.2.2
  have degree : W.natDegree=d+8 := lead.1
  have lc : W.leadingCoeff<0 := by
    have posD : 0<(d:ℝ) := by exact_mod_cast (by omega : 0<d)
    change (extension _ _ _ _ _ _).leadingCoeff<0
    rw [lead.2]; exact neg_lt_zero.mpr (by positivity)
  have sides := reflected_tails (W := W) (degree ▸ (by omega)) (degree ▸ even.add (by decide : Even 8)) lc
  have wide := bounded q ⟨hq.1.le,hq.2.le⟩ u ⟨hu.1.le,hu.2.le⟩ v ⟨hv.1.le,hv.2.le⟩
  have cap : y (Fin.last n)<W.eval (R*a) := high w wide
  obtain ⟨S,T,right,left,upper,ref,O₁,O₂,diff,p₁,mark₁,p₂,mark₂⟩ := matched_physical_orbits dvd hd mm large ap a1
    A B (far.trans reg.plus_loc.1) (by linarith only [gap,dp]) m1 m2 m3
  have sr := mul_lt_mul_of_pos_left (far.trans reg.plus_loc.1) large
  have tr := mul_lt_mul_of_pos_left (far.trans reg.minus_loc.1) large
  rw [mul_one] at sr tr
  have zW := ((double_zero_iff _).mp Wdvd).1
  have radial : S.flight.path S.time 0=R*B.zPlus := by simpa only [one_mul] using S.radial
  have turning : S.flight.path S.time 1=W.eval (S.flight.path S.time 0) :=
    S.turning.trans (congrArg W.eval (by simpa only [one_mul] using radial.symm))
  obtain ⟨vMax,_,maxVal,near,_⟩ := S.flight.prefix_max_at_launch zero_lt_one (by norm_num) zW S.inside turning
  have during : R*a∈Icc 0 (1*S.flight.path S.time 0) := ⟨mul_nonneg large.le ap.le,S.radial.symm ▸ mul_le_mul_of_nonneg_left (a1.trans (far.trans reg.plus_loc.1)).le large.le⟩
  have prior := maxVal (R*a) during
  simp only [one_mul] at prior near
  have retain (i : Fin (n+1)) : SignedOrdinaryHits W (y i) ((-1:ℝ)^i.val) := by
    simpa only [pickSite,pickSign] using allRetained (pick i)
  obtain ⟨l₀,r₀,⟨L₀⟩,⟨R₀⟩,sgn⟩ := retain 0
  have test (σ : ℝ) (side : σ=1 ∨ σ= -1) : ∃ h, Nonempty (HalfFlight (field W 1) σ (y 0) h) := by
    rcases side with rfl|rfl
    · exact ⟨_,⟨R₀⟩⟩
    · exact ⟨_,⟨L₀⟩⟩
  have ne : lowerHit (field W 1) 1 (y 0)≠lowerHit (field W 1) (-1) (y 0) := by
    rw [lowerHit_eq R₀,lowerHit_eq L₀]
    rintro rfl
    simp only [sub_self,mul_zero,lt_self_iff_false] at sgn
  have i₁ := isolated_mark_of_reflected_tails Wdvd sides p₁ mark₁ (fun σ side => by
    rcases side with rfl|rfl
    · exact ⟨_,⟨A.right⟩⟩
    · exact ⟨_,⟨A.left⟩⟩) test ne
  have i₂ := isolated_mark_of_reflected_tails Wdvd sides p₂ mark₂ (fun σ side => by
    rcases side with rfl|rfl
    · exact ⟨_,⟨S.refFlight⟩⟩
    · exact ⟨_,⟨ref ▸ T.refFlight⟩⟩) test ne
  have accepted := extraR q ⟨hq.1.le,hq.2.le⟩ u (incl (min_le_right ..) hu) v (incl (min_le_right ..) hv)
  refine ⟨w,cz ▸ wn,accepted,?_,degree,allRetained,?_,partners w wide A B reg m1 m2 calibration⟩
  · exact support.trans (by rw [supp w.1 (cz ▸ wn)])
  refine ⟨Wdvd,sides,compact_ordinary_windows Wdvd mm odd y inc domain retain,retain,
    A,_,_,S,T,sr,tr,m1,ref,upper,right,left,cap.trans_le A.lower_launch,?_,O₁,O₂,diff,⟨p₁,i₁,mark₁⟩,p₂,i₂,mark₂⟩
  linarith only [cap,prior,near,S.upper_lt]

theorem MatchedOuter.on_exact_support_in_box {ι : Type*} [Finite ι] {n d m : ℕ} {P : ℝ[X]} {lam : ℝ} {y : Fin (n+1) → ℝ}
    (marked : MatchedOuter P d m lam y (fun i => (-1:ℝ)^i.val) (Icc (y 0) (y (Fin.last n))))
    (hd : 2≤d) (deg : P.natDegree=d) (even : Even d) (cp : 0<P.leadingCoeff) (next : P.coeff (d-1)≠0)
    (dvd : X^2∣P) (mm : 2 ≤ m) (odd : Odd m) (md : m<d-1) (inc : StrictMono y)
    {K : Finset ℕ} (supp : ∀ q<0, (P+C q*X^m).support=K) {H l a b : ℝ} (s : ℝ)
    (hp : 0<H) (lp : 0<l) (la : l<a) (ab : a<b) (b1 : b≤1) {heightBound η : ℝ} (nonneg : 0≤heightBound) (tol : 0<η)
    (height signs : ι → ℝ) (boundedHeights : ∀ i, |height i|≤heightBound)
    (tests : ∀ i, ShiftedIncomingHits (P+C (balanceCoefficient P 1 m)*X^m) (height i) s (signs i))
    {z radius : ℝ} (zp : 1<z) (zEq : crest d P.leadingCoeff z=0) (rad : 0<radius)
    (Z : ℝ → Controls → Prop)
    (extra : ∀ lo hi : ℝ, ∀ᶠ R : ℝ in atTop, ∀ q∈Icc lo hi, ∀ u∈Ioo (-radius) radius,
      ∀ v∈Ioo (-radius) radius, Z R (calibratedControls P d z q u v)) :
    ∀ᶠ R : ℝ in atTop, ∃ w : Controls, w.1<0 ∧ Z R w ∧
      let W := literal P d m R w
      W.support=K∪{d+1,d+3,d+8} ∧ W.natDegree=d+8 ∧ PhysicalOuterPortrait W m y R (R^d*H) s l a b ∧
        PhysicalHeightTests W R (R^d*H) s heightBound η height signs := by
  have data := on_exact_support_with_ordinary (y := y) id (fun _ => rfl) (fun _ => rfl) marked
    hd deg even cp next dvd mm odd md inc supp s hp lp la ab b1 nonneg tol height signs boundedHeights tests
    zp zEq rad Z extra
  filter_upwards [data] with R witness
  obtain ⟨w,neg,extraW,support,degree,_,portrait,physical⟩ := witness
  exact ⟨w,neg,extraW,support,degree,portrait,physical⟩

theorem MatchedOuter.on_exact_support_with_tests {ι : Type*} [Finite ι] {n d m : ℕ} {P : ℝ[X]} {lam : ℝ} {y : Fin (n+1) → ℝ}
    (marked : MatchedOuter P d m lam y (fun i => (-1:ℝ)^i.val) (Icc (y 0) (y (Fin.last n))))
    (hd : 2≤d) (deg : P.natDegree=d) (even : Even d) (cp : 0<P.leadingCoeff) (next : P.coeff (d-1)≠0)
    (dvd : X^2∣P) (mm : 2 ≤ m) (odd : Odd m) (md : m<d-1) (inc : StrictMono y)
    {K : Finset ℕ} (supp : ∀ q<0, (P+C q*X^m).support=K) {H l a b : ℝ} (s : ℝ)
    (hp : 0<H) (lp : 0<l) (la : l<a) (ab : a<b) (b1 : b≤1) {heightBound η : ℝ} (nonneg : 0≤heightBound) (tol : 0<η)
    (height signs : ι → ℝ) (boundedHeights : ∀ i, |height i|≤heightBound)
    (tests : ∀ i, ShiftedIncomingHits (P+C (balanceCoefficient P 1 m)*X^m) (height i) s (signs i)) :
    ∀ᶠ R : ℝ in atTop, ∃ w : Controls, w.1<0 ∧
      let W := literal P d m R w
      W.support=K∪{d+1,d+3,d+8} ∧ W.natDegree=d+8 ∧ PhysicalOuterPortrait W m y R (R^d*H) s l a b ∧
        PhysicalHeightTests W R (R^d*H) s heightBound η height signs := by
  have copy := marked
  obtain ⟨_,_,_,_,_,all⟩ := copy
  obtain ⟨z,zp,zEq,_⟩ := all H s 1 l a b hp zero_lt_one lp la ab b1
  have result := marked.on_exact_support_in_box hd deg even cp next dvd mm odd md inc supp s hp lp la ab b1
    nonneg tol height signs boundedHeights tests zp zEq zero_lt_one (fun _ _ => True) (by simp)
  simpa only [true_and] using result

theorem MatchedOuter.on_exact_support_with_partners {n d m : ℕ} {P : ℝ[X]} {lam : ℝ} {y : Fin (n+1) → ℝ}
    (marked : MatchedOuter P d m lam y (fun i => (-1:ℝ)^i.val) (Icc (y 0) (y (Fin.last n))))
    (hd : 2≤d) (deg : P.natDegree=d) (even : Even d) (cp : 0<P.leadingCoeff) (next : P.coeff (d-1)≠0)
    (dvd : X^2∣P) (mm : 2 ≤ m) (odd : Odd m) (md : m<d-1) (inc : StrictMono y)
    {K : Finset ℕ} (supp : ∀ q<0, (P+C q*X^m).support=K) {H l a b : ℝ} (s : ℝ)
    (hp : 0<H) (lp : 0<l) (la : l<a) (ab : a<b) (b1 : b≤1) {heightBound η : ℝ} (nonneg : 0≤heightBound) (tol : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∃ w : Controls, w.1<0 ∧
      let W := literal P d m R w
      W.support=K∪{d+1,d+3,d+8} ∧ W.natDegree=d+8 ∧ PhysicalOuterPortrait W m y R (R^d*H) s l a b ∧
        PhysicalHeightPartners W R (R^d*H) s heightBound η := by
  let empty : Fin 0 → ℝ := Fin.elim0
  filter_upwards [marked.on_exact_support_with_tests hd deg even cp next dvd mm odd md inc supp s hp lp la ab b1
    nonneg tol empty empty (fun i => i.elim0) (fun i => i.elim0)] with R result
  obtain ⟨w,wn,support,degree,portrait,tests⟩ := result
  exact ⟨w,wn,support,degree,portrait,tests.partners⟩

theorem MatchedOuter.on_exact_support {n d m : ℕ} {P : ℝ[X]} {lam : ℝ} {y : Fin (n+1) → ℝ}
    (marked : MatchedOuter P d m lam y (fun i => (-1:ℝ)^i.val) (Icc (y 0) (y (Fin.last n))))
    (hd : 2≤d) (deg : P.natDegree=d) (even : Even d) (cp : 0<P.leadingCoeff) (next : P.coeff (d-1)≠0)
    (dvd : X^2∣P) (mm : 2 ≤ m) (odd : Odd m) (md : m<d-1) (inc : StrictMono y)
    {K : Finset ℕ} (supp : ∀ q<0, (P+C q*X^m).support=K) {H l a b : ℝ} (s : ℝ)
    (hp : 0<H) (lp : 0<l) (la : l<a) (ab : a<b) (b1 : b≤1) :
    ∀ᶠ R : ℝ in atTop, ∃ w : Controls, w.1<0 ∧
      let W := literal P d m R w
      W.support=K∪{d+1,d+3,d+8} ∧ W.natDegree=d+8 ∧ PhysicalOuterPortrait W m y R (R^d*H) s l a b := by
  filter_upwards [marked.on_exact_support_with_partners hd deg even cp next dvd mm odd md inc supp s hp lp la ab b1
    (le_refl (0:ℝ)) zero_lt_one] with R result
  obtain ⟨w,wn,support,degree,portrait,_⟩ := result
  exact ⟨w,wn,support,degree,portrait⟩

namespace R48Valley

theorem DepthStage.terminal_oriented_data {n L : ℕ} {j : Fin 4} {E Q : ℝ[X]} (stage : DepthStage n j L E Q)
    (hl : 1≤L) {T b : ℝ} (tp : 0<T) (bp : 0<b) :
    let d := blockDegree n L
    let m := 129*n
    let P := preparedPolynomial E Q m T b 0
    P.natDegree=d ∧ 0<P.leadingCoeff ∧ 0<(-1:ℝ)^j.val*P.coeff (d-1) ∧
      ∀ q<0, (P+C q*X^m).support=(preparedDegrees n j L).toFinset := by
  let m := 129*n
  let d := blockDegree n L
  let P := preparedPolynomial E Q m T b 0
  let S := stage.profile
  have hm := S.seed_min
  have de : E.natDegree=d := by rw [stage.even_degree]; dsimp [d,blockDegree,e]; omega
  have dq : Q.natDegree=d-1 := by rw [stage.odd_degree]; dsimp [d,blockDegree,e]; omega
  have apart := disjoint_support_of_parity S.even_eval S.odd_eval
  have non : Q≠0 := by intro eq; simpa [eq] using stage.leading_sign
  have qt : d-1∈Q.support := mem_support_iff.mpr (by rw [← dq]; exact leadingCoeff_ne_zero.mpr non)
  have et : E.coeff (d-1)=0 := notMem_support_iff.mp fun inside => Finset.disjoint_left.mp apart inside qt
  obtain ⟨c,cp,degree⟩ := S.prepared_leading tp bp
  refine ⟨(degree 0).1.trans de,(degree 0).2 ▸ cp,?_,?_⟩
  · change 0<(-1:ℝ)^j.val*P.coeff (d-1)
    simp only [P,preparedPolynomial,map_zero,zero_mul,add_zero,coeff_add,coeff_rescaled,et,zero_mul,mul_zero,zero_add]
    have sign := stage.leading_sign
    rw [leadingCoeff,dq] at sign
    have scaled := mul_pos (mul_pos bp (pow_pos tp (2*m-1))) (mul_pos sign (pow_pos (inv_pos.mpr tp) (d-1)))
    convert scaled using 1; ring
  · intro q neg
    have absent : m∉E.support∪Q.support := by
      intro mem
      rcases Finset.mem_union.mp mem with ev|od
      · have := S.even_low _ ev; dsimp [m] at *; omega
      · have := S.odd_low _ od; dsimp [m] at *; omega
    have eq : P+C q*X^m=preparedPolynomial E Q m T b q := by simp [P,m,preparedPolynomial]
    change (P+C q*X^m).support=_
    rw [eq,preparedPolynomial_support tp.ne' bp.ne' neg.ne apart absent,← stage.support]
    ext k; simp only [Finset.mem_union,Finset.mem_singleton,Finset.mem_insert]; tauto

theorem DepthStage.terminal_data {n L : ℕ} {j : Fin 4} {E Q : ℝ[X]} (stage : DepthStage n j L E Q)
    (hl : 1≤L) {T b : ℝ} (tp : 0<T) (bp : 0<b) :
    let d := blockDegree n L
    let m := 129*n
    let P := preparedPolynomial E Q m T b 0
    P.natDegree=d ∧ 0<P.leadingCoeff ∧ P.coeff (d-1)≠0 ∧
      ∀ q<0, (P+C q*X^m).support=(preparedDegrees n j L).toFinset := by
  obtain ⟨deg,cp,orient,supp⟩ := stage.terminal_oriented_data hl tp bp
  exact ⟨deg,cp,right_ne_zero_of_mul orient.ne',supp⟩

/-- For every allowed stage, the polynomial on the full support (4.1)
has the old ordinary windows and the two different isolated marked cycles. -/
theorem iterated_matched_partners : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    ∃ (E Q : ℝ[X]) (h : Fin (j.val+6*L+1) → ℝ) (D : Fin (j.val+4*L+1) → ℝ),
      DepthStage n j L E Q ∧ StrictMono h ∧ StrictMono D ∧
      ∀ b : ℝ, 0<b → ∀ᶠ T : ℝ in atTop,
        let m := 129*n
        let d := blockDegree n L
        let P := preparedPolynomial E Q m T b 0
        let y := fun i => T^(2*m)*h i
        let F := preparedPolynomial E Q m T b (preparedBalance E Q m T b)
        let z := fun i => -(T^(2*m)*D i)
        (∀ᶠ s : ℝ in 𝓝[>] 0, (∀ i, ShiftedIncomingHits F (y i) s ((-1:ℝ)^i.val)) ∧
          (∀ i, ShiftedIncomingHits F (z i) s ((-1:ℝ)^i.val)) ∧ ∀ᶠ u : ℝ in atBot, DeepIncomingTest F u s) ∧
        ∀ H s l a v : ℝ, 0<H → 0<l → l<a → a<v → v≤1 → ∀ A η : ℝ, 0≤A → 0<η → ∀ᶠ R : ℝ in atTop,
          ∃ w : Controls, w.1<0 ∧
            let W := literal P d m R w
            W.support=(allDegrees n j L).toFinset ∧ W.natDegree=d+8 ∧ PhysicalOuterPortrait W m y R (R^d*H) s l a v ∧
              PhysicalHeightPartners W R (R^d*H) s A η := by
  filter_upwards [iterated_calibrated_sign_inputs] with n stage
  intro odd j L hl
  obtain ⟨E,Q,h,D,S,inc,_,dinc,_,prep⟩ := stage odd j L hl
  refine ⟨E,Q,h,D,S,inc,dinc,fun b bp => ?_⟩
  filter_upwards [prep b bp,eventually_gt_atTop (0:ℝ)] with T data tp
  refine ⟨data.2.2.2.2,?_⟩
  intro H s l a v hp lp la av v1 A η ap tol
  obtain ⟨deg,cp,next,support⟩ := S.terminal_data hl tp bp
  have dvd := (prepared_all_flights S.profile.seed_min S.profile.even_low S.profile.odd_low S.profile.coefficient S.profile.positive
    S.profile.degree S.profile.even_eval S.profile.odd_eval tp b 0).1
  have even : Even (blockDegree n L) := ⟨129*(n+3*L),by dsimp [blockDegree]; omega⟩
  have md : 129*n<blockDegree n L-1 := by dsimp [blockDegree]; omega
  have matched := data.2.2.2.1.on_exact_support_with_partners (by dsimp [blockDegree]; omega) deg even cp next dvd S.profile.seed_min S.profile.seed_odd
    md (fun i j lt => mul_lt_mul_of_pos_left (inc lt) (pow_pos tp _)) support s hp lp la av v1 ap tol
  filter_upwards [matched] with R w
  simpa [allDegrees] using w

theorem iterated_matched_support : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    ∃ (E Q : ℝ[X]) (h : Fin (j.val+6*L+1) → ℝ) (D : Fin (j.val+4*L+1) → ℝ),
      DepthStage n j L E Q ∧ StrictMono h ∧ StrictMono D ∧
      ∀ b : ℝ, 0<b → ∀ᶠ T : ℝ in atTop,
        let m := 129*n
        let d := blockDegree n L
        let P := preparedPolynomial E Q m T b 0
        let y := fun i => T^(2*m)*h i
        let F := preparedPolynomial E Q m T b (preparedBalance E Q m T b)
        let z := fun i => -(T^(2*m)*D i)
        (∀ᶠ s : ℝ in 𝓝[>] 0, (∀ i, ShiftedIncomingHits F (y i) s ((-1:ℝ)^i.val)) ∧
          (∀ i, ShiftedIncomingHits F (z i) s ((-1:ℝ)^i.val)) ∧ ∀ᶠ u : ℝ in atBot, DeepIncomingTest F u s) ∧
        ∀ H s l a v : ℝ, 0<H → 0<l → l<a → a<v → v≤1 → ∀ᶠ R : ℝ in atTop,
          ∃ w : Controls, w.1<0 ∧
            let W := literal P d m R w
            W.support=(allDegrees n j L).toFinset ∧ W.natDegree=d+8 ∧ PhysicalOuterPortrait W m y R (R^d*H) s l a v := by
  filter_upwards [iterated_matched_partners] with n result
  intro odd j L hl
  obtain ⟨E,Q,h,D,S,inc,dinc,scales⟩ := result odd j L hl
  refine ⟨E,Q,h,D,S,inc,dinc,fun b bp => ?_⟩
  filter_upwards [scales b bp] with T prepared
  refine ⟨prepared.1,?_⟩
  intro H s l a v hp lp la av v1
  filter_upwards [prepared.2 H s l a v hp lp la av v1 0 1 le_rfl zero_lt_one] with R attained
  obtain ⟨w,wn,support,degree,portrait,_⟩ := attained
  exact ⟨w,wn,support,degree,portrait⟩

end R48Valley
end SparseLienard
