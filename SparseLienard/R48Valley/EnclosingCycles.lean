module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.SplitMarkWindows
public import SparseLienard.R48Valley.SeedBrackets
public import SparseLienard.PreparedSeedContinuity
public import SparseLienard.SeedDepthList
public import SparseLienard.R48Valley.FiniteHeightTests
public import SparseLienard.ClassicalRealization
public import SparseLienard.LinearCountLiminf

public section

/-! The enclosing reference and its two-sided tests on the common exact
support. All windows are regularized at one coefficient on an open family. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial Hilbert16Target R48Fold
open scoped Topology ENNReal
attribute [local irreducible] field lowerHit preparedPolynomial literal actionCoefficient
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000

theorem iterated_seed_windows : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    ∃ (W : ℝ[X]) (H e : ℝ), W.support=(allDegrees n j L).toFinset ∧ W.natDegree=blockDegree n L+8 ∧
      X^2∣W ∧ 2 ≤ 129*n ∧ Odd (129*n) ∧ 129*n∈W.support ∧
      (∃ x< -lowerHit (field (-W) 1) 1 H, ∃ A B : Set Plane, A≠B ∧
        (HyperbolicLimitCycle (field W 1) A ∧ A∩upperAxis={axis x}) ∧
        (HyperbolicLimitCycle (field W 1) B ∧ B∩upperAxis={axis (-lowerHit (field (-W) 1) 1 H)})) ∧
      ReturnWindowPrefix W (16*L+3*j.val+10) e := by
  have growing : Tendsto (fun n : ℕ => 129*n) atTop atTop := tendsto_atTop_mono (fun n => show n≤129*n by omega) tendsto_id
  filter_upwards [iterated_oriented_fold_inputs,growing.eventually balanced_seed_brackets] with n all seedTests
  intro odd j L hl
  obtain ⟨E,Q,h,D,S,inc,hp,dinc,dp,stages⟩ := all odd j L hl
  let m := 129*n
  have hm : 2 ≤ m := S.profile.seed_min
  obtain ⟨b,bp,_,⟨x,xp,p,xp',q,pq,z₀,qz,interval⟩,k₁,kn,near,k₂,kord,farSeed⟩ := seedTests S.profile.seed_odd
  let hs : Fin 4 → ℝ := ![x,p,q,z₀]
  let os : Fin 4 → ℝ := ![1,-1,-1,1]
  obtain ⟨_,_,leftBal,rightBal,_,_,_,seedInterval⟩ := interval
  have seedAt (i : Fin 4) := (seedInterval _ ⟨leftBal.le,rightBal.le⟩).2 i
  have ordinaryT (i : Fin 4) := S.profile.fixed_ordinary_sign S.unit_even S.unit_odd (b := b) (seedAt i)
  have nearT := S.profile.fixed_incoming_sign S.unit_even S.unit_odd (b := b) near
  have farT := S.profile.fixed_incoming_sign S.unit_even S.unit_odd (b := b) farSeed
  have largeD := ((tendsto_pow_atTop (α := ℝ) (show 2*m≠0 by omega)).atTop_mul_const (dp 0)).eventually_gt_atTop (-k₂)
  have largeH := ((tendsto_pow_atTop (α := ℝ) (show 2*m≠0 by omega)).atTop_mul_const (hp 0)).eventually_gt_atTop z₀
  obtain ⟨T,⟨negative,_,balance,_,oldBracket,_,shifts⟩,seedW,nearW,farW,loc,high,tp⟩ :=
    ((stages b bp).and ((eventually_all.mpr ordinaryT).and (nearT.and (farT.and (largeD.and (largeH.and (eventually_gt_atTop (0:ℝ)))))))).exists
  let d := blockDegree n L
  let P := preparedPolynomial E Q m T b 0
  let y := fun i => T^(2*m)*h i
  let sites := Sum.elim y hs
  let ordinarySign := Sum.elim (fun i : Fin (j.val+6*L+1) => (-1:ℝ)^i.val) os
  let oldZ := fun i => -(T^(2*m)*D i)
  let z := seedDepthList (y 0) k₁ k₂ oldZ
  let heights := Sum.elim y z
  let signs := Sum.elim (fun i : Fin (j.val+6*L+1) => (-1:ℝ)^i.val) (fun i : Fin ((j.val+4*L+2)+1) => (-1:ℝ)^i.val)
  let ω := (-1:ℝ)^(j.val+4*L)
  have parity : ω=(-1:ℝ)^j.val := by norm_num [ω,pow_add,pow_mul]
  have side : ω=1 ∨ ω= -1 := (neg_one_pow_eq_or ℝ _)
  obtain ⟨deg,cp,sgn,support⟩ := S.terminal_oriented_data hl tp (b := b) bp
  have orient : 0<ω*P.coeff (d-1) := parity ▸ sgn
  have dvd := (prepared_all_flights S.profile.seed_min S.profile.even_low S.profile.odd_low S.profile.coefficient
    S.profile.positive S.profile.degree S.profile.even_eval S.profile.odd_eval tp b 0).1
  have even : Even d := ⟨129*(n+3*L),by dsimp [d,blockDegree]; omega⟩
  have md : m<d-1 := by dsimp [m,d,blockDegree]; omega
  obtain ⟨g,gp,ge,H,hpos,a,ha,r,rp,both⟩ := both_matched_action_boxes dvd deg cp even S.profile.seed_min md side orient
  obtain ⟨dvdW,wt⟩ := prepared_side_tails S.profile.seed_min S.profile.even_low S.profile.odd_low S.profile.coefficient
    S.profile.positive S.profile.degree S.profile.even_eval S.profile.odd_eval tp b (preparedBalance E Q m T b)
  have exp : (2:ℝ)<((2*m:ℕ):ℝ) := by exact_mod_cast (show 2<2*m by omega)
  obtain ⟨t,⟨hi,low,deeper⟩,small,largeSeed,tpos⟩ :=
    ((shifts ω side).and ((nearW.shifts dvdW exp wt).and ((farW.shifts dvdW exp wt).and self_mem_nhdsWithin))).exists
  obtain ⟨u,deep,far⟩ := (deeper.and (eventually_lt_atBot (z (Fin.last _)))).exists
  let s := ω*t
  let A := ∑ i, |heights i|
  have bound (i) : |heights i|≤A := Finset.single_le_sum (f := fun i => |heights i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  let testH := Sum.elim heights (fun _ : Unit => u)
  let indicators := Sum.elim signs (fun _ : Unit => -ω)
  have bounds (i) : |testH i| ≤ max A |u| := by
    rcases i with i|i
    · exact (bound i).trans (le_max_left ..)
    · exact le_max_right ..
  have eq : P+C (balanceCoefficient P 1 m)*X^m=preparedPolynomial E Q m T b (preparedBalance E Q m T b) := by
    simp [P,preparedBalance,preparedPolynomial]
  have tests (i) : ShiftedIncomingHits (P+C (balanceCoefficient P 1 m)*X^m) (testH i) s (indicators i) := by
    rw [eq]
    rcases i with (i|i)|i
    · exact hi i
    · exact seedDepthList_signs (fun h sign => ShiftedIncomingHits _ h s sign) (by simpa [y] using hi 0) small largeSeed low i
    · obtain ⟨p,l,right,left,_,_,gap⟩ := deep
      have pos : 0<t := tpos
      exact ⟨p,l,right,left,by change 0< -ω*(p-l); linarith only [pos,gap]⟩
  have power := pow_pos tp (2*m)
  have yinc : StrictMono y := fun i j ij => mul_lt_mul_of_pos_left (inc ij) power
  have nonneg := (abs_nonneg u).trans (le_max_right A |u|)
  obtain ⟨lo,hi,lowBal,highBal,_,_,_,along⟩ := oldBracket
  have old i := (along _ ⟨lowBal.le,highBal.le⟩).2 i
  have full (i) : SignedOrdinaryHits (preparedPolynomial E Q m T b (preparedBalance E Q m T b)) (sites i) (ordinarySign i) := by
    rcases i with i|i
    · exact old i
    · exact seedW i
  have opos (i) : 0<sites i := (full i).choose_spec.choose_spec.1.some.upper_pos
  have bracket := S.profile.ordinary_signed_interval tp bp negative balance sites ordinarySign opos full
  have de : E.natDegree=d := by rw [S.even_degree]; dsimp [d,e,blockDegree]; omega
  have box := S.profile.ordinary_fold_box (by dsimp [d,blockDegree]; omega : 3≤d) even de tp bp sites ordinarySign
    (Icc (y 0) (y (Fin.last _))) isCompact_Icc (fun _ mem => (opos (.inl 0)).trans_le mem.1) bracket
  have matched := (S.profile.physical_fold_faces de even tp bp box).simultaneous dvd (by dsimp [d,blockDegree]; omega) S.profile.seed_min
  have result := MatchedOuter.on_exact_support_with_ordinary (y := y) Sum.inl (fun _ => rfl) (fun _ => rfl) matched (by dsimp [d,blockDegree]; omega) deg even cp (right_ne_zero_of_mul orient.ne')
    dvd S.profile.seed_min S.profile.seed_odd md yinc support s hpos (l := a/2) (a := a) (b := 1)
    (half_pos ha.1) (half_lt_self ha.1) ha.2 le_rfl nonneg zero_lt_one testH indicators bounds tests
    gp ge rp (fun R w => ReferenceActionOrder (literal P d m R w) 1 (R^d*H) ω ∧
      AscendingActionOrder (literal P d m R w) (R*a) (R*(a/2)) (R*1) ω) both
  obtain ⟨R,⟨w,_,order,supp,degree,retained,portrait,physical⟩,large⟩ := (result.and (eventually_gt_atTop (0:ℝ))).exists
  have yPos (i) : 0<y i := mul_pos power (hp i)
  have oldDec : StrictAnti oldZ := fun i j ij => neg_lt_neg (mul_lt_mul_of_pos_left (dinc ij) power)
  have zDec : StrictAnti z := seedDepthList_strictAnti oldDec (by dsimp [oldZ]; linarith only [loc]) kord (kn.trans (yPos 0))
  have meet (i j) : z j≤y i := (zDec.antitone (Fin.zero_le j)).trans (show z 0≤y i by simpa [z,seedDepthList] using yinc.monotone (Fin.zero_le i))
  have signEq : (-1:ℝ)^(j.val+6*L)=ω := by rw [parity]; norm_num [pow_add,pow_mul]
  have physical' : PhysicalHeightTests (literal P d m R w) R (R^d*H) s (max A |u|) 1 testH
      (Sum.elim signs (fun _ : Unit => -((-1:ℝ)^(j.val+4*L+2)))) := by
    simpa only [indicators,ω,pow_add,pow_two,neg_mul_neg,one_mul,mul_one] using physical
  have initial := prepend_two_ordinary_brackets portrait.doubleZero portrait.reflectedTail yinc portrait.ordinarySigns xp' pq qz high
    (retained (.inr 0)) (retained (.inr 1)) (retained (.inr 2)) (retained (.inr 3))
  obtain ⟨v,below,hit,V⟩ := portrait.through_prefix_height_windows (t := 3) initial physical' yinc zDec meet
    (fun i => (bound i).trans (le_max_left ..)) (le_max_right ..) far large ha.2.le (by
      rw [signEq]
      intro A eq x v low high first last windows
      exact order.2.bridge portrait.doubleZero portrait.reflectedTail A eq low high first last windows)
  obtain ⟨_,e,more⟩ := portrait.enclosing_windows order.1 below (by simpa only [ω,pow_add,pow_two,neg_mul_neg,one_mul,mul_one] using hit) V
  have orbit := portrait.hyperbolic_marks order.2 order.1 large ha.2.le
  have support' : (literal P d m R w).support=(allDegrees n j L).toFinset := by simpa [allDegrees,d] using supp
  have seed : m∈(preparedDegrees n j L).toFinset := S.support ▸ Finset.mem_insert_self _ _
  have seed' : m∈(literal P d m R w).support := supp ▸ Finset.mem_union_left _ seed
  have number : (j.val+6*L+2)+(j.val+6*L+(j.val+4*L+2))+3+1+2=16*L+3*j.val+10 := by omega
  exact ⟨_,_,e,support',degree,portrait.doubleZero,S.profile.seed_min,S.profile.seed_odd,seed',orbit,number ▸ more⟩

theorem iterated_split_mark_windows : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    ∃ (W : ℝ[X]) (H e : ℝ), W.support=(allDegrees n j L).toFinset ∧ W.natDegree=blockDegree n L+8 ∧
      X^2∣W ∧ 2 ≤ 129*n ∧ Odd (129*n) ∧ 129*n∈W.support ∧
      (∃ x< -lowerHit (field (-W) 1) 1 H, ∃ A B : Set Plane, A≠B ∧
        (HyperbolicLimitCycle (field W 1) A ∧ A∩upperAxis={axis x}) ∧
        (HyperbolicLimitCycle (field W 1) B ∧ B∩upperAxis={axis (-lowerHit (field (-W) 1) 1 H)})) ∧
      ReturnWindowPrefix W (16*L+3*j.val+6) e := by
  filter_upwards [iterated_seed_windows] with n all
  intro odd j L hl
  obtain ⟨W,H,e,supp,deg,dvd,hm,om,mem,marks,prefixW⟩ := all odd j L hl
  exact ⟨W,H,e,supp,deg,dvd,hm,om,mem,marks,prefixW.take (by omega)⟩

theorem split_mark_realizations : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    let K := (allDegrees n j L).toFinset
    let N := 16*L+3*j.val+6
    (∃ W : ℝ[X], W.support=K ∧ W.natDegree=blockDegree n L+8 ∧
      ∃ O : Fin N → Set Plane, Function.Injective O ∧ ∀ i,
        PeriodicOrbit (field W 1) (O i) ∧ IsolatedOrbit (field W 1) (O i)) ∧ openRealization K N := by
  filter_upwards [iterated_split_mark_windows] with n stage
  intro odd j L hl
  obtain ⟨W,_,_,supp,degree,dvd,hm,om,mem,_,lo,hi,windows,_⟩ := stage odd j L hl
  obtain ⟨⟨O,inj,cycles⟩,family⟩ := windows.realization dvd hm om
  rw [Finset.insert_eq_of_mem mem,supp] at family
  exact ⟨⟨W,supp,degree,O,inj,fun i => ⟨(cycles i).1,(cycles i).2.1⟩⟩,by simpa using family⟩

theorem split_mark_classical_family : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    let K := (allDegrees n j L).toFinset
    ∃ U : Set (K → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ c∈U,
      let P := primitive K c
      P.support=K ∧ (∀ i, c i≠0) ∧
        ∃ O : Fin (16*L+3*j.val+6) → Set Plane, Function.Injective O ∧ ∀ i, ClassicalHyperbolicOrbit P (O i) := by
  filter_upwards [split_mark_realizations] with n stage
  exact fun odd j L hl => (stage odd j L hl).2.classical_family

/-- Every support cardinality at least ten, with its literal exponent list
and an open coefficient family of simultaneous classical hyperbolic orbits. -/
theorem split_mark_family_for_k (k : ℕ) (hk : 10≤k) :
    ∃ (n L : ℕ) (j : Fin 4), Odd n ∧ 1≤L ∧ k=4*L+6+j.val ∧
      let K := (allDegrees n j L).toFinset
      K.card=k ∧ ∃ U : Set (K → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ c∈U,
        let P := primitive K c
        P.support=K ∧ (∀ i, c i≠0) ∧ ∃ O : Fin (4*k-21) → Set Plane,
          Function.Injective O ∧ ∀ i, ClassicalHyperbolicOrbit P (O i) := by
  obtain ⟨N,all⟩ := eventually_atTop.mp split_mark_classical_family
  let n := 2*N+1
  let L := (k-6)/4
  let j : Fin 4 := ⟨(k-6)%4,Nat.mod_lt _ (by decide)⟩
  have large : N≤n := by dsimp [n]; omega
  have odd : Odd n := ⟨N,rfl⟩
  have hl : 1≤L := by dsimp [L]; omega
  have split : k=4*L+6+j.val := by dsimp [L,j]; omega
  have num : 4*k-21≤16*L+3*j.val+6 := by omega
  obtain ⟨U,op,ne,data⟩ := all n large odd j L hl
  have size := (general_support (n := n) (by dsimp [n]; omega) hl (show j.val≤3 by omega)).2.1
  refine ⟨n,L,j,odd,hl,split,size.trans split.symm,U,op,ne,?_⟩
  intro c hc
  obtain ⟨supp,nz,O,inj,orbits⟩ := data c hc
  exact ⟨supp,nz,O ∘ Fin.castLE num,inj.comp (Fin.castLE_injective num),fun i => orbits _⟩

theorem split_mark_count {L j : ℕ} (hl : 1≤L) (hj : j≤3) :
    ((16*L+3*j+6 : ℕ) : ℝ≥0∞)≤cycleSup (4*L+6+j) true := by
  obtain ⟨N,ready⟩ := eventually_atTop.mp split_mark_realizations
  let n := 2*N+1
  have large : N≤n := by dsimp [n]; omega
  have support := general_support (n := n) (by dsimp [n]; omega) hl hj
  have family := (ready n large (show Odd n from ⟨N,rfl⟩) ⟨j,by omega⟩ L hl).2
  have zero : 0∉(allDegrees n j L).toFinset := by
    intro mem
    have low := (support.2.2.1 0 (List.mem_toFinset.mp mem)).1
    omega
  exact support.2.1 ▸ family.le_cycleSup zero

theorem split_mark_linear_bound {k : ℕ} (hk : 10≤k) : ((4*k-21 : ℕ) : ℝ≥0∞)≤cycleSup k true := by
  let L := (k-6)/4
  let j := (k-6)%4
  have split : k=4*L+6+j := by dsimp [L,j]; omega
  have hl : 1≤L := by dsimp [L]; omega
  have hj : j≤3 := by dsimp [j]; omega
  have bound := split_mark_count hl hj
  rw [← split] at bound
  exact le_trans (by exact_mod_cast (show 4*k-21≤16*L+3*j+6 by omega)) bound

end SparseLienard.R48Valley
