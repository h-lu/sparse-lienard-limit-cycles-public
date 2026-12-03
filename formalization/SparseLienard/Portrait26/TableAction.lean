import SparseLienard.Portrait26.ActionBounds
import SparseLienard.OrdinaryActionCut

noncomputable section
namespace SparseLienard.Portrait26
open Set Certificate
open scoped NNReal

/-- Running-minimum action as a function of the turning potential u=r²/2. -/
def tableAction (right : Bool) (a u : ℝ) : ℝ :=
  inwardAction (fun x => (profile 1 false a).eval ((halfSign right:ℝ)*x)) (outerSlope right a) (Real.sqrt (2*u))

theorem tableAction_lipschitz (right : Bool) {a : ℝ} (ha : parameterBox.Contains a) :
    LipschitzOnWith (2*(4358*10^7)^2) (tableAction right a) (Icc 0 ((R:ℝ)^2/2)) := by
  let q := fun x => (profile 1 false a).eval ((halfSign right:ℝ)*x)
  let g := outerSlope right a
  have reg : ContDiff ℝ 1 q := by
    have dp : ContDiff ℝ 1 (profile 1 false a).eval := by
      simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) (profile 1 false a) 1
    exact dp.comp (contDiff_const.mul contDiff_id)
  have dq (t : ℝ) : HasDerivAt q (t*g.eval t) t := by
    rw [show t*g.eval t = _ from outerSlope_identity right a t]
    convert! ((profile 1 false a).hasDerivAt ((halfSign right:ℝ)*t)).comp
      (h := fun t : ℝ => (halfSign right:ℝ)*t) t ((hasDerivAt_id t).const_mul (halfSign right:ℝ)) using 1
    ring
  exact turnInwardAction_lipschitz g (by norm_num [R]) (4358*10^7) reg dq
    (fun x hx => outerSlope_bound right ha hx.1 hx.2)
    (fun x hx => outerSlope_variation right ha hx.1 hx.2)

private theorem halfSign_sq (right : Bool) (x : ℝ) : ((halfSign right:ℝ)*x)^2=x^2 := by
  cases right <;> simp [halfSign]

/-- The reference turn passes radius 2 and each Table S1 launch turns before 7/4.
This separates their potential ordinates by more than ε. -/
theorem table_turn_interval (right : Bool) {a h : ℝ} (ha : parameterBox.Contains a)
    (hh : 0 < h) (low : h ≤ 3000000) :
    let F := turnPotential (profile 1 false a) ε (halfSign right)
    0 ≤ F h ∧ F D ≤ (R:ℝ)^2/2 ∧ (ε:ℝ) ≤ F D-F h ∧ F D-F h ≤ 3 ∧ 2 < F D := by
  let P := profile 1 false a
  let σ : ℝ := halfSign right
  have he : 0 < (ε:ℝ) := by norm_num [ε,C,N]
  have tiny : (ε:ℝ) ≤ 1/4 := by norm_num [ε,C,N]
  have unit : σ*σ=1 := by cases right <;> norm_num [σ,halfSign]
  have p0 : P.eval 0=0 := by simp [P,literal_profile]
  have dh : h ≤ (D:ℝ) := low.trans (by norm_num [D])
  obtain ⟨b,⟨H⟩⟩ := dimensionless_flight right ha hh dh
  obtain ⟨c,⟨G⟩⟩ := dimensionless_flight right ha (by norm_num [D] : 0 < (D:ℝ)) le_rfl
  obtain ⟨t,ht,turn,_⟩ := H.unique_turn p0 he
  obtain ⟨s,hs,refTurn,_⟩ := G.unique_turn p0 he
  have th := H.turnPotential_eq he p0 ht (sub_eq_zero.mp turn)
  have td := G.turnPotential_eq he p0 hs (sub_eq_zero.mp refTurn)
  let x := σ*H.path t 0
  let y := σ*G.path s 0
  have x0 : 0 ≤ x := (H.side t ht).le
  have y0 : 0 ≤ y := (G.side s hs).le
  have small : 3000000 < P.eval (σ*(7/4)) := by
    have test : 3000000 < (evaluate .value (halfSign right) false parameterBox (.point (7/4))).lo := by
      cases right <;> decide +kernel
    have bound := (evaluate_sound ha (Box.mem_point (7/4)) .value (halfSign right) false).1
    change _ ≤ (profile (halfSign right) false a).eval _ at bound
    rw [outer_profile_eval] at bound
    push_cast at bound
    exact ((Rat.cast_lt (K := ℝ)).mpr test).trans_le bound
  have xsmall : x ≤ 7/4 := (H.radial_range_of_barrier he.le unit (by norm_num : (0:ℝ) < 7/4)
    (low.trans_lt small) t ⟨ht.1.le,ht.2.le⟩).2
  have ybig : 2 < y := by
    by_contra! tinyTurn
    obtain ⟨w,hw,_,_,env⟩ := G.outward_suffix he unit p0 hs (sub_eq_zero.mp refTurn)
      (left_mem_Icc.mpr hs.1.le)
    simp only [G.start,axis_x,axis_y,mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at hw env
    have bound := (evaluate_sound ha (show (⟨0,2⟩:Box).Contains w from
      ⟨by simpa using hw.1,by simpa using hw.2.trans tinyTurn⟩) .value (halfSign right) false).2
    have cert : (evaluate .value (halfSign right) false parameterBox ⟨0,2⟩).hi ≤ 400000000 := by
      cases right <;> decide +kernel
    change (profile (halfSign right) false a).eval w ≤ _ at bound
    rw [outer_profile_eval] at bound
    have qm : P.eval (σ*w) ≤ 400000000 := bound.trans (by exact_mod_cast cert)
    change ((D:ℝ)-P.eval (σ*w))^2 ≤ (ε:ℝ)*y^2 at env
    have m := mul_le_mul tiny (pow_le_pow_left₀ y0 tinyTurn 2) (sq_nonneg y) (by norm_num)
    have gt : 2 < (D:ℝ)-P.eval (σ*w) := by norm_num [D] at *; linarith
    nlinarith only [env,m,pow_lt_pow_left₀ gt (by norm_num : (0:ℝ)≤2) (by decide : 2 ≠ 0)]
  have yR := (G.radial_range_of_barrier he.le unit (by norm_num [R] : 0 < (R:ℝ))
    (dimensionless_radius_test right ha) s ⟨hs.1.le,hs.2.le⟩).2
  dsimp only
  rw [th,td,← halfSign_sq right (H.path t 0),← halfSign_sq right (G.path s 0)]
  change 0 ≤ x^2/2 ∧ y^2/2 ≤ (R:ℝ)^2/2 ∧ (ε:ℝ) ≤ y^2/2-x^2/2 ∧ y^2/2-x^2/2 ≤ 3 ∧ 2 < y^2/2
  constructor
  · positivity
  refine ⟨by linarith only [pow_le_pow_left₀ y0 yR 2],?_,?_,?_⟩
  · linarith only [pow_le_pow_left₀ x0 xsmall 2,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ybig.le 2,tiny]
  · have rad : (R:ℝ)^2/2 ≤ 3 := by norm_num [R]
    linarith only [rad,pow_le_pow_left₀ y0 yR 2,sq_nonneg x]
  · linarith only [pow_lt_pow_left₀ ybig (by norm_num : (0:ℝ) ≤ 2) (by decide : 2 ≠ 0)]

/-- Dimensionless ordinary deficit from the canonical lower transverse hits. -/
def tableDeficit (right : Bool) (a h : ℝ) : ℝ :=
  let b := lowerHit (field (profile 1 false a) ε) (halfSign right)
  ((b D)^2-(b h)^2)/2

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 2000 in
/-- The finite logarithmic error of Table S1 for actual half-returns, minimized over
the real interval of turning potentials. This result precedes the algebraic
identification of that minimum with the selected branch cost. -/
theorem table_physical_log_error (right : Bool) {a h : ℝ} (ha : parameterBox.Contains a)
    (hh : 0 < h) (high : h ≤ 3000000) :
    let F := turnPotential (profile 1 false a) ε (halfSign right)
    ∃ m ∈ Icc (F h) (F D), (∀ t ∈ Icc (F h) (F D), tableAction right a m ≤ tableAction right a t) ∧
      |-(ε:ℝ)*Real.log (tableDeficit right a h/ε)-tableAction right a m| < (actionError:ℝ) := by
  let P := profile 1 false a
  let σ : ℝ := halfSign right
  let F := turnPotential P ε σ
  let I := Icc (F h) (F D)
  let A := tableAction right a
  let L : ℝ := 4358*10^7
  let err : ℝ := (1/2^880)*R*L
  have eps : 0 < (ε:ℝ) := by norm_num [ε,C,N]
  have dh : h < (D:ℝ) := high.trans_lt (by norm_num [D])
  have flights (x : ℝ) (hx : x ∈ Icc h (D:ℝ)) : Nonempty (HalfFlight (field P ε) σ x (lowerHit (field P ε) σ x)) := by
    obtain ⟨b,⟨H⟩⟩ := dimensionless_flight right ha (hh.trans_le hx.1) hx.2
    rw [lowerHit_eq H]; exact ⟨H⟩
  obtain ⟨ord,J,cont,phys,identity⟩ := squared_deficit_integral eps (by cases right <;> norm_num [σ,halfSign] : σ ≠ 0)
    (by simp [P,literal_profile] : P.eval 0=0) dh flights
  obtain ⟨pos,cap,long,short,_⟩ := table_turn_interval right ha hh high
  have sub : I ⊆ Icc 0 ((R:ℝ)^2/2) := Icc_subset_Icc pos cap
  have lip := (tableAction_lipschitz right ha).mono sub
  obtain ⟨m,hm,small⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ord.le) lip.continuousOn
  have least := isMinOn_iff.mp small
  have approx (t : ℝ) (ht : t ∈ I) : |(ε:ℝ)*J t-A t| ≤ err := by
    obtain ⟨x,hx,H,s,hs,turn,tval,rate⟩ := phys t ht
    have rt := H.side s hs
    have rad : Real.sqrt (2*t)=σ*H.path s 0 := by
      apply (Real.sqrt_eq_iff_eq_sq (mul_nonneg (by norm_num) (sub ht).1) rt.le).mpr
      rw [halfSign_sq,← tval]; ring
    have bound := table_inward_action_error right ha H hx.2 hs turn
    simpa only [A,tableAction,rad,rate,err,L,P,σ] using bound
  have near (t : ℝ) (ht : t ∈ I) (dist : |t-m| ≤ (ε:ℝ)) : A t-A m ≤ (2*L^2)*(ε:ℝ) := by
    have bd := lip.dist_le_mul t ht m hm
    simp only [Real.dist_eq,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat] at bd
    exact (le_abs_self _).trans (bd.trans (mul_le_mul_of_nonneg_left dist (by positivity)))
  have bound := finite_laplace_bound eps long short hm (by positivity : 0 ≤ 2*L^2) cont least approx near
  have defEq : tableDeficit right a h/ε = ∫ u in F h..F D, Real.exp (-J u) := by
    change ((_)^2-(_)^2)/2/(ε:ℝ) = _
    rw [identity,mul_div_cancel_left₀ _ eps.ne']
  refine ⟨m,hm,least,?_⟩
  rw [defEq]
  apply bound.trans_lt
  apply lt_of_le_of_lt _ table_log_error_budget
  dsimp only [err,L]
  linarith only [mul_nonneg (show 0 ≤ (1/2^880:ℝ)*(R:ℝ) by apply mul_nonneg (by positivity); norm_num [R])
    (show (0:ℝ) ≤ 4358*10^7 by positivity),mul_nonneg (sq_nonneg (4358*10^7:ℝ)) eps.le]

end SparseLienard.Portrait26
