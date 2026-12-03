import SparseLienard.Portrait26.ValleyReturns

noncomputable section
namespace SparseLienard.Portrait26
open Set Certificate

/-- Crossover radius in the dimensionless field. In seed units this is 2^17. -/
def seedCut : ℚ := 1/2^31
def seedSlopeBound : ℚ := 1/2^365
def smallError : ℚ := (1/2^880)*seedCut*seedSlopeBound
def farAction : ℚ := 1/2^820

def fromSeedBox (b : Box) : Box := ⟨b.lo/N,b.hi/N⟩

def seedEndpoint (s : SeedTest) : Endpoint :=
  ⟨s.height/N^14,false,s.positive,fromSeedBox s.rightTurn,fromSeedBox s.leftTurn⟩

def seedTurnBox (s : SeedTest) (right : Bool) := if right then s.rightTurn else s.leftTurn

private def seedChecks (s : SeedTest) (right : Bool) : Bool :=
  let e := seedEndpoint s
  let T := endpointTurnBox e right
  let G := shapeBoxes right
  let sign := halfSign right
  let A := evaluate .action sign false parameterBox
  let cost := (A T).add (A G.seedMin).neg
  let K := (A G.landing).add (A G.seedMin).neg
  turnCheck e right && decide (0 < e.height ∧ e.height ≤ 3000000 ∧ G.seedMin.hi ≤ T.lo ∧
    T.hi^2/2+ε ≤ seedCut^2/2 ∧ 0 < T.hi ∧ G.seedMin.hi ≤ seedCut ∧ seedCut ≤ G.crest.lo ∧
    cost.hi < K.lo ∧ cost.hi < farAction/2 ∧ farAction < (costBox sign G false (.point seedCut)).lo)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem seed_crossover_checked : seedTests.all (fun s => seedChecks s true && seedChecks s false) = true := by
  decide +kernel

theorem seed_cut_variation (right : Bool) {a r : ℝ} (ha : parameterBox.Contains a) (lo : 0 ≤ r) (hi : r ≤ (seedCut:ℝ)) :
    |(outerSlope right a).eval 0|+(∫ x in (0:ℝ)..r,|(outerSlope right a).derivative.eval x|) ≤ seedSlopeBound := by
  let ts := (terms (halfSign right) false).radialSlope
  let bbox := boxes bBox parameterBox (.point 0)
  have env (i : Input) : (bbox i).Contains (input B a 0 i) := by
    cases i
    · exact B_mem
    · exact ha
    · exact_mod_cast Box.mem_point 0
  have cert : ts.normUpper bbox seedCut ≤ seedSlopeBound := by cases right <;> decide +kernel
  exact (Terms.endpoint_variation ts _ lo).trans ((Terms.coefficientNorm_mono _ _ lo hi).trans
    ((Terms.normUpper_sound ts env (by norm_num [seedCut] : 0 ≤ seedCut)).trans (by exact_mod_cast cert)))

set_option exponentiation.threshold 2000 in
theorem seed_cut_physical_error (right : Bool) {a h b t : ℝ} (ha : parameterBox.Contains a)
    (H : HalfFlight (field (profile 1 false a) ε) (halfSign right) h b)
    (ht : t ∈ Ioo 0 H.time) (turn : H.path t 1=(profile 1 false a).eval (H.path t 0))
    (cut : (halfSign right:ℝ)*H.path t 0 ≤ seedCut) :
    let σ : ℝ := halfSign right
    let q := fun x => (profile 1 false a).eval (σ*x)
    let r := σ*H.path t 0
    |(ε:ℝ)*(∫ u in t..H.time, σ*(profile 1 false a).derivative.eval (H.path u 0))-
      inwardAction q (outerSlope right a) r| ≤ (smallError:ℝ) := by
  have pos := (H.side t ht).le
  have he : 0 < (ε:ℝ) := by norm_num [ε,C,N]
  have unit : (halfSign right:ℝ)*(halfSign right:ℝ)=1 := by cases right <;> norm_num [halfSign]
  have main := H.inward_action_error he unit (by simp [literal_profile]) ht turn (outerSlope_identity right a)
  have root : Real.sqrt (ε:ℝ)=1/2^880 := by
    rw [Real.sqrt_eq_iff_eq_sq he.le (by positivity),epsilon_exact]; push_cast; norm_num
  apply main.trans
  rw [root]
  unfold smallError; push_cast
  exact (mul_le_mul_of_nonneg_left (seed_cut_variation right ha pos cut) (mul_nonneg (by positivity) pos)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cut (by positivity)) (by norm_num [seedSlopeBound]))

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 2000 in
theorem seed_local_log_budget :
    (N:ℝ)^26*((smallError:ℝ)+2*(4358*10^7)^2*(ε:ℝ)+(ε:ℝ)*(|Real.log (ε:ℝ)|+Real.log 3)) < 4 := by
  have eps : (ε:ℝ)=(2^1760:ℝ)⁻¹ := by rw [epsilon_exact]; push_cast; rw [one_div]
  have lg : |Real.log (ε:ℝ)| ≤ (1760:ℝ) := by
    rw [eps,Real.log_inv,abs_neg,Real.log_pow,abs_of_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))]
    have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at b ⊢; exact b
  have le := mul_le_mul_of_nonneg_left (add_le_add lg
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)] : Real.log 3 ≤ 2))
    (show 0 ≤ (ε:ℝ) by norm_num [ε,C,N])
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add le_rfl le) (by positivity))
  have cert : N^26*(smallError+2*(4358*10^7)^2*ε+ε*(1760+2)) < 4 := by decide +kernel
  exact_mod_cast cert

/-- Scaling of a true action difference, obtained by differentiating the
seed profile and changing variables in the exact action integral. -/
theorem seed_action_scaling (σ : ℚ) (a : ℝ) {x y : ℝ} (x0 : 0 < x) (xy : x ≤ y) :
    quantity .action σ true a ((N:ℝ)*y)-quantity .action σ true a ((N:ℝ)*x) =
      (N:ℝ)^26*(quantity .action σ false a y-quantity .action σ false a x) := by
  let p := profile σ false a
  let qs := profile σ true a
  have n : 0 < (N:ℝ) := by norm_num [N]
  have slope (u : ℝ) : qs.derivative.eval ((N:ℝ)*u)=(N:ℝ)^13*p.derivative.eval u := by
    have eq (v : ℝ) : qs.eval ((N:ℝ)*v)=(N:ℝ)^14*p.eval v := by
      rw [seed_profile,mul_div_cancel_left₀ _ n.ne']
    have d := (qs.hasDerivAt ((N:ℝ)*u)).comp (h := fun v : ℝ => (N:ℝ)*v) u ((hasDerivAt_id u).const_mul (N:ℝ))
    have val := (d.congr_of_eventuallyEq (.of_forall (fun v => (eq v).symm))).unique ((p.hasDerivAt u).const_mul ((N:ℝ)^14))
    apply mul_right_cancel₀ n.ne'
    convert! val using 1 <;> ring
  let A := quantity .action σ true a
  have deriv (u : ℝ) (hu : u ∈ uIcc x y) :
      HasDerivAt (fun t => A ((N:ℝ)*t)) ((N:ℝ)^26*(p.derivative.eval u^2/u)) u := by
    rw [uIcc_of_le xy] at hu
    have up := x0.trans_le hu.1
    have D := Terms.action_hasDerivAt (terms σ true) (input B a 0) ((N:ℝ)*u) (mul_pos n up).ne' (by
      intro v hv; simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
    change HasDerivAt A (qs.derivative.eval ((N:ℝ)*u)^2/((N:ℝ)*u)) _ at D
    convert! D.comp (h := fun v : ℝ => (N:ℝ)*v) u ((hasDerivAt_id u).const_mul (N:ℝ)) using 1
    rw [slope]; field_simp
  have cont : ContinuousOn (fun u => (N:ℝ)^26*(p.derivative.eval u^2/u)) (Icc x y) :=
    continuousOn_const.mul ((p.derivative.continuous.pow 2).continuousOn.div continuousOn_id (fun _ hu => (x0.trans_le hu.1).ne'))
  have calcInt := intervalIntegral.integral_eq_sub_of_hasDerivAt deriv (cont.intervalIntegrable_of_Icc xy)
  rw [intervalIntegral.integral_const_mul] at calcInt
  change _ * (∫ u in x..y, (quantity .slope σ false a u)^2/u)=_ at calcInt
  rw [action_difference x0 xy] at calcInt
  exact calcInt.symm

def seedTurnRadius (s : SeedTest) (right : Bool) (a : ℝ) :=
  Real.sqrt (2*turnPotential (profile 1 false a) ε (halfSign right) (seedEndpoint s).height)

/-- In dimensionless radii the actual seed launch and its ε-long extension
are on the first rise before the crossover. Beyond the crossover the least
later action already exceeds the outer physical error. -/
theorem seed_turn_geometry (s : SeedTest) (mem : s ∈ seedTests) (right : Bool) {a : ℝ}
    (ha : parameterBox.Contains a) (g : Shape (halfSign right) a (shapeBoxes right)) :
    let h := ((seedEndpoint s).height:ℝ)
    let t := seedTurnRadius s right a
    let A := quantity .action (halfSign right) false a
    let m := A t-A g.ρ
    0 < h ∧ h ≤ 3000000 ∧ (seedTurnBox s right).Contains ((N:ℝ)*t) ∧
      (seedMinBox right).Contains ((N:ℝ)*g.ρ) ∧ g.ρ ≤ t ∧ t^2/2+(ε:ℝ) ≤ (seedCut:ℝ)^2/2 ∧
      g.ρ ≤ (seedCut:ℝ) ∧ (seedCut:ℝ) ≤ g.p ∧ m ≤ A g.a-A g.ρ ∧ m < (farAction:ℝ)/2 ∧
      (farAction:ℝ) < shapeCost g false seedCut := by
  let e := seedEndpoint s
  let T := endpointTurnBox e right
  let σ : ℝ := halfSign right
  let t := seedTurnRadius s right a
  let G := shapeBoxes right
  let A := evaluate .action (halfSign right) false parameterBox
  let cost := (A T).add (A G.seedMin).neg
  let K := (A G.landing).add (A G.seedMin).neg
  have checks := List.all_eq_true.mp seed_crossover_checked _ mem
  simp only [Bool.and_eq_true] at checks
  have one : seedChecks s right = true := by cases right; exact checks.2; exact checks.1
  simp only [seedChecks,Bool.and_eq_true,decide_eq_true_eq] at one
  obtain ⟨turnTest,ph,hh,rho,cut,_,rhoCut,cutPeak,cheap,small,far⟩ := one
  have hp := (Rat.cast_pos (K := ℝ)).mpr ph
  have hi : (e.height:ℝ) ≤ 3000000 := by exact_mod_cast hh
  have he : 0 < (ε:ℝ) := by norm_num [ε,C,N]
  obtain ⟨b,⟨H⟩⟩ := dimensionless_flight right ha hp (hi.trans (by norm_num [D]))
  obtain ⟨z,hz,level,_⟩ := H.unique_turn (by simp [literal_profile]) he
  have turn := sub_eq_zero.mp level
  have Ft := H.turnPotential_eq he (by simp [literal_profile]) hz turn
  have eq : t=σ*H.path z 0 := by
    change Real.sqrt (2*turnPotential _ _ _ e.height)=_
    rw [Ft]; apply (Real.sqrt_eq_iff_eq_sq (by positivity) (H.side z hz).le).mpr
    cases right <;> simp [halfSign] <;> ring
  have hit : T.Contains t := eq ▸ reached_turn_of_check e right turnTest ha H hz turn
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have inSeed : (fromSeedBox (seedTurnBox s right)).Contains t := by
    cases right <;> exact hit
  have n : 0 < (N:ℝ) := by norm_num [N]
  have scaled : (seedTurnBox s right).Contains ((N:ℝ)*t) := by
    obtain ⟨lo,hi⟩ := inSeed
    change (((seedTurnBox s right).lo/N:ℚ):ℝ) ≤ _ at lo
    change _ ≤ (((seedTurnBox s right).hi/N:ℚ):ℝ) at hi
    push_cast at lo hi
    rw [mul_comm]
    exact ⟨(div_le_iff₀ n).mp lo,(le_div_iff₀ n).mp hi⟩
  have rr : (seedMinBox right).Contains ((N:ℝ)*g.ρ) := by
    have eq : seedMinBox right = G.seedMin.mul (.point N) := by cases right <;> rfl
    rw [eq,mul_comm]; exact g.ρ_mem.mul (Box.mem_point N)
  have mBox := (evaluate_sound ha hit .action (halfSign right) false).add (evaluate_sound ha g.ρ_mem .action (halfSign right) false).neg
  have kBox := (evaluate_sound ha g.a_mem .action (halfSign right) false).add (evaluate_sound ha g.ρ_mem .action (halfSign right) false).neg
  have fBox := costBox_sound g ha (Box.mem_point seedCut) false
  have subeq (x y : ℝ) : x + -y = x-y := (sub_eq_add_neg ..).symm
  simp only [subeq] at mBox kBox
  dsimp only
  refine ⟨hp,hi,scaled,rr,(g.ρ_mem.2.trans ((Rat.cast_le (K := ℝ)).mpr rho)).trans hit.1,?_,
    g.ρ_mem.2.trans ((Rat.cast_le (K := ℝ)).mpr rhoCut),((Rat.cast_le (K := ℝ)).mpr cutPeak).trans g.p_mem.1,
    (mBox.2.trans (Rat.cast_lt.mpr cheap).le).trans kBox.1,mBox.2.trans_lt (by exact_mod_cast small),
    ((Rat.cast_lt (K := ℝ)).mpr far).trans_le fBox.1⟩
  have dyn := pow_le_pow_left₀ t0 hit.2 2
  have num := (Rat.cast_le (K := ℝ)).mpr cut
  push_cast at num
  change t^2/2+(ε:ℝ) ≤ _
  linarith only [dyn,num]

end SparseLienard.Portrait26
