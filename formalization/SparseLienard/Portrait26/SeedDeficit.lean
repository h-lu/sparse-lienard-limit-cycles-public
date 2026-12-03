import SparseLienard.Portrait26.SeedAction

noncomputable section
namespace SparseLienard.Portrait26
open Set Certificate

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 2000 in
/-- The physical finite log deficit at each of the three seed launches.
The common normalization inside the logarithm is the outer ε. -/
theorem seed_endpoint_physical_cost (s : SeedTest) (mem : s ∈ seedTests) (right : Bool) {a : ℝ}
    (ha : parameterBox.Contains a) (g : Shape (halfSign right) a (shapeBoxes right)) :
    let t := seedTurnRadius s right a
    let cost := -(ε:ℝ)*Real.log (tableDeficit right a (seedEndpoint s).height/ε)
    let A := quantity .action (halfSign right) true a
    |(N:ℝ)^26*cost-(A ((N:ℝ)*t)-A ((N:ℝ)*g.ρ))| < 4 := by
  let P := profile 1 false a
  let σ : ℝ := halfSign right
  let h : ℝ := (seedEndpoint s).height
  let F := turnPotential P ε σ
  let rad := fun x : ℝ => Real.sqrt (2*x)
  let t := seedTurnRadius s right a
  let d := rad (F D)
  let cut : ℝ := seedCut
  let Act := tableAction right a
  let q := profile (halfSign right) false a
  let I := inwardAction q.eval (outerSlope right a)
  let A := quantity .action (halfSign right) false a
  let m := A t-A g.ρ
  let G := Icc (F h) (F D)
  let L : ℝ := 4358*10^7
  let D₁ : ℝ := smallError
  let D₂ : ℝ := (1/2^880)*R*L
  have eps : 0 < (ε:ℝ) := by norm_num [ε,C,N]
  have cut0 : 0 < cut := by norm_num [cut,seedCut]
  have ⟨hp,high,_,_,ρt,extension,ρcut,cutp,costK,cheap,far⟩ := seed_turn_geometry s mem right ha g
  have ⟨hF,dF,long,short,past⟩ := table_turn_interval right ha hp high
  have hd : h < (D:ℝ) := high.trans_lt (by norm_num [D])
  have flights (x : ℝ) (hx : x ∈ Icc h (D:ℝ)) : Nonempty (HalfFlight (field P ε) σ x (lowerHit (field P ε) σ x)) := by
    obtain ⟨b,⟨H⟩⟩ := dimensionless_flight right ha (hp.trans_le hx.1) hx.2
    rw [lowerHit_eq H]; exact ⟨H⟩
  obtain ⟨ord,J,cont,phys,identity⟩ := squared_deficit_integral eps (by cases right <;> norm_num [σ,halfSign] : σ ≠ 0)
    (by simp [P,literal_profile] : P.eval 0=0) hd flights
  have mono : Monotone rad := fun x y xy => Real.sqrt_le_sqrt (by linarith)
  have r0 (x : ℝ) : 0 ≤ rad x := Real.sqrt_nonneg _
  have sqr {x : ℝ} (pos : 0 ≤ x) : (rad x)^2=2*x := Real.sq_sqrt (by positivity)
  have cap : d ≤ (R:ℝ) := (sq_le_sq₀ (r0 _) (by norm_num [R])).mp
    (by linarith only [sqr (x := F D) (by linarith only [past]),dF])
  have two : 2 < d := (sq_lt_sq₀ (by norm_num) (r0 _)).mp
    (by linarith only [sqr (x := F D) (by linarith only [past]),past])
  have cd : g.c ≤ d := g.ordered.2.2.2.2.le.trans two.le
  have cutd : cut ≤ d := (show cut ≤ 2 by norm_num [cut,seedCut]).trans two.le
  change t^2/2+(ε:ℝ) ≤ cut^2/2 at extension
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have tcut : t ≤ cut := (sq_le_sq₀ t0 cut0.le).mp (by linarith only [extension,eps])
  have eval (x : ℝ) : Act x=I (rad x) := by
    have same : (fun x => P.eval (σ*x))=q.eval := funext (fun x => (outer_profile_eval right a x).symm)
    exact congrArg (fun f => inwardAction f (outerSlope right a) (rad x)) same
  have least := least_shape_cost right ha g false (t := t) ⟨ρt,tcut.trans cutp⟩ (mono ord.le) cd cap
  have startCost : shapeCost g false t=m := min_eq_left costK
  rw [startCost] at least
  have tail := least_shape_cost right ha g false (t := cut) ⟨ρcut,cutp⟩ cutd cd cap
  have atStart : Act (F h)=m := by
    have geom := shape_geometry right ha g
    have base := inwardAction_at_minimum q (outerSlope right a) g.ordered.1.le geom.1
    have gain := gain_on_rise right a g.ordered.1 ρt (geom.2.1.mono (Icc_subset_Icc_right (tcut.trans cutp)))
    change I t-I g.ρ=m at gain
    change I g.ρ=0 at base
    rw [eval]; change I t=m; simpa only [base,sub_zero] using gain
  have bounds (v : ℝ) (hv : v ∈ G) : |(ε:ℝ)*J v-Act v| ≤ D₂ ∧
      (rad v ≤ cut → |(ε:ℝ)*J v-Act v| ≤ D₁) := by
    obtain ⟨x,hx,H,z,hz,turn,tval,rate⟩ := phys v hv
    have eq : rad v=σ*H.path z 0 := by
      apply (Real.sqrt_eq_iff_eq_sq (mul_nonneg (by norm_num) (hF.trans hv.1)) (H.side z hz).le).mpr
      rw [← tval]; cases right <;> simp [σ,halfSign] <;> ring
    have unfolding : Act v = inwardAction (fun u => P.eval (σ*u)) (outerSlope right a) (σ*H.path z 0) :=
      congrArg (inwardAction (fun u => P.eval (σ*u)) (outerSlope right a)) eq
    rw [unfolding,rate]
    exact ⟨table_inward_action_error right ha H hx.2 hz turn,
      fun small => seed_cut_physical_error right ha H hz turn (eq ▸ small)⟩
  have lower (v : ℝ) (hv : v ∈ G) : m-D₁ ≤ (ε:ℝ)*J v := by
    by_cases near : rad v ≤ cut
    · have minimal := least.2 (show I (rad v) ∈ I '' Icc t d from ⟨rad v,⟨mono hv.1,mono hv.2⟩,rfl⟩)
      rw [← eval] at minimal
      linarith only [minimal,(abs_le.mp ((bounds v hv).2 near)).1]
    · have after := tail.2 (show I (rad v) ∈ I '' Icc cut d from ⟨rad v,⟨le_of_not_ge near,mono hv.2⟩,rfl⟩)
      rw [← eval] at after
      have bound : D₂ < (farAction:ℝ)/2 := by
        have cert : (1/2^880)*R*(4358*10^7) < farAction/2 := by decide +kernel
        have cast := (Rat.cast_lt (K := ℝ)).mpr cert
        push_cast at cast
        exact cast
      have nonneg : 0 ≤ D₁ := Rat.cast_nonneg.mpr (by decide +kernel : 0 ≤ smallError)
      change m < _ at cheap
      linarith only [cheap,far,after,(abs_le.mp (bounds v hv).1).1,bound,nonneg]
  have sub : G ⊆ Icc 0 ((R:ℝ)^2/2) := Icc_subset_Icc hF dF
  have lip := (tableAction_lipschitz right ha).mono sub
  have upper (v : ℝ) (hv : v ∈ G) (distance : |v-F h| ≤ (ε:ℝ)) : (ε:ℝ)*J v ≤ m+D₁+2*L^2*(ε:ℝ) := by
    have small : rad v ≤ cut := by
      apply (sq_le_sq₀ (r0 _) cut0.le).mp
      have ts : t^2=2*F h := sqr hF
      linarith only [sqr (hF.trans hv.1),ts,extension,(abs_le.mp distance).2]
    have bd := lip.dist_le_mul v hv (F h) (left_mem_Icc.mpr ord.le)
    simp only [Real.dist_eq,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat] at bd
    change |Act v-Act (F h)| ≤ (2*L^2)*|v-F h| at bd
    have le := (le_abs_self _).trans (bd.trans (mul_le_mul_of_nonneg_left distance (by positivity)))
    rw [atStart] at le
    linarith only [le,(abs_le.mp ((bounds v hv).2 small)).2]
  have estimate := finite_laplace_sandwich eps long short (left_mem_Icc.mpr ord.le)
    (by positivity : 0 ≤ 2*L^2) cont lower upper
  have defEq : tableDeficit right a h/ε = ∫ u in F h..F D, Real.exp (-J u) := by
    change ((_)^2-(_)^2)/2/(ε:ℝ) = _
    rw [identity,mul_div_cancel_left₀ _ eps.ne']
  rw [← defEq] at estimate
  have scale := seed_action_scaling (halfSign right) a g.ordered.1 ρt
  have positive : 0 ≤ (N:ℝ)^26 := by norm_num [N]
  change |(N:ℝ)^26*(-(ε:ℝ)*Real.log (tableDeficit right a h/ε))-(quantity .action (halfSign right) true a ((N:ℝ)*t)-quantity .action (halfSign right) true a ((N:ℝ)*g.ρ))| < 4
  rw [scale,← mul_sub,abs_mul,abs_of_nonneg positive]
  exact (mul_le_mul_of_nonneg_left estimate positive).trans_lt seed_local_log_budget

end SparseLienard.Portrait26
