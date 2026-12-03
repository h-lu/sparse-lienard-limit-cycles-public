import SparseLienard.Portrait26.LeastAction

noncomputable section
namespace SparseLienard.Portrait26
open Set Certificate Hilbert16Target

private def branchCheck (e : Endpoint) (right : Bool) : Bool :=
  let T := endpointTurnBox e right
  let G := shapeBoxes right
  decide (0 < e.height ∧ e.height ≤ 3000000) &&
  (if e.exterior then decide (G.floorRadius.hi ≤ T.lo)
   else decide (G.seedMin.hi ≤ T.lo ∧ T.hi ≤ G.crest.lo))

private theorem height_branches : endpoints.all (fun e => branchCheck e true && branchCheck e false) = true := by
  decide +kernel

/-- Cost of the actual deficit at one of the table's endpoints, at the reached
radius in the signed interval certificate. -/
theorem endpoint_physical_cost (e : Endpoint) (mem : e ∈ endpoints) (right : Bool) {a : ℝ}
    (ha : parameterBox.Contains a) (g : Shape (halfSign right) a (shapeBoxes right)) :
    ∃ t, (endpointTurnBox e right).Contains t ∧
      |-(ε:ℝ)*Real.log (tableDeficit right a e.height/ε)-shapeCost g e.exterior t| < (actionError:ℝ) := by
  let σ : ℝ := halfSign right
  let P := profile 1 false a
  let q := profile (halfSign right) false a
  let F := turnPotential P ε σ
  let rad := fun x : ℝ => Real.sqrt (2*x)
  let t := rad (F e.height)
  let d := rad (F D)
  have chip := List.all_eq_true.mp height_branches e mem
  simp only [Bool.and_eq_true] at chip
  have check : branchCheck e right = true := by cases right; exact chip.2; exact chip.1
  simp only [branchCheck,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨pos,upper⟩,part⟩ := check
  have h0 := (Rat.cast_pos (K := ℝ)).mpr pos
  have hi : (e.height:ℝ) ≤ 3000000 := by exact_mod_cast upper
  have he : 0 < (ε:ℝ) := by norm_num [ε,C,N]
  obtain ⟨hF,dF,len,_,past⟩ := table_turn_interval right ha h0 hi
  have fd : F e.height ≤ F D := by linarith only [len,he]
  have rad_mono : Monotone rad := fun x y le => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left le (by norm_num))
  have dt : t ≤ d := rad_mono fd
  have d0 : 0 ≤ d := Real.sqrt_nonneg _
  have ds : d^2=2*(F D) := Real.sq_sqrt (by linarith only [past])
  have dR : d ≤ (R:ℝ) := (sq_le_sq₀ d0 (by norm_num [R])).mp (by linarith only [ds,dF])
  have two : 2 < d := (sq_lt_sq₀ (by norm_num) d0).mp (by linarith only [ds,past])
  obtain ⟨b,⟨H⟩⟩ := dimensionless_flight right ha h0 (hi.trans (by norm_num [D]))
  obtain ⟨s,hs,level,_⟩ := H.unique_turn (by simp [literal_profile]) he
  have turn := sub_eq_zero.mp level
  have eqF := H.turnPotential_eq he (by simp [literal_profile]) hs turn
  have eq : t=σ*H.path s 0 := by
    apply (Real.sqrt_eq_iff_eq_sq (mul_nonneg (by norm_num) hF) (H.side s hs).le).mpr
    change 2*turnPotential P ε σ e.height = _
    rw [eqF]; cases right <;> simp [halfSign] <;> ring
  have hit : (endpointTurnBox e right).Contains t := eq ▸ reached_endpoint_turn e mem right ha H hs turn
  have branch : if e.exterior then g.c ≤ t else t ∈ Icc g.ρ g.p := by
    split at part <;> rename_i flag
    · simp only [flag,↓reduceIte]
      exact (g.c_mem.2.trans (by exact_mod_cast of_decide_eq_true part)).trans hit.1
    · simp only [Bool.not_eq_true] at flag
      simp only [flag,Bool.false_eq_true,↓reduceIte]
      obtain ⟨a,b⟩ := of_decide_eq_true part
      exact ⟨(g.ρ_mem.2.trans (by exact_mod_cast a)).trans hit.1,
        (hit.2.trans (by exact_mod_cast b)).trans g.p_mem.1⟩
  let I := inwardAction q.eval (outerSlope right a)
  have costs := least_shape_cost right ha g e.exterior branch dt (g.ordered.2.2.2.2.le.trans two.le) dR
  obtain ⟨m,hm,least,error⟩ := table_physical_log_error right ha h0 hi
  have eval (u : ℝ) : tableAction right a u = I (rad u) := by
    have same : (fun x => P.eval (σ*x))=q.eval := funext (fun x => (outer_profile_eval right a x).symm)
    exact congrArg (fun f => inwardAction f (outerSlope right a) (rad u)) same
  have attained := costs.2 (show I (rad m) ∈ I '' Icc t d from
    ⟨rad m,⟨rad_mono hm.1,rad_mono hm.2⟩,rfl⟩)
  obtain ⟨x,hx,val⟩ := costs.1
  have x0 := (Real.sqrt_nonneg _).trans hx.1
  have ts : t^2=2*F e.height := Real.sq_sqrt (by linarith only [hF])
  have hm' : x^2/2 ∈ Icc (F e.height) (F D) := ⟨by linarith only [pow_le_pow_left₀ (Real.sqrt_nonneg _) hx.1 2,ts],
    by linarith only [pow_le_pow_left₀ x0 hx.2 2,ds]⟩
  have inverse : rad (x^2/2)=x := by
    dsimp only [rad]; rw [show (2:ℝ)*(x^2/2)=x^2 by ring,Real.sqrt_sq x0]
  have cmp := least _ hm'
  rw [eval (x^2/2),inverse] at cmp
  change I x=shapeCost g e.exterior t at val
  rw [val] at cmp
  have id := le_antisymm cmp ((eval m).symm ▸ attained)
  exact ⟨t,hit,by rwa [id] at error⟩

/-- Conversion of ordinates from the dimensionless action table to the seed
field, including the clock and restoring-force coefficient. -/
theorem seed_flight_of_table {a σ h b : ℝ} (H : HalfFlight (field (profile 1 false a) ε) σ h b) :
    Nonempty (HalfFlight (seedField a) σ ((N:ℝ)^14*h) ((N:ℝ)^14*b)) := by
  have hn : 0 < (N:ℝ) := by norm_num [N]
  have id : rescaled (profile 1 false a) N ((N:ℝ)^14)=profile 1 true a := by
    apply Polynomial.funext; intro x; rw [eval_rescaled,seed_profile]
  have strength : (ε:ℝ)*(((N:ℝ)^14)/N)^2=1/(C:ℝ)^2 := by norm_num [ε,C,N]
  have G := H.rescale hn (pow_pos hn 14)
  simpa only [seedField,id,strength] using Nonempty.intro G

theorem table_deficit_in_seed (right : Bool) {a h : ℝ} (ha : parameterBox.Contains a) (h0 : 0 < h) (hi : h ≤ (D:ℝ)) :
    seedDeficit a (halfSign right) ((N:ℝ)^14*h)=(N:ℝ)^28*tableDeficit right a h := by
  let Y := field (profile 1 false a) ε
  let σ : ℝ := halfSign right
  have hit {x : ℝ} (pos : 0 < x) (cap : x ≤ (D:ℝ)) :
      lowerHit (seedField a) σ ((N:ℝ)^14*x)=(N:ℝ)^14*lowerHit Y σ x := by
    obtain ⟨b,⟨H⟩⟩ := dimensionless_flight right ha pos cap
    rw [lowerHit_eq H]; exact lowerHit_eq (seed_flight_of_table H).some
  have eq : ((D*N^14:ℚ):ℝ)=(N:ℝ)^14*D := by push_cast; ring
  change ((lowerHit (seedField a) σ _ )^2-(lowerHit (seedField a) σ _)^2)/2 = _
  rw [eq,hit (by norm_num [D] : 0 < (D:ℝ)) le_rfl,hit h0 hi]
  change _ = (N:ℝ)^28*(((lowerHit Y σ D)^2-(lowerHit Y σ h)^2)/2)
  ring

end SparseLienard.Portrait26
