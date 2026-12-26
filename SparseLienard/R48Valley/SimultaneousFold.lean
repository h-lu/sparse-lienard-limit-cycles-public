module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.OuterFaces
public import SparseLienard.ContinuousFoldResidual

@[expose] public section

/-! An actual common zero of M1, M2 and M3 on a single terminal extension.
The earlier descending turns have ordinates zero and the prescribed shift.
The ordinary windows persist on this same polynomial. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial R48Fold
open scoped Topology ContDiff
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
attribute [local irreducible] field lowerHit turnPotential markedLaunch normalized foldEpsilon literal
  selectedLog referenceResidual calibratedControls ascentValue deficit

/-- Exact matches, with the moving turns on a common exterior interval
and a positive separation from both reference turns in scaled potential. -/
def MatchedOuter {ι : Type*} (P : ℝ[X]) (d m : ℕ) (lam : ℝ) (y sign : ι → ℝ) (K : Set ℝ) : Prop :=
  ∃ lo hi : ℝ, lo<lam ∧ lam<hi ∧ hi<0 ∧ ∀ H s r l a b : ℝ, 0<H → 0<r → 0<l → l<a → a<b → b≤1 →
    ∃ z₀>1, crest d P.leadingCoeff z₀=0 ∧ ∃ δ>0, ∃ l₂ r₂ : ℝ, 1<l₂ ∧ l₂<r₂ ∧ ∀ᶠ R : ℝ in atTop,
      ∃ q∈Ioo lo hi, ∃ u∈Ioo (-r) r, ∃ v∈Ioo (-r) r,
        let w := calibratedControls P d z₀ q u v
        let W := literal P d m R w
        let F := normalized P d m R w
        let ε := foldEpsilon d R
        (∀ i, SignedOrdinaryHits W (y i) (sign i)) ∧ TwoSidedFlightDomain W K ∧
        ∃ (A : AscendingMark W 1 (R*a) (R*l) (R*b)) (B : OuterPair F ε H (s/R^d)),
          B.RegularOn l₂ r₂ ∧ δ<turnPotential F ε 1 B.plus.reference-turnPotential F ε 1 B.plus.upper ∧
          δ<turnPotential F ε (-1) B.minus.reference-turnPotential F ε (-1) B.minus.upper ∧
          ascentResidual A=0 ∧ B.plus.reference=B.minus.reference ∧ deficit B.plus=deficit B.minus ∧ B.plus.upper=B.minus.upper

private theorem equal_upper_data {F ε H k l r R} (B : OuterPair F ε H k) (D : B.RegularOn l r)
    (ep : 0<ε) (rp : 0<R) (m2 : referenceResidual F ε R H=0) (m3 : selectedLog F ε R H l r k=0) :
    B.plus.reference=B.minus.reference ∧ deficit B.plus=deficit B.minus ∧ B.plus.upper=B.minus.upper := by
  rw [B.referenceResidual_eq] at m2
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp m2).resolve_right (by norm_num))).resolve_right rp.ne')
  rw [B.selectedLog_eq D] at m3
  change (-ε*R/2)*Real.log (deficit B.plus/deficit B.minus)=0 at m3
  have zero := (mul_eq_zero.mp m3).resolve_left (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ep.ne') rp.ne') (by norm_num))
  have pos := div_pos (deficit_pos B.plus) (deficit_pos B.minus)
  have one : deficit B.plus/deficit B.minus=1 := by
    have x := congrArg Real.exp zero
    rwa [Real.exp_log pos,Real.exp_zero] at x
  have gaps := (div_eq_one_iff_eq (deficit_pos B.minus).ne').mp one
  refine ⟨eq,gaps,(sq_eq_sq₀ B.plus.flight.upper_pos.le B.minus.flight.upper_pos.le).mp ?_⟩
  unfold deficit at gaps
  rw [eq] at gaps; linarith only [gaps]

theorem PhysicalFoldFaces.simultaneous {ι : Type*} {P : ℝ[X]} {d m : ℕ} {lam : ℝ} {y sign : ι → ℝ} {K : Set ℝ}
    (faces : PhysicalFoldFaces P d m lam y sign K) (dvd : X^2∣P) (hd : 2≤d) (mm : 2 ≤ m) :
    MatchedOuter P d m lam y sign K := by
  obtain ⟨lo,hi,low,high,negative,all⟩ := faces
  refine ⟨lo,hi,low,high,negative,?_⟩
  intro H s r l a b hp rp lp la ab b1
  obtain ⟨z₀,zp,root,δ,dp,l₂,r₂,lpos,lr,box⟩ := all H s r l a b hp rp lp la ab b1
  refine ⟨z₀,zp,root,δ,dp,l₂,r₂,lpos,lr,?_⟩
  filter_upwards [box,eventually_gt_atTop (0:ℝ)] with R data large
  let D := rectangle (lo,-r,-r) (hi,r,r)
  let w := fun t : Triple => calibratedControls P d z₀ t.1 t.2.1 t.2.2
  let W := fun t => literal P d m R (w t)
  let F := fun t => normalized P d m R (w t)
  let ε := foldEpsilon d R
  let f := fun t : Triple => physicalResidual (W t) (F t) ε R H (R*a) l₂ r₂ (s/R^d)
  have eps : 0<ε := by dsimp [ε]; unfold foldEpsilon; positivity
  have smooth : ContDiff ℝ ∞ w := by unfold w calibratedControls; fun_prop
  have into : ContDiff ℝ ∞ (fun z : Triple × ℝ => (w z.1,z.2)) := (smooth.comp contDiff_fst).prodMk contDiff_snd
  have cont : ContinuousOn f D := by
    apply continuous_physical_residual (W := W) (F := F) (l₁ := R*l) (r₁ := R*b)
      ((literal_smooth P d m R).comp into) ((normalized_smooth P d m R).comp into)
      (fun t => ((double_zero_iff _).mp (literal_double_zero dvd hd mm R (w t))).1)
      (fun t => ((double_zero_iff _).mp (normalized_double_zero dvd hd mm R (w t))).1) eps
    intro t ht
    obtain ⟨_,_,A,B,reg,_⟩ := data.1 t.1 ht.1 t.2.1 ht.2.1 t.2.2 ht.2.2
    exact ⟨A,B,reg⟩
  have controls {t : Triple} (ht : t∈D) : |(f t).2.1-t.2.1|<r/2 ∧ |(f t).2.2-t.2.2|<r/2 := by
    obtain ⟨_,_,_,B,reg,_,_,ref,log⟩ := data.1 t.1 ht.1 t.2.1 ht.2.1 t.2.2 ht.2.2
    change |referenceResidual (F t) ε R H-t.2.1|<r/2 ∧ |selectedLog (F t) ε R H l₂ r₂ (s/R^d)-t.2.2|<r/2
    rw [B.referenceResidual_eq R,B.selectedLog_eq reg R]
    exact ⟨ref,log⟩
  have left (t : Triple) (ht : t∈D) (atLo : t.1=lo) : (f t).1<0 := by
    obtain ⟨A,_,neg,_⟩ := data.2 t.2.1 ht.2.1 t.2.2 ht.2.2
    change ascentValue (literal P d m R (calibratedControls P d z₀ t.1 t.2.1 t.2.2)) (R*a)<0
    rw [atLo,ascentValue_eq A]; exact neg
  have right (t : Triple) (ht : t∈D) (atHi : t.1=hi) : 0<(f t).1 := by
    obtain ⟨_,A,_,pos⟩ := data.2 t.2.1 ht.2.1 t.2.2 ht.2.2
    change 0<ascentValue (literal P d m R (calibratedControls P d z₀ t.1 t.2.1 t.2.2)) (R*a)
    rw [atHi,ascentValue_eq A]; exact pos
  have yl (t : Triple) (ht : t∈D) (eq : t.2.1= -r) : (f t).2.1<0 := by linarith only [(abs_lt.mp (controls ht).1).2,eq,rp]
  have yr (t : Triple) (ht : t∈D) (eq : t.2.1=r) : 0<(f t).2.1 := by linarith only [(abs_lt.mp (controls ht).1).1,eq,rp]
  have zl (t : Triple) (ht : t∈D) (eq : t.2.2= -r) : (f t).2.2<0 := by linarith only [(abs_lt.mp (controls ht).2).2,eq,rp]
  have zr (t : Triple) (ht : t∈D) (eq : t.2.2=r) : 0<(f t).2.2 := by linarith only [(abs_lt.mp (controls ht).2).1,eq,rp]
  obtain ⟨t,ht,hit⟩ := three_matches f (lo := (lo,-r,-r)) (hi := (hi,r,r))
    ⟨low.trans high,by linarith,by linarith⟩ cont left right yl yr zl zr
  have e₁ := congrArg Prod.fst hit
  have e₂ := congrArg (fun x : Triple => x.2.1) hit
  have e₃ := congrArg (fun x : Triple => x.2.2) hit
  change (f t).1=0 at e₁
  change (f t).2.1=0 at e₂
  change (f t).2.2=0 at e₃
  have inner {u v x y : ℝ} (inBox : x∈Icc u v) (eq : y=0) (low : x=u → y<0) (high : x=v → 0<y) :
      x∈Ioo u v := ⟨lt_of_le_of_ne inBox.1 (fun same => (low same.symm).ne eq),
        lt_of_le_of_ne inBox.2 (fun same => (high same).ne' eq)⟩
  obtain ⟨retain,domain,⟨A⟩,B,reg,d₁,d₂,_⟩ := data.1 t.1 ht.1 t.2.1 ht.2.1 t.2.2 ht.2.2
  have pairs := equal_upper_data B reg eps large e₂ e₃
  have close : ascentResidual A=0 := (ascentValue_eq A).symm.trans e₁
  exact ⟨t.1,inner ht.1 e₁ (left t ht) (right t ht),t.2.1,inner ht.2.1 e₂ (yl t ht) (yr t ht),
    t.2.2,inner ht.2.2 e₃ (zl t ht) (zr t ht),retain,domain,A,B,reg,d₁,d₂,close,pairs⟩

namespace R48Valley

/-- The complete pre-fold input and the actual three matches come from
the same preparation, including both finite shifted incoming sign lists. -/
theorem iterated_oriented_calibrated_inputs : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    ∃ (E Q : ℝ[X]) (H : Fin (j.val+6*L+1) → ℝ) (D : Fin (j.val+4*L+1) → ℝ),
      DepthStage n j L E Q ∧ StrictMono H ∧ (∀ i, 0<H i) ∧ StrictMono D ∧ (∀ i, 0<D i) ∧
      ∀ b : ℝ, 0<b → ∀ᶠ T : ℝ in atTop,
        let m := 129*n
        let F := preparedPolynomial E Q m T b
        let lam := preparedBalance E Q m T b
        let y := fun i => T^(2*m)*H i
        let z := fun i => -(T^(2*m)*D i)
        (F lam).support=(preparedDegrees n j L).toFinset ∧ ordinaryLimit (F lam) 1 1=ordinaryLimit (F lam) 1 (-1) ∧
        OrdinaryWindowRealization (F lam) m (fun i : Fin (j.val+6*L) => y i.castSucc) (fun i => y i.succ) ∧
        MatchedOuter (F 0) (blockDegree n L) m lam y (fun i => (-1:ℝ)^i.val)
          (Icc (y 0) (y (Fin.last (j.val+6*L)))) ∧
        ∀ orient : ℝ, orient=1 ∨ orient= -1 → ∀ᶠ t : ℝ in 𝓝[>] 0, (∀ i, ShiftedIncomingHits (F lam) (y i) (orient*t) ((-1:ℝ)^i.val)) ∧
          (∀ i, ShiftedIncomingHits (F lam) (z i) (orient*t) ((-1:ℝ)^i.val)) ∧ ∀ᶠ h : ℝ in atBot, OrientedDeepIncomingTest (F lam) h t orient := by
  filter_upwards [iterated_oriented_fold_inputs] with n each
  intro odd j L hl
  obtain ⟨E,Q,H,D,stage,hm,hp,dm,dp,all⟩ := each odd j L hl
  refine ⟨E,Q,H,D,stage,hm,hp,dm,dp,?_⟩
  intro b bp
  filter_upwards [all b bp,eventually_gt_atTop (0:ℝ)] with T data tp
  let S := stage.profile
  have dvd := (prepared_all_flights S.seed_min S.even_low S.odd_low S.coefficient S.positive S.degree
    S.even_eval S.odd_eval tp b 0).1
  have degree : E.natDegree=blockDegree n L := by rw [stage.even_degree]; dsimp [e,blockDegree]; omega
  have even : Even (blockDegree n L) := ⟨129*(n+3*L),by dsimp [blockDegree]; omega⟩
  obtain ⟨_,sp,bal,ordinary,_,fold,incoming⟩ := data
  exact ⟨sp,bal,ordinary,(S.physical_fold_faces degree even tp bp fold).simultaneous dvd
    (by dsimp [blockDegree]; omega) S.seed_min,incoming⟩

theorem iterated_calibrated_sign_inputs : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    ∃ (E Q : ℝ[X]) (H : Fin (j.val+6*L+1) → ℝ) (D : Fin (j.val+4*L+1) → ℝ),
      DepthStage n j L E Q ∧ StrictMono H ∧ (∀ i, 0<H i) ∧ StrictMono D ∧ (∀ i, 0<D i) ∧
      ∀ b : ℝ, 0<b → ∀ᶠ T : ℝ in atTop,
        let m := 129*n
        let F := preparedPolynomial E Q m T b
        let lam := preparedBalance E Q m T b
        let y := fun i => T^(2*m)*H i
        let z := fun i => -(T^(2*m)*D i)
        (F lam).support=(preparedDegrees n j L).toFinset ∧ ordinaryLimit (F lam) 1 1=ordinaryLimit (F lam) 1 (-1) ∧
        OrdinaryWindowRealization (F lam) m (fun i : Fin (j.val+6*L) => y i.castSucc) (fun i => y i.succ) ∧
        MatchedOuter (F 0) (blockDegree n L) m lam y (fun i => (-1:ℝ)^i.val)
          (Icc (y 0) (y (Fin.last (j.val+6*L)))) ∧
        ∀ᶠ s : ℝ in 𝓝[>] 0, (∀ i, ShiftedIncomingHits (F lam) (y i) s ((-1:ℝ)^i.val)) ∧
          (∀ i, ShiftedIncomingHits (F lam) (z i) s ((-1:ℝ)^i.val)) ∧ ∀ᶠ h : ℝ in atBot, DeepIncomingTest (F lam) h s := by
  filter_upwards [iterated_oriented_calibrated_inputs] with n all
  intro on j L hl
  obtain ⟨E,Q,H,D,stage,hm,hp,dm,dp,each⟩ := all on j L hl
  refine ⟨E,Q,H,D,stage,hm,hp,dm,dp,fun b bp => ?_⟩
  filter_upwards [each b bp] with T data
  obtain ⟨support,bal,win,fold,both⟩ := data
  exact ⟨support,bal,win,fold,by simpa only [OrientedDeepIncomingTest,DeepIncomingTest,one_mul] using both 1 (.inl rfl)⟩

theorem iterated_three_matches : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    ∃ (E Q : ℝ[X]) (H : Fin (j.val+6*L+1) → ℝ), DepthStage n j L E Q ∧ StrictMono H ∧
      ∀ b : ℝ, 0<b → ∀ᶠ T : ℝ in atTop,
        let m := 129*n
        let F := preparedPolynomial E Q m T b
        let lam := preparedBalance E Q m T b
        let y := fun i => T^(2*m)*H i
        (F lam).support=(preparedDegrees n j L).toFinset ∧ ordinaryLimit (F lam) 1 1=ordinaryLimit (F lam) 1 (-1) ∧
        MatchedOuter (F 0) (blockDegree n L) m lam y (fun i => (-1:ℝ)^i.val)
          (Icc (y 0) (y (Fin.last (j.val+6*L)))) := by
  filter_upwards [iterated_outer_faces] with n each
  intro odd j L hl
  obtain ⟨E,Q,H,stage,mono,all⟩ := each odd j L hl
  refine ⟨E,Q,H,stage,mono,?_⟩
  intro b bp
  filter_upwards [all b bp,eventually_gt_atTop (0:ℝ)] with T data tp
  let S := stage.profile
  have dvd := (prepared_all_flights S.seed_min S.even_low S.odd_low S.coefficient S.positive S.degree
    S.even_eval S.odd_eval tp b 0).1
  exact ⟨data.1,data.2.1,data.2.2.simultaneous dvd (by dsimp [blockDegree]; omega) S.seed_min⟩

end R48Valley
end SparseLienard
