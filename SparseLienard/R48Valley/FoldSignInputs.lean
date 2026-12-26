module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.PreparedSignLists
public import SparseLienard.PreparedFoldBox
public import SparseLienard.OrientedIncomingShift

public section

/-! The coefficient bracket and the translated incoming tests belong to the
same balanced primitive. The deep incoming test can be taken below all the
finite ordinates. These are inputs to the terminal-fold matching. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set Polynomial
open scoped Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 600000

theorem iterated_oriented_fold_inputs : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    ∃ (E Q : ℝ[X]) (H : Fin (j.val+6*L+1) → ℝ) (D : Fin (j.val+4*L+1) → ℝ),
      DepthStage n j L E Q ∧ StrictMono H ∧ (∀ i, 0<H i) ∧ StrictMono D ∧ (∀ i, 0<D i) ∧
      ∀ b : ℝ, 0<b → ∀ᶠ T : ℝ in atTop,
        let m := 129*n
        let F := preparedPolynomial E Q m T b
        let lam := preparedBalance E Q m T b
        let W := F lam
        let y := fun i => T^(2*m)*H i
        let z := fun i => -(T^(2*m)*D i)
        lam<0 ∧ W.support=(preparedDegrees n j L).toFinset ∧ ordinaryLimit W 1 1=ordinaryLimit W 1 (-1) ∧
        OrdinaryWindowRealization W m (fun i : Fin (j.val+6*L) => y i.castSucc) (fun i => y i.succ) ∧
        OrdinaryCoefficientBracket F lam y (fun i => (-1:ℝ)^i.val) ∧
        OrdinaryFoldBox F (blockDegree n L) lam y (fun i => (-1:ℝ)^i.val)
          (Icc (y 0) (y (Fin.last (j.val+6*L)))) ∧
        ∀ ω : ℝ, ω=1 ∨ ω= -1 → ∀ᶠ t : ℝ in 𝓝[>] 0,
          (∀ i, ShiftedIncomingHits W (y i) (ω*t) ((-1:ℝ)^i.val)) ∧
          (∀ i, ShiftedIncomingHits W (z i) (ω*t) ((-1:ℝ)^i.val)) ∧
          ∀ᶠ h : ℝ in atBot, OrientedDeepIncomingTest W h t ω := by
  filter_upwards [iterated_balanced_sign_lists] with n all
  intro on j L hl
  obtain ⟨E,Q,H,D,stage,hm,hp,_,dm,dp,_,each⟩ := all on j L hl
  refine ⟨E,Q,H,D,stage,hm,hp,dm,dp,fun b bp => ?_⟩
  filter_upwards [each b bp,eventually_gt_atTop (0:ℝ)] with T data tp
  let m := 129*n
  let lam := preparedBalance E Q m T b
  let y := fun i => T^(2*m)*H i
  let z := fun i => -(T^(2*m)*D i)
  let P := stage.profile
  obtain ⟨neg,supp,_,bal,pos,depth,windows⟩ := data
  have bracket := P.ordinary_interval tp bp neg bal y _ _ (fun i => mul_pos (pow_pos tp _) (hp i)) pos
  obtain ⟨dvd,tails⟩ := prepared_side_tails P.seed_min P.even_low P.odd_low P.coefficient P.positive
    P.degree P.even_eval P.odd_eval tp b lam
  have hm : 2 ≤ m := P.seed_min
  have exp : 2<((2*m : ℕ):ℝ) := by exact_mod_cast (show 2<2*m by omega)
  have high := finite_incoming_shifts dvd exp tails y _ (fun i => (pos i).incoming)
  have low := finite_incoming_shifts dvd exp tails z _ depth
  have degree : E.natDegree=blockDegree n L := by
    rw [stage.even_degree]; dsimp [e,blockDegree]; omega
  have fold := P.ordinary_fold_box (by dsimp [blockDegree]; omega : 3≤blockDegree n L)
    (show Even (blockDegree n L) from ⟨129*(n+3*L),by dsimp [blockDegree]; omega⟩) degree tp bp y _
    (Icc (y 0) (y (Fin.last (j.val+6*L)))) isCompact_Icc
    (fun _ loc => (mul_pos (pow_pos tp _) (hp 0)).trans_le loc.1) bracket
  refine ⟨neg,supp,bal,windows,bracket,fold,?_⟩
  intro ω orientation
  have scale : Tendsto (fun t : ℝ => ω*t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using
      ((tendsto_const_nhds (x := ω)).mul (tendsto_id (x := 𝓝 (0:ℝ)))).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0) (a := 0))
  filter_upwards [scale.eventually high.1,scale.eventually low.1,self_mem_nhdsWithin] with t pos neg tp'
  exact ⟨pos,neg,oriented_deep_incoming dvd exp tails orientation tp'⟩

theorem iterated_fold_sign_inputs : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    ∃ (E Q : ℝ[X]) (H : Fin (j.val+6*L+1) → ℝ) (D : Fin (j.val+4*L+1) → ℝ),
      DepthStage n j L E Q ∧ StrictMono H ∧ (∀ i, 0<H i) ∧ StrictMono D ∧ (∀ i, 0<D i) ∧
      ∀ b : ℝ, 0<b → ∀ᶠ T : ℝ in atTop,
        let m := 129*n
        let F := preparedPolynomial E Q m T b
        let lam := preparedBalance E Q m T b
        let W := F lam
        let y := fun i => T^(2*m)*H i
        let z := fun i => -(T^(2*m)*D i)
        lam<0 ∧ W.support=(preparedDegrees n j L).toFinset ∧ ordinaryLimit W 1 1=ordinaryLimit W 1 (-1) ∧
        OrdinaryWindowRealization W m (fun i : Fin (j.val+6*L) => y i.castSucc) (fun i => y i.succ) ∧
        OrdinaryCoefficientBracket F lam y (fun i => (-1:ℝ)^i.val) ∧
        OrdinaryFoldBox F (blockDegree n L) lam y (fun i => (-1:ℝ)^i.val)
          (Icc (y 0) (y (Fin.last (j.val+6*L)))) ∧
        ∀ᶠ s : ℝ in 𝓝[>] 0,
          (∀ i, ShiftedIncomingHits W (y i) s ((-1:ℝ)^i.val)) ∧
          (∀ i, ShiftedIncomingHits W (z i) s ((-1:ℝ)^i.val)) ∧
          ∀ᶠ h : ℝ in atBot, DeepIncomingTest W h s := by
  filter_upwards [iterated_oriented_fold_inputs] with n all
  intro on j L hl
  obtain ⟨E,Q,H,D,stage,hm,hp,dm,dp,each⟩ := all on j L hl
  refine ⟨E,Q,H,D,stage,hm,hp,dm,dp,fun b bp => ?_⟩
  filter_upwards [each b bp] with T data
  obtain ⟨neg,supp,bal,win,interval,fold,both⟩ := data
  exact ⟨neg,supp,bal,win,interval,fold,by simpa only [OrientedDeepIncomingTest,DeepIncomingTest,one_mul] using both 1 (.inl rfl)⟩

end SparseLienard.R48Valley
