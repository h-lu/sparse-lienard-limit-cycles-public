module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.MatchedSupport

public section

/-! Positive and negative incoming heights of the full valley prefix,
realized as finite signed half-returns, including a prescribed sufficiently deep test, at a single terminal coefficient. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial R48Fold
open scoped Topology
set_option maxHeartbeats 850000

/-- Both lists share the same strictly ordered launch map. The coefficient
also has the old ordinary windows, both isolated exterior marks, and the
full exact support of (4.1). For each positive shift a sufficiently deep
prescribed ordinate can be included before the terminal scale is chosen. -/
theorem iterated_oriented_height_tests : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    ∃ (E Q : ℝ[X]) (h : Fin (j.val+6*L+1) → ℝ) (D : Fin (j.val+4*L+1) → ℝ),
      DepthStage n j L E Q ∧ StrictMono h ∧ (∀ i, 0<h i) ∧ StrictMono D ∧ (∀ i, 0<D i) ∧
      ∀ b : ℝ, 0<b → ∀ᶠ T : ℝ in atTop,
        let m := 129*n
        let d := blockDegree n L
        let P := preparedPolynomial E Q m T b 0
        let y := fun i => T^(2*m)*h i
        let z := fun i => -(T^(2*m)*D i)
        let heights := Sum.elim y z
        let signs := Sum.elim (fun i : Fin (j.val+6*L+1) => (-1:ℝ)^i.val)
          (fun i : Fin (j.val+4*L+1) => (-1:ℝ)^i.val)
        ∃ A≥(0:ℝ), (∀ i, |heights i|≤A) ∧ ∀ ω : ℝ, ω=1 ∨ ω= -1 → ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ u : ℝ in atBot,
          u<z (Fin.last _) ∧ ∀ H l a v η : ℝ,
          0<H → 0<l → l<a → a<v → v≤1 → 0<η → ∀ᶠ R : ℝ in atTop, ∃ w : Controls, w.1<0 ∧
            let W := literal P d m R w
            W.support=(allDegrees n j L).toFinset ∧ W.natDegree=d+8 ∧ PhysicalOuterPortrait W m y R (R^d*H) (ω*t) l a v ∧
              PhysicalHeightTests W R (R^d*H) (ω*t) (max A |u|) η
                (Sum.elim heights (fun _ : Unit => u)) (Sum.elim signs (fun _ : Unit => -ω)) := by
  filter_upwards [iterated_oriented_calibrated_inputs] with n stages
  intro odd j L hl
  obtain ⟨E,Q,h,D,S,hm,hp,dm,dp,prep⟩ := stages odd j L hl
  refine ⟨E,Q,h,D,S,hm,hp,dm,dp,fun b bp => ?_⟩
  filter_upwards [prep b bp,eventually_gt_atTop (0:ℝ)] with T data tp
  let m := 129*n
  let y := fun i => T^(2*m)*h i
  let z := fun i => -(T^(2*m)*D i)
  let A := ∑ i, |Sum.elim y z i|
  have bound (i) : |Sum.elim y z i|≤A := Finset.single_le_sum (f := fun i => |Sum.elim y z i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have an : 0≤A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨A,an,bound,?_⟩
  intro ω side
  filter_upwards [data.2.2.2.2 ω side,self_mem_nhdsWithin] with t incoming tp'
  let s := ω*t
  filter_upwards [incoming.2.2,eventually_lt_atBot (z (Fin.last _))] with u deep far
  refine ⟨far,?_⟩
  intro H l a v η hp' lp la av v1 tol
  obtain ⟨deg,cp,next,support⟩ := S.terminal_data hl tp bp
  have dvd := (prepared_all_flights S.profile.seed_min S.profile.even_low S.profile.odd_low S.profile.coefficient S.profile.positive
    S.profile.degree S.profile.even_eval S.profile.odd_eval tp b 0).1
  have even : Even (blockDegree n L) := ⟨129*(n+3*L),by dsimp [blockDegree]; omega⟩
  have md : 129*n<blockDegree n L-1 := by dsimp [blockDegree]; omega
  let F := preparedPolynomial E Q m T b
  let lam := preparedBalance E Q m T b
  have eq : F 0+C (balanceCoefficient (F 0) 1 m)*X^m=F lam := by simp [F,lam,preparedBalance,preparedPolynomial]
  let signs := Sum.elim (fun i : Fin (j.val+6*L+1) => (-1:ℝ)^i.val) (fun i : Fin (j.val+4*L+1) => (-1:ℝ)^i.val)
  have tests (i) : ShiftedIncomingHits (F 0+C (balanceCoefficient (F 0) 1 m)*X^m) (Sum.elim y z i) s (signs i) := by
    rw [eq]; rcases i with i|i
    · exact incoming.1 i
    · exact incoming.2.1 i
  let heights := Sum.elim (Sum.elim y z) (fun _ : Unit => u)
  let indicators := Sum.elim signs (fun _ : Unit => -ω)
  have allSigns (i) : ShiftedIncomingHits (F 0+C (balanceCoefficient (F 0) 1 m)*X^m) (heights i) s (indicators i) := by
    rcases i with i|i
    · exact tests i
    · rw [eq]
      obtain ⟨r,l,hr,hl,_,_,gap⟩ := deep
      refine ⟨r,l,hr,hl,?_⟩
      change 0< -ω*(r-l)
      have positive : 0<t := tp'
      linarith only [gap,positive]
  have allBounds (i) : |heights i| ≤ max A |u| := by
    rcases i with i|i
    · exact (bound i).trans (le_max_left ..)
    · exact le_max_right ..
  have result := data.2.2.2.1.on_exact_support_with_tests (by dsimp [blockDegree]; omega) deg even cp next dvd
    S.profile.seed_min S.profile.seed_odd md (fun i j lt => mul_lt_mul_of_pos_left (hm lt) (pow_pos tp _))
    support s hp' lp la av v1 (an.trans (le_max_left ..)) tol heights indicators allBounds allSigns
  filter_upwards [result] with R attained
  simpa [allDegrees,heights,indicators,y,z,m,signs] using attained

theorem iterated_finite_height_tests_with_deep : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    ∃ (E Q : ℝ[X]) (h : Fin (j.val+6*L+1) → ℝ) (D : Fin (j.val+4*L+1) → ℝ),
      DepthStage n j L E Q ∧ StrictMono h ∧ (∀ i, 0<h i) ∧ StrictMono D ∧ (∀ i, 0<D i) ∧
      ∀ b : ℝ, 0<b → ∀ᶠ T : ℝ in atTop,
        let m := 129*n
        let d := blockDegree n L
        let P := preparedPolynomial E Q m T b 0
        let y := fun i => T^(2*m)*h i
        let z := fun i => -(T^(2*m)*D i)
        let heights := Sum.elim y z
        let signs := Sum.elim (fun i : Fin (j.val+6*L+1) => (-1:ℝ)^i.val)
          (fun i : Fin (j.val+4*L+1) => (-1:ℝ)^i.val)
        ∃ A≥(0:ℝ), (∀ i, |heights i|≤A) ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ u : ℝ in atBot,
          u<z (Fin.last _) ∧ ∀ H l a v η : ℝ,
          0<H → 0<l → l<a → a<v → v≤1 → 0<η → ∀ᶠ R : ℝ in atTop, ∃ w : Controls, w.1<0 ∧
            let W := literal P d m R w
            W.support=(allDegrees n j L).toFinset ∧ W.natDegree=d+8 ∧ PhysicalOuterPortrait W m y R (R^d*H) s l a v ∧
              PhysicalHeightTests W R (R^d*H) s (max A |u|) η
                (Sum.elim heights (fun _ : Unit => u)) (Sum.elim signs (fun _ : Unit => -1)) := by
  filter_upwards [iterated_oriented_height_tests] with n all
  intro odd j L hl
  obtain ⟨E,Q,h,D,S,hm,hp,dm,dp,each⟩ := all odd j L hl
  refine ⟨E,Q,h,D,S,hm,hp,dm,dp,fun b bp => ?_⟩
  filter_upwards [each b bp] with T data
  obtain ⟨A,an,range,both⟩ := data
  exact ⟨A,an,range,by simpa only [one_mul] using both 1 (.inl rfl)⟩

/-- Both lists share the same strictly ordered launch map. The coefficient
also has the old ordinary windows, both isolated exterior marks, and the
full exact support of (4.1). -/
theorem iterated_finite_height_tests : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    ∃ (E Q : ℝ[X]) (h : Fin (j.val+6*L+1) → ℝ) (D : Fin (j.val+4*L+1) → ℝ),
      DepthStage n j L E Q ∧ StrictMono h ∧ (∀ i, 0<h i) ∧ StrictMono D ∧ (∀ i, 0<D i) ∧
      ∀ b : ℝ, 0<b → ∀ᶠ T : ℝ in atTop,
        let m := 129*n
        let d := blockDegree n L
        let P := preparedPolynomial E Q m T b 0
        let y := fun i => T^(2*m)*h i
        let z := fun i => -(T^(2*m)*D i)
        let heights := Sum.elim y z
        let signs := Sum.elim (fun i : Fin (j.val+6*L+1) => (-1:ℝ)^i.val)
          (fun i : Fin (j.val+4*L+1) => (-1:ℝ)^i.val)
        ∃ A≥(0:ℝ), (∀ i, |heights i|≤A) ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ H l a v η : ℝ,
          0<H → 0<l → l<a → a<v → v≤1 → 0<η → ∀ᶠ R : ℝ in atTop, ∃ w : Controls, w.1<0 ∧
            let W := literal P d m R w
            W.support=(allDegrees n j L).toFinset ∧ W.natDegree=d+8 ∧ PhysicalOuterPortrait W m y R (R^d*H) s l a v ∧
              PhysicalHeightTests W R (R^d*H) s A η heights signs := by
  filter_upwards [iterated_finite_height_tests_with_deep] with n prepared
  intro odd j L hl
  obtain ⟨E,Q,h,D,S,hm,hp,dm,dp,stage⟩ := prepared odd j L hl
  refine ⟨E,Q,h,D,S,hm,hp,dm,dp,fun b hb => ?_⟩
  filter_upwards [stage b hb] with T ready
  obtain ⟨A,an,range,shifts⟩ := ready
  refine ⟨A,an,range,?_⟩
  filter_upwards [shifts] with s deep
  obtain ⟨u,_,scales⟩ := deep.exists
  intro H l a v η hp lp la av v1 tol
  filter_upwards [scales H l a v η hp lp la av v1 tol] with R witness
  obtain ⟨w,wn,support,degree,portrait,tests⟩ := witness
  exact ⟨w,wn,support,degree,portrait,tests.restrict (le_max_left A |u|) Sum.inl⟩

end SparseLienard.R48Valley
