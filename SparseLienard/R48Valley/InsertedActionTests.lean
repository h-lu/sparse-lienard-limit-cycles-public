module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.TwoValleyActions
public import SparseLienard.R48Valley.NextPreparation
public import SparseLienard.R48Valley.SecondValleyGeometry
public import SparseLienard.R48Valley.NewSignLists

public section

/-! Seven tests for the actual two-valley action. The first completed
offset is evaluated at the continued inner landing and floor. Each
cutoff window and both derivatives refer to the literal updated pair. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 400000
attribute [local irreducible] evenPoly oddPoly

theorem scaled_height_test {A f : ℝ → ℝ} {h z : ℝ} (pos : ∀ᶠ S in atTop, 0<A S)
    (lim : Tendsto (fun S => f S/A S) atTop (𝓝 z)) (away : h≠z) :
    ∀ᶠ S in atTop, (A S*h<f S ↔ h<z) ∧ A S*h≠f S := by
  rcases lt_or_gt_of_ne away with lo|hi
  · filter_upwards [pos,lim.eventually_const_lt lo] with S sp ord
    have less : A S*h<f S := by rw [mul_comm]; exact (lt_div_iff₀ sp).mp ord
    exact ⟨iff_of_true less lo,less.ne⟩
  · filter_upwards [pos,lim.eventually_lt_const hi] with S sp ord
    have less : f S<A S*h := by rw [mul_comm]; exact (div_lt_iff₀ sp).mp ord
    exact ⟨iff_of_false less.not_gt hi.not_gt,less.ne'⟩

theorem InsertionBranches.positive_ray {n N : ℕ} {D : Landing n} {P : ℝ[X]} {α : ℝ}
    {O : CriticalPortrait (P+C α*X^(e n+2)) N} (B : InsertionBranches D P α O) (de : P.natDegree<e n+2)
    (ap : 0<α) (axis : P.eval 0=0) : ∀ᶠ S : ℝ in atTop, ∀ x>0, 0<(insertedEvenPoly P α n S).eval x := by
  filter_upwards [B.portrait,eventually_gt_atTop (0:ℝ)] with S data sp
  obtain ⟨T,_,_,roots,_⟩ := data
  let F := insertedEvenPoly P α n S
  have top := inserted_even_leading de ap sp
  have lead : 0<F.leadingCoeff := top.2.1 ▸ (by positivity)
  apply positive_of_positive_critical_values (top.2.2.trans axis)
    (F.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp (top.1 ▸ (by omega))) lead.le)
  intro x xp crit
  obtain ⟨i,rfl⟩ := (roots x xp).mp crit
  exact T.height_pos i

private theorem action_of_inserted_geometry {E Q : ℝ[X]} {p₁ c₁ p c a₁ a v h so si : ℝ}
    (shape : TwoValleys E p₁ c₁ p c) (first : a₁∈Ioo 0 p₁) (l₁ : E.eval a₁=E.eval c₁)
    (second : a∈Ioo c₁ p) (l₂ : E.eval a=E.eval c) (hit : E.eval v=h) (high : E.eval p₁<h)
    (floorReg : h≠E.eval c) (crestReg : h≠E.eval p)
    (lowSide : h<E.eval c → v∈Ioo c₁ p) (highSide : ¬h<E.eval c → c<v)
    (qz : Q.eval 0=0) (ez : E.derivative.eval 0=0)
    (signed : let offset := completedArcSum E Q (fun _ : Unit => a₁) (fun _ => c₁)
      let V := insertionArcValues E Q p c a v h offset
      0<so*V.1 ∧ 0<si*V.2) :
    ∃ vo vi : ℝ, Nonempty (PositiveActionTest E Q E.derivative.divX h vo vi) ∧ 0<so*vo ∧ 0<si*vi := by
  let g := E.derivative.divX
  have gd (x : ℝ) : E.derivative.eval x=x*g.eval x := by simpa only [ez,sub_zero] using (divX_eval_sub_axis E.derivative x).symm
  let V := insertionArcValues E Q p c a v h (completedArcSum E Q (fun _ : Unit => a₁) (fun _ => c₁))
  refine ⟨V.1,V.2,?_,signed⟩
  simpa only [V,insertionArcValues,completedArcSum,Fintype.sum_unique] using
    shape.outer_action_test first l₁ second l₂ hit high floorReg crestReg lowSide highSide qz gd

theorem two_valley_regular_tests :
    ∀ᶠ n : ℕ in atTop, ∀ (P Z : ℝ[X]) (α β : ℝ),
      P.natDegree<e n+2 → Z.natDegree<e n+1 → 0<α → β≠0 → P.eval 0=0 →
      ∀ old : CriticalPortrait (P+C α*X^(e n+2)) 2,
      (P+C α*X^(e n+2)).eval (old.radius 1)<(P+C α*X^(e n+2)).eval (old.radius 0) →
      ∃ H : Fin 7 → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧
      ∀ᶠ S : ℝ in atTop, let F := insertedEvenPoly P α n S
        let G := insertedOddPoly Z β n 0 S
        let y := fun i => α*S^(e n+2)*H i
        let ω := β/|β|
        (∀ x>0, 0<F.eval x) ∧ StrictMono y ∧
        (∀ i, 0<y i) ∧
        (G.eval 0=0 → F.derivative.eval 0=0 →
          ∀ i, ∃ vo vi : ℝ, Nonempty (PositiveActionTest F G F.derivative.divX (y i) vo vi) ∧
            0<((-1:ℝ)^i.val*ω)*vo ∧ 0<((-1:ℝ)^i.val*ω)*vi) := by
  filter_upwards [new_regular_six_six_arc_signs (ι := Unit)] with n theoremN
  intro P Z α β er qr alphaPos nz axis old oldFall
  obtain ⟨D,all⟩ := theoremN
  obtain ⟨B,H,ord,pos,avoid,arcs⟩ := all 0 P Z α β er qr alphaPos nz old
  obtain ⟨a₀,a,lim,lands⟩ := B.first_landing axis oldFall
  as_aux_lemma =>
    obtain ⟨land,test,signed⟩ := arcs (fun _ => a) (fun _ => (B.old 1).point) (fun _ => a₀) (fun _ => old.radius 1)
      (fun _ => lim) (fun _ => (B.old 1).radius_limit)
    let A := fun S : ℝ => α*S^(e n+2)
    have apos : ∀ᶠ S in atTop, 0<A S := (eventually_gt_atTop (0:ℝ)).mono fun S sp => mul_pos alphaPos (pow_pos sp _)
    have huge : Tendsto A atTop atTop := tendsto_const_nhds.pos_mul_atTop alphaPos (tendsto_pow_atTop (by omega))
    have small := (B.old 0).height_limit.div_atTop huge
    have early i := small.eventually_lt_const (pos i)
    have floors i := scaled_height_test apos B.floor.height_limit (avoid i).1
    have peaks i := scaled_height_test apos B.peak.height_limit (avoid i).2
    refine ⟨H,ord,pos,?_⟩
    filter_upwards [B.two_valleys er alphaPos axis oldFall,B.positive_ray er alphaPos axis,lands,signed,
      eventually_all.mpr early,eventually_all.mpr floors,eventually_all.mpr peaks,eventually_gt_atTop (0:ℝ),apos]
        with S shape positive landing data lower floorTest peakTest sp scalePos
    let F := insertedEvenPoly P α n S
    let G := insertedOddPoly Z β n 0 S
    refine ⟨positive,data.1,fun i => mul_pos scalePos (pos i),?_⟩
    intro qz ez i
    obtain ⟨level,hit,points,lpeak,lo,hi,so,si⟩ := data.2 i
    have earlier : F.eval ((B.old 0).point S)<A S*H i := ((div_lt_iff₀ scalePos).mp (lower i)).trans_eq (mul_comm ..)
    exact action_of_inserted_geometry (Q := G) shape landing.1 landing.2 ⟨(points 1).1,lpeak⟩ level hit earlier
      (floorTest i).2 (peakTest i).2 (fun h => ⟨(points 1).2,lo ((floorTest i).1.mp h)⟩)
      (fun h => hi (fun contra => h ((floorTest i).1.mpr contra))) qz ez ⟨so,si⟩

end SparseLienard.R48Valley
