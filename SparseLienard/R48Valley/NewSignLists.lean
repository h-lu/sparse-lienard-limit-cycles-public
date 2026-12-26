module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.NewVariations

@[expose] public section

/-! Both positive-height sign lists of the inserted arc sums, including
any finite collection of continued old completed arcs, at one scale. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Filter
open scoped Topology
set_option maxRecDepth 12000
attribute [local irreducible] evenPoly oddPoly slopePoly

def insertionArcValues (E Q : ℝ[X]) (peak floor a v h offset : ℝ) : ℝ × ℝ :=
  let g := E.derivative.divX
  let U' := radialVariation g Q
  lastValleyValues h (E.eval floor) (E.eval peak) offset (U' v) (U' a+g.eval a*Q.eval floor) (U' floor)

private theorem normalize_values (h m M o u b c : ℝ) {A k : ℝ} (ap : 0<A) :
    lastValleyValues h (m/A) (M/A) (o/k) (u/k) (b/k) (c/k) =
      ((lastValleyValues (A*h) m M o u b c).1/k,(lastValleyValues (A*h) m M o u b c).2/k) := by
  have cmp (z : ℝ) : h<z/A ↔ A*h<z := by rw [lt_div_iff₀ ap,mul_comm h]
  by_cases lo : A*h < m <;> by_cases mid : A*h<M <;> simp [lastValleyValues,cmp,lo,mid,add_div,sub_div]

/-- The local signs are produced by Lemma 3.3. The two lists below concern
the actual level inverses in the updated polynomial and the signed arc
sums there. Transfer through a new preparation to the two physical return
maps is a further dynamical statement. -/
theorem new_offset_six_six_signs :
    ∀ᶠ n : ℕ in atTop, ∃ D : Landing n, ∀ (j : Fin 4) (P Q : ℝ[X]) (α β : ℝ) {N : ℕ},
      P.natDegree<e n+2 → Q.natDegree<e n+(1+2*j.val) → 0<α → β≠0 →
      ∀ O : CriticalPortrait (P+C α*X^(e n+2)) N, ∃ B : InsertionBranches D P α O,
      ∃ H : Fin 7 → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧
      (∀ i, H i≠(evenPoly n).eval D.c ∧ H i≠(evenPoly n).eval D.p) ∧
      ∀ (off : ℝ → ℝ) (o : ℝ), Tendsto off atTop (𝓝 o) → ∃ land test : Fin 7 → ℝ → ℝ,
        ∀ᶠ S : ℝ in atTop, let E := insertedEvenPoly P α n S
          let W := insertedOddPoly Q β n j.val S
          let h := fun i => α*S^(e n+2)*H i
          StrictMono h ∧ ∀ i, 0<land i S ∧ 0<test i S ∧ E.eval (land i S)=E.eval (B.floor.point S) ∧ E.eval (test i S)=h i ∧
            (∀ k, (B.old k).point S<land i S ∧ (B.old k).point S<test i S) ∧ land i S<B.peak.point S ∧
            (H i<(evenPoly n).eval D.c → test i S<B.peak.point S) ∧
            (¬H i<(evenPoly n).eval D.c → B.floor.point S<test i S) ∧
            let V := insertionArcValues E W (B.peak.point S) (B.floor.point S) (land i S) (test i S) (h i) (off S)
            0<(-1:ℝ)^i.val*(β/|β|)*V.1 ∧ 0<(-1:ℝ)^i.val*(β/|β|)*V.2 := by
  filter_upwards [six_six_regular_variation_changes,eventually_gt_atTop (0:ℕ)] with n tests hn
  obtain ⟨D,all⟩ := tests
  refine ⟨D,?_⟩
  intro j P Q α β N de dq ap bn O
  obtain ⟨B⟩ := D.insertion_branches hn de ap O
  obtain ⟨H,ordered,hp,avoid,signed⟩ := all j
  refine ⟨B,H,ordered,hp,avoid,?_⟩
  intro off o ol
  choose land test points limit using fun i => new_offset_variation_limit D hn j B de dq ap bn ol (hp i) (avoid i).1 (avoid i).2
  let ω := β/|β|
  have nz : ω≠0 := div_ne_zero bn (abs_pos.mpr bn).ne'
  have good (i : Fin 7) (v : ℝ) (pos : 0<(-1:ℝ)^i.val*v) : 0<((-1:ℝ)^i.val*ω)*(ω*v) := by
    linarith only [mul_pos (sq_pos_of_ne_zero nz) pos]
  have each (i : Fin 7) := ((((continuous_fst.tendsto _).comp (limit i)).const_mul ((-1:ℝ)^i.val*ω)).eventually_const_lt
    (good i _ (signed i).1)).and (((((continuous_snd.tendsto _).comp (limit i)).const_mul ((-1:ℝ)^i.val*ω)).eventually_const_lt (good i _ (signed i).2)))
  refine ⟨land,test,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_all.mpr points,eventually_all.mpr each] with S sp hits gap
  dsimp only
  have height : 0<α*S^(e n+2) := mul_pos ap (pow_pos sp _)
  refine ⟨fun i k ik => mul_lt_mul_of_pos_left (ordered ik) height,?_⟩
  intro i
  obtain ⟨lp,tp,l,t,older,p,lo,hi⟩ := hits i
  refine ⟨lp,tp,l,t,older,p,lo,hi,?_⟩
  have g := gap i
  dsimp only [Function.comp_def] at g
  simp only [normalize_values (A := α*S^(e n+2)) _ _ _ _ _ _ _ height,← mul_div_assoc] at g
  have scale : 0<α*|β| *S^(e n+2+(e n+(1+2*j.val))-2) := by positivity
  exact ⟨(div_pos_iff_of_pos_right scale).mp g.1,(div_pos_iff_of_pos_right scale).mp g.2⟩

theorem new_regular_six_six_arc_signs {ι : Type*} [Fintype ι] :
    ∀ᶠ n : ℕ in atTop, ∃ D : Landing n, ∀ (j : Fin 4) (P Q : ℝ[X]) (α β : ℝ) {N : ℕ},
      P.natDegree<e n+2 → Q.natDegree<e n+(1+2*j.val) → 0<α → β≠0 →
      ∀ O : CriticalPortrait (P+C α*X^(e n+2)) N, ∃ B : InsertionBranches D P α O,
      ∃ H : Fin 7 → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧
      (∀ i, H i≠(evenPoly n).eval D.c ∧ H i≠(evenPoly n).eval D.p) ∧
      ∀ (a c : ι → ℝ → ℝ) (a₀ c₀ : ι → ℝ), (∀ i, Tendsto (a i) atTop (𝓝 (a₀ i))) →
        (∀ i, Tendsto (c i) atTop (𝓝 (c₀ i))) → ∃ land test : Fin 7 → ℝ → ℝ,
        ∀ᶠ S : ℝ in atTop, let E := insertedEvenPoly P α n S
          let W := insertedOddPoly Q β n j.val S
          let offset := completedArcSum E W (fun i => a i S) (fun i => c i S)
          let h := fun i => α*S^(e n+2)*H i
          StrictMono h ∧ ∀ i, E.eval (land i S)=E.eval (B.floor.point S) ∧ E.eval (test i S)=h i ∧
            (∀ k, (B.old k).point S<land i S ∧ (B.old k).point S<test i S) ∧ land i S<B.peak.point S ∧
            (H i<(evenPoly n).eval D.c → test i S<B.peak.point S) ∧
            (¬H i<(evenPoly n).eval D.c → B.floor.point S<test i S) ∧
            let V := insertionArcValues E W (B.peak.point S) (B.floor.point S) (land i S) (test i S) (h i) offset
            0<(-1:ℝ)^i.val*(β/|β|)*V.1 ∧ 0<(-1:ℝ)^i.val*(β/|β|)*V.2 := by
  filter_upwards [new_offset_six_six_signs] with n ⟨D,each⟩
  refine ⟨D,fun j P Q α β N de dq ap bn O => ?_⟩
  obtain ⟨B,H,ordered,hp,avoid,arc⟩ := each j P Q α β de dq ap bn O
  refine ⟨B,H,ordered,hp,avoid,fun a c a₀ c₀ al cl => ?_⟩
  obtain ⟨land,test,good⟩ := arc _ _ (old_offsets_limit P Q n j al cl)
  exact ⟨land,test,good.mono (fun _ data => ⟨data.1,fun i => (data.2 i).2.2⟩)⟩

theorem new_six_six_arc_signs {ι : Type*} [Fintype ι] :
    ∀ᶠ n : ℕ in atTop, ∃ D : Landing n, ∀ (j : Fin 4) (P Q : ℝ[X]) (α β : ℝ) {N : ℕ},
      P.natDegree<e n+2 → Q.natDegree<e n+(1+2*j.val) → 0<α → β≠0 →
      ∀ O : CriticalPortrait (P+C α*X^(e n+2)) N, ∃ B : InsertionBranches D P α O,
      ∃ H : Fin 7 → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧
      ∀ (a c : ι → ℝ → ℝ) (a₀ c₀ : ι → ℝ), (∀ i, Tendsto (a i) atTop (𝓝 (a₀ i))) →
        (∀ i, Tendsto (c i) atTop (𝓝 (c₀ i))) → ∃ land test : Fin 7 → ℝ → ℝ,
        ∀ᶠ S : ℝ in atTop, let E := insertedEvenPoly P α n S
          let W := insertedOddPoly Q β n j.val S
          let offset := completedArcSum E W (fun i => a i S) (fun i => c i S)
          let h := fun i => α*S^(e n+2)*H i
          StrictMono h ∧ ∀ i, E.eval (land i S)=E.eval (B.floor.point S) ∧ E.eval (test i S)=h i ∧
            (∀ k, (B.old k).point S<land i S ∧ (B.old k).point S<test i S) ∧ land i S<B.peak.point S ∧
            (H i<(evenPoly n).eval D.c → test i S<B.peak.point S) ∧
            (¬H i<(evenPoly n).eval D.c → B.floor.point S<test i S) ∧
            let V := insertionArcValues E W (B.peak.point S) (B.floor.point S) (land i S) (test i S) (h i) offset
            0<(-1:ℝ)^i.val*(β/|β|)*V.1 ∧ 0<(-1:ℝ)^i.val*(β/|β|)*V.2 := by
  filter_upwards [new_regular_six_six_arc_signs (ι := ι)] with n regular
  obtain ⟨D,all⟩ := regular
  refine ⟨D,fun j P Q α β N de dq ap bn O => ?_⟩
  obtain ⟨B,H,ord,pos,_,data⟩ := all j P Q α β de dq ap bn O
  exact ⟨B,H,ord,pos,data⟩

end SparseLienard.R48Valley
