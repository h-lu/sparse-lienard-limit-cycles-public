module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.NewArcPoints
public import SparseLienard.LastValleyValues

@[expose] public section

/-! The finite sum of completed old arcs vanishes in new action units.
At the new landing, floor and test inverse the two signed sums converge
to the isolated ordinary and incoming first-variation coefficients. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Polynomial Set
open scoped Topology
set_option maxRecDepth 12000
attribute [local irreducible] evenPoly oddPoly slopePoly

/-- The manuscript's completed-arc sum, with its physical radial weights. -/
def completedArcSum {ι : Type*} [Fintype ι] (E Q : ℝ[X]) (a c : ι → ℝ) :=
  let g := E.derivative.divX
  ∑ i, (radialVariation g Q (a i)-radialVariation g Q (c i)+g.eval (a i)*Q.eval (c i))

theorem old_offsets_limit {ι : Type*} [Fintype ι] (P Q : ℝ[X]) {α β : ℝ}
    (n : ℕ) (j : Fin 4) {a c : ι → ℝ → ℝ} {a₀ c₀ : ι → ℝ}
    (al : ∀ i, Tendsto (a i) atTop (𝓝 (a₀ i))) (cl : ∀ i, Tendsto (c i) atTop (𝓝 (c₀ i))) :
    Tendsto (fun S : ℝ => completedArcSum (insertedEvenPoly P α n S) (insertedOddPoly Q β n j.val S)
      (fun i => a i S) (fun i => c i S)) atTop (𝓝 (completedArcSum (P+C α*X^(e n+2)) (Q+C β*X^(e n+(1+2*j.val))) a₀ c₀)) := by
  let F := oldEvenFamily P α n
  let G := F.derivative.divX
  let W := oldOddFamily Q β n j.val
  have accum := tendsto_finsetSum Finset.univ (fun (i : ι) _ =>
    ((specialized_radialVariation_limit G W tendsto_inv_atTop_zero (al i)).sub
      (specialized_radialVariation_limit G W tendsto_inv_atTop_zero (cl i))).add
      ((specialize_limit G tendsto_inv_atTop_zero (al i)).mul (specialize_limit W tendsto_inv_atTop_zero (cl i))))
  simpa only [completedArcSum,G,F,W,← specialize_divX,← specialize_derivative,oldEvenFamily_at,oldOddFamily_at,oldEvenFamily_zero,oldOddFamily_zero] using accum

theorem old_offsets_vanish {ι : Type*} [Fintype ι] (P Q : ℝ[X]) {α β : ℝ}
    (ap : 0<α) (bn : β≠0) (n : ℕ) (j : Fin 4) {a c : ι → ℝ → ℝ} {a₀ c₀ : ι → ℝ}
    (al : ∀ i, Tendsto (a i) atTop (𝓝 (a₀ i))) (cl : ∀ i, Tendsto (c i) atTop (𝓝 (c₀ i))) :
    let d := e n+2
    let p := e n+(1+2*j.val)
    Tendsto (fun S : ℝ => completedArcSum (insertedEvenPoly P α n S) (insertedOddPoly Q β n j.val S)
      (fun i => a i S) (fun i => c i S)/(α*|β| *S^(d+p-2))) atTop (𝓝 0) := by
  have top := (tendsto_pow_atTop (α := ℝ) (show e n+2+(e n+(1+2*j.val))-2≠0 by omega)).const_mul_atTop
    (mul_pos ap (abs_pos.mpr bn))
  exact (old_offsets_limit P Q n j al cl).div_atTop top

theorem new_offset_variation_limit {n N : ℕ} (D : Landing n) (hn : 0<n)
    (j : Fin 4) {P Q : ℝ[X]} {α β : ℝ}
    {O : CriticalPortrait (P+C α*X^(e n+2)) N} (B : InsertionBranches D P α O)
    (de : P.natDegree<e n+2) (dq : Q.natDegree<e n+(1+2*j.val)) (ap : 0<α) (bn : β≠0)
    {off : ℝ → ℝ} {o : ℝ} (ol : Tendsto off atTop (𝓝 o)) {h : ℝ} (hp : 0<h)
    (hc : h≠(evenPoly n).eval D.c) (hm : h≠(evenPoly n).eval D.p) :
    let E := insertedEvenPoly P α n
    let W := insertedOddPoly Q β n j.val
    let A := fun S : ℝ => α*S^(e n+2)
    let M := fun S : ℝ => α*|β| *S^(e n+2+(e n+(1+2*j.val))-2)
    let V := oneValleyVariations (evenPoly n) (slopePoly n) (oddPoly n j.val) D.p D.c h
    ∃ land test : ℝ → ℝ,
      (∀ᶠ S in atTop, 0<land S ∧ 0<test S ∧ (E S).eval (land S)=(E S).eval (B.floor.point S) ∧ (E S).eval (test S)=A S*h ∧
        (∀ i, (B.old i).point S<land S ∧ (B.old i).point S<test S) ∧ land S<B.peak.point S ∧
        (h<(evenPoly n).eval D.c → test S<B.peak.point S) ∧ (¬h<(evenPoly n).eval D.c → B.floor.point S<test S)) ∧
      Tendsto (fun S => let f := (E S).eval
        let g := (E S).derivative.divX
        let U' := radialVariation g (W S)
        lastValleyValues h (f (B.floor.point S)/A S) (f (B.peak.point S)/A S)
          (off S/M S) (U' (test S)/M S) ((U' (land S)+g.eval (land S)*(W S).eval (B.floor.point S))/M S)
          (U' (B.floor.point S)/M S)) atTop (𝓝 ((β/|β|)*V.1,(β/|β|)*V.2)) := by
  obtain ⟨v,vp,vh,low,high,land,test,ll,vl,points⟩ := D.new_arc_points hn B de ap hp hc hm
  have ltest := (new_action_terms de dq ap bn vl B.floor.radius_limit).1
  have lfloor := (new_action_terms de dq ap bn B.floor.radius_limit B.floor.radius_limit).1
  have block := new_action_terms de dq ap bn ll B.floor.radius_limit
  have lb := block.1.add block.2
  simp only [← add_div,← mul_add] at lb
  have retained := ol.div_atTop ((tendsto_pow_atTop (α := ℝ) (show e n+2+(e n+(1+2*j.val))-2≠0 by omega)).const_mul_atTop
    (mul_pos ap (abs_pos.mpr bn)))
  have total := lastValleyValues_limit hc hm B.floor.height_limit B.peak.height_limit retained ltest lb lfloor
  have loc := D.shape.last_values (g := slopePoly n) (Q := oddPoly n j.val)
    ⟨D.a_pos.le,D.a_lt_p.le⟩ D.attained vh low (fun h => (high h).le)
  let k := β/|β|
  have val := lastValleyValues_mul h ((evenPoly n).eval D.c) ((evenPoly n).eval D.p) k 0
    (U n j.val v) (U n j.val D.a+(slopePoly n).eval D.a*(oddPoly n j.val).eval D.c) (U n j.val D.c)
  rw [mul_zero] at val
  simp only [U] at val
  rw [loc] at val
  refine ⟨land,test,?_,val ▸ total⟩
  filter_upwards [points,ll.eventually_const_lt D.a_pos,vl.eventually_const_lt vp,eventually_gt_atTop (0:ℝ)] with S data la tv sp
  exact ⟨(div_pos_iff_of_pos_right sp).mp la,(div_pos_iff_of_pos_right sp).mp tv,data⟩

theorem new_variation_limit {ι : Type*} [Fintype ι] {n N : ℕ} (D : Landing n) (hn : 0<n)
    (j : Fin 4) {P Q : ℝ[X]} {α β : ℝ}
    {O : CriticalPortrait (P+C α*X^(e n+2)) N} (B : InsertionBranches D P α O)
    (de : P.natDegree<e n+2) (dq : Q.natDegree<e n+(1+2*j.val)) (ap : 0<α) (bn : β≠0)
    {a c : ι → ℝ → ℝ} {a₀ c₀ : ι → ℝ} (al : ∀ i, Tendsto (a i) atTop (𝓝 (a₀ i)))
    (cl : ∀ i, Tendsto (c i) atTop (𝓝 (c₀ i))) {h : ℝ} (hp : 0<h)
    (hc : h≠(evenPoly n).eval D.c) (hm : h≠(evenPoly n).eval D.p) :
    let E := insertedEvenPoly P α n
    let W := insertedOddPoly Q β n j.val
    let A := fun S : ℝ => α*S^(e n+2)
    let M := fun S : ℝ => α*|β| *S^(e n+2+(e n+(1+2*j.val))-2)
    let V := oneValleyVariations (evenPoly n) (slopePoly n) (oddPoly n j.val) D.p D.c h
    ∃ land test : ℝ → ℝ,
      (∀ᶠ S in atTop, (E S).eval (land S)=(E S).eval (B.floor.point S) ∧ (E S).eval (test S)=A S*h ∧
        (∀ i, (B.old i).point S<land S ∧ (B.old i).point S<test S) ∧ land S<B.peak.point S ∧
        (h<(evenPoly n).eval D.c → test S<B.peak.point S) ∧ (¬h<(evenPoly n).eval D.c → B.floor.point S<test S)) ∧
      Tendsto (fun S => let f := (E S).eval
        let g := (E S).derivative.divX
        let U' := radialVariation g (W S)
        let offset := completedArcSum (E S) (W S) (fun i => a i S) (fun i => c i S)
        lastValleyValues h (f (B.floor.point S)/A S) (f (B.peak.point S)/A S)
          (offset/M S) (U' (test S)/M S) ((U' (land S)+g.eval (land S)*(W S).eval (B.floor.point S))/M S)
          (U' (B.floor.point S)/M S)) atTop (𝓝 ((β/|β|)*V.1,(β/|β|)*V.2)) := by
  obtain ⟨land,test,points,limit⟩ := new_offset_variation_limit D hn j B de dq ap bn
    (old_offsets_limit P Q n j al cl) hp hc hm
  exact ⟨land,test,points.mono (fun _ data => data.2.2),limit⟩

end SparseLienard.R48Valley
