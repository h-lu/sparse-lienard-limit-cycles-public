import SparseLienard.Descartes
import SparseLienard.Portrait26.ActionBounds

noncomputable section
namespace SparseLienard.Portrait26
open Certificate Polynomial Set

def shapeBoxes (right : Bool) := if right then rightBoxes else leftBoxes

private theorem derivative_degree (right : Bool) (a : ℝ) :
    (profile (halfSign right) false a).derivative.natDegree=25 := by
  let p := profile (halfSign right) false a
  have top : p.natDegree ≤ 26 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have ne (j : ℕ) (hj : j ≤ 26) : j ≠ k := (hj.trans_lt hk).ne
    simp [p,profile,terms,Terms.polynomial,ne _ (by decide : 7 ≤ 26),ne _ (by decide : 13 ≤ 26),
      ne _ (by decide : 14 ≤ 26),ne _ (by decide : 15 ≤ 26),ne _ (by decide : 24 ≤ 26),
      ne _ (by decide : 25 ≤ 26),ne _ (by decide : 26 ≤ 26)]
  have leading : p.coeff 26 ≠ 0 := by norm_num [p,profile,terms,Terms.polynomial]
  have deg : p.natDegree=26 := le_antisymm top (le_natDegree_of_ne_zero leading)
  rw [natDegree_derivative,show (profile (halfSign right) false a).natDegree=26 from deg]

theorem positive_critical_bound (right : Bool) {a : ℝ} (ha : parameterBox.Contains a) :
    (profile (halfSign right) false a).derivative.roots.countP (0 < ·) ≤ if right then 3 else 4 := by
  let ts := (terms (halfSign right) false).slope
  let env := boxes bBox parameterBox (.point 0)
  have mem (i : Input) : (env i).Contains (input B a 0 i) := by
    cases i
    · exact B_mem
    · exact ha
    · exact_mod_cast Box.mem_point 0
  have deg : (ts.polynomial (input B a 0)).natDegree=25 := by
    rw [show ts.polynomial (input B a 0)=(profile (halfSign right) false a).derivative from Terms.polynomial_slope ..]
    exact derivative_degree right a
  have nz : ts.polynomial (input B a 0) ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < _)
  have checked : (List.range (25+1)).all (fun k => (ts.coeffBox env k).signed) = true := by cases right <;> decide +kernel
  have bound := Terms.positive_roots_bound ts mem 25 deg nz checked
  have value : ts.variationUpper env 25 = if right then 3 else 4 := by cases right <;> decide +kernel
  rwa [show ts.polynomial (input B a 0)=(profile (halfSign right) false a).derivative from Terms.polynomial_slope ..,value] at bound

def innerCrest : Box := ⟨(1369/1000)/N,(137/100)/N⟩

theorem left_inner_crest {a : ℝ} (ha : parameterBox.Contains a) :
    ∃ z, innerCrest.Contains z ∧ (profile (-1) false a).derivative.eval z=0 := by
  have cert : rootCheck .slope (-1) false false parameterBox innerCrest (.point 0) = true := by decide +kernel
  obtain ⟨z,hz,st⟩ := rootCheck_sound cert ha (Box.mem_point 0)
  exact ⟨z,hz,by simpa [quantity] using st⟩

/-- The exact derivative has no other positive roots on either side.
The reflected left profile has one additional seed maximum before its minimum. -/
theorem critical_exhaustion (right : Bool) {a : ℝ} (ha : parameterBox.Contains a)
    (g : Shape (halfSign right) a (shapeBoxes right)) :
    ∃ z, (right = false → innerCrest.Contains z ∧ 0 < z ∧ z < g.ρ ∧ (profile (halfSign right) false a).derivative.eval z=0) ∧
      ∀ x, 0 < x → (profile (halfSign right) false a).derivative.eval x=0 →
        x=g.ρ ∨ x=g.p ∨ x=g.c ∨ (right=false ∧ x=z) := by
  classical
  let p := (profile (halfSign right) false a).derivative
  have nz : p ≠ 0 := ne_zero_of_natDegree_gt (show 0 < p.natDegree by rw [show p.natDegree=25 from derivative_degree right a]; decide)
  have ⟨r0,ra,ap,pc,_⟩ := g.ordered
  have rp := ra.trans ap
  have p0 := r0.trans rp
  have c0 := p0.trans pc
  have rr : p.IsRoot g.ρ := g.ρ_critical
  have pr : p.IsRoot g.p := g.p_critical
  have cr : p.IsRoot g.c := g.c_critical
  have lim := positive_critical_bound right ha
  cases right with
  | true =>
    let S : Finset ℝ := {g.ρ,g.p,g.c}
    have size : S.card=3 := by simp [S,rp.ne,(rp.trans pc).ne,pc.ne]
    have all := exhaust_positive_roots p nz S (by
      intro x hx; simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact ⟨r0,rr⟩
      · exact ⟨p0,pr⟩
      · exact ⟨c0,cr⟩) (by rw [size]; exact lim)
    exact ⟨0,by simp,fun x hx root => by simpa [S] using all x hx root⟩
  | false =>
    obtain ⟨z,hz,zr⟩ := left_inner_crest ha
    have z0 : 0 < z := lt_of_lt_of_le (by exact_mod_cast (by decide +kernel : 0 < innerCrest.lo)) hz.1
    have zρ : z < g.ρ := (hz.2.trans_lt (by exact_mod_cast (by decide +kernel : innerCrest.hi < leftBoxes.seedMin.lo))).trans_le g.ρ_mem.1
    let S : Finset ℝ := {g.ρ,g.p,g.c,z}
    have size : S.card=4 := by
      simp [S,rp.ne,(rp.trans pc).ne,pc.ne,zρ.ne', (zρ.trans rp).ne', (zρ.trans (rp.trans pc)).ne']
    have all := exhaust_positive_roots p nz S (by
      intro x hx; simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact ⟨r0,rr⟩
      · exact ⟨p0,pr⟩
      · exact ⟨c0,cr⟩
      · exact ⟨z0,zr⟩) (by rw [size]; exact lim)
    exact ⟨z,fun _ => ⟨hz,z0,zρ,zr⟩,fun x hx root => by simpa [S] using all x hx root⟩

end SparseLienard.Portrait26
