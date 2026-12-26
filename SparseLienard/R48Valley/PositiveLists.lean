module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OneValleyVariation
public import SparseLienard.R48Valley.NodeHeights

public section

/-! The two six-change lists of Lemma 3.3. The same seven heights work
for the ordinary and incoming variations of the literal isolated pair. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology

set_option maxRecDepth 16000
attribute [local irreducible] evenPoly oddPoly slopePoly nodeRadius

private theorem positive_lists_at_shift (j : Fin 4) :
    ∀ᶠ n : ℕ in atTop, ∀ D : Landing n, ∃ H : Fin 7 → ℝ, StrictMono H ∧
      (∀ i, 0<H i) ∧ (∀ i, H i≠(evenPoly n).eval D.c ∧ H i≠(evenPoly n).eval D.p) ∧ ∀ i,
      let V := oneValleyVariations (evenPoly n) (slopePoly n) (oddPoly n j) D.p D.c (H i)
      0<(-1:ℝ)^i.val*V.1 ∧ 0<(-1:ℝ)^i.val*V.2 := by
  obtain ⟨B,_,offset⟩ := skippedOffset_bound j
  have hj : j.val≤3 := by omega
  have early : ∀ᶠ n in atTop, ∀ i : Fin 6, i.val<3 → ∀ D : Landing n,
      nodeRadius i ∈ Icc 0 D.p ∧ (evenPoly n).eval (nodeRadius i)<(evenPoly n).eval D.c := by
    apply eventually_all.mpr; intro i; by_cases h : i.val<3
    · exact (initial_node_heights h).mono fun _ H _ => H
    · exact .of_forall fun _ h' => (h h').elim
  have late : ∀ᶠ n in atTop, ∀ i : Fin 6, 3 ≤ i.val → ∀ D : Landing n,
      D.c≤nodeRadius i ∧ (evenPoly n).eval D.p<(evenPoly n).eval (nodeRadius i) ∧
        B*((n:ℝ)+1)<nodeSign i*U n j (nodeRadius i) := by
    apply eventually_all.mpr; intro i; by_cases h : 3 ≤ i.val
    · filter_upwards [exterior_node_heights h,U_large_node hj i h B] with n cut large
      exact fun _ D => ⟨(cut D).1,(cut D).2,large⟩
    · exact .of_forall fun _ h' => (h h').elim
  filter_upwards [early,late,six_radial_variation_signs,band_negative hj,offset] with n pre post nodes band off
  intro D
  let f := (evenPoly n).eval
  let h := fun i => f (nodeRadius i)
  let V := oneValleyVariations (evenPoly n) (slopePoly n) (oddPoly n j) D.p D.c
  have am : D.a∈Icc 0 D.p := ⟨D.a_pos.le,D.a_lt_p.le⟩
  obtain ⟨mid,inside,neg⟩ := D.shape.negative_band_test (g := slopePoly n) (Q := oddPoly n j) am D.attained (band D)
  have low (i : Fin 6) (hi : i.val<3) :
      0<nodeSign i*(V (h i)).1 ∧ 0<nodeSign i*(V (h i)).2 := by
    have data := pre i hi D
    dsimp only [V,h,f]; rw [D.shape.initial_values data.1 data.2]
    exact ⟨nodes j i,nodes j i⟩
  have high (i : Fin 6) (hi : 3 ≤ i.val) :
      0<nodeSign i*(V (h i)).1 ∧ 0<nodeSign i*(V (h i)).2 := by
    obtain ⟨whereR,height,large⟩ := post i hi D
    have est := abs_le.mp (off D)
    have sig : nodeSign i=1 ∨ nodeSign i= -1 := by fin_cases i <;> norm_num [nodeSign]
    have positive : 0<nodeSign i*(skippedOffset n j D+U n j (nodeRadius i)) := by
      rcases sig with eq|eq <;> rw [eq] at large ⊢ <;> linarith only [large,est.1,est.2]
    dsimp only [V,h,f]; rw [D.shape.exterior_values am D.attained whereR height]
    exact ⟨positive,positive⟩
  have loOrd {i k : Fin 6} (lt : i<k) (small : k.val<3) : h i<h k :=
    D.shape.firstRise (pre i (by omega) D).1 (pre k small D).1 (nodeRadius_strictMono lt)
  have hiOrd {i k : Fin 6} (lt : i<k) (big : 3 ≤ i.val) : h i<h k :=
    D.shape.lastRise (post i big D).1 (post k (by omega) D).1 (nodeRadius_strictMono lt)
  let H : Fin 7 → ℝ := ![h 0,h 1,h 2,mid,h 3,h 4,h 5]
  have inc : StrictMono H := by
    apply Fin.strictMono_iff_lt_succ.mpr; intro i
    fin_cases i
    · exact loOrd (i := 0) (k := 1) (by decide) (by decide)
    · exact loOrd (i := 1) (k := 2) (by decide) (by decide)
    · exact (pre 2 (by decide) D).2.trans inside.1
    · exact inside.2.trans (post 3 (by decide) D).2.1
    · exact hiOrd (i := 3) (k := 4) (by decide) (by decide)
    · exact hiOrd (i := 4) (k := 5) (by decide) (by decide)
  have fall : f D.c<f D.p := D.shape.descent (left_mem_Icc.mpr D.shape.crest_lt_floor.le)
    (right_mem_Icc.mpr D.shape.crest_lt_floor.le) D.shape.crest_lt_floor
  have reg (i : Fin 7) : H i≠f D.c ∧ H i≠f D.p := by
    have early (k : Fin 6) (hk : k.val<3) : h k≠f D.c ∧ h k≠f D.p :=
      ⟨(pre k hk D).2.ne,((pre k hk D).2.trans fall).ne⟩
    have late (k : Fin 6) (hk : 3≤k.val) : h k≠f D.c ∧ h k≠f D.p :=
      ⟨(fall.trans (post k hk D).2.1).ne',(post k hk D).2.1.ne'⟩
    fin_cases i
    · exact early 0 (by decide)
    · exact early 1 (by decide)
    · exact early 2 (by decide)
    · exact ⟨inside.1.ne',inside.2.ne⟩
    · exact late 3 (by decide)
    · exact late 4 (by decide)
    · exact late 5 (by decide)
  refine ⟨H,inc,fun i => (evenPoly_pos n (nodeRadius_positive 0)).trans_le (inc.monotone (Fin.zero_le i)),reg,?_⟩
  intro i
  change 0<(-1:ℝ)^i.val*(V (H i)).1 ∧ 0<(-1:ℝ)^i.val*(V (H i)).2
  fin_cases i
  · simpa [H,nodeSign] using low 0 (by decide)
  · simpa [H,nodeSign] using low 1 (by decide)
  · simpa [H,nodeSign] using low 2 (by decide)
  · simpa [H,V,show (-1:ℝ)^3 = -1 by norm_num] using neg
  · simpa [H,nodeSign,show (-1:ℝ)^4 = 1 by norm_num] using high 3 (by decide)
  · simpa [H,nodeSign,show (-1:ℝ)^5 = -1 by norm_num] using high 4 (by decide)
  · simpa [H,nodeSign,show (-1:ℝ)^6 = 1 by norm_num] using high 5 (by decide)

/-- One sufficiently large degree serves all four shift choices. All
three branch inverses and the common negative band test are constructed. -/
theorem six_six_regular_variation_changes :
    ∀ᶠ n : ℕ in atTop, ∃ D : Landing n, ∀ j : Fin 4, ∃ H : Fin 7 → ℝ, StrictMono H ∧
      (∀ i, 0<H i) ∧ (∀ i, H i≠(evenPoly n).eval D.c ∧ H i≠(evenPoly n).eval D.p) ∧ ∀ i,
      let V := oneValleyVariations (evenPoly n) (slopePoly n) (oddPoly n j) D.p D.c (H i)
      0<(-1:ℝ)^i.val*V.1 ∧ 0<(-1:ℝ)^i.val*V.2 := by
  filter_upwards [physical_landing,eventually_all.mpr positive_lists_at_shift] with n data tests
  obtain ⟨D⟩ := data
  exact ⟨D,fun j => tests j D⟩

theorem six_six_variation_changes :
    ∀ᶠ n : ℕ in atTop, ∃ D : Landing n, ∀ j : Fin 4, ∃ H : Fin 7 → ℝ, StrictMono H ∧
      (∀ i, 0<H i) ∧ ∀ i,
      let V := oneValleyVariations (evenPoly n) (slopePoly n) (oddPoly n j) D.p D.c (H i)
      0<(-1:ℝ)^i.val*V.1 ∧ 0<(-1:ℝ)^i.val*V.2 := by
  filter_upwards [six_six_regular_variation_changes] with n good
  obtain ⟨D,tests⟩ := good
  refine ⟨D,fun j => ?_⟩
  obtain ⟨H,inc,pos,_,sign⟩ := tests j
  exact ⟨H,inc,pos,sign⟩

end SparseLienard.R48Valley
