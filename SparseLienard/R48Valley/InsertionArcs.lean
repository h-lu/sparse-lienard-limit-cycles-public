module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OldArcContinuation
public import SparseLienard.CappedWeight
public import SparseLienard.R48Valley.InsertedPolynomials

public section

/-! Continuation at an old simple extremum, landing, and height test
for the four literal powers added in the frozen insertion. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology

theorem inserted_even_expansion (P : ℝ[X]) (α : ℝ) (n : ℕ) (S : ℝ) :
    let d := e n+2
    insertedEvenPoly P α n S=perturbedPolynomial (P+C α*X^d) (X^(d+516)) (X^(d+774))
      (α*(η n-3)/S^516,α*2/S^774) := by
  simp [insertedEvenPoly,scaledBlock,Fin.sum_univ_three,evenCoeff,evenOffset,perturbedPolynomial]
  ring

theorem inserted_odd_expansion (Q : ℝ[X]) (β : ℝ) (n j : ℕ) (S : ℝ) :
    let p := e n+(1+2*j)
    insertedOddPoly Q β n j S=perturbedPolynomial (Q+C β*X^p) (X^(p+258)) (X^(p+(774-2*j)))
      (β*(-(9/8+q n))/S^258,β*(1/8)/S^(774-2*j)) := by
  simp [insertedOddPoly,scaledBlock,Fin.sum_univ_three,oddCoeff,oddOffset,perturbedPolynomial]
  ring

/-- Along the full scale filter, a fixed old regular test and a
completed old arc have their old Wronskian limits. The continued
critical point remains simple and has the same curvature sign. -/
theorem old_arc_after_insertion (P Q g : ℝ[X]) (α β : ℝ) (n : ℕ) (j : Fin 4) {c a v h : ℝ} :
    let E := P+C α*X^(e n+2)
    let W := Q+C β*X^(e n+(1+2*j.val))
    (∀ x, x*g.eval x=E.derivative.eval x) →
    E.derivative.eval c=0 → E.derivative.derivative.eval c≠0 → E.eval a=E.eval c →
    E.derivative.eval a≠0 → E.eval v=h → E.derivative.eval v≠0 →
    ∃ G : ℝ → ℝ[X], (∀ S x, x*(G S).eval x=(insertedEvenPoly P α n S).derivative.eval x) ∧
      ∃ cut land test : ℝ → ℝ,
        Tendsto cut atTop (𝓝 c) ∧ Tendsto land atTop (𝓝 a) ∧ Tendsto test atTop (𝓝 v) ∧
        (∀ᶠ S : ℝ in atTop, let f := insertedEvenPoly P α n S
          f.derivative.eval (cut S)=0 ∧ 0<f.derivative.derivative.eval (cut S)*E.derivative.derivative.eval c ∧
          f.eval (land S)=f.eval (cut S) ∧ f.eval (test S)=h) ∧
        (let U := fun S x => radialVariation (G S) (insertedOddPoly Q β n j.val S) x
         Tendsto (fun S => U S (test S)) atTop (𝓝 (radialVariation g W v)) ∧
         Tendsto (fun S => U S (cut S)) atTop (𝓝 (radialVariation g W c)) ∧
         Tendsto (fun S => U S (land S)+(G S).eval (land S)*(insertedOddPoly Q β n j.val S).eval (cut S)) atTop
           (𝓝 (radialVariation g W a+g.eval a*W.eval c))) := by
  dsimp only
  intro gd critical simple atA reg atV vr
  let d := e n+2
  let p := e n+(1+2*j.val)
  let E := P+C α*X^d
  let W := Q+C β*X^p
  let z := fun S : ℝ => (α*(η n-3)/S^516,α*2/S^774)
  let w := fun S : ℝ => (β*(-(9/8+q n))/S^258,β*(1/8)/S^(774-2*j.val))
  have vanish (b : ℝ) (k : ℕ) (kp : 0<k) : Tendsto (fun S : ℝ => b/S^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop kp.ne')
  have zl : Tendsto z atTop (𝓝 0) := (vanish _ _ (by decide : 0<516)).prodMk_nhds (vanish _ _ (by decide : 0<774))
  have wl : Tendsto w atTop (𝓝 0) := (vanish _ _ (by decide : 0<258)).prodMk_nhds
    (vanish _ _ (show 0<774-2*j.val by have := j.isLt; omega))
  obtain ⟨g₁,g₁d⟩ := exists_radial_slope (P := (X^(d+516) : ℝ[X])) (pow_dvd_pow X (by omega)) 1
  obtain ⟨g₂,g₂d⟩ := exists_radial_slope (P := (X^(d+774) : ℝ[X])) (pow_dvd_pow X (by omega)) 1
  simp only [one_mul] at g₁d g₂d
  let G := fun S => perturbedPolynomial g g₁ g₂ (z S)
  have eqE (S : ℝ) : insertedEvenPoly P α n S=perturbedPolynomial E (X^(d+516)) (X^(d+774)) (z S) := inserted_even_expansion ..
  have eqW (S : ℝ) : insertedOddPoly Q β n j.val S=perturbedPolynomial W (X^(p+258)) (X^(p+(774-2*j.val))) (w S) := inserted_odd_expansion ..
  obtain ⟨C,A,V,cl,al,vl,roots,limV,limC,limB⟩ := continued_old_arc E (X^(d+516)) (X^(d+774))
    g g₁ g₂ W (X^(p+258)) (X^(p+(774-2*j.val))) zl wl critical simple atA reg atV vr
  refine ⟨G,?_,C,A,V,cl,al,vl,?_,?_⟩
  · intro S x
    simp only [eqE,perturbedPolynomial_derivative,G,perturbedPolynomial_eval,perturbedProfile,mul_add]
    linear_combination gd x+(z S).1*g₁d x+(z S).2*g₂d x
  · simpa only [eqE] using roots
  · simpa only [eqW,G] using And.intro limV (And.intro limC limB)


/-- Every finite collection of strict signed sums of old arc terms keeps
its signs at a common scale. Test, floor and landing radii are continued
at their actual levels in the updated polynomial. Each sum may include
offsets contributed by any earlier arcs in the collection. -/
theorem finite_old_arc_signs_after_insertion {ι κ : Type*} [Fintype ι] [Nonempty ι] [Finite κ]
    (P Q g : ℝ[X]) (α β : ℝ) (n : ℕ) (j : Fin 4) (c a v h : ι → ℝ)
    (x y b : κ → ι → ℝ) (sign : κ → ℝ) :
    let E := P+C α*X^(e n+2)
    let W := Q+C β*X^(e n+(1+2*j.val))
    (∀ r, r*g.eval r=E.derivative.eval r) →
    (∀ i, E.derivative.eval (c i)=0 ∧ E.derivative.derivative.eval (c i)≠0 ∧
      E.eval (a i)=E.eval (c i) ∧ E.derivative.eval (a i)≠0 ∧
      E.eval (v i)=h i ∧ E.derivative.eval (v i)≠0) →
    (∀ k, 0<sign k*∑ i, (x k i*radialVariation g W (v i)+y k i*radialVariation g W (c i)+
      b k i*(radialVariation g W (a i)+g.eval (a i)*W.eval (c i)))) →
    ∃ G : ℝ → ℝ[X], (∀ S r, r*(G S).eval r=(insertedEvenPoly P α n S).derivative.eval r) ∧
      ∃ cut land test : ι → ℝ → ℝ,
        (∀ i, Tendsto (cut i) atTop (𝓝 (c i)) ∧ Tendsto (land i) atTop (𝓝 (a i)) ∧ Tendsto (test i) atTop (𝓝 (v i))) ∧
        ∀ᶠ S : ℝ in atTop, let F := insertedEvenPoly P α n S
          let W' := insertedOddPoly Q β n j.val S
          let U := radialVariation (G S) W'
          (∀ i, F.derivative.eval (cut i S)=0 ∧ 0<F.derivative.derivative.eval (cut i S)*E.derivative.derivative.eval (c i) ∧
            F.eval (land i S)=F.eval (cut i S) ∧ F.eval (test i S)=h i) ∧
          ∀ k, 0<sign k*∑ i, (x k i*U (test i S)+y k i*U (cut i S)+
            b k i*(U (land i S)+(G S).eval (land i S)*W'.eval (cut i S))) := by
  classical
  dsimp only
  intro gd pts old
  have all (i : ι) := old_arc_after_insertion P Q g α β n j gd
    (pts i).1 (pts i).2.1 (pts i).2.2.1 (pts i).2.2.2.1 (pts i).2.2.2.2.1 (pts i).2.2.2.2.2
  choose G weights cut land test cl al vl roots uv uc ub using all
  let G' := G (Classical.arbitrary ι)
  have eq (i : ι) (S : ℝ) : G i S=G' S :=
    radial_weight_unique (fun r => (weights i S r).trans (weights (Classical.arbitrary ι) S r).symm)
  simp only [eq] at uv uc ub
  refine ⟨G',weights _,cut,land,test,fun i => ⟨cl i,al i,vl i⟩,?_⟩
  have signed (k : κ) : ∀ᶠ S : ℝ in atTop, 0<sign k*∑ i,
      (x k i*radialVariation (G' S) (insertedOddPoly Q β n j.val S) (test i S)+
       y k i*radialVariation (G' S) (insertedOddPoly Q β n j.val S) (cut i S)+
       b k i*(radialVariation (G' S) (insertedOddPoly Q β n j.val S) (land i S)+
         (G' S).eval (land i S)*(insertedOddPoly Q β n j.val S).eval (cut i S))) := by
    apply Filter.Tendsto.eventually_const_lt (old k)
    apply Filter.Tendsto.const_mul
    exact tendsto_finsetSum _ (fun i _ => (((uv i).const_mul (x k i)).add ((uc i).const_mul (y k i))).add
      ((ub i).const_mul (b k i)))
  exact (eventually_all.mpr roots).and (eventually_all.mpr signed)

end SparseLienard.R48Valley
