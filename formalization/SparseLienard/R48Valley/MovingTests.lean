import SparseLienard.TrackedValleyArcs
import SparseLienard.SymmetricVariation
import SparseLienard.R48Valley.PolynomialData

/-! Seven regular positive heights on the literal frozen profiles. Both
sums of moving slow-divergence integrals have strict symmetric differences
at the same parameters, including bounded lower-order seed perturbations. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology
set_option maxRecDepth 12000
attribute [local irreducible] evenPoly oddPoly slopePoly

/-- Both signs concern integrals on the continued arcs of the perturbed
polynomials. The true cutoff action and the physical intercept require
the further inward-envelope identification. -/
theorem isolated_moving_arc_signs : ∀ᶠ n : ℕ in atTop, ∃ D : Landing n, ∀ j : Fin 4,
    let E := evenPoly n
    let Q := oddPoly n j
    let R : ℝ[X] := X^(129*n)
    ∃ H : Fin 7 → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧
      ∃ v : Fin 7 → ℝ, (∀ i, 0<v i ∧ E.eval (v i)=H i ∧
        (H i<E.eval D.c → v i∈Icc 0 D.p) ∧ (¬H i<E.eval D.c → D.c<v i)) ∧
      ∃ C : Fin 7 → MovingLevel E.derivative Q.derivative R.derivative (fun _ => 0) D.c,
      ∃ A : (i : Fin 7) → MovingLevel E Q R (fun z => perturbedProfile E Q R z ((C i).point z)) D.a,
      ∃ W : (i : Fin 7) → MovingLevel E Q R (fun _ => H i) (v i),
        ∀ B : ℝ, 0≤B → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u : ℝ, |u|≤B*t^2 → ∀ i,
          let I := valleyArcPair E Q R D.p D.c (H i) (C i).point (A i).point (W i).point
          0<(-1:ℝ)^i.val*((I (t,u)).1-(I (-t,-u)).1) ∧
          0<(-1:ℝ)^i.val*((I (t,u)).2-(I (-t,-u)).2) := by
  filter_upwards [six_six_regular_variation_changes,eventually_gt_atTop (0:ℕ)] with n good hn
  obtain ⟨D,tests⟩ := good
  refine ⟨D,fun j => ?_⟩
  let E := evenPoly n
  let Q := oddPoly n j
  let R : ℝ[X] := X^(129*n)
  obtain ⟨H,inc,pos,avoid,sign⟩ := tests j
  have tail : Tendsto E.eval atTop atTop := by
    have large := (tendsto_pow_atTop (α := ℝ) (show 258*n+774≠0 by omega)).const_mul_atTop
      (div_pos (η_pos n) (by norm_num : (0:ℝ)<36))
    exact tendsto_atTop_mono' atTop ((eventually_ge_atTop (1:ℝ)).mono fun x hx => isolated_tail hn x hx) large
  have ez : E.eval 0=0 := by simp [E,evenPoly_eval]
  have gz : (slopePoly n).eval 0=0 := by
    simp [slopePoly,shiftedSlope,shiftedProfile_eval,zero_pow (show e n≠0 by dsimp [e]; omega)]
  have r2 : X^2∣R := pow_dvd_pow X (by omega)
  obtain ⟨_,_,q2,_⟩ := isolated_depth_data hn (show j.val≤3 by omega)
  obtain ⟨crit,_,simple⟩ := D.simple_extrema hn
  have each (i : Fin 7) := one_valley_moving_actions D.shape tail ez gz (slopePoly_spec n) q2 r2 crit simple.ne'
    ⟨D.a_pos,D.a_lt_p⟩ D.attained (pos i) (avoid i).1 (avoid i).2
  choose v vp vh low high C A W variation using each
  refine ⟨H,inc,pos,v,fun i => ⟨vp i,vh i,low i,high i⟩,C,A,W,?_⟩
  intro B bn
  let I := fun (i : Fin 7) => valleyArcPair E Q R D.p D.c (H i) (C i).point (A i).point (W i).point
  have signed (i : Fin 7) : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u : ℝ, |u|≤B*t^2 →
      0<(-1:ℝ)^i.val*((I i (t,u)).1-(I i (-t,-u)).1) ∧
      0<(-1:ℝ)^i.val*((I i (t,u)).2-(I i (-t,-u)).2) := by
    have left := uniform_flat_central_sign (F := fun z => (I i z).1) (sign i).1
      (fun s sd sz => (variation i s sd sz).1) bn
    have right := uniform_flat_central_sign (F := fun z => (I i z).2) (sign i).2
      (fun s sd sz => (variation i s sd sz).2) bn
    exact (left.and right).mono fun t data u hu => ⟨data.1 u hu,data.2 u hu⟩
  exact (eventually_all.mpr signed).mono fun t data u hu i => data i u hu

end SparseLienard.R48Valley
