module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.SimultaneousFold
public import SparseLienard.PreparedOrdinaryRate

public section

/-! The matched ascending and reference orbits in the unscaled classical
field, and the two ordinary half-flights at the shared M3 upper launch. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Polynomial Hilbert16Target
attribute [local irreducible] field lowerHit turnPotential
set_option maxHeartbeats 650000

private theorem unscaled_potential {P : ℝ[X]} {d m : ℕ} {R σ h b : ℝ} {w : Controls}
    (dvd : X^2∣P) (hd : 2≤d) (mm : 2 ≤ m) (rp : 0<R)
    (F : HalfFlight (field (normalized P d m R w) (foldEpsilon d R)) σ h b) :
    turnPotential (literal P d m R w) 1 σ (R^d*h)=R^2*turnPotential (normalized P d m R w) (foldEpsilon d R) σ h := by
  have pos := pow_pos rp d
  have un : rescaled (normalized P d m R w) R (R^d)=literal P d m R w := by
    apply Polynomial.funext; intro x
    simp only [normalized,eval_rescaled,div_inv_eq_mul,div_mul_cancel₀ _ rp.ne',mul_inv_cancel_left₀ pos.ne']
  have clock : foldEpsilon d R*(R^d/R)^2=1 := by unfold foldEpsilon; field_simp
  have eq := F.turnPotential_rescale (sq_pos_of_pos (div_pos rp pos))
    ((double_zero_iff _).mp (normalized_double_zero dvd hd mm R w)).1 rp pos
  rwa [un,clock] at eq

/-- Two distinct periodic images in the same literal polynomial field.
The right and left M3 turns start at one physical upper ordinate and have
turning ordinates zero and s. -/
theorem matched_physical_orbits {P : ℝ[X]} {d m : ℕ} {R H s a l r : ℝ} {w : Controls}
    (dvd : X^2∣P) (hd : 2≤d) (mm : 2 ≤ m) (rp : 0<R) (ap : 0<a) (a1 : a<1)
    (A : AscendingMark (literal P d m R w) 1 (R*a) (R*l) (R*r))
    (B : OuterPair (normalized P d m R w) (foldEpsilon d R) H (s/R^d))
    (far : 1<B.zPlus)
    (gap : turnPotential (normalized P d m R w) (foldEpsilon d R) 1 B.plus.upper<
      turnPotential (normalized P d m R w) (foldEpsilon d R) 1 B.plus.reference)
    (m1 : ascentResidual A=0) (m2 : B.plus.reference=B.minus.reference) (m3 : B.plus.upper=B.minus.upper) :
    let W := literal P d m R w
    ∃ (S : DescendingMark W 1 1 (R^d*H) (R*B.zPlus))
      (T : DescendingMark W 1 (-1) (R^d*H) (R*B.zMinus)),
      S.flight.path S.time 1=0 ∧ T.flight.path T.time 1=s ∧ S.upper=T.upper ∧ S.reference=T.reference ∧
      ∃ O₁ O₂ : Set Plane, O₁≠O₂ ∧ PeriodicOrbit (field W 1) O₁ ∧ O₁∩upperAxis={axis A.height} ∧
        PeriodicOrbit (field W 1) O₂ ∧ O₂∩upperAxis={axis S.reference} := by
  let W := literal P d m R w
  let F := normalized P d m R w
  let ε := foldEpsilon d R
  have zero := ((double_zero_iff _).mp (literal_double_zero dvd hd mm R w)).1
  have zF := ((double_zero_iff _).mp (normalized_double_zero dvd hd mm R w)).1
  have ep : 0<ε := sq_pos_of_pos (div_pos rp (pow_pos rp d))
  obtain ⟨S,T,shot,shift,su,sr,tu,tr⟩ := B.literal_trajectories dvd hd mm rp
  have upper := su.trans ((congrArg (R^d*·) m3).trans tu.symm)
  have ref := sr.trans ((congrArg (R^d*·) m2).trans tr.symm)
  have hits := sub_eq_zero.mp m1
  have left : HalfFlight (field W 1) (-1) A.height (lowerHit (field W 1) 1 A.height) := hits ▸ A.left
  obtain ⟨O₁,p₁,axis₁⟩ := periodicOrbit_of_halves zero A.right left
  have later : HalfFlight (field W 1) (-1) S.reference (-(R^d*H)) := ref ▸ T.refFlight
  obtain ⟨O₂,p₂,axis₂⟩ := periodicOrbit_of_halves zero S.refFlight later
  have low := A.right.turnRadius_sq zero_lt_one zero
  rw [A.right.turnRadius_eq zero_lt_one (by norm_num) zero A.right_inside A.right_turn,one_mul,A.prescribed] at low
  have mark := B.plus.flight.turnRadius_sq ep zF
  rw [B.plus.radius] at mark
  have high := unscaled_potential dvd hd mm rp B.plus.refFlight
  rw [← sr] at high
  have nearer := pow_lt_pow_left₀ (a1.trans far) ap.le (by decide : (2:ℕ)≠0)
  have separated : A.height≠S.reference := by
    intro eq
    rw [eq,high,mul_pow] at low
    have comp : a^2<2*turnPotential F ε 1 B.plus.reference := by linarith only [nearer,mark,gap]
    have := mul_lt_mul_of_pos_left comp (sq_pos_of_pos rp)
    linarith only [this,low]
  refine ⟨S,T,shot,shift,upper,ref,O₁,O₂,?_,p₁,axis₁,p₂,axis₂⟩
  intro eq
  rw [eq,axis₂] at axis₁
  exact separated (axis_injective (singleton_injective axis₁).symm)

end SparseLienard.R48Fold
