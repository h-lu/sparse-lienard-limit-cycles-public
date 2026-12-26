module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.LocalLaunch
public import SparseLienard.SmallDisk
public import SparseLienard.ProfileOrder
public import SparseLienard.OrderedReturnPrefix
public import SparseLienard.SeedBalanceSign

public section

/-! A strict radial profile order near the origin gives the actual sign
of all sufficiently small ordinary half-returns. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology
attribute [local irreducible] field lowerHit

theorem small_launch_profile_sign {P : ℝ[X]} (dvd : X^2∣P)
    (order : ∀ᶠ r : ℝ in 𝓝[>] 0, P.eval r<P.eval (-r)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, SignedOrdinaryHits P h 1 := by
  obtain ⟨δ,dp,localOrder⟩ := Metric.mem_nhdsWithin_iff.mp order
  obtain ⟨zero,atZero⟩ := (double_zero_iff _).mp dvd
  have deriv := hasDerivAt_iff_tendsto_slope_left_right.mp (P.hasDerivAt 0)
  have near := deriv.2.abs.eventually_lt_const (show |P.derivative.eval 0|<1/8 by rw [atZero,abs_zero]; norm_num)
  obtain ⟨r,rp,small⟩ := Metric.mem_nhdsWithin_iff.mp near
  let cutoff := min δ r/2
  have pos : 0<cutoff := half_pos (lt_min dp rp)
  filter_upwards [small_launch_halves dvd,self_mem_nhdsWithin,
    (eventually_lt_nhds pos).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))] with h flights hp limit
  have hp' : 0<h := hp
  have hδ : 2*h<δ := by dsimp only [cutoff] at limit; linarith only [limit,min_le_left δ r]
  have hr : 2*h<r := by dsimp only [cutoff] at limit; linarith only [limit,min_le_right δ r]
  obtain ⟨b,⟨F⟩⟩ := flights 1 (by simp)
  obtain ⟨c,⟨G⟩⟩ := flights (-1) (by simp)
  have bounded := F.radius_lt_of_small zero_lt_one (by norm_num) (δ := 2*h) (by positivity) (by ring_nf; rfl) (by
    intro x hx; rw [one_mul]
    rcases eq_or_lt_of_le hx.1 with eq|xp
    · rw [← eq,zero,abs_zero]; positivity
    · have bound := small (a := x) ⟨by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos xp]; exact hx.2.trans_lt hr,xp⟩
      change |slope P.eval 0 x|<1/8 at bound
      simp only [slope_def_field,zero,sub_zero,abs_div,abs_of_pos xp] at bound
      have := (div_lt_iff₀ xp).mp bound
      linarith only [this,hx.2])
  have less := F.lower_lt_of_profile G zero_lt_one (by norm_num) (by norm_num) dvd (by
    intro t ht
    have x := F.side t ht
    have y := bounded t ht
    simp only [one_mul,neg_one_mul] at x y ⊢
    exact localOrder ⟨by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos x]; exact y.trans hδ,x⟩)
  exact ⟨c,b,⟨G⟩,⟨F⟩,by simpa only [one_mul] using sub_pos.mpr less⟩

/-- The first bounded seed endpoint on the actual balanced trinomial, for
every positive seed amplitude and every allowed odd exponent. -/
theorem balanced_trinomial_small_sign {m : ℕ} (hm : 2 ≤ m) (odd : Odd m) {a b : ℝ} (ap : 0<a) (bp : 0<b) :
    let E := C a*X^(2*m)+C b*X^(2*m-1)
    let P := E+C (balanceCoefficient E 1 m)*X^m
    ∀ᶠ h : ℝ in 𝓝[>] 0, SignedOrdinaryHits P h 1 := by
  let E := C a*X^(2*m)+C b*X^(2*m-1)
  let lam := balanceCoefficient E 1 m
  have neg : lam<0 := trinomial_balance_negative hm odd ap bp zero_lt_one
  have dvd : X^2∣E := dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _) (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)
  apply small_launch_profile_sign (add_monomial_double_zero dvd hm lam)
  have ev : Even (2*m) := even_two_mul _
  have od : Odd (2*m-1) := Nat.Even.sub_odd (by omega) ev (by decide : Odd 1)
  have con : Continuous (fun x : ℝ => b*x^(m-1)+lam) := by fun_prop
  have near := con.continuousAt.eventually_lt_const (show b*(0:ℝ)^(m-1)+lam<0 by simp [show m-1≠0 by omega,neg])
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x less xp
  have pos : 0<x := xp
  have pow : x^(2*m-1)=x^(m-1)*x^m := by rw [← pow_add]; congr 1; omega
  have small := mul_neg_of_neg_of_pos less (pow_pos pos m)
  simp only [E,eval_add,eval_C_mul,eval_pow,eval_X,ev.neg_pow,od.neg_pow,odd.neg_pow,pow]
  change a*x^(2*m)+b*(x^(m-1)*x^m)+lam*x^m<a*x^(2*m)+b*(-(x^(m-1)*x^m))+lam*(-(x^m))
  linarith only [small]

end SparseLienard
