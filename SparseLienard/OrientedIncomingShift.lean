module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ShiftedIncomingTests

@[expose] public section

/-! Physical incoming tests for either orientation of a common height shift. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

def OrientedDeepIncomingTest (P : ℝ[X]) (h t ω : ℝ) : Prop :=
  ∃ r l : ℝ, PhysicalIncomingMark P 1 h r ∧ PhysicalIncomingMark P (-1) (h+ω*t) l ∧
    |r-h|<t/4 ∧ |l-(h+ω*t)|<t/4 ∧ ω*(r-l)< -t/2

theorem oriented_deep_incoming {P : ℝ[X]} (dvd : X^2∣P) {d : ℝ} (dp : 2<d)
    (tails : ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∃ c>0, ∃ K : ℝ, ∀ x≥K, c*x^d≤P.eval (σ*x))
    {ω : ℝ} (side : ω=1 ∨ ω= -1) {t : ℝ} (tp : 0<t) :
    ∀ᶠ h : ℝ in atBot, OrientedDeepIncomingTest P h t ω := by
  obtain ⟨a,ap,K,ra⟩ := tails 1 (.inl rfl)
  obtain ⟨b,bp,M,lb⟩ := tails (-1) (.inr rfl)
  have up : (1:ℝ)*1=1 := by norm_num
  have um : (-1:ℝ)*(-1)=1 := by norm_num
  let R := polynomialIncomingFamily dvd zero_lt_one up ap dp ra
  let L := polynomialIncomingFamily dvd zero_lt_one um bp dp lb
  have rc : ContinuousOn (fun x : ℝ => P.eval (1*x)) (Ici 0) := by fun_prop
  have lc : ContinuousOn (fun x : ℝ => P.eval ((-1)*x)) (Ici 0) := by fun_prop
  have rl := R.intercept_atBot rc zero_le_one ap dp ra
  have ll := (L.intercept_atBot lc zero_le_one bp dp lb).comp (tendsto_atBot_add_const_right atBot (ω*t) tendsto_id)
  have tol : |(0:ℝ)|<t/4 := by rw [abs_zero]; positivity
  filter_upwards [rl.abs.eventually_lt_const tol,ll.abs.eventually_lt_const tol] with h hr hl
  refine ⟨_,_,(R.solves h).unit_physical_mark up ap (by linarith : 1<d) ra,
    (L.solves (h+ω*t)).unit_physical_mark um bp (by linarith : 1<d) lb,hr,hl,?_⟩
  change |R.intercept h-h|<t/4 at hr
  change |L.intercept (h+ω*t)-(h+ω*t)|<t/4 at hl
  change ω*(R.intercept h-L.intercept (h+ω*t))< -t/2
  rcases side with rfl|rfl <;> linarith only [(abs_lt.mp hr).1,(abs_lt.mp hr).2,(abs_lt.mp hl).1,(abs_lt.mp hl).2]

end SparseLienard
