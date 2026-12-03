import SparseLienard.Portrait26.Parameters
import SparseLienard.SparsePolynomial

noncomputable section
namespace SparseLienard.Portrait26

open Certificate Polynomial

inductive Input | beta | alpha | radius deriving DecidableEq, Repr
def input (b a r : ℝ) : Input → ℝ
  | .beta => b
  | .alpha => a
  | .radius => r

def boxes (b a r : Box) : Input → Box
  | .beta => b
  | .alpha => a
  | .radius => r

def N : ℚ := 2^48
def C : ℚ := 2^256
def ε : ℚ := 1/(C*N^13)^2
def R : ℚ := 9/4
def D : ℚ := 2^29

theorem epsilon_exact : ε = 1/2^1760 := by decide +kernel

/-- In seed units the polynomial is multiplied by N^14 and evaluated at X/N. -/
def terms (σ : ℚ) (seed : Bool) : Terms Input :=
  let scale (k : ℕ) : ℚ := if seed then N^14/N^k else 1
  let odd (k : ℕ) (q : ℚ) := Expr.const (scale k * σ * q/N) * Expr.var Input.beta
  [(7, Expr.const (-(scale 7 * σ)/N^7) * Expr.var .alpha),
   (13, odd 13 1), (14, .const (scale 14)), (15, odd 15 (-3959/3375)),
   (24, .const (scale 24 * (-467/80))), (25, odd 25 (17/125)),
   (26, .const (scale 26 * (97/20)))]

def profile (σ : ℚ) (seed : Bool) (a : ℝ) : ℝ[X] :=
  (terms σ seed).polynomial (input B a 0)

def support26 : Finset ℕ := {7,13,14,15,24,25,26}

theorem literal_profile (σ : ℚ) (a x : ℝ) :
    (profile σ false a).eval x =
      x^14 - 467/80*x^24 + 97/20*x^26 +
      σ*(B/N)*(x^13-3959/3375*x^15+17/125*x^25) - σ*a/(N:ℝ)^7*x^7 := by
  simp [profile, terms, Terms.polynomial, input]
  ring

theorem seed_profile (σ : ℚ) (a x : ℝ) :
    (profile σ true a).eval x = (N:ℝ)^14 * (profile σ false a).eval (x/N) := by
  rw [literal_profile]
  simp [profile, terms, Terms.polynomial, input]
  have hn : (N:ℝ) ≠ 0 := by norm_num [N]
  field_simp
  ring

theorem exact_support {a : ℝ} (ha : parameterBox.Contains a) :
    (profile 1 false a).support = support26 := by
  have hB : B ≠ 0 := (zero_lt_one.trans B_bounds.1).ne'
  have hα := (parameter_bounds ha).1.ne'
  classical
  ext k
  rw [Polynomial.mem_support_iff]
  simp only [profile, terms, Bool.false_eq_true, ↓reduceIte, Terms.polynomial, coeff_add,
    coeff_monomial_apply, add_zero]
  by_cases h : k ∈ support26
  · simp [support26] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [input, support26, N, hB, hα]
  · have ne : ∀ n ∈ support26, n ≠ k := fun n hn e => h (e ▸ hn)
    simp [h, ne _ (show 7 ∈ support26 by decide), ne _ (show 13 ∈ support26 by decide),
      ne _ (show 14 ∈ support26 by decide), ne _ (show 15 ∈ support26 by decide),
      ne _ (show 24 ∈ support26 by decide), ne _ (show 25 ∈ support26 by decide),
      ne _ (show 26 ∈ support26 by decide)]

theorem cardinal_degree {a : ℝ} (ha : parameterBox.Contains a) :
    (profile 1 false a).support.card = 7 ∧ (profile 1 false a).natDegree = 26 := by
  rw [exact_support ha]
  constructor
  · decide +kernel
  · apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      apply notMem_support_iff.mp
      rw [exact_support ha]
      intro mem
      exact (show ∀ k ∈ support26, k ≤ 26 by decide +kernel) n mem |>.not_gt hn
    · apply le_natDegree_of_ne_zero
      apply mem_support_iff.mp
      rw [exact_support ha]
      decide +kernel

inductive Quantity | value | slope | action deriving Repr, DecidableEq

def expression (k : Quantity) (σ : ℚ) (seed : Bool) : Expr Input :=
  let ts := terms σ seed
  let p := match k with
    | .value => ts
    | .slope => ts.slope
    | .action => ts.action
  p.atArg (.var .radius)

def quantity (k : Quantity) (σ : ℚ) (seed : Bool) (a r : ℝ) : ℝ :=
  match k with
  | .value => (profile σ seed a).eval r
  | .slope => (profile σ seed a).derivative.eval r
  | .action => ((terms σ seed).action.polynomial (input B a 0)).eval r

theorem eval_expression (k : Quantity) (σ : ℚ) (seed : Bool) (a r : ℝ) :
    (expression k σ seed).value (input B a r) = quantity k σ seed a r := by
  cases k
  · exact Terms.value_atArg _ _ _
  · simp only [expression, Terms.value_atArg, Terms.polynomial_slope]
    rfl
  · exact Terms.value_atArg _ _ _

def evaluate (k : Quantity) (σ : ℚ) (seed : Bool) (a r : Box) : Box :=
  (expression k σ seed).enclose (boxes bBox a r)

theorem evaluate_sound {a r : ℝ} {A T : Box} (ha : A.Contains a) (hr : T.Contains r)
    (k : Quantity) (σ : ℚ) (seed : Bool) :
    (evaluate k σ seed A T).Contains (quantity k σ seed a r) := by
  rw [← eval_expression]
  apply Expr.sound (v := input B a r)
  intro i
  cases i
  · exact B_mem
  · exact ha
  · exact hr

theorem action_difference {a r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) (σ : ℚ) (seed : Bool) :
    (∫ x in r..t, (quantity .slope σ seed a x)^2/x) =
      quantity .action σ seed a t - quantity .action σ seed a r := by
  apply Terms.action_integral _ _ hr hrt
  intro p hp
  simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

end SparseLienard.Portrait26
