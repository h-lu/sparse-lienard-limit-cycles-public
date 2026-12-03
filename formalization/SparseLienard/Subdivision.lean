import SparseLienard.SparsePolynomial

namespace SparseLienard.Certificate
open Polynomial

/-- A successful dyadic subdivision covers every real point of the original box. -/
def subdivide (test : Box → Bool) : ℕ → Box → Bool
  | 0, b => test b
  | n+1, b => if test b then true else
      let m := (b.lo+b.hi)/2
      subdivide test n ⟨b.lo,m⟩ && subdivide test n ⟨m,b.hi⟩

theorem subdivide_sound {test : Box → Bool} {n : ℕ} {b : Box}
    (cert : subdivide test n b = true) {x : ℝ} (hx : b.Contains x) :
    ∃ panel : Box, panel.Contains x ∧ test panel = true := by
  induction n generalizing b with
  | zero => exact ⟨b,hx,cert⟩
  | succ n ih =>
    unfold subdivide at cert
    split at cert
    · exact ⟨b,hx,by assumption⟩
    · simp only [Bool.and_eq_true] at cert
      obtain ⟨l,r⟩ := cert
      rcases le_total x (((b.lo+b.hi)/2 : ℚ) : ℝ) with left | right
      · exact ih l ⟨hx.1,left⟩
      · exact ih r ⟨right,hx.2⟩

namespace Terms

/-- The polynomial quotient of the second-order Taylor remainder of x^n. -/
noncomputable def quadratic (x r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => x*quadratic x r n + n*r^(n-1)

private theorem pow_remainder (x r : ℝ) (n : ℕ) :
    x^n-r^n-(n*r^(n-1))*(x-r) = (x-r)^2*quadratic x r n := by
  induction n with
  | zero => simp [quadratic]
  | succ n ih =>
    have shift : (n:ℝ)*r^(n-1)*r = n*r^n := by
      cases n with
      | zero => simp
      | succ m => simp only [Nat.add_one_sub_one, pow_succ r m]; ring
    rw [pow_succ x n,pow_succ r n,Nat.succ_sub_one,Nat.cast_succ,quadratic]
    linear_combination x*ih + (x-r)*shift

def quadraticBox (x r : Box) : ℕ → Box
  | 0 => .point 0
  | n+1 => (x.mul (quadraticBox x r n)).add ((Box.point n).mul (r.pow (n-1)))

theorem quadratic_sound {x r : ℝ} {T G : Box} (hx : T.Contains x) (hr : G.Contains r) (n : ℕ) :
    (quadraticBox T G n).Contains (quadratic x r n) := by
  induction n with
  | zero => exact ⟨by simp [quadraticBox,Box.point,quadratic],by simp [quadraticBox,Box.point,quadratic]⟩
  | succ n ih =>
    simpa only [quadraticBox,quadratic,Rat.cast_natCast] using
      ((hx.mul ih).add ((Box.mem_point (n:ℚ)).mul (hr.pow (n-1))))

variable {ι : Type}

noncomputable def remainder (v : ι → ℝ) (x r : ℝ) (p : Terms ι) : ℝ :=
  (p.map fun (n,a) => a.value v * quadratic x r n).sum

def remainderBox (v : ι → Box) (x r : Box) : Terms ι → Box
  | [] => .point 0
  | (n,a)::p => ((a.enclose v).mul (quadraticBox x r n)).add (remainderBox v x r p)

theorem remainder_sound {v : ι → ℝ} {B : ι → Box} (h : ∀ i, (B i).Contains (v i))
    {x r : ℝ} {T G : Box} (hx : T.Contains x) (hr : G.Contains r) (p : Terms ι) :
    (remainderBox B T G p).Contains (remainder v x r p) := by
  induction p with
  | nil => exact ⟨by simp [remainder,remainderBox,Box.point],by simp [remainder,remainderBox,Box.point]⟩
  | cons t p ih =>
    obtain ⟨n,a⟩ := t
    exact ((a.sound h).mul (quadratic_sound hx hr n)).add ih

theorem eval_remainder (v : ι → ℝ) (x r : ℝ) (p : Terms ι) :
    (p.polynomial v).eval x - (p.polynomial v).eval r - (p.polynomial v).derivative.eval r*(x-r)
    = (x-r)^2*remainder v x r p := by
  induction p with
  | nil => simp [polynomial,remainder]
  | cons t p ih =>
    obtain ⟨n,a⟩ := t
    simp only [polynomial,eval_add,derivative_add,eval_monomial,derivative_monomial]
    change _ = (x-r)^2 * (a.value v*quadratic x r n + remainder v x r p)
    linear_combination ih + a.value v * pow_remainder x r n

/-- Removing a power of the variable from each positive exponent
gives the next Horner coefficient of the Taylor quotient. -/
def lower (p : Terms ι) : Terms ι := p.map fun (n,c) => (n-1,c)

noncomputable def constantPart (v : ι → ℝ) (r : ℝ) : Terms ι → ℝ
  | [] => 0
  | (n,c)::p => c.value v * ((n-1 : ℕ)*r^(n-2)) + constantPart v r p

def constantPartBox (v : ι → Box) (r : Box) : Terms ι → Box
  | [] => .point 0
  | (n,c)::p => ((c.enclose v).mul ((Box.point (n-1 : ℕ)).mul
      (r.pow (n-2)))).add (constantPartBox v r p)

private theorem constantPart_sound {v : ι → ℝ} {B : ι → Box} (h : ∀ i, (B i).Contains (v i))
    {r : ℝ} {G : Box} (hr : G.Contains r) (p : Terms ι) :
    (constantPartBox B G p).Contains (constantPart v r p) := by
  induction p with
  | nil => exact Box.mem_point 0
  | cons t p ih =>
    obtain ⟨n,c⟩ := t
    simpa only [constantPartBox,constantPart,Rat.cast_natCast] using
      ((c.sound h).mul ((Box.mem_point ((n-1 : ℕ) : ℚ)).mul (hr.pow (n-2)))).add ih

private theorem remainder_step (v : ι → ℝ) (x r : ℝ) (p : Terms ι) :
    remainder v x r p = constantPart v r p + x*remainder v x r (lower p) := by
  induction p with
  | nil => simp [remainder,constantPart,lower]
  | cons t p ih =>
    obtain ⟨n,a⟩ := t
    change a.value v*quadratic x r n + remainder v x r p =
      (a.value v*((n-1 : ℕ)*r^(n-2)) + constantPart v r p) +
      x*(a.value v*quadratic x r (n-1) + remainder v x r (lower p))
    have mon : quadratic x r n = x*quadratic x r (n-1) + (n-1 : ℕ)*r^(n-2) := by
      cases n with
      | zero => simp [quadratic]
      | succ k => rfl
    rw [mon,ih]
    ring

/-- Group powers of the moving radius before evaluating an interval.
This preserves cancellations in the Taylor quotient's coefficients. -/
def groupedBox (v : ι → Box) (x r : Box) : ℕ → Terms ι → Box
  | 0,p => remainderBox v x r p
  | k+1,p => (constantPartBox v r p).add (x.mul (groupedBox v x r k (lower p)))

theorem grouped_sound {v : ι → ℝ} {B : ι → Box} (h : ∀ i, (B i).Contains (v i))
    {x r : ℝ} {T G : Box} (hx : T.Contains x) (hr : G.Contains r) (k : ℕ) (p : Terms ι) :
    (groupedBox B T G k p).Contains (remainder v x r p) := by
  induction k generalizing p with
  | zero => exact remainder_sound h hx hr p
  | succ k ih =>
    rw [remainder_step]
    exact (constantPart_sound h hr p).add (hx.mul (ih (lower p)))

end Terms
end SparseLienard.Certificate
