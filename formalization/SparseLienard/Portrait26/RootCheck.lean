import SparseLienard.Portrait26.Profile

namespace SparseLienard.Portrait26
open Certificate Set

/-- A rational strict bracket valid for every coefficient and target level
in their respective boxes. The Boolean orientation distinguishes a descending crossing. -/
def rootCheck (k : Quantity) (σ : ℚ) (seed rising : Bool) (A T H : Box) : Bool :=
  let l := evaluate k σ seed A (.point T.lo)
  let u := evaluate k σ seed A (.point T.hi)
  decide (T.lo < T.hi) &&
    if rising then decide (l.hi < H.lo ∧ H.hi < u.lo)
    else decide (u.hi < H.lo ∧ H.hi < l.lo)

theorem rootCheck_sound {k σ seed rising A T H} (test : rootCheck k σ seed rising A T H = true)
    {α y : ℝ} (ha : A.Contains α) (hy : H.Contains y) :
    ∃ t, T.Contains t ∧ quantity k σ seed α t = y := by
  have l := evaluate_sound ha (Box.mem_point T.lo) k σ seed
  have r := evaluate_sound ha (Box.mem_point T.hi) k σ seed
  have cont : Continuous (quantity k σ seed α) := by
    cases k <;> apply Polynomial.continuous
  cases rising <;> simp [rootCheck] at test
  · obtain ⟨ord, below, above⟩ := test
    apply intermediate_value_Icc' (by exact_mod_cast ord.le) cont.continuousOn
    exact ⟨(r.2.trans (by exact_mod_cast below.le)).trans hy.1,
      (hy.2.trans (by exact_mod_cast above.le)).trans l.1⟩
  · obtain ⟨ord, below, above⟩ := test
    apply intermediate_value_Icc (by exact_mod_cast ord.le) cont.continuousOn
    exact ⟨(l.2.trans (by exact_mod_cast below.le)).trans hy.1,
      (hy.2.trans (by exact_mod_cast above.le)).trans r.1⟩

structure ShapeBoxes where
  seedMin : Box
  crest : Box
  floorRadius : Box
  landing : Box
  deriving Repr

def checkShape (σ : ℚ) (G : ShapeBoxes) : Bool :=
  rootCheck .slope σ false true parameterBox G.seedMin (.point 0) &&
  rootCheck .slope σ false false parameterBox G.crest (.point 0) &&
  rootCheck .slope σ false true parameterBox G.floorRadius (.point 0) &&
  rootCheck .value σ false true parameterBox G.landing
    (evaluate .value σ false parameterBox G.floorRadius) &&
  decide (0 < G.seedMin.lo ∧ G.seedMin.hi < G.landing.lo ∧ G.landing.hi < G.crest.lo ∧
    G.crest.hi < G.floorRadius.lo ∧ G.floorRadius.hi < 2)

structure Shape (σ : ℚ) (α : ℝ) (G : ShapeBoxes) where
  ρ : ℝ
  p : ℝ
  c : ℝ
  a : ℝ
  ρ_mem : G.seedMin.Contains ρ
  p_mem : G.crest.Contains p
  c_mem : G.floorRadius.Contains c
  a_mem : G.landing.Contains a
  ρ_critical : quantity .slope σ false α ρ = 0
  p_critical : quantity .slope σ false α p = 0
  c_critical : quantity .slope σ false α c = 0
  a_level : quantity .value σ false α a = quantity .value σ false α c
  ordered : 0 < ρ ∧ ρ < a ∧ a < p ∧ p < c ∧ c < 2

theorem checkShape_sound {σ G} (cert : checkShape σ G = true)
    {α : ℝ} (ha : parameterBox.Contains α) : Nonempty (Shape σ α G) := by
  simp only [checkShape, Bool.and_eq_true, decide_eq_true_eq] at cert
  obtain ⟨⟨⟨⟨tρ,tp⟩,tc⟩,ta⟩,ord⟩ := cert
  obtain ⟨ρ,hρ,eρ⟩ := rootCheck_sound tρ ha (Box.mem_point 0)
  obtain ⟨p,hp,ep⟩ := rootCheck_sound tp ha (Box.mem_point 0)
  obtain ⟨c,hc,ec⟩ := rootCheck_sound tc ha (Box.mem_point 0)
  obtain ⟨a,hat,ea⟩ := rootCheck_sound ta ha (evaluate_sound ha hc .value σ false)
  obtain ⟨i,j,k,l,m⟩ := ord
  exact ⟨⟨ρ,p,c,a,hρ,hp,hc,hat,by simpa using eρ,by simpa using ep,by simpa using ec,ea,
    lt_of_lt_of_le (by exact_mod_cast i) hρ.1,
    (hρ.2.trans_lt (by exact_mod_cast j)).trans_le hat.1,
    (hat.2.trans_lt (by exact_mod_cast k)).trans_le hp.1,
    (hp.2.trans_lt (by exact_mod_cast l)).trans_le hc.1,
    hc.2.trans_lt (by exact_mod_cast m)⟩⟩

/-- The two algebraic expressions for the least later action in the
supplement. Identification with an actual finite orbit is a separate estimate. -/
noncomputable def shapeCost {σ α G} (g : Shape σ α G) (exterior : Bool) (t : ℝ) : ℝ :=
  let A := quantity .action σ false α
  let K := A g.a - A g.ρ
  if exterior then K + A t - A g.c else min (A t - A g.ρ) K

def costBox (σ : ℚ) (G : ShapeBoxes) (exterior : Bool) (T : Box) : Box :=
  let A := evaluate .action σ false parameterBox
  let K := (A G.landing).add (A G.seedMin).neg
  if exterior then (K.add (A T)).add (A G.floorRadius).neg
  else ((A T).add (A G.seedMin).neg).minBox K

theorem costBox_sound {σ G α t T} (g : Shape σ α G) (ha : parameterBox.Contains α)
    (ht : T.Contains t) (e : Bool) : (costBox σ G e T).Contains (shapeCost g e t) := by
  have A := fun {r S} (h : Box.Contains S r) => evaluate_sound ha h .action σ false
  have K := (A g.a_mem).add (A g.ρ_mem).neg
  cases e
  · exact ((A ht).add (A g.ρ_mem).neg).minBox K
  · exact (K.add (A ht)).add (A g.c_mem).neg

end SparseLienard.Portrait26
