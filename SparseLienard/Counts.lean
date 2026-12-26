module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Support

@[expose] public section

/-! The exponent lists in (4.1) and the numerical corollaries of a physical
realization. The general realization is the active paper target. The historical
finite statement is retained for compatibility. -/

namespace SparseLienard
open Set Filter Hilbert16Target
open scoped ENNReal Topology

def blockDegree (n i : ℕ) := 258*(n+3*i)
def extra (j i : ℕ) := if i=0 then 2*j else 0

def prefixDegrees (n : ℕ) : ℕ → List ℕ
  | 0 => [129*n, blockDegree n 0 - 1, blockDegree n 0]
  | j+1 => prefixDegrees n j ++ [blockDegree n 0 + 2*j+1]

def preparedDegrees (n j : ℕ) : ℕ → List ℕ
  | 0 => prefixDegrees n j
  | i+1 =>
    let d := blockDegree n i
    preparedDegrees n j i ++ [d+extra j i+257, d+516, d+773, d+774]

def allDegrees (n j L : ℕ) : List ℕ :=
  let d := blockDegree n L
  preparedDegrees n j L ++ [d+1,d+3,d+8]

private def OrderedThrough (xs : List ℕ) (b : ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, 2 ≤ x ∧ x ≤ b

private theorem append_degree {xs b y} (h : OrderedThrough xs b) (hy : b < y) (two : 2 ≤ y) :
    OrderedThrough (xs ++ [y]) y := by
  refine ⟨List.pairwise_append.mpr ⟨h.1,by simp,?_⟩,?_⟩
  · intro x hx z hz
    obtain rfl : z = y := by simpa using hz
    exact (h.2 x hx).2.trans_lt hy
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨(h.2 x hx).1, (h.2 x hx).2.trans hy.le⟩
    · obtain rfl : x = y := by simpa using hx
      exact ⟨two,le_rfl⟩

private theorem prefix_order {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    OrderedThrough (prefixDegrees n j) (blockDegree n 0+2*j) := by
  induction j with
  | zero =>
    simp [OrderedThrough, prefixDegrees, blockDegree]
    omega
  | succ j ih =>
    have prev := append_degree ih (y := blockDegree n 0+2*j+1) (by omega)
      (by dsimp [blockDegree]; omega)
    refine ⟨prev.1,fun x hx => ⟨(prev.2 x hx).1,?_⟩⟩
    have := (prev.2 x hx).2
    omega

private theorem prepared_order {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ 3) (i : ℕ) :
    OrderedThrough (preparedDegrees n j i) (blockDegree n i + extra j i) := by
  induction i with
  | zero => simpa [preparedDegrees, extra] using prefix_order hn j
  | succ i ih =>
    let d := blockDegree n i
    have off : extra j i ≤ 6 := by simp [extra]; split <;> omega
    have a := append_degree ih (y := d+extra j i+257) (by dsimp [d]; omega) (by omega)
    have b := append_degree a (y := d+516) (by omega) (by omega)
    have c := append_degree b (y := d+773) (by omega) (by omega)
    have e := append_degree c (y := d+774) (by omega) (by omega)
    have next : blockDegree n (i+1) = d+774 := by dsimp [d,blockDegree]; omega
    simpa [preparedDegrees, next, extra, d, List.append_assoc] using e

theorem general_support {n L j : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) (hj : j ≤ 3) :
    (allDegrees n j L).Pairwise (· < ·) ∧
    (allDegrees n j L).toFinset.card = 4*L+6+j ∧
    (∀ x ∈ allDegrees n j L, 2 ≤ x ∧ x ≤ blockDegree n L+8) ∧
    blockDegree n L+8 ∈ allDegrees n j L := by
  let d := blockDegree n L
  have old : OrderedThrough (preparedDegrees n j L) d := by
    simpa [d,extra,show L ≠ 0 by omega] using prepared_order hn hj L
  have a := append_degree old (y := d+1) (by omega) (by dsimp [d,blockDegree]; omega)
  have b := append_degree a (y := d+3) (by omega) (by omega)
  have c := append_degree b (y := d+8) (by omega) (by omega)
  have all : OrderedThrough (allDegrees n j L) (d+8) := by
    simpa [allDegrees,d,List.append_assoc] using c
  have plen (i : ℕ) : (prefixDegrees n i).length = 3+i := by
    induction i with
    | zero => rfl
    | succ i ih => simp [prefixDegrees,ih]; omega
  have blen (i : ℕ) : (preparedDegrees n j i).length = 3+j+4*i := by
    induction i with
    | zero => simpa [preparedDegrees] using plen j
    | succ i ih => simp [preparedDegrees,ih]; omega
  refine ⟨all.1,?_,all.2,by simp [allDegrees]⟩
  rw [List.toFinset_card_of_nodup (all.1.imp (fun {a b} hab => Nat.ne_of_lt hab))]
  simp [allDegrees,blen]
  omega

/-- The count requires one common open coefficient set for each support. -/
def GeneralRealization : Prop := ∀ L j : ℕ, 1 ≤ L → j ≤ 3 →
  ∃ n : ℕ, 1 ≤ n ∧ Odd n ∧ openRealization (allDegrees n j L).toFinset (16*L+10+3*j)

def Degree48Realization : Prop := openRealization support48 58

/-- Supremum over actual simultaneous orbit families, allowing linear terms
as in the definition of H(k) in Section 1. -/
noncomputable def cycleSup (k : ℕ) (hyper : Bool) : ℝ≥0∞ :=
  ⨆ (P : Polynomial ℝ) (_ : P.support.card = k) (_ : P.eval 0 = 0)
     (n : ℕ) (_ : ∃ O : Fin n → Set Plane, Function.Injective O ∧
       ∀ i, if hyper then HyperbolicLimitCycle (field P 1) (O i)
         else PeriodicOrbit (field P 1) (O i) ∧ IsolatedOrbit (field P 1) (O i)), (n : ℝ≥0∞)

theorem hyper_le_isolated (k : ℕ) : cycleSup k true ≤ cycleSup k false := by
  apply iSup_le
  intro P
  apply iSup_le
  intro card
  apply iSup_le
  intro zero
  apply iSup_le
  intro n
  apply iSup_le
  rintro ⟨O,inj,hyp⟩
  have iso (i) : PeriodicOrbit (field P 1) (O i) ∧ IsolatedOrbit (field P 1) (O i) := by
    obtain ⟨h,γ,T,hγ,im,_⟩ := (show HyperbolicLimitCycle _ _ from hyp i)
    exact ⟨⟨γ,T,hγ,im⟩,h⟩
  exact le_iSup_of_le P (le_iSup_of_le card (le_iSup_of_le zero
    (le_iSup_of_le n (le_iSup_of_le ⟨O,inj,iso⟩ le_rfl))))

theorem count_of_realization (main : GeneralRealization) {L j : ℕ} (hL : 1 ≤ L) (hj : j ≤ 3) :
    ((16*L+10+3*j : ℕ) : ℝ≥0∞) ≤ cycleSup (4*L+6+j) true := by
  obtain ⟨n,hn,_,U,_,⟨c,hc⟩,good⟩ := main L j hL hj
  obtain ⟨hs,cycles⟩ := good c hc
  obtain ⟨_,card,size,_⟩ := general_support hn hL hj
  have hz : (primitive (allDegrees n j L).toFinset c).eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,coeff_primitive,dite_eq_right]
    simpa only [List.mem_toFinset] using fun h => (by have := (size 0 h).1; omega)
  exact le_iSup_of_le _ (le_iSup_of_le ((congrArg Finset.card hs).trans card) (le_iSup_of_le hz
    (le_iSup_of_le _ (le_iSup_of_le cycles le_rfl))))

theorem linear_bound_of_realization (main : GeneralRealization) {k : ℕ} (hk : 10 ≤ k) :
    ((4*k-17 : ℕ) : ℝ≥0∞) ≤ cycleSup k true := by
  let L := (k-6)/4
  let j := (k-6)%4
  have split : k = 4*L+6+j := by dsimp [L,j]; omega
  have lo : 1 ≤ L := by dsimp [L]; omega
  have hi : j ≤ 3 := by dsimp [j]; omega
  have count := count_of_realization main lo hi
  rw [← split] at count
  exact le_trans (by exact_mod_cast (show 4*k-17 ≤ 16*L+10+3*j by omega)) count

theorem liminf_of_realization (main : GeneralRealization) :
    (4 : ℝ≥0∞) ≤ liminf (fun k : ℕ => cycleSup k true / k) atTop := by
  have ratio : Tendsto (fun k : ℕ => (4 : ℝ) - 17/(k : ℝ)) atTop (𝓝 4) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub
      (tendsto_const_nhds.div_atTop (g := fun k : ℕ => (k : ℝ)) tendsto_natCast_atTop_atTop :
       Tendsto (fun k : ℕ => (17 : ℝ)/(k : ℝ)) atTop (𝓝 0))
  have bound : ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal (4 - 17/(k : ℝ)) ≤ cycleSup k true / k := by
    filter_upwards [eventually_ge_atTop 10] with k hk
    have pos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have eq : (4 : ℝ)-17/k = ((4*k-17 : ℕ) : ℝ)/k := by
      rw [Nat.cast_sub (by omega : 17 ≤ 4*k)]
      push_cast
      field_simp
    rw [eq, ENNReal.ofReal_div_of_pos pos]
    simpa using (ENNReal.div_le_div_right (linear_bound_of_realization main hk) (k : ℝ≥0∞))
  have lim := (ENNReal.tendsto_ofReal ratio).liminf_eq
  simpa [lim] using (liminf_le_liminf bound)

theorem asymptotic_bounds_of_realization (main : GeneralRealization) :
    (4 : ℝ≥0∞) ≤ liminf (fun k : ℕ => cycleSup k true / k) atTop ∧
    liminf (fun k : ℕ => cycleSup k true / k) atTop ≤
      liminf (fun k : ℕ => cycleSup k false / k) atTop :=
  ⟨liminf_of_realization main,liminf_le_liminf (.of_forall fun k =>
    ENNReal.div_le_div_right (hyper_le_isolated k) _)⟩

end SparseLienard
