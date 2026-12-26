module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.EnclosingCycles

public section

/-! The general sparse classical Liénard theorem on the frozen exponent list.
The matched polynomial supplies all windows. One coefficient regularizes them
simultaneously and hyperbolic continuation opens all support coefficients. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial Hilbert16Target
open scoped Topology ENNReal

theorem general_realizations : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    let K := (allDegrees n j L).toFinset
    let N := 16*L+10+3*j.val
    (∃ W : ℝ[X], W.support=K ∧ W.natDegree=blockDegree n L+8 ∧
      ∃ O : Fin N → Set Plane, Function.Injective O ∧ ∀ i,
        PeriodicOrbit (field W 1) (O i) ∧ IsolatedOrbit (field W 1) (O i)) ∧ openRealization K N := by
  filter_upwards [iterated_seed_windows] with n stage
  intro odd j L hl
  obtain ⟨W,_,_,supp,degree,dvd,hm,om,mem,_,rectangles⟩ := stage odd j L hl
  have count : 16*L+3*j.val+10=16*L+10+3*j.val := by omega
  rw [count] at rectangles
  obtain ⟨lo,hi,windows,_⟩ := rectangles
  obtain ⟨⟨O,inj,cycles⟩,family⟩ := windows.realization dvd hm om
  rw [Finset.insert_eq_of_mem mem,supp] at family
  exact ⟨⟨W,supp,degree,O,inj,fun i => ⟨(cycles i).1,(cycles i).2.1⟩⟩,by simpa using family⟩

theorem general_classical_family : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    let K := (allDegrees n j L).toFinset
    ∃ U : Set (K → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ c∈U,
      let P := primitive K c
      P.support=K ∧ (∀ i, c i≠0) ∧
        ∃ O : Fin (16*L+10+3*j.val) → Set Plane, Function.Injective O ∧ ∀ i, ClassicalHyperbolicOrbit P (O i) := by
  filter_upwards [general_realizations] with n stage
  exact fun odd j L hl => (stage odd j L hl).2.classical_family

/-- Every support cardinality at least ten, with its literal exponent list
and an open coefficient family of simultaneous classical hyperbolic orbits. -/
theorem general_family_for_k (k : ℕ) (hk : 10≤k) :
    ∃ (n L : ℕ) (j : Fin 4), Odd n ∧ 1≤L ∧ k=4*L+6+j.val ∧
      let K := (allDegrees n j L).toFinset
      K.card=k ∧ ∃ U : Set (K → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ c∈U,
        let P := primitive K c
        P.support=K ∧ (∀ i, c i≠0) ∧ ∃ O : Fin (4*k-17) → Set Plane,
          Function.Injective O ∧ ∀ i, ClassicalHyperbolicOrbit P (O i) := by
  obtain ⟨N,all⟩ := eventually_atTop.mp general_classical_family
  let n := 2*N+1
  let L := (k-6)/4
  let j : Fin 4 := ⟨(k-6)%4,Nat.mod_lt _ (by decide)⟩
  have large : N≤n := by dsimp [n]; omega
  have odd : Odd n := ⟨N,rfl⟩
  have hl : 1≤L := by dsimp [L]; omega
  have split : k=4*L+6+j.val := by dsimp [L,j]; omega
  have num : 4*k-17≤16*L+10+3*j.val := by omega
  obtain ⟨U,op,ne,data⟩ := all n large odd j L hl
  have size := (general_support (n := n) (by dsimp [n]; omega) hl (show j.val≤3 by omega)).2.1
  refine ⟨n,L,j,odd,hl,split,size.trans split.symm,U,op,ne,?_⟩
  intro c hc
  obtain ⟨supp,nz,O,inj,orbits⟩ := data c hc
  exact ⟨supp,nz,O ∘ Fin.castLE num,inj.comp (Fin.castLE_injective num),fun i => orbits _⟩

/-- Discharge the original project-wide statement of the paper's realization. -/
theorem general_realization : GeneralRealization := by
  intro L j hl hj
  obtain ⟨N,all⟩ := eventually_atTop.mp general_realizations
  let n := 2*N+1
  have pos : 1≤n := by dsimp [n]; omega
  have odd : Odd n := ⟨N,rfl⟩
  exact ⟨n,pos,odd,(all n (by dsimp [n]; omega) odd ⟨j,by omega⟩ L hl).2⟩

theorem general_linear_bound {k : ℕ} (hk : 10≤k) :
    ((4*k-17 : ℕ) : ℝ≥0∞)≤cycleSup k true := linear_bound_of_realization general_realization hk

end SparseLienard.R48Valley
