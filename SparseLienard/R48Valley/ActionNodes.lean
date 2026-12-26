module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.Profiles

@[expose] public section

/-! Six genuine radial variation signs from Lemma 3.3. The rectangular
table is checked over the reals and then used in the limit of the true
integral, for one degree threshold and all four shifts. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set
open scoped Topology

set_option maxRecDepth 25000

def node : Fin 6 → ℝ := ![1/8192,1/8,1/2,3/2,16,8192]
def nodeSign : Fin 6 → ℝ := ![1,-1,1,1,-1,1]
def margin : Fin 6 → ℝ := ![9/10,10,20,300,10^7,10^22]
def nodeRadius (i : Fin 6) : ℝ := (node i)^((258:ℝ)⁻¹)

theorem node_positive (i : Fin 6) : 0<node i := by fin_cases i <;> norm_num [node]
theorem nodeRadius_positive (i : Fin 6) : 0<nodeRadius i := Real.rpow_pos_of_pos (node_positive i) _
theorem nodeRadius_power (i : Fin 6) : (nodeRadius i)^258=node i :=
  Real.rpow_inv_natCast_pow (node_positive i).le (by decide)

theorem node_strictMono : StrictMono node := by
  apply Fin.strictMono_iff_lt_succ.mpr; intro i
  fin_cases i <;> norm_num [node,Fin.succ]
theorem nodeRadius_strictMono : StrictMono nodeRadius := fun _ _ lt =>
  Real.rpow_lt_rpow (node_positive _).le (node_strictMono lt) (by norm_num)

private theorem xi_window (i : Fin 6) {j : ℕ} (hj : j≤3) :
    let ξ := ((nodeRadius i)^(2*j))⁻¹
    (if i.val<3 then 1 else 4/5)≤ξ ∧ ξ≤(if i.val<3 then 5/4 else 1) := by
  let r := nodeRadius i
  have rp : 0<r := nodeRadius_positive i
  have low : (4/5:ℝ)^43≤node i := by fin_cases i <;> norm_num [node]
  have high : node i≤(5/4:ℝ)^43 := by fin_cases i <;> norm_num [node]
  have eq : (r^6)^43=node i := by rw [← pow_mul]; exact nodeRadius_power i
  have low6 : (4/5:ℝ)≤r^6 := le_of_pow_le_pow_left₀ (by decide : 43≠0) (pow_nonneg rp.le 6) (low.trans_eq eq.symm)
  have high6 : r^6≤5/4 := le_of_pow_le_pow_left₀ (by decide : 43≠0) (by norm_num) (eq.le.trans high)
  have power := pow_pos rp (2*j)
  by_cases small : i.val<3
  · have lowNode : node i≤1 := by fin_cases i <;> norm_num [node] at *
    have r1 : r≤1 := le_of_pow_le_pow_left₀ (by decide : 258≠0) zero_le_one (by simpa only [one_pow] using (nodeRadius_power i).le.trans lowNode)
    simp only [small,ite_true]
    exact ⟨(one_le_inv₀ power).mpr (pow_le_one₀ rp.le r1),
      (inv_le_comm₀ power (by norm_num)).mpr (by
        norm_num; exact low6.trans (pow_le_pow_of_le_one rp.le r1 (by omega)))⟩
  · have highNode : 1≤node i := by fin_cases i <;> norm_num [node] at *
    have r1 : 1≤r := le_of_pow_le_pow_left₀ (by decide : 258≠0) rp.le (by simpa only [one_pow] using highNode.trans_eq (nodeRadius_power i).symm)
    simp only [small,ite_false]
    exact ⟨(le_inv_comm₀ (by norm_num) power).mpr (by
      norm_num; exact (pow_le_pow_right₀ r1 (by omega : 2*j≤6)).trans high6),
      (inv_le_one₀ power).mpr (one_le_pow₀ r1)⟩

/-- Exact affine rectangle certificate at the six frozen rational nodes. -/
theorem node_rectangle (i : Fin 6) {l ξ : ℝ} (lz : 0≤l) (lh : l≤6)
    (xl : (if i.val<3 then 1 else 4/5)≤ξ) (xh : ξ≤(if i.val<3 then 5/4 else 1)) :
    8*margin i < nodeSign i*eightW l ξ (node i) := by
  fin_cases i <;> norm_num [margin,nodeSign,node,eightW,evenShape] at * <;> linarith

private theorem margin_nonneg (i : Fin 6) : 0 ≤ margin i := by fin_cases i <;> norm_num [margin]

attribute [local irreducible] limiting nodeRadius margin nodeSign eightW

theorem limiting_node_margin {j : ℕ} (hj : j≤3) (i : Fin 6) :
    margin i < nodeSign i*limiting j (nodeRadius i) := by
  have box := xi_window i hj
  have cert := node_rectangle i (l := 2*(j:ℝ)) (by positivity) (by exact_mod_cast (show 2*j≤6 by omega)) box.1 box.2
  have eq := limiting_eq_eightW hj (nodeRadius_positive i)
  rw [nodeRadius_power] at eq
  rw [← eq,mul_left_comm (nodeSign i) 8] at cert
  exact (mul_lt_mul_iff_right₀ (a := (8:ℝ)) (b := margin i) (c := nodeSign i*limiting j (nodeRadius i)) (by norm_num)).mp cert

/-- One degree threshold works for all shifts. The six signs concern
the action variation integral of the inserted even and odd polynomials. -/
theorem six_radial_variation_signs :
    ∀ᶠ n : ℕ in atTop, ∀ (j : Fin 4) (i : Fin 6), 0<nodeSign i*U n j (nodeRadius i) := by
  apply eventually_all.mpr; intro j
  apply eventually_all.mpr; intro i
  have pos : 0<nodeSign i*limiting j (nodeRadius i) :=
    (margin_nonneg i).trans_lt (limiting_node_margin (j := j.val) (by omega) i)
  have cv := (reduced_limit j (tendsto_const_nhds (x := nodeRadius i))).const_mul (nodeSign i)
  filter_upwards [eventually_gt_atTop (0:ℕ),cv.eventually (Ioi_mem_nhds pos)] with n hn good
  have eg : 0<e n := by dsimp [e]; omega
  have fac : 0<((e n:ℝ)+2)/(2*e n+(1+2*(j:ℕ):ℕ))*(nodeRadius i)^(2*e n+(1+2*(j:ℕ))) :=
    mul_pos (div_pos (by positivity) (by positivity)) (pow_pos (nodeRadius_positive i) _)
  rw [U_exact hn,mul_left_comm]
  exact mul_pos fac good

end SparseLienard.R48Valley
