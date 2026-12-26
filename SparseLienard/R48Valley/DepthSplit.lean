module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.DepthExterior

public section

/-! Exact division of the signed radial integral at the fixed low cut
and at both endpoints of a symmetric floor interval. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter MeasureTheory Polynomial Classical
open scoped Topology
set_option maxRecDepth 8000

theorem depth_density_integrable {n j : ℕ} (hn : 4≤n) (hj : j≤3) {H : ℝ} (hp : 0<H) :
    IntegrableOn (radialDensity n j H) (Ioi 0) := by
  have nonneg (r : ℝ) (hr : 0≤r) : 0≤(evenPoly n).eval r := by
    rw [evenPoly_eval]; exact mul_nonneg (pow_nonneg hr _) (evenShape_pos
      (v := η n) (pow_pos (by norm_num : (0:ℝ)<2/3) _) (pow_nonneg hr 258)).le
  have cont : ContinuousOn (radialDensity n j H) (Ici 0) := (continuousOn_id.mul (oddPoly n j).continuous.continuousOn).div
    ((continuousOn_const.add (evenPoly n).continuous.continuousOn).pow 2)
    (fun r hr => pow_ne_zero 2 (add_pos_of_pos_of_nonneg hp (nonneg r hr)).ne')
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ)≤2)]
  apply IntegrableOn.union ((cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have int := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) (by norm_num : (0:ℝ)<2)).const_mul 10
  apply int.mono' ((cont.mono (show Ioi (2:ℝ)⊆Ici 0 from fun x hx => (show (0:ℝ)≤2 by norm_num).trans (show 2<x from hx).le)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (2:ℝ)))] with r hr
  have tr : 2<r := hr
  have rp : 0≤r := by linarith
  have gap : (1:ℝ)≤|r-1| := by rw [abs_of_nonneg (by linarith)]; linarith
  simpa [Real.rpow_neg rp,Real.rpow_two,div_eq_mul_inv] using
    far_density_bound hn hj zero_lt_one le_rfl (δ := 1) zero_lt_one hp (by linarith) gap

theorem depth_split {n j : ℕ} (hn : 4≤n) (hj : j≤3) {H T δ : ℝ} (hp : 0<H)
    (tp : 0<T) (dp : 0<δ) (below : T≤1-δ) :
    depthIntegral (evenPoly n).eval (oddPoly n j).eval H =
      depthIntegral (evenPoly n).eval (fun r => if r≤T then (oddPoly n j).eval r else 0) H+
      (∫ r in {r : ℝ | T<r ∧ δ≤|r-1|}, radialDensity n j H r)+
      ∫ x in -δ..δ, radialDensity n j H (1+x) := by
  let f := radialDensity n j H
  let s := {r : ℝ | T<r ∧ δ≤|r-1|}
  let c := Ioo (1-δ) (1+δ)
  have eq : s ∪ c=Ioi T := by
    ext r
    constructor
    · rintro (h|h); exact h.1; exact below.trans_lt h.1
    · intro h; by_cases sep : δ≤|r-1|
      · exact .inl ⟨h,sep⟩
      · have a := abs_lt.mp (not_le.mp sep); exact .inr ⟨by linarith [a.1],by linarith [a.2]⟩
  have dis : Disjoint s c := disjoint_left.mpr (by
    intro r h k
    have l : 1-δ<r := k.1
    have u : r<1+δ := k.2
    exact not_lt_of_ge h.2 (abs_lt.mpr ⟨by linarith,by linarith⟩))
  have int : IntegrableOn f (Ioi 0) := depth_density_integrable hn hj hp
  have sub : s⊆Ioi 0 := fun r hr => tp.trans hr.1
  have csub : c⊆Ioi 0 := fun r hr => tp.trans (below.trans_lt hr.1)
  have rend : (∫ r in c, f r)=∫ x in -δ..δ, f (1+x) := by
    rw [intervalIntegral.integral_comp_add_left]
    rw [intervalIntegral.integral_of_le (by linarith),integral_Ioc_eq_integral_Ioo]
    simp [c,sub_eq_add_neg]
  have old : depthIntegral (evenPoly n).eval (fun r => if r≤T then (oddPoly n j).eval r else 0) H=∫ r in Ioc 0 T, f r := by
    have same : (fun r : ℝ => r*(if r≤T then (oddPoly n j).eval r else 0)/(H+(evenPoly n).eval r)^2)
        =(Iic T).indicator f := by
      funext r; by_cases q : r≤T <;> simp [q,indicator,f,radialDensity]
    rw [depthIntegral,same,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
    rw [inter_comm]; rfl
  rw [old,← rend]
  change (∫ r in Ioi 0, f r)=_
  rw [← Ioc_union_Ioi_eq_Ioi tp.le,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (int.mono_set Ioc_subset_Ioi_self) (int.mono_set (Ioi_subset_Ioi tp.le))]
  rw [← eq,setIntegral_union dis measurableSet_Ioo (int.mono_set sub) (int.mono_set csub),add_assoc]

end SparseLienard.R48Valley
