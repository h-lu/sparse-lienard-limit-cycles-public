module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Potential

public section

/-! A quantitative trapping disk for finite launches. The clock here is
loss of ordinate, so the energy derivative contains the primitive alone. -/

noncomputable section
namespace SparseLienard
open Set Polynomial

/-- The first possible exit from y² + εr² < 4h² is incompatible with
d(y² + εr²)/ds = −2q(r) and the at most 3h loss of ordinate before exit. -/
theorem PotentialGraph.small_disk {q : ℝ → ℝ} {ε h b δ : ℝ} (G : PotentialGraph q ε h b)
    (he : 0 < ε) (hh : 0 < h) (hδ : 0 ≤ δ) (scale : 4*h^2 ≤ ε*δ^2)
    (small : ∀ r ∈ Icc 0 δ, |q r| ≤ h/4) :
    ∀ s ∈ Icc 0 (h-b), ε*(G.radius s)^2+(h-s)^2 < 4*h^2 := by
  let E := fun s => ε*(G.radius s)^2+(h-s)^2
  let I := Icc 0 (h-b)
  have ec : ContinuousOn E I := (continuousOn_const.mul (G.continuous.pow 2)).add
    ((continuousOn_const.sub continuousOn_id).pow 2)
  have start : E 0 = h^2 := by simp [E,G.start]
  have ed (s : ℝ) (hs : s ∈ Ioo 0 (h-b)) : HasDerivAt E (-2*q (G.radius s)) s := by
    have raw := ((G.equation s hs).const_mul (2*ε)).add (((hasDerivAt_id s).const_sub h).pow 2)
    convert! raw using 1
    · ext v
      change ε*(G.radius v)^2+(h-v)^2 = 2*ε*((G.radius v)^2/2)+(h-v)^2
      ring
    · simp only [id_eq]; field_simp; ring
  intro u hu
  change E u < _
  by_contra! high
  let J := Icc 0 u
  let Z := J ∩ E ⁻¹' {4*h^2}
  have sub : J ⊆ I := Icc_subset_Icc_right hu.2
  have compact : IsCompact Z := isCompact_Icc.of_isClosed_subset
    ((ec.mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have init : E 0 < 4*h^2 := by rw [start]; nlinarith [sq_pos_of_pos hh]
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc hu.1 (ec.mono sub) ⟨init.le,high⟩
  obtain ⟨t,⟨ht,et⟩,least⟩ := compact.exists_isLeast ⟨v,hv,ev⟩
  change E t = 4*h^2 at et
  have up (s : ℝ) (hs : s ∈ Icc 0 t) : E s ≤ 4*h^2 := by
    by_contra! more
    obtain ⟨a,ha,eq⟩ := intermediate_value_Icc hs.1
      (ec.mono (Icc_subset_Icc_right (hs.2.trans (ht.2.trans hu.2)))) ⟨init.le,more.le⟩
    have ta := least (show a ∈ Z from ⟨⟨ha.1,ha.2.trans (hs.2.trans ht.2)⟩,eq⟩)
    have st := le_antisymm hs.2 (ta.trans ha.2)
    exact more.ne' (st ▸ et)
  have loss : t ≤ 3*h := by
    have e := mul_nonneg he.le (sq_nonneg (G.radius t))
    change ε*(G.radius t)^2+(h-t)^2 = _ at et
    by_contra! late
    nlinarith [mul_pos (show 0 < t-3*h by linarith) (show 0 < t+h by linarith)]
  let f := fun s => E s-(h/2)*s
  have mono : AntitoneOn f (Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f := f) (convex_Icc _ _)
      ((ec.mono (Icc_subset_Icc_right (ht.2.trans hu.2))).sub (continuousOn_const.mul continuousOn_id))
      (f' := fun s => -2*q (G.radius s)-h/2)
    · intro s hs
      rw [interior_Icc] at hs
      have d := (ed s ⟨hs.1,hs.2.trans_le (ht.2.trans hu.2)⟩).sub ((hasDerivAt_id s).const_mul (h/2))
      convert! d.hasDerivWithinAt using 1
      ring
    · intro s hs
      rw [interior_Icc] at hs
      have es := up s ⟨hs.1.le,hs.2.le⟩
      change ε*(G.radius s)^2+(h-s)^2 ≤ _ at es
      have rs := G.radius_nonneg (s := s) ⟨hs.1.le,hs.2.le.trans (ht.2.trans hu.2)⟩
      have sq : (G.radius s)^2 ≤ δ^2 := (mul_le_mul_iff_right₀ he).mp (by linarith [sq_nonneg (h-s)])
      have bound := small _ ⟨rs,(sq_le_sq₀ rs hδ).mp sq⟩
      linarith [(abs_le.mp bound).1]
  have d := mono (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  simp only [f,et,start,mul_zero,sub_zero] at d
  nlinarith [mul_le_mul_of_nonneg_left loss hh.le,sq_pos_of_pos hh]

theorem HalfFlight.radius_lt_of_small {P : ℝ[X]} {ε h b σ δ : ℝ} (H : HalfFlight (field P ε) σ h b)
    (he : 0 < ε) (unit : σ*σ=1) (hδ : 0 ≤ δ) (scale : 4*h^2 ≤ ε*δ^2)
    (small : ∀ r ∈ Icc 0 δ, |P.eval (σ*r)| ≤ h/4) :
    ∀ t ∈ Ioo 0 H.time, σ*H.path t 0 < δ := by
  obtain ⟨G,align⟩ := H.potential he unit
  intro t ht
  have dy := H.ordinate_strictAnti he
  have tm : t ∈ Icc 0 H.time := ⟨ht.1.le,ht.2.le⟩
  have lo := dy (left_mem_Icc.mpr H.time_pos.le) tm ht.1
  have hi := dy tm (right_mem_Icc.mpr H.time_pos.le) ht.2
  simp only [H.start,H.finish,axis_y] at lo hi
  have loss : h-H.path t 1 ∈ Icc 0 (h-b) := ⟨by linarith,by linarith⟩
  have bound := G.small_disk he H.upper_pos hδ scale small _ loss
  rw [align t tm] at bound
  apply (sq_lt_sq₀ (H.side t ht).le hδ).mp
  apply (mul_lt_mul_iff_right₀ he).mp
  linarith [sq_nonneg (h-(h-H.path t 1))]

end SparseLienard
