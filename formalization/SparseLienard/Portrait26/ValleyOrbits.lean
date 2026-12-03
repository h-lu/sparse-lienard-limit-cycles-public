import SparseLienard.Portrait26.ValleyReturns

noncomputable section
namespace SparseLienard.Portrait26
open Set Certificate Hilbert16Target

theorem endpoint_physical_log_separation (e : Endpoint) (mem : e ∈ endpoints) {a : ℝ} (ha : parameterBox.Contains a) :
    let cost := fun right => -(ε:ℝ)*Real.log (tableDeficit right a e.height/ε)
    if e.positive then (costMargin:ℝ) < cost false-cost true else cost false-cost true < -(costMargin:ℝ) := by
  let r : Shape (halfSign true) a (shapeBoxes true) := (checkShape_sound right_shape_checked ha).some
  let l : Shape (halfSign false) a (shapeBoxes false) := (checkShape_sound left_shape_checked ha).some
  obtain ⟨t,ht,er⟩ := endpoint_physical_cost e mem true ha r
  obtain ⟨u,hu,el⟩ := endpoint_physical_cost e mem false ha l
  let cr := -(ε:ℝ)*Real.log (tableDeficit true a e.height/ε)
  let cl := -(ε:ℝ)*Real.log (tableDeficit false a e.height/ε)
  let sr := shapeCost r e.exterior t
  let sl := shapeCost l e.exterior u
  have both := endpoint_cost_separation e mem ha r l ht hu er.le el.le
  change (if e.positive then (costMargin:ℝ) < sl+(cl-sl)-(sr+(cr-sr))
    else sl+(cl-sl)-(sr+(cr-sr)) < -(costMargin:ℝ)) at both
  rwa [show sl+(cl-sl)=cl by ring,show sr+(cr-sr)=cr by ring] at both

/-- At exact balance the two physical costs in dimensionless variables
determine the signed lower-hit difference in classical coordinates. -/
theorem balanced_classical_log_order {h : ℚ} (hp : 0 < h) (hD : h < D) {a : ℝ} (ha : parameterBox.Contains a)
    (balance : balancedReference a) :
    let X := field (classicalPrimitive a) 1
    let Y := ((C*(N^14*h):ℚ):ℝ)
    let gap := lowerHit X 1 Y-lowerHit X (-1) Y
    let cost := fun right => -(ε:ℝ)*Real.log (tableDeficit right a h/ε)
    (0 < gap ↔ 0 < cost false-cost true) ∧ (gap < 0 ↔ cost false-cost true < 0) := by
  let W := (N:ℝ)^14*h
  have h0 := (Rat.cast_pos (K := ℝ)).mpr hp
  have hd := (Rat.cast_lt (K := ℝ)).mpr hD
  have hn : 0 < (N:ℝ)^14 := by norm_num [N]
  have e0 : 0 < (ε:ℝ) := by norm_num [ε,C,N]
  have nPos : 0 < (N:ℝ)^28 := by norm_num [N]
  have pos : 0 < W := mul_pos hn h0
  have cap : W < ((D*N^14:ℚ):ℝ) := by
    push_cast; rw [mul_comm (D:ℝ)]; exact mul_lt_mul_of_pos_left hd hn
  have conn := balanced_log_order balance pos cap e0 (mul_pos nPos e0)
  have scale (s : Bool) : seedDeficit a (halfSign s) W/((N:ℝ)^28*ε)=tableDeficit s a h/ε := by
    rw [show W=(N:ℝ)^14*h by rfl,table_deficit_in_seed s ha h0 hd.le]
    exact mul_div_mul_left _ _ nPos.ne'
  have left : seedDeficit a (-1) W/((N:ℝ)^28*ε)=_ := scale false
  have right : seedDeficit a 1 W/((N:ℝ)^28*ε)=_ := scale true
  dsimp only at conn
  rw [left,right] at conn
  dsimp only
  have atY : ((C*(N^14*h):ℚ):ℝ) = (C:ℝ)*W := by push_cast; rfl
  rw [atY,classical_lowerHit ha pos cap.le (σ := 1) (by simp),classical_lowerHit ha pos cap.le (σ := -1) (by simp),← mul_sub]
  have c : 0 < (C:ℝ) := by norm_num [C]
  rw [mul_pos_iff_of_pos_left c]
  exact ⟨conn.1,⟨fun neg => conn.2.mp (neg_of_mul_neg_right neg c.le),fun neg => mul_neg_of_pos_of_neg c (conn.2.mpr neg)⟩⟩

theorem valley_classical_sign (e : Endpoint) (mem : e ∈ endpoints) {a : ℝ} (ha : parameterBox.Contains a)
    (balance : balancedReference a) :
    let X := field (classicalPrimitive a) 1
    let Y := ((C*(N^14*e.height):ℚ):ℝ)
    let gap := lowerHit X 1 Y-lowerHit X (-1) Y
    if e.positive then 0 < gap else gap < 0 := by
  have data : endpoints.all (fun f => decide (0 < f.height ∧ f.height < D))=true := by decide +kernel
  have ⟨hp,hD⟩ := of_decide_eq_true (List.all_eq_true.mp data e mem)
  have order := balanced_classical_log_order hp hD ha balance
  have phys := endpoint_physical_log_separation e mem ha
  have positive : 0 < (costMargin:ℝ) := by norm_num [costMargin]
  dsimp only at phys ⊢
  split <;> rename_i yes
  · rw [ite_eq_left yes] at phys; exact order.1.mpr (positive.trans phys)
  · rw [ite_eq_right yes] at phys; exact order.2.mpr (phys.trans (neg_neg_of_pos positive))

def valleyWindowIndex (i : Fin 6) : Fin 8 := ⟨i.val+2,by omega⟩

private def lowEndpoint (i : Fin 6) := endpoints[2*i.val]'(by change _ < 12; omega)
private def highEndpoint (i : Fin 6) := endpoints[2*i.val+1]'(by change _ < 12; omega)

theorem valley_window_signs {a : ℝ} (ha : parameterBox.Contains a) (bal : balancedReference a) (i : Fin 6) :
    let d := fun h => lowerHit (field (classicalPrimitive a) 1) 1 h-lowerHit (field (classicalPrimitive a) 1) (-1) h
    let W := classicalWindow (valleyWindowIndex i)
    (d W.lo < 0 ∧ 0 < d W.hi) ∨ (0 < d W.lo ∧ d W.hi < 0) := by
  have checked : ∀ j, let lo := lowEndpoint j; let hi := highEndpoint j; let W := classicalWindow (valleyWindowIndex j)
    W.lo=C*(N^14*lo.height) ∧ W.hi=C*(N^14*hi.height) ∧ lo.positive=(!hi.positive) := by decide +kernel
  let lo := lowEndpoint i
  let hi := highEndpoint i
  have ⟨l,r,opp⟩ := checked i
  have signL := valley_classical_sign lo (List.getElem_mem ..) ha bal
  have signR := valley_classical_sign hi (List.getElem_mem ..) ha bal
  dsimp only at signL signR ⊢
  rw [l,r]
  change lo.positive=(!hi.positive) at opp
  cases s : hi.positive
  · simp only [s,Bool.not_false] at opp
    exact Or.inr ⟨by simpa only [opp,ite_true] using signL,by simpa only [s,Bool.false_eq_true,ite_false] using signR⟩
  · simp only [s,Bool.not_true] at opp
    exact Or.inl ⟨by simpa only [opp,Bool.false_eq_true,ite_false] using signL,by simpa only [s,ite_true] using signR⟩

/-- All six ordinary valley windows contain actual classical periodic orbit
images at the same exactly balanced coefficient. -/
theorem six_valley_orbits {a : ℝ} (ha : parameterBox.Contains a) (bal : balancedReference a) :
    ∃ O : Fin 6 → Set Plane, Function.Injective O ∧ ∀ i, markedOrbit a (valleyWindowIndex i) (O i) := by
  have each (i : Fin 6) : ∃ O, markedOrbit a (valleyWindowIndex i) O := by
    let j := valleyWindowIndex i
    have order : ((classicalWindow j).lo:ℝ) ≤ (classicalWindow j).hi := by exact_mod_cast (classicalWindows_ordered.1 j).2.le
    obtain ⟨y,hy,O,orbit,hit⟩ := orbit_in_bracket (by simp [classicalPrimitive,literal_profile] : (classicalPrimitive a).eval 0=0)
      order (classical_window_flights ha j) (valley_window_signs ha bal i)
    exact ⟨O,orbit,y,hy,hit⟩
  choose O mark using each
  refine ⟨O,?_,mark⟩
  have separate {i j : Fin 6} (lt : i < j) : O i ≠ O j := by
    obtain ⟨_,x,hx,sx⟩ := mark i
    obtain ⟨_,y,hy,sy⟩ := mark j
    have sep : (classicalWindow (valleyWindowIndex i)).hi < (classicalWindow (valleyWindowIndex j)).lo :=
      classicalWindows_ordered.2 _ _ (by change i.val+2 < j.val+2; omega)
    have xy := (hx.2.trans (Rat.cast_lt.mpr sep)).trans hy.1
    intro eq
    rw [eq,sy,Set.singleton_eq_singleton_iff] at sx
    exact xy.ne (congrFun sx.symm 1)
  intro i j eq
  rcases lt_trichotomy i j with low|same|high
  · exact False.elim (separate low eq)
  · exact same
  · exact False.elim (separate high eq.symm)

theorem balanced_six_valley_orbits :
    ∃ a ∈ Ioo (parameterBox.lo:ℝ) (parameterBox.hi:ℝ), balancedReference a ∧
      (∀ u, parameterBox.Contains u → balancedReference u → u=a) ∧ (classicalPrimitive a).support=support26 ∧
      ∃ O : Fin 6 → Set Plane, Function.Injective O ∧ ∀ i, markedOrbit a (valleyWindowIndex i) (O i) := by
  obtain ⟨a,ha,bal,unique⟩ := reference_balance_unique
  exact ⟨a,ha,bal,unique,classical_support ⟨ha.1.le,ha.2.le⟩,six_valley_orbits ⟨ha.1.le,ha.2.le⟩ bal⟩

end SparseLienard.Portrait26
