module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.SeedBalanceSign
public import SparseLienard.SparseStrictMinimum

@[expose] public section

/-! Equal-depth stationary radii for the trinomial needed in the general
seed. The reduced depth equation avoids the spurious factor v^m+1. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Set Filter

def seedProfile (m : ℕ) (b a σ : ℝ) : ℝ[X] := X^(2*m)+C σ*(C b*X^(2*m-1)-C a*X^m)

private theorem powers_grow {m : ℕ} (hm : 6 ≤ m) : 4*m≤2^(m-1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [show m+1-1=(m-1)+1 by omega,pow_succ]; omega

theorem seed_depth_equation {m : ℕ} (hm : 6 ≤ m) :
    ∃ v∈Ioo (1:ℝ) 2, v^m*v^(m-1)+1=(2*(m:ℝ)-1)*(v^m+v^(m-1)) := by
  let f := fun x : ℝ => x^m*x^(m-1)+1-(2*(m:ℝ)-1)*(x^m+x^(m-1))
  have mr : 6≤(m:ℝ) := by exact_mod_cast hm
  have left : f 1<0 := by dsimp [f]; simp only [one_pow,one_mul]; linarith only [mr]
  have y : 4*(m:ℝ)≤(2:ℝ)^(m-1) := by exact_mod_cast powers_grow hm
  have x : 6*(m:ℝ)≤(2:ℝ)^m := by
    have expand : (2:ℝ)^m=2^(m-1)*2 := by rw [← pow_succ]; congr 1; omega
    linarith only [mr,y,expand]
  have right : 0<f 2 := by
    dsimp [f]
    have sq := mul_nonneg (sub_nonneg.mpr (show 3*(m:ℝ)≤(2:ℝ)^m by linarith)) (sub_nonneg.mpr y)
    nlinarith only [sq,y,x,mr,mul_le_mul_of_nonneg_left x (show 0≤(m:ℝ) by positivity),
      mul_le_mul_of_nonneg_left y (show 0≤(m:ℝ) by positivity),sq_nonneg ((m:ℝ)-1)]
  have cont : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨v,hv,zero⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ)≤2) cont.continuousOn (show 0∈Ioo (f 1) (f 2) from ⟨left,right⟩)
  exact ⟨v,hv,sub_eq_zero.mp zero⟩

theorem seed_jet {m : ℕ} (hm : 2 ≤ m) (b a σ : ℝ) {x : ℝ} (xp : 0<x) :
    let P := seedProfile m b a σ
    let T := x^m
    P.eval x=T^2+σ*(b*T^2/x-a*T) ∧
    x*P.derivative.eval x=2*m*T^2+σ*((2*m-1)*b*T^2/x-m*a*T) ∧
    x^2*P.derivative.derivative.eval x=2*m*(2*m-1)*T^2+σ*((2*m-1)*(2*m-2)*b*T^2/x-m*(m-1)*a*T) := by
  have m0 : 0 < m := by omega
  have pow1 (j : ℕ) (jp : 0<j) : x^(j-1)*x=x^j := by rw [← pow_succ]; congr 1; omega
  have pow2 (j : ℕ) (jp : 2≤j) : x^(j-1-1)*x^2=x^j := by rw [← pow_add]; congr 1; omega
  have jet (j : ℕ) (jp : 2≤j) :
      x*(X^j : ℝ[X]).derivative.eval x=j*x^j ∧ x^2*(X^j : ℝ[X]).derivative.derivative.eval x=j*(j-1)*x^j := by
    simp only [derivative_X_pow,derivative_C_mul,eval_mul,eval_C,eval_pow,eval_X,Nat.cast_sub (show 1≤j by omega),Nat.cast_one]
    constructor
    · linear_combination (j:ℝ)*pow1 j (by omega)
    · linear_combination (j:ℝ)*(j-1)*pow2 j jp
  have d := jet (2*m) (by omega)
  have o := jet (2*m-1) (by omega)
  have s := jet m hm
  have exp : x^(2*m)=(x^m)^2 := by rw [mul_comm 2 m,pow_mul]
  have odd : x^(2*m-1)=x^(2*m)/x := (eq_div_iff xp.ne').mpr (pow1 _ (by omega))
  push_cast [Nat.cast_sub (show 1≤2*m by omega)] at d o
  simp only [seedProfile,derivative_add,derivative_sub,derivative_C_mul,eval_add,eval_sub,eval_C_mul,eval_pow,eval_X]
  constructor
  · rw [odd,exp]; ring
  · constructor
    · linear_combination d.1+σ*b*o.1-σ*a*s.1+2*m*exp+σ*(2*m-1)*b*(odd.trans (congrArg (· /x) exp))
    · linear_combination d.2+σ*b*o.2-σ*a*s.2+2*m*(2*m-1)*exp+σ*(2*m-1)*(2*m-2)*b*(odd.trans (congrArg (· /x) exp))

def seedB (m : ℕ) (v : ℝ) : ℝ := 2*(m:ℝ)/(2*m-1)*(v^m+1)/(v^(m-1)-1)

def seedA (m : ℕ) (b : ℝ) : ℝ := 2+(2*(m:ℝ)-1)/m*b

/-- Stationarity, equal depth, and curvature for the explicit amplitudes. -/
theorem seed_stationary_pair_at {m : ℕ} (hm : 128 ≤ m) {v : ℝ} (hv : v∈Ioo (1:ℝ) 2)
    (level : v^m*v^(m-1)+1=(2*(m:ℝ)-1)*(v^m+v^(m-1))) :
    let b := seedB m v
    let a := seedA m b
    let P := seedProfile m b a 1
    let Q := seedProfile m b a (-1)
    0<b ∧ 0<a ∧ P.derivative.eval 1=0 ∧ Q.derivative.eval v=0 ∧ P.eval 1=Q.eval v ∧ P.eval 1<0 ∧
      0<P.derivative.derivative.eval 1 ∧ v^2*P.derivative.derivative.eval 1<Q.derivative.derivative.eval v := by
  let T := v^m
  let U := v^(m-1)
  let M : ℝ := m
  have mr : 128≤M := by dsimp [M]; exact_mod_cast hm
  have mp : 0<M := by linarith only [mr]
  have vp := zero_lt_one.trans hv.1
  have up : 1<U := one_lt_pow₀ hv.1 (by omega : m-1≠0)
  have tp : 0<T := pow_pos vp _
  have tv : T=v*U := by dsimp only [T,U]; rw [mul_comm,← pow_succ]; congr 1; omega
  change T*U+1=(2*M-1)*(T+U) at level
  have balance : T=(2*M-1)*(v+1)-1/U := by
    apply (mul_right_cancel₀ (zero_lt_one.trans up).ne')
    rw [sub_mul,one_div_mul_cancel (zero_lt_one.trans up).ne']
    linear_combination level+(2*M-1)*tv
  have fall : 3*M<T := by
    have one := (div_lt_one (zero_lt_one.trans up)).mpr up
    nlinarith only [one,balance,hv.1,mr,mul_pos (show 0<2*M-1 by linarith) (sub_pos.mpr hv.1)]
  let b := 2*M/(2*M-1)*(T+1)/(U-1)
  let a := 2+(2*M-1)/M*b
  have pos2 : 0<2*M-1 := by linarith
  have u1 := sub_pos.mpr up
  have bp : 0<b := div_pos (mul_pos (div_pos (by positivity) pos2) (by positivity)) u1
  have ap : 0<a := by dsimp only [a]; positivity
  have defB : (2*M-1)*b*(U-1)=2*M*(T+1) := by dsimp only [b]; field_simp
  have defA : M*a=2*M+(2*M-1)*b := by dsimp only [a]; field_simp
  have bSmall : b<8 := by
    have t2 := mul_lt_mul_of_pos_right hv.2 (zero_lt_one.trans up)
    have uw : 3<U := by linarith only [tv,t2,fall,mr]
    have lead : 2*M/(2*M-1)<2 := (div_lt_iff₀ pos2).mpr (by linarith only [mr])
    have ratio : (T+1)/(U-1)<4 := (div_lt_iff₀ u1).mpr (by linarith only [tv,t2,uw])
    have product := mul_lt_mul_of_pos_right lead (div_pos (by positivity : 0<T+1) u1)
    dsimp only [b]; rw [mul_div_assoc]
    linarith only [product,ratio]
  obtain ⟨p,pd,pc⟩ := seed_jet (m := m) (by omega) b a 1 (x := 1) zero_lt_one
  obtain ⟨q,qd,qc⟩ := seed_jet (m := m) (by omega) b a (-1) vp
  simp only [one_pow,one_mul,div_one,mul_one] at p pd pc
  let P := seedProfile m b a 1
  let Q := seedProfile m b a (-1)
  change P.eval 1=1+(b-a) at p
  change P.derivative.eval 1=2*M+((2*M-1)*b-M*a) at pd
  change P.derivative.derivative.eval 1=2*M*(2*M-1)+((2*M-1)*(2*M-2)*b-M*(M-1)*a) at pc
  change v*Q.derivative.eval v=2*M*T^2+(-1)*((2*M-1)*b*T^2/v-M*a*T) at qd
  change v^2*Q.derivative.derivative.eval v=2*M*(2*M-1)*T^2+(-1)*((2*M-1)*(2*M-2)*b*T^2/v-M*(M-1)*a*T) at qc
  have frac : T^2/v=T*U := by apply (div_eq_iff vp.ne').mpr; linear_combination T*tv
  change Q.eval v=T^2+(-1)*(b*T^2/v-a*T) at q
  rw [mul_div_assoc,frac] at q
  simp only [mul_div_assoc,frac] at qd qc
  have pd0 : P.derivative.eval 1=0 := by linarith only [pd,defA]
  have qd0 : Q.derivative.eval v=0 := by
    apply (mul_left_cancel₀ vp.ne')
    linear_combination qd-T*defB+T*defA
  have equal : P.eval 1=Q.eval v := by
    let N := M*T*U-(2*M-1)*T-(M-1)
    have shape : 2*N=(T+1)*(2*M-1)*(U-1) := by dsimp only [N]; linear_combination level
    have scaled : M*(P.eval 1-Q.eval v)= -M*(T+1)^2+b*N := by
      dsimp only [N]
      linear_combination M*p-M*q-(T+1)*defA
    have cancel : b*(2*N)=2*M*(T+1)^2 := by
      rw [shape]; linear_combination (T+1)*defB
    apply (mul_left_cancel₀ mp.ne')
    linarith only [scaled,cancel]
  have curP : P.derivative.derivative.eval 1=2*M^2+(2*M-1)*(M-1)*b := by
    linear_combination pc-(M-1)*defA
  have curQ : v^2*Q.derivative.derivative.eval v=2*M*T^2*(T-M*(v+1)+1)/(T-v) := by
    have denom : 0<T-v := by linarith only [fall,hv.2,mr]
    apply (eq_div_iff denom.ne').mpr
    have second : v^2*Q.derivative.derivative.eval v=2*M^2*T^2-(2*M-1)*(M-1)*b*T*U := by
      linear_combination qc-(M-1)*qd+(M-1)*v*qd0
    rw [second]
    have product : U*(T-v)=T*(U-1) := by linear_combination tv
    calc
      _ = 2*M^2*T^2*(T-v)-(M-1)*T^2*((2*M-1)*b*(U-1)) := by
        linear_combination -((2*M-1)*(M-1)*b*T)*product
      _ = _ := by rw [defB]; ring
  have gap : (T-v)/4<T-M*(v+1)+1 := by
    have one := (div_lt_one (zero_lt_one.trans up)).mpr up
    nlinarith only [one,balance,hv.1,hv.2,mr,mul_pos mp (sub_pos.mpr hv.1)]
  have ppos : 0<P.derivative.derivative.eval 1 := by rw [curP]; exact add_pos (by positivity) (mul_pos (mul_pos pos2 (by linarith : 0<M-1)) bp)
  have pbound : P.derivative.derivative.eval 1<18*M^2 := by
    rw [curP]
    nlinarith only [mul_lt_mul_of_pos_left bSmall (mul_pos pos2 (by linarith : 0<M-1)),mr]
  have qbound : M*T^2/2<v^2*Q.derivative.derivative.eval v := by
    rw [curQ]
    apply (lt_div_iff₀ (by linarith only [fall,hv.2,mr] : 0<T-v)).mpr
    nlinarith only [mul_lt_mul_of_pos_left gap (mul_pos mp (sq_pos_of_pos tp))]
  have vv : v^4<16 := by
    have sq := (sq_lt_sq₀ vp.le (by norm_num : (0:ℝ)≤2)).mpr hv.2
    have sq2 := (sq_lt_sq₀ (sq_nonneg v) (sq_nonneg (2:ℝ))).mpr sq
    nlinarith only [sq2]
  have count : 16*(18*M^2)<M*T^2/2 := by
    have square := (sq_lt_sq₀ (by positivity : 0≤3*M) tp.le).mpr fall
    nlinarith only [mul_lt_mul_of_pos_left square mp,mul_nonneg (sub_nonneg.mpr mr) (sq_nonneg M),sq_pos_of_pos mp]
  refine ⟨bp,ap,pd0,qd0,equal,?_,ppos,?_⟩
  · have value : M*P.eval 1= -M-(M-1)*b := by linear_combination M*p-defA
    by_contra! non
    have z : 0≤P.eval 1 := non
    linarith only [value,mp,mul_nonneg mp.le z,mul_pos (by linarith : 0<M-1) bp]
  · change v^2*P.derivative.derivative.eval 1<Q.derivative.derivative.eval v
    apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos vp)).mp
    have bound := mul_lt_mul_of_pos_right vv ppos
    nlinarith only [bound,pbound,count,qbound]

theorem seed_stationary_pair {m : ℕ} (hm : 128 ≤ m) :
    ∃ b>0, ∃ a>0, ∃ v∈Ioo (1:ℝ) 2,
      let P := seedProfile m b a 1
      let Q := seedProfile m b a (-1)
      P.derivative.eval 1=0 ∧ Q.derivative.eval v=0 ∧ P.eval 1=Q.eval v ∧ P.eval 1<0 ∧
        0<P.derivative.derivative.eval 1 ∧ v^2*P.derivative.derivative.eval 1<Q.derivative.derivative.eval v := by
  obtain ⟨v,hv,eq⟩ := seed_depth_equation (m := m) (by omega)
  obtain ⟨bp,ap,h⟩ := seed_stationary_pair_at hm hv eq
  exact ⟨_,bp,_,ap,v,hv,h⟩

theorem seed_sparse_and_coercive {m : ℕ} (hm : 2 ≤ m) (b a σ : ℝ) :
    (seedProfile m b a σ).support.card≤3 ∧ Tendsto (seedProfile m b a σ).eval atTop atTop := by
  classical
  let p := seedProfile m b a σ
  have support : p.support⊆{2*m,2*m-1,m} := by
    intro i hi; by_contra non
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at non
    exact (mem_support_iff.mp hi) (by simp [p,seedProfile,coeff_C_mul,coeff_X_pow,non.1,non.2.1,non.2.2])
  have card : ({2*m,2*m-1,m} : Finset ℕ).card=3 := by simp [show 2*m≠2*m-1 by omega,show 2*m≠m by omega,show 2*m-1≠m by omega]
  have lead : p.coeff (2*m)=1 := by
    simp [p,seedProfile,coeff_C_mul,coeff_X_pow,show 2*m≠2*m-1 by omega,show 2*m≠m by omega]
  have degree : p.natDegree=2*m := by
    apply le_antisymm _ (le_natDegree_of_ne_zero (lead ▸ one_ne_zero))
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi; apply notMem_support_iff.mp
    intro bad; have := support bad
    simp only [Finset.mem_insert,Finset.mem_singleton] at this
    omega
  have leading : p.leadingCoeff=1 := by rw [leadingCoeff,degree,lead]
  exact ⟨(Finset.card_le_card support).trans_eq card,p.tendsto_atTop_of_leadingCoeff_nonneg
    (natDegree_pos_iff_degree_pos.mp (degree ▸ (by omega : 0<2*m))) (leading ▸ zero_le_one)⟩

/-- The explicit equal-depth pair has unique radial minima. -/
theorem seed_equal_minima_at {m : ℕ} (hm : 128 ≤ m) {v : ℝ} (hv : v∈Ioo (1:ℝ) 2)
    (level : v^m*v^(m-1)+1=(2*(m:ℝ)-1)*(v^m+v^(m-1))) :
    let b := seedB m v
    let a := seedA m b
    let P := seedProfile m b a 1
    let Q := seedProfile m b a (-1)
    0<b ∧ 0<a ∧ P.derivative.eval 1=0 ∧ Q.derivative.eval v=0 ∧ P.eval 1=Q.eval v ∧ P.eval 1<0 ∧
      (∀ x≥(0:ℝ), x≠1 → P.eval 1<P.eval x) ∧ (∀ x≥(0:ℝ), x≠v → Q.eval v<Q.eval x) ∧
      0<P.derivative.derivative.eval 1 ∧ v^2*P.derivative.derivative.eval 1<Q.derivative.derivative.eval v := by
  let b := seedB m v
  let a := seedA m b
  obtain ⟨bp,ap,pc,qc,eq,neg,pp,curv⟩ := seed_stationary_pair_at hm hv level
  have zero (σ : ℝ) : (seedProfile m b a σ).eval 0=0 := by
    simp [seedProfile,show m≠0 by omega,show 2*m≠0 by omega,show 2*m-1≠0 by omega]
  obtain ⟨ps,pt⟩ := seed_sparse_and_coercive (m := m) (by omega) b a 1
  obtain ⟨qs,qt⟩ := seed_sparse_and_coercive (m := m) (by omega) b a (-1)
  have xp := zero_lt_one.trans hv.1
  have qp := (mul_pos (sq_pos_of_pos xp) pp).trans curv
  exact ⟨bp,ap,pc,qc,eq,neg,strict_minimum_on_ray_of_three_terms ps pt zero_lt_one
    (by rw [zero]; exact neg) pc pp,strict_minimum_on_ray_of_three_terms qs qt xp (by rw [zero,← eq]; exact neg) qc qp,pp,curv⟩

theorem seed_equal_minima {m : ℕ} (hm : 128 ≤ m) :
    ∃ b>0, ∃ a>0, ∃ v∈Ioo (1:ℝ) 2,
      let P := seedProfile m b a 1
      let Q := seedProfile m b a (-1)
      P.derivative.eval 1=0 ∧ Q.derivative.eval v=0 ∧ P.eval 1=Q.eval v ∧ P.eval 1<0 ∧
        (∀ x≥(0:ℝ), x≠1 → P.eval 1<P.eval x) ∧ (∀ x≥(0:ℝ), x≠v → Q.eval v<Q.eval x) ∧
        0<P.derivative.derivative.eval 1 ∧ v^2*P.derivative.derivative.eval 1<Q.derivative.derivative.eval v := by
  obtain ⟨v,hv,level⟩ := seed_depth_equation (m := m) (by omega)
  obtain ⟨bp,ap,h⟩ := seed_equal_minima_at hm hv level
  exact ⟨_,bp,_,ap,v,hv,h⟩

end SparseLienard.R48Valley
