import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238.SignedFour
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

noncomputable def kill (a : ℕ) (p : K[X]) : K[X] := X * derivative p - C (a : K) * p

theorem killCoeff (p : K[X]) (a j : ℕ) :
    (kill a p).coeff j = ((j:K) - (a:K))*p.coeff j := by
  cases j with
  | zero => simp [kill]
  | succ j =>
    simp only [kill,coeff_sub,coeff_X_mul,coeff_derivative,coeff_C_mul]
    push_cast
    ring

theorem step (p : K[X]) (x : K) (a k : ℕ)
    (h : (X-C x)^(k+1) ∣ p) : (X-C x)^k ∣ kill a p := by
  obtain ⟨q,rfl⟩ := h
  refine ⟨X*(C (((k+1:ℕ):K))*q + (X-C x)*derivative q) - C (a:K)*(X-C x)*q,?_⟩
  unfold kill
  rw [derivative_mul,derivative_pow]
  simp only [Nat.add_sub_cancel,derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,pow_succ]
  ring

theorem singletonCase (p : K[X]) (a : ℕ) (hk : kill a p=0) :
    p=C (p.coeff a)*X^a := by
  ext j
  by_cases eq : a=j
  · subst j
    simp [coeff_C_mul_X_pow]
  · have h := killCoeff p a j
    rw [hk,coeff_zero] at h
    have hj : (j : K)≠(a:K) := by exact_mod_cast Ne.symm eq
    have z : p.coeff j=0 := (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr hj)
    simp [coeff_C_mul_X_pow,eq,Ne.symm eq,z]

theorem kill_ne_zero (p : ℝ[X]) (x : ℝ) (hx : 0 < x) (a k : ℕ)
    (nz : p ≠ 0) (dvd : (X - C x)^(k+1) ∣ p) : kill a p ≠ 0 := by
  intro z
  have hv : p.eval x = 0 := by obtain ⟨q,rfl⟩ := dvd; simp
  have form := singletonCase p a z
  have ev := congrArg (Polynomial.eval x) form
  rw [hv] at ev
  simp only [eval_mul,eval_C,eval_pow,eval_X] at ev
  have ha : p.coeff a ≠ 0 := by
    intro h
    rw [h] at form
    exact nz (by simpa using form)
  exact (mul_ne_zero ha (pow_ne_zero _ hx.ne')) ev.symm

theorem noPower (x : ℝ) (hx : 0<x) (S : Finset ℕ) (p : ℝ[X]) (nz : p ≠ 0)
    (pos : ∀ j, j∉S → 0≤p.coeff j) : ¬ (X-C x)^(2*S.card+1) ∣ p := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty =>
    intro dv
    have ev : p.eval x = 0 := by
      obtain ⟨q,rfl⟩ := dv
      simp
    have ne : p.support.Nonempty := by
      by_contra neg
      apply nz
      ext j
      by_contra hj
      exact neg ⟨j,Polynomial.mem_support_iff.mpr (by simpa using hj)⟩
    have large : 0 < p.eval x := by
      rw [Polynomial.eval_eq_sum,Polynomial.sum_def]
      apply Finset.sum_pos _ ne
      intro j hj
      exact mul_pos (lt_of_le_of_ne (pos j (by simp)) (Ne.symm (Polynomial.mem_support_iff.mp hj))) (pow_pos hx j)
    exact (ne_of_gt large) ev
  | @insert a S ha ih =>
    intro dv
    let k := 2*S.card+1
    have hsize : 2*(insert a S).card+1 = (k+1)+1 := by
      rw [Finset.card_insert_of_notMem ha]
      dsimp [k]
      omega
    rw [hsize] at dv
    have once := step p x a (k+1) dv
    have twice := step (kill a p) x a k once
    have nz1 := kill_ne_zero p x hx a (k+1) nz dv
    have nz2 := kill_ne_zero (kill a p) x hx a k nz1 once
    apply ih _ nz2 _ twice
    intro j hj
    rw [killCoeff,killCoeff,←mul_assoc,←sq]
    by_cases hja : j = a
    · subst j
      simp
    · exact mul_nonneg (sq_nonneg _) (pos j (by simp [hja,hj]))

theorem bound (x : ℝ) (hx : 0<x) (S : Finset ℕ) (p : ℝ[X]) (nz : p ≠ 0)
    (pos : ∀ j, j∉S → 0≤p.coeff j) : p.rootMultiplicity x ≤ 2*S.card := by
  by_contra! h
  exact noPower x hx S p nz pos ((le_rootMultiplicity_iff nz).mp h)


open Polynomial
set_option maxHeartbeats 0
set_option maxRecDepth 8192
noncomputable section
private theorem nnMul (p q : ℝ[X]) (hp : ∀ n,0≤p.coeff n) (hq : ∀ n,0≤q.coeff n)
    (n : ℕ) : 0≤(p*q).coeff n := by
  rw [coeff_mul]
  exact Finset.sum_nonneg (fun t _ => mul_nonneg (hp t.1) (hq t.2))
private theorem nnCube (p : ℝ[X]) (hp : ∀ n,0≤p.coeff n) (n : ℕ) : 0≤(p^3).coeff n := by
  rw [show p^3=p*p*p by ring]
  exact nnMul _ _ (nnMul _ _ hp hp) hp n

theorem signed2 (p q : ℝ[X]) (hp : ∀ n,0≤p.coeff n) (hq : ∀ n,0≤q.coeff n)
    (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (i j k l : Nat) (x : ℝ) (hx : 0<x) (nz : (p^3+q^3+(C a*X^i + C b*X^j + -C c*X^k + -C d*X^l)^3)≠0) :
    (p^3+q^3+(C a*X^i + C b*X^j + -C c*X^k + -C d*X^l)^3).rootMultiplicity x ≤ 20 := by
  classical
  let S : Finset Nat := {(i + i + k),(i + i + l),(i + j + k),(i + j + l),(j + j + k),(j + j + l),(k + k + k),(k + k + l),(k + l + l),(l + l + l)}
  have split : (C a*X^i + C b*X^j + -C c*X^k + -C d*X^l : ℝ[X])^3=(C (1*a*a*a)*X^(i + i + i) + C (3*a*a*b)*X^(i + i + j) + C (3*a*b*b)*X^(i + j + j) + C (3*a*c*c)*X^(i + k + k) + C (6*a*c*d)*X^(i + k + l) + C (3*a*d*d)*X^(i + l + l) + C (1*b*b*b)*X^(j + j + j) + C (3*b*c*c)*X^(j + k + k) + C (6*b*c*d)*X^(j + k + l) + C (3*b*d*d)*X^(j + l + l))-(C (3*a*a*c)*X^(i + i + k) + C (3*a*a*d)*X^(i + i + l) + C (6*a*b*c)*X^(i + j + k) + C (6*a*b*d)*X^(i + j + l) + C (3*b*b*c)*X^(j + j + k) + C (3*b*b*d)*X^(j + j + l) + C (1*c*c*c)*X^(k + k + k) + C (3*c*c*d)*X^(k + k + l) + C (3*c*d*d)*X^(k + l + l) + C (1*d*d*d)*X^(l + l + l)) := by
    simp only [map_mul,map_ofNat,map_one,pow_add]
    ring
  have cnt : S.card≤10 := by
    dsimp [S]
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    simp
  have out : ∀ n, n∉S → 0≤(p^3+q^3+(C a*X^i + C b*X^j + -C c*X^k + -C d*X^l)^3).coeff n := by
    intro n off
    have no0 : (i + i + k)≠n := by intro eq; apply off; rw [←eq]; simp [S]
    have no1 : (i + i + l)≠n := by intro eq; apply off; rw [←eq]; simp [S]
    have no2 : (i + j + k)≠n := by intro eq; apply off; rw [←eq]; simp [S]
    have no3 : (i + j + l)≠n := by intro eq; apply off; rw [←eq]; simp [S]
    have no4 : (j + j + k)≠n := by intro eq; apply off; rw [←eq]; simp [S]
    have no5 : (j + j + l)≠n := by intro eq; apply off; rw [←eq]; simp [S]
    have no6 : (k + k + k)≠n := by intro eq; apply off; rw [←eq]; simp [S]
    have no7 : (k + k + l)≠n := by intro eq; apply off; rw [←eq]; simp [S]
    have no8 : (k + l + l)≠n := by intro eq; apply off; rw [←eq]; simp [S]
    have no9 : (l + l + l)≠n := by intro eq; apply off; rw [←eq]; simp [S]
    rw [split]
    simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, if_neg (Ne.symm no0), if_neg (Ne.symm no1), if_neg (Ne.symm no2), if_neg (Ne.symm no3), if_neg (Ne.symm no4), if_neg (Ne.symm no5), if_neg (Ne.symm no6), if_neg (Ne.symm no7), if_neg (Ne.symm no8), if_neg (Ne.symm no9), add_zero, sub_zero]
    have pu := nnCube p hp n
    have qu := nnCube q hq n
    repeat' first | apply add_nonneg | exact pu | exact qu | (split <;> positivity)
  have h := bound x hx S _ nz out
  omega

theorem signed3 (p q : ℝ[X]) (hp : ∀ n,0≤p.coeff n) (hq : ∀ n,0≤q.coeff n)
    (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (i j k l : Nat) (x : ℝ) (hx : 0<x) (nz : (p^3+q^3+(C a*X^i + C b*X^j + C c*X^k + -C d*X^l)^3)≠0) :
    (p^3+q^3+(C a*X^i + C b*X^j + C c*X^k + -C d*X^l)^3).rootMultiplicity x ≤ 14 := by
  classical
  let S : Finset Nat := {(i + i + l),(i + j + l),(i + k + l),(j + j + l),(j + k + l),(k + k + l),(l + l + l)}
  have split : (C a*X^i + C b*X^j + C c*X^k + -C d*X^l : ℝ[X])^3=(C (1*a*a*a)*X^(i + i + i) + C (3*a*a*b)*X^(i + i + j) + C (3*a*a*c)*X^(i + i + k) + C (3*a*b*b)*X^(i + j + j) + C (6*a*b*c)*X^(i + j + k) + C (3*a*c*c)*X^(i + k + k) + C (3*a*d*d)*X^(i + l + l) + C (1*b*b*b)*X^(j + j + j) + C (3*b*b*c)*X^(j + j + k) + C (3*b*c*c)*X^(j + k + k) + C (3*b*d*d)*X^(j + l + l) + C (1*c*c*c)*X^(k + k + k) + C (3*c*d*d)*X^(k + l + l))-(C (3*a*a*d)*X^(i + i + l) + C (6*a*b*d)*X^(i + j + l) + C (6*a*c*d)*X^(i + k + l) + C (3*b*b*d)*X^(j + j + l) + C (6*b*c*d)*X^(j + k + l) + C (3*c*c*d)*X^(k + k + l) + C (1*d*d*d)*X^(l + l + l)) := by
    simp only [map_mul,map_ofNat,map_one,pow_add]
    ring
  have cnt : S.card≤7 := by
    dsimp [S]
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    simp
  have out : ∀ n, n∉S → 0≤(p^3+q^3+(C a*X^i + C b*X^j + C c*X^k + -C d*X^l)^3).coeff n := by
    intro n off
    have no0 : (i + i + l)≠n := by intro eq; apply off; rw [←eq]; simp [S]
    have no1 : (i + j + l)≠n := by intro eq; apply off; rw [←eq]; simp [S]
    have no2 : (i + k + l)≠n := by intro eq; apply off; rw [←eq]; simp [S]
    have no3 : (j + j + l)≠n := by intro eq; apply off; rw [←eq]; simp [S]
    have no4 : (j + k + l)≠n := by intro eq; apply off; rw [←eq]; simp [S]
    have no5 : (k + k + l)≠n := by intro eq; apply off; rw [←eq]; simp [S]
    have no6 : (l + l + l)≠n := by intro eq; apply off; rw [←eq]; simp [S]
    rw [split]
    simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, if_neg (Ne.symm no0), if_neg (Ne.symm no1), if_neg (Ne.symm no2), if_neg (Ne.symm no3), if_neg (Ne.symm no4), if_neg (Ne.symm no5), if_neg (Ne.symm no6), add_zero, sub_zero]
    have pu := nnCube p hp n
    have qu := nnCube q hq n
    repeat' first | apply add_nonneg | exact pu | exact qu | (split <;> positivity)
  have h := bound x hx S _ nz out
  omega
end
end PEqualNP.Outside.L_gct_238.SignedFour
