import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_236.Minority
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

theorem threeMons (p : ℝ[X]) (hp : p.support.card≤3) :
    ∃ (e : Fin 3 → ℕ) (a : Fin 3 → ℝ), p=∑i,C (a i)*X^(e i) := by
  have one (q : ℝ[X]) (n : ℕ) (hc : q.support.card ≤ n+1) : q.eraseLead.support.card≤n := by
    by_cases z : q=0
    · simp [z]
    · have h := Polynomial.card_support_eraseLead_add_one z
      omega
  have r := one p 2 hp
  have t := one p.eraseLead 1 r
  have u := one p.eraseLead.eraseLead 0 t
  have h0 : p.eraseLead.eraseLead.eraseLead=0 := Polynomial.card_support_eq_zero.mp (by omega)
  have split (q : ℝ[X]) : q.eraseLead+C q.leadingCoeff*X^q.natDegree=q := by
    rw [Polynomial.C_mul_X_pow_eq_monomial]
    exact q.eraseLead_add_monomial_natDegree_leadingCoeff
  refine ⟨![p.eraseLead.eraseLead.natDegree,p.eraseLead.natDegree,p.natDegree],
    ![p.eraseLead.eraseLead.leadingCoeff,p.eraseLead.leadingCoeff,p.leadingCoeff],?_⟩
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have v := split p.eraseLead.eraseLead
  rw [h0,zero_add] at v
  rw [v,split p.eraseLead]
  exact (split p).symm

end PEqualNP.Outside.L_gct_236.Minority
