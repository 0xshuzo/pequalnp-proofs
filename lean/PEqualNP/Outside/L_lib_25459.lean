import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25459

private def H (a b c d e : ℂ) := a*c*e + 2*b*c*d - c^3 - a*d^2 - e*b^2

private theorem local_zero (s : ℕ → ℂ) (d k : ℕ) (hk : k + 4 ≤ d)
    (hp : (∀ j, j ≤ d → j % 2 = 1 → s j = 0) ∨ (∀ j, j ≤ d → j % 2 = 0 → s j = 0))
    (hr : s k * s (k+4) = s (k+2)^2) :
    H (s k) (s (k+1)) (s (k+2)) (s (k+3)) (s (k+4)) = 0 := by
  rcases hp with hp | hp <;> rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with he | he
  all_goals first
    | rw [hp (k+1) (by omega) (by omega), hp (k+3) (by omega) (by omega)]
      unfold H
      linear_combination (s (k+2)) * hr
    | rw [hp k (by omega) (by omega), hp (k+2) (by omega) (by omega), hp (k+4) (by omega) (by omega)]
      simp [H]

private def m (x y w : Fin 3 → ℂ) (j : ℕ) : ℂ :=
  ∑ a, w a * x a ^ (4-j) * y a ^ j

set_option maxHeartbeats 2500000 in
private theorem formula (x y w : Fin 3 → ℂ) :
    H (m x y w 0) (m x y w 1) (m x y w 2) (m x y w 3) (m x y w 4) =
    w 0 * w 1 * w 2 * (x 0*y 1-x 1*y 0)^2 * (x 0*y 2-x 2*y 0)^2 * (x 1*y 2-x 2*y 1)^2 := by
  norm_num [m, H, Fin.sum_univ_three]; ring

private theorem threePowers : ∀ (d : ℕ) (x y v : Fin 3 → ℂ), 4 ≤ d →
  (∀ a : Fin 3, v a ≠ 0) →
  (∀ a b : Fin 3, a ≠ b → x a * y b ≠ x b * y a) →
  let s : ℕ → ℂ := fun j =>
    (Finset.univ : Finset (Fin 3)).sum (fun a : Fin 3 => v a * x a ^ (d - j) * y a ^ j)
  ¬ (((∀ j : ℕ, j ≤ d → j % 2 = 1 → s j = 0) ∨ (∀ j : ℕ, j ≤ d → j % 2 = 0 → s j = 0)) ∧
     (∀ k : ℕ, k + 4 ≤ d → s k * s (k + 4) = s (k + 2) ^ 2)) := by
  intro d x y v hd hv hxy
  dsimp only
  let s := fun j : ℕ => ∑ a, v a * x a ^ (d-j) * y a ^ j
  change ¬ ((_ ∨ _) ∧ _)
  rintro ⟨hp, hr⟩
  have block (k : ℕ) (hk : k+4 ≤ d)
      (hw : ∀ a, v a * x a ^ (d-(k+4)) * y a ^ k ≠ 0) : False := by
    let w := fun a => v a * x a ^ (d-(k+4)) * y a ^ k
    have hm (j : ℕ) (hj : j ≤ 4) : s (k+j) = PEqualNP.Outside.L_lib_25459.m x y w j := by
      unfold s PEqualNP.Outside.L_lib_25459.m w
      apply Finset.sum_congr rfl
      intro a _
      rw [show d-(k+j) = (d-(k+4)) + (4-j) by omega, pow_add, pow_add]
      ring
    have hh := PEqualNP.Outside.L_lib_25459.local_zero s d k hk hp (hr k hk)
    rw [show s k = PEqualNP.Outside.L_lib_25459.m x y w 0 by simpa using hm 0 (by decide),
        hm 1 (by decide), hm 2 (by decide), hm 3 (by decide), hm 4 (by decide),
        PEqualNP.Outside.L_lib_25459.formula] at hh
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 2))
      (pow_ne_zero _ (sub_ne_zero.mpr (hxy 0 1 (by decide)))))
      (pow_ne_zero _ (sub_ne_zero.mpr (hxy 0 2 (by decide)))))
      (pow_ne_zero _ (sub_ne_zero.mpr (hxy 1 2 (by decide))))) hh
  by_cases hx : ∀ a, x a ≠ 0
  · apply block 0 (by omega)
    intro a
    simp [hv a, hx a]
  by_cases hy : ∀ a, y a ≠ 0
  · apply block (d-4) (by omega)
    intro a
    simp [show d-(d-4+4) = 0 by omega, hv a, hy a]
  push Not at hx hy
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨c, hc⟩ := exists_ne a
    exact hxy c a hc (by simp [ha, hb])
  obtain ⟨c, hc⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
    fin_cases a <;> fin_cases b <;> decide
  have xc : x c ≠ 0 := by
    intro h
    exact hxy c a hc.1 (by simp [ha,h])
  have yc : y c ≠ 0 := by
    intro h
    exact hxy c b hc.2 (by simp [hb,h])
  have nonzero (j : ℕ) (hj : 0 < j) (hj' : j < d) : s j ≠ 0 := by
    have onlyc : s j = v c * x c ^ (d-j) * y c ^ j := by
      apply Finset.sum_eq_single c
      · intro z _ hzc
        have : z = a ∨ z = b := by
          by_contra! hz
          omega
        rcases this with rfl | rfl
        · simp [ha, zero_pow (show d-j ≠ 0 by omega)]
        · simp [hb, zero_pow (show j ≠ 0 by omega)]
      · simp
    rw [onlyc]
    exact mul_ne_zero (mul_ne_zero (hv c) (pow_ne_zero _ xc)) (pow_ne_zero _ yc)
  rcases hp with h | h
  · exact nonzero 1 (by decide) (by omega) (h 1 (by omega) (by decide))
  · exact nonzero 2 (by decide) (by omega) (h 2 (by omega) (by decide))

private theorem filter_three (w : ℂ) (hw : IsPrimitiveRoot w 3) (d m : ℕ) :
    (if m % 3 = (2*d) % 3 then (1:ℂ) else 0) =
      ∑ a : Fin 3, ((w ^ a.val)^d / 3) * (w ^ a.val)^m := by
  let z := w^(d+m)
  have ht (a : Fin 3) : ((w ^ a.val)^d / 3) * (w ^ a.val)^m = z^a.val / 3 := by
    dsimp [z]
    rw [← pow_mul, ← pow_mul, ← pow_mul, Nat.add_mul]
    rw [Nat.mul_comm d, Nat.mul_comm m, pow_add]
    ring
  simp_rw [ht]
  rw [Fin.sum_univ_three]
  change _ = z^0/3 + z^1/3 + z^2/3
  split
  · rename_i h
    have hz : z = 1 := (hw.pow_eq_one_iff_dvd _).2 (by omega)
    norm_num [hz]
  · rename_i h
    have hn : z ≠ 1 := fun he => h (by have := (hw.pow_eq_one_iff_dvd _).1 he; omega)
    have he : z^3 = 1 := by
      dsimp [z]
      rw [← pow_mul, Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow]
    have hz : (z-1)*(1+z+z^2) = 0 := by linear_combination he
    have hz' := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)
    linear_combination -hz' / 3

private theorem expand_three (d j : ℕ) (p q r t : ℂ) (z v : Fin 3 → ℂ) :
    (∑ i ∈ Finset.range (d-j+1), ∑ l ∈ Finset.range (j+1),
      (↑((d-j).choose i) : ℂ) * ↑(j.choose l) * p^(d-j-i) * q^i * r^(j-l) * t^l *
        (∑ a, v a * (z a)^(i+l))) =
    ∑ a, v a * (p+q*z a)^(d-j) * (r+t*z a)^j := by
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [add_comm p, add_pow, add_comm r, add_pow]
  rw [Finset.mul_sum (a := v a), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [pow_add, mul_pow, mul_pow]
  ring

end PEqualNP.Outside.L_lib_25459

theorem PEqualNP.Outside.L_lib_25459 : ∀ (d : ℕ) (p q r t : ℂ), 4 ≤ d → p * t - q * r ≠ 0 →
  let f : ℕ → ℂ := fun m => if m % 3 = (2 * d) % 3 then (1 : ℂ) else (0 : ℂ)
  let s : ℕ → ℂ := fun j =>
    (Finset.range (d - j + 1)).sum (fun i =>
      (Finset.range (j + 1)).sum (fun l =>
        ((Nat.choose (d - j) i : ℕ) : ℂ) * ((Nat.choose j l : ℕ) : ℂ) *
          p ^ (d - j - i) * q ^ i * r ^ (j - l) * t ^ l * f (i + l)))
  ¬ (((∀ j : ℕ, j ≤ d → j % 2 = 1 → s j = 0) ∨ (∀ j : ℕ, j ≤ d → j % 2 = 0 → s j = 0)) ∧
     (∀ k : ℕ, k + 4 ≤ d → s k * s (k + 4) = s (k + 2) ^ 2)) := by
  intro d p q r t hd hdet
  obtain ⟨w, hw⟩ : ∃ w : ℂ, IsPrimitiveRoot w 3 := ⟨_, Complex.isPrimitiveRoot_exp 3 (by decide)⟩
  let z := fun a : Fin 3 => w^a.val
  let v := fun a : Fin 3 => (z a)^d / 3
  let x := fun a : Fin 3 => p + q*z a
  let y := fun a : Fin 3 => r + t*z a
  have hv (a : Fin 3) : v a ≠ 0 := by
    dsimp [v,z]
    exact div_ne_zero (pow_ne_zero _ (pow_ne_zero _ (hw.ne_zero (by decide)))) (by norm_num)
  have hxy (a b : Fin 3) (h : a ≠ b) : x a * y b ≠ x b * y a := by
    intro he
    have hn : z b ≠ z a := fun he' => h (Fin.ext (hw.pow_inj a.isLt b.isLt he'.symm))
    apply mul_ne_zero hdet (sub_ne_zero.mpr hn)
    dsimp [x,y] at he
    linear_combination he
  have elim := PEqualNP.Outside.L_lib_25459.threePowers d x y v hd hv hxy
  dsimp only
  simp_rw [PEqualNP.Outside.L_lib_25459.filter_three w hw d,
    PEqualNP.Outside.L_lib_25459.expand_three]
  exact elim
