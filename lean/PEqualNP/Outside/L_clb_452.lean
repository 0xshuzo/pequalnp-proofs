import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_452_aux

open Nat

theorem fact3 (n : ℕ) : n ^ n ≤ 3 ^ n * n ! := by
  have h1 : (n : ℝ) ^ n / n ! ≤ Real.exp n := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (by positivity) n
  have h2 : Real.exp n ≤ 3 ^ n := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le n
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have h3 : (n : ℝ) ^ n ≤ 3 ^ n * n ! := by
    rw [div_le_iff₀ hf] at h1
    nlinarith
  exact_mod_cast h3

theorem pow_le_fact (n x : ℕ) (h : 3 * x ≤ n) : x ^ n ≤ n ! := by
  have h1 : (3 * x) ^ n ≤ n ^ n := Nat.pow_le_pow_left h n
  have h2 := fact3 n
  rw [mul_pow] at h1
  have h3 : 3 ^ n * x ^ n ≤ 3 ^ n * n ! := h1.trans h2
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

theorem choose_mul_le (n k : ℕ) : n.choose k * k ! ≤ n ^ k := by
  have := Nat.descFactorial_le_pow n k
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm] at this
  exact this

theorem choose_le (n k : ℕ) : n.choose k ≤ n ^ k :=
  (Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)).trans (choose_mul_le n k)

theorem ceil_ge (X a : ℕ) (ha : 1 ≤ a) : X ≤ a * ((X + a - 1) / a) := by
  have h1 := Nat.div_add_mod (X + a - 1) a
  have h2 := Nat.mod_lt (X + a - 1) (show a > 0 by omega)
  omega

theorem ceil_le (X a : ℕ) : a * ((X + a - 1) / a) ≤ X + a - 1 :=
  Nat.mul_div_le (X + a - 1) a

theorem pow_lt_of (q e n : ℕ) (hq : q < 2 ^ e) (hn : n ≠ 0) : q ^ n < 2 ^ (e * n) := by
  rw [pow_mul]
  exact Nat.pow_lt_pow_left hq hn

theorem two_pow_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h

theorem twice_le_pow (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      decide
    · rw [pow_succ]
      omega

theorem pair_bound (n p g : ℕ) (hp : 1 ≤ p) (hn : n ≤ 2 ^ p) :
    (n * (n - 1) / 2) ^ g ≤ 2 ^ (g * (2 * p - 1)) := by
  have hsplit : p + p = (2 * p - 1) + 1 := by omega
  have hprod : n * (n - 1) ≤ 2 ^ (2 * p - 1) * 2 := calc
    n * (n - 1) ≤ 2 ^ p * 2 ^ p := Nat.mul_le_mul hn ((Nat.sub_le n 1).trans hn)
    _ = 2 ^ (p + p) := (pow_add (2 : ℕ) p p).symm
    _ = 2 ^ (2 * p - 1) * 2 := by rw [hsplit, pow_succ]
  have hhalf : n * (n - 1) / 2 ≤ 2 ^ (2 * p - 1) := by omega
  calc (n * (n - 1) / 2) ^ g ≤ (2 ^ (2 * p - 1)) ^ g := Nat.pow_le_pow_left hhalf g
    _ = 2 ^ (g * (2 * p - 1)) := by rw [← pow_mul, Nat.mul_comm (2 * p - 1) g]

theorem nlo (u e : ℕ) (hu : 1 ≤ u) :
    (u + 1) ^ 2 ≤ (u + 1) ^ (e + 2) * ((u + 1) ^ (e + 2) - 1) / ((u + 1) * (u + 1 - 1)) := by
  have hu1 : u + 1 - 1 = u := by omega
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))]
  have hq2d : (u + 1) ^ 2 ≤ (u + 1) ^ (e + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : (u + 1) ^ 2 - 1 = u * (u + 2) := by
    have : (u + 1) ^ 2 = u * (u + 2) + 1 := by ring
    omega
  calc (u + 1) ^ 2 * ((u + 1) * (u + 1 - 1)) ≤ (u + 1) ^ 2 * ((u + 1) ^ 2 - 1) := by
        rw [hu1, hsq]
        apply Nat.mul_le_mul_left
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left u (by omega)
    _ ≤ (u + 1) ^ (e + 2) * ((u + 1) ^ (e + 2) - 1) :=
        Nat.mul_le_mul hq2d (Nat.sub_le_sub_right hq2d 1)

theorem nhi (u e : ℕ) (hu : 1 ≤ u) :
    (u + 1) ^ (e + 2) * ((u + 1) ^ (e + 2) - 1) / ((u + 1) * (u + 1 - 1)) ≤
      2 * (u + 1) ^ (2 * e + 2) := by
  have hu1 : u + 1 - 1 = u := by omega
  apply Nat.div_le_of_le_mul
  rw [hu1]
  have h1 : (u + 1) ^ (e + 2) * ((u + 1) ^ (e + 2) - 1) ≤ (u + 1) ^ (e + 2) * (u + 1) ^ (e + 2) :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : (u + 1) ^ (e + 2) * (u + 1) ^ (e + 2) = (u + 1) ^ 2 * (u + 1) ^ (2 * e + 2) := by ring
  have h3 : (u + 1) ^ 2 ≤ 2 * ((u + 1) * u) := by nlinarith
  calc _ ≤ _ := h1
    _ = (u + 1) ^ 2 * (u + 1) ^ (2 * e + 2) := h2
    _ ≤ 2 * ((u + 1) * u) * (u + 1) ^ (2 * e + 2) := Nat.mul_le_mul_right _ h3
    _ = (u + 1) * u * (2 * (u + 1) ^ (2 * e + 2)) := by ring

theorem gbound (u e : ℕ) (hu : 1 ≤ u) :
    ((u + 1) ^ (e + 2) - 1) / (u + 1 - 1) ≤ 2 * (u + 1) ^ (e + 1) := by
  have hu1 : u + 1 - 1 = u := by omega
  apply Nat.div_le_of_le_mul
  rw [hu1]
  have h1 : (u + 1) ^ (e + 2) = (u + 1) * (u + 1) ^ (e + 1) := by ring
  have h2 : u + 1 ≤ u * 2 := by omega
  calc (u + 1) ^ (e + 2) - 1 ≤ (u + 1) ^ (e + 2) := Nat.sub_le _ _
    _ = (u + 1) * (u + 1) ^ (e + 1) := h1
    _ ≤ u * 2 * (u + 1) ^ (e + 1) := Nat.mul_le_mul_right _ h2
    _ = u * (2 * (u + 1) ^ (e + 1)) := by ring

theorem c9 (u e ell rho r a m : ℕ) (hu : 1 ≤ u) (hq2 : u + 1 < 2 ^ (ell + 1))
    (er : r = 3 * 2 ^ rho) (ha : a + rho = ell + 2) (em : m = 2 ^ a)
    (H1 : 3 * e + 5 + (3 * e + 5) * ell + 3 ≤ r) :
    4 * ((u + 1) ^ (e + 2)) ^ 2 * (((u + 1) ^ (e + 2) - 1) / (u + 1 - 1)) * (u + 1).choose r < m ^ r := by
  have hcr := choose_mul_le (u + 1) r
  have hfr : (2 ^ rho) ^ r ≤ r ! := pow_le_fact r (2 ^ rho) (by omega)
  have hmr : 2 ^ ((ell + 2) * r) ≤ m ^ r * r ! := by
    have : 2 ^ ((ell + 2) * r) = m ^ r * (2 ^ rho) ^ r := by
      rw [em, ← pow_mul, ← pow_mul, ← pow_add, ← Nat.add_mul, ha]
    rw [this]
    exact Nat.mul_le_mul_left _ hfr
  have hbig : 8 * (u + 1) ^ (3 * e + 5 + r) < 2 ^ ((ell + 2) * r) := by
    have h1 := pow_lt_of (u + 1) (ell + 1) (3 * e + 5 + r) hq2 (by omega)
    have h2 : 8 * 2 ^ ((ell + 1) * (3 * e + 5 + r)) = 2 ^ (3 + (ell + 1) * (3 * e + 5 + r)) := by ring
    have h3 : 3 + (ell + 1) * (3 * e + 5 + r) ≤ (ell + 2) * r := by
      have x1 : (ell + 1) * (3 * e + 5 + r) = 3 * e + 5 + (3 * e + 5) * ell + (ell + 1) * r := by ring
      have x2 : (ell + 2) * r = (ell + 1) * r + r := by ring
      omega
    calc 8 * (u + 1) ^ (3 * e + 5 + r) < 8 * 2 ^ ((ell + 1) * (3 * e + 5 + r)) := by omega
      _ = _ := h2
      _ ≤ _ := two_pow_le h3
  have hG := gbound u e hu
  have hlhs : 4 * ((u + 1) ^ (e + 2)) ^ 2 * (((u + 1) ^ (e + 2) - 1) / (u + 1 - 1)) * (u + 1).choose r * r ! ≤
      8 * (u + 1) ^ (3 * e + 5 + r) := by
    calc 4 * ((u + 1) ^ (e + 2)) ^ 2 * (((u + 1) ^ (e + 2) - 1) / (u + 1 - 1)) * (u + 1).choose r * r !
        = 4 * ((u + 1) ^ (e + 2)) ^ 2 * (((u + 1) ^ (e + 2) - 1) / (u + 1 - 1)) * ((u + 1).choose r * r !) := by ring
      _ ≤ 4 * ((u + 1) ^ (e + 2)) ^ 2 * (2 * (u + 1) ^ (e + 1)) * (u + 1) ^ r := by gcongr
      _ = 8 * (u + 1) ^ (3 * e + 5 + r) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hlhs (lt_of_lt_of_le hbig hmr))

theorem c10 (u e ell t theta a m X : ℕ) (hu : 1 ≤ u) (hell : 1 ≤ ell) (hq2 : u + 1 < 2 ^ (ell + 1))
    (hθ : 3 * 2 ^ theta ≤ t) (em : m = 2 ^ a) (hkey : 2 * a + theta = ell + 1 + X)
    (hXt : 4 * (e + 2) * (ell + 1) ≤ X * t) :
    4 * ((u + 1) ^ (e + 2)) ^ 2 * ((u + 1) ^ (e + 2) * ((u + 1) ^ (e + 2) - 1) / ((u + 1) * (u + 1 - 1))) *
      (u + 1).choose t < m ^ (2 * t) := by
  have hft : (2 ^ theta) ^ t ≤ t ! := pow_le_fact t _ hθ
  have hmt : 2 ^ ((ell + 1) * t + 4 * (e + 2) * (ell + 1)) ≤ m ^ (2 * t) * t ! := by
    have h1 : 2 ^ ((ell + 1) * t + 4 * (e + 2) * (ell + 1)) ≤ 2 ^ ((2 * a + theta) * t) := by
      apply two_pow_le
      have x : (ell + 1 + X) * t = (ell + 1) * t + X * t := by ring
      rw [hkey, x]
      omega
    have h2 : 2 ^ ((2 * a + theta) * t) = m ^ (2 * t) * (2 ^ theta) ^ t := by
      rw [em, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [h2] at h1
    exact h1.trans (Nat.mul_le_mul_left _ hft)
  have hbig : 8 * (u + 1) ^ (4 * e + 6 + t) < 2 ^ ((ell + 1) * t + 4 * (e + 2) * (ell + 1)) := by
    have h1 := pow_lt_of (u + 1) (ell + 1) (4 * e + 6 + t) hq2 (by omega)
    have h2 : 8 * 2 ^ ((ell + 1) * (4 * e + 6 + t)) = 2 ^ (3 + (ell + 1) * (4 * e + 6 + t)) := by ring
    have h3 : 3 + (ell + 1) * (4 * e + 6 + t) ≤ (ell + 1) * t + 4 * (e + 2) * (ell + 1) := by
      have x1 : (ell + 1) * (4 * e + 6 + t) = (4 * e + 6) * (ell + 1) + (ell + 1) * t := by ring
      have x2 : 4 * (e + 2) * (ell + 1) = (4 * e + 6) * (ell + 1) + 2 * (ell + 1) := by ring
      omega
    calc 8 * (u + 1) ^ (4 * e + 6 + t) < 8 * 2 ^ ((ell + 1) * (4 * e + 6 + t)) := by omega
      _ = _ := h2
      _ ≤ _ := two_pow_le h3
  have hcr := choose_mul_le (u + 1) t
  have hN := nhi u e hu
  have hlhs : 4 * ((u + 1) ^ (e + 2)) ^ 2 * ((u + 1) ^ (e + 2) * ((u + 1) ^ (e + 2) - 1) / ((u + 1) * (u + 1 - 1))) *
      (u + 1).choose t * t ! ≤ 8 * (u + 1) ^ (4 * e + 6 + t) := by
    calc _ = 4 * ((u + 1) ^ (e + 2)) ^ 2 * ((u + 1) ^ (e + 2) * ((u + 1) ^ (e + 2) - 1) / ((u + 1) * (u + 1 - 1))) *
          ((u + 1).choose t * t !) := by ring
      _ ≤ 4 * ((u + 1) ^ (e + 2)) ^ 2 * (2 * (u + 1) ^ (2 * e + 2)) * (u + 1) ^ t := by gcongr
      _ = 8 * (u + 1) ^ (4 * e + 6 + t) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hlhs (lt_of_lt_of_le hbig hmt))

theorem c11 (r sigma s a M P c0 : ℕ) (H0 : 1 ≤ a) (hr : 3 ≤ r) (es : s = 2 * r + sigma)
    (hsig : 4 * P * c0 ≤ a * sigma) (hMu : a * M ≤ 2 + c0 * (s + 2) + a - 1) (hca : a + 1 ≤ 4 * c0) :
    M * P ≤ s * (s - 1) / 2 - s * (r - 1) := by
  have hs1 : s - 1 = 2 * (r - 1) + (sigma + 1) := by omega
  have hsplit : s * (s - 1) / 2 = s * (r - 1) + s * (sigma + 1) / 2 := by
    rw [hs1, Nat.mul_add]
    have : s * (2 * (r - 1)) = 2 * (s * (r - 1)) := by ring
    rw [this, Nat.add_comm, Nat.add_mul_div_left _ _ (by norm_num), Nat.add_comm]
  rw [hsplit, Nat.add_sub_cancel_left, Nat.le_div_iff_mul_le (by norm_num)]
  have hs6 : 6 ≤ s := by omega
  have key : a * (M * P * 2) ≤ a * (s * (sigma + 1)) := by
    have e1 : a * (M * P * 2) = 2 * P * (a * M) := by ring
    have e2 : a * (s * (sigma + 1)) = s * (a * sigma) + s * a := by ring
    rw [e1, e2]
    have f3 : 2 + c0 * (s + 2) + a - 1 = c0 * s + 2 * c0 + (a + 1) := by
      have : c0 * (s + 2) = c0 * s + 2 * c0 := by ring
      omega
    rw [f3] at hMu
    have f1 : 2 * P * (a * M) ≤ 2 * P * (c0 * s + 2 * c0 + (a + 1)) := Nat.mul_le_mul_left _ hMu
    have f2 : s * (4 * P * c0) ≤ s * (a * sigma) := Nat.mul_le_mul_left _ hsig
    have f4 : 2 * P * (a + 1) ≤ 2 * P * (4 * c0) := Nat.mul_le_mul_left _ hca
    have f5 : 6 * (P * c0) ≤ s * (P * c0) := Nat.mul_le_mul_right _ hs6
    have g1 : 2 * P * (c0 * s + 2 * c0 + (a + 1)) = 2 * (s * (P * c0)) + 4 * (P * c0) + 2 * P * (a + 1) := by ring
    have g2 : s * (4 * P * c0) = 4 * (s * (P * c0)) := by ring
    have g3 : 2 * P * (4 * c0) = 8 * (P * c0) := by ring
    have g4 : 0 ≤ s * a := Nat.zero_le _
    omega
  exact Nat.le_of_mul_le_mul_left key (by omega)

theorem c12 (Q c0 s a M m : ℕ) (hQ : Q < 2 ^ c0) (hMl : 2 + c0 * (s + 2) ≤ a * M) (em : m = 2 ^ a) :
    4 * Q ^ 2 * Q.choose s < m ^ M := by
  have hcs := choose_le Q s
  calc 4 * Q ^ 2 * Q.choose s ≤ 4 * Q ^ 2 * Q ^ s := Nat.mul_le_mul_left _ hcs
    _ = 4 * Q ^ (s + 2) := by ring
    _ < 4 * (2 ^ c0) ^ (s + 2) := by
        have := Nat.pow_lt_pow_left hQ (show s + 2 ≠ 0 by omega)
        omega
    _ = 2 ^ (2 + c0 * (s + 2)) := by rw [← pow_mul]; ring
    _ ≤ 2 ^ (a * M) := two_pow_le hMl
    _ = m ^ M := by rw [em, pow_mul]

theorem c17 (Q q ell b k l g c0 T : ℕ) (_hb : 1 ≤ b) (hg : 1 ≤ g) (hc0 : 16 ≤ c0)
    (hQ : Q < 2 ^ c0) (hT : T < 2 * c0) (hq1 : 2 ^ ell ≤ q) (hq2 : q < 2 ^ (ell + 1)) (hell : 1 ≤ ell)
    (hk : 1 ≤ k) (hl : 1 ≤ l)
    (H3 : 2 ^ (b + 4) * k * l ^ 4 * (ell + 1) ^ 2 ≤ 2 ^ ell)
    (hbl : 2 * g * c0 ≤ b * l) :
    (Q * (Q - 1) / 2) ^ g + T + 3 < (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l := by
  have hlog : Nat.log 2 q = ell := by
    rw [Nat.log_eq_iff (Or.inl (by omega))]
    exact ⟨hq1, hq2⟩
  rw [hlog]
  have hDpos : 0 < 16 * k * l ^ 4 * (ell + 1) ^ 2 := by positivity
  have hD : 2 ^ b * (16 * k * l ^ 4 * (ell + 1) ^ 2) ≤ q := by
    have : 2 ^ b * (16 * k * l ^ 4 * (ell + 1) ^ 2) = 2 ^ (b + 4) * k * l ^ 4 * (ell + 1) ^ 2 := by ring
    omega
  have hqD : 2 ^ b ≤ q / (16 * k * l ^ 4 * (ell + 1) ^ 2) := by
    rw [Nat.le_div_iff_mul_le hDpos]
    exact hD
  have hR : 2 ^ (2 * g * c0) ≤ (q / (16 * k * l ^ 4 * (ell + 1) ^ 2)) ^ l := by
    calc 2 ^ (2 * g * c0) ≤ 2 ^ (b * l) := two_pow_le hbl
      _ = (2 ^ b) ^ l := by rw [pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left hqD l
  have hP := pair_bound Q c0 g (by omega) hQ.le
  have hY : 2 * c0 - 1 ≤ g * (2 * c0 - 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hYg : g * (2 * c0 - 1) + 1 ≤ 2 * g * c0 := by
    have h1 : g * (2 * c0 - 1) + g = 2 * g * c0 := by
      rw [Nat.mul_sub, Nat.mul_one]
      have : g ≤ g * (2 * c0) := Nat.le_mul_of_pos_right _ (by omega)
      rw [Nat.sub_add_cancel this]
      ring
    omega
  have htw := twice_le_pow (2 * c0 - 1)
  have hpow1 : 2 ^ (2 * c0 - 1) ≤ 2 ^ (g * (2 * c0 - 1)) := two_pow_le hY
  have hpow2 : 2 ^ (g * (2 * c0 - 1) + 1) ≤ 2 ^ (2 * g * c0) := two_pow_le hYg
  rw [pow_succ] at hpow2
  omega

theorem core (d g b lam rho ell q c0 t theta r a m P sigma s M l k L T : ℕ)
    (hd : 2 ≤ d) (hg : 1 ≤ g) (hb : 1 ≤ b) (hlam : 1 ≤ lam) (hell : 1 ≤ ell)
    (hq1 : 2 ^ ell ≤ q) (hq2 : q < 2 ^ (ell + 1))
    (ec0 : c0 = d * (ell + 1)) (et : t = 4 * lam * d) (eth : theta = Nat.log 2 (t / 3))
    (er : r = 3 * 2 ^ rho) (ea : a = ell + 2 - rho) (em : m = 2 ^ a)
    (eP : P = (t - 1) * (t - 2) / 2) (esig : sigma = (4 * P * c0 + a - 1) / a)
    (es : s = 2 * r + sigma) (eM : M = (2 + c0 * (s + 2) + a - 1) / a)
    (el : l = max 2 ((2 * g * c0 + b - 1) / b)) (ek : k = s + l * (l - 1))
    (eL : L = q ^ d * (q ^ d - 1) / (q * (q - 1)) / (2 * m)) (eT : T = Nat.log 2 L)
    (H0 : 1 ≤ a) (H1 : (3 * d - 1) * (ell + 1) + 3 ≤ r)
    (H2 : ell + 1 ≤ lam * (ell + 3 + theta - 2 * rho))
    (H3 : 2 ^ (b + 4) * k * l ^ 4 * (ell + 1) ^ 2 ≤ 2 ^ ell) :
    2 ≤ d ∧ 2 ≤ m ∧ 2 ≤ r ∧ 3 ≤ t ∧ 2 ≤ s ∧ 1 ≤ M ∧
    2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
    16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
    4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r ∧
    4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) ∧
    M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) ∧
    4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M ∧
    2 ^ T ≤ L ∧ s < k ∧ 2 ≤ l ∧ l * (l - 1) ≤ k - s ∧
    (q ^ d * (q ^ d - 1) / 2) ^ g + T + 3 < (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have hq : 2 ≤ q := by
    have := two_pow_le hell
    simp only [pow_one] at this
    omega
  obtain ⟨u, rfl⟩ : ∃ u, q = u + 1 := ⟨q - 1, by omega⟩
  have hu : 1 ≤ u := by omega
  have hrho : rho ≤ ell + 1 := by omega
  have hr3 : 3 ≤ r := by
    have := Nat.one_le_two_pow (n := rho)
    omega
  have ht8 : 8 ≤ t := by
    rw [et]
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hlam) hd
    omega
  have hl2 : 2 ≤ l := by rw [el]; exact le_max_left _ _
  have hll : 2 ≤ l * (l - 1) := Nat.mul_le_mul hl2 (show 1 ≤ l - 1 by omega)
  have hm2 : 2 ≤ m := by
    rw [em]
    have := two_pow_le H0
    simpa using this
  have h512 : 512 * (ell + 1) ^ 2 ≤ 2 ^ ell := by
    have e1 : 32 ≤ 2 ^ (b + 4) := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ (b + 4) := two_pow_le (by omega)
    have e2 : 16 ≤ l ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ l ^ 4 := Nat.pow_le_pow_left hl2 4
    have e3 : 1 ≤ k := by omega
    calc 512 * (ell + 1) ^ 2 = 32 * 1 * 16 * (ell + 1) ^ 2 := by ring
      _ ≤ 2 ^ (b + 4) * k * l ^ 4 * (ell + 1) ^ 2 := by gcongr
      _ ≤ 2 ^ ell := H3
  have hell7 : 7 ≤ ell := by
    by_contra h
    have : ell < 7 := by omega
    clear H3 H2 H1
    interval_cases ell <;> norm_num at h512
  have hc0 : 16 ≤ c0 := by
    rw [ec0]
    have := Nat.mul_le_mul hd (show 8 ≤ ell + 1 by omega)
    omega
  have hQ : (u + 1) ^ (e + 2) < 2 ^ c0 := by
    rw [ec0, Nat.mul_comm (e + 2)]
    exact pow_lt_of (u + 1) (ell + 1) (e + 2) hq2 (by omega)
  have hNlo := nlo u e hu
  set N := (u + 1) ^ (e + 2) * ((u + 1) ^ (e + 2) - 1) / ((u + 1) * (u + 1 - 1)) with hN
  have hma : m ≤ 2 ^ (ell + 2) := by rw [em]; exact two_pow_le (by omega)
  have hq2l : 2 ^ (2 * ell) ≤ (u + 1) ^ 2 := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hq1 2
  have k8 : 16 * m < N := by
    have h1 : 16 * m ≤ 2 ^ (ell + 6) := by
      calc 16 * m ≤ 16 * 2 ^ (ell + 2) := Nat.mul_le_mul_left 16 hma
        _ = 2 ^ (ell + 6) := by ring
    have h2 : 2 ^ (ell + 6) < 2 ^ (2 * ell) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have k7 : 2 * m * L ≤ N := by rw [eL]; exact Nat.mul_div_le N (2 * m)
  have hL1 : 1 ≤ L := by
    rw [eL, Nat.le_div_iff_mul_le (by omega)]
    omega
  have k13 : 2 ^ T ≤ L := by rw [eT]; exact Nat.pow_log_le_self 2 (by omega)
  have hT : T < 2 * c0 := by
    rw [eT]
    apply Nat.log_lt_of_lt_pow (by omega)
    have h1 : L ≤ N := by rw [eL]; exact Nat.div_le_self _ _
    have h2 : N ≤ (u + 1) ^ (e + 2) * ((u + 1) ^ (e + 2) - 1) := Nat.div_le_self _ _
    have h3 : (u + 1) ^ (e + 2) * ((u + 1) ^ (e + 2) - 1) ≤ (u + 1) ^ (e + 2) * (u + 1) ^ (e + 2) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h4 : (u + 1) ^ (e + 2) * (u + 1) ^ (e + 2) < 2 ^ c0 * 2 ^ c0 := Nat.mul_lt_mul'' hQ hQ
    have h5 : 2 ^ c0 * 2 ^ c0 = 2 ^ (2 * c0) := by ring
    omega
  have k9 : 4 * ((u + 1) ^ (e + 2)) ^ 2 * (((u + 1) ^ (e + 2) - 1) / (u + 1 - 1)) * (u + 1).choose r < m ^ r := by
    apply c9 u e ell rho r a m hu hq2 er (by omega) em
    have x : (3 * (e + 2) - 1) * (ell + 1) = 3 * e + 5 + (3 * e + 5) * ell := by
      rw [show 3 * (e + 2) - 1 = 3 * e + 5 by omega]
      ring
    omega
  have hθ : 3 * 2 ^ theta ≤ t := by
    have := Nat.pow_log_le_self 2 (show t / 3 ≠ 0 by omega)
    rw [← eth] at this
    omega
  have hX : 2 * rho ≤ ell + 3 + theta := by
    by_contra h
    have : ell + 3 + theta - 2 * rho = 0 := by omega
    rw [this, Nat.mul_zero] at H2
    omega
  have k10 := c10 u e ell t theta a m (ell + 3 + theta - 2 * rho) hu hell hq2 hθ em (by omega) (by
    rw [et]
    have h1 := Nat.mul_le_mul_left (4 * (e + 2)) H2
    have h2 : 4 * (e + 2) * (lam * (ell + 3 + theta - 2 * rho)) =
        (ell + 3 + theta - 2 * rho) * (4 * lam * (e + 2)) := by ring
    omega)
  have hsig := ceil_ge (4 * P * c0) a H0
  rw [← esig] at hsig
  have hMu := ceil_le (2 + c0 * (s + 2)) a
  rw [← eM] at hMu
  have hMl := ceil_ge (2 + c0 * (s + 2)) a H0
  rw [← eM] at hMl
  have hca : a + 1 ≤ 4 * c0 := by
    have : 4 * (ell + 1) ≤ c0 * 2 := by
      rw [ec0]
      have := Nat.mul_le_mul_right (ell + 1) hd
      omega
    omega
  have k11 : M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) := by
    rw [← eP]
    exact c11 r sigma s a M P c0 H0 hr3 es hsig hMu hca
  have k12 := c12 _ c0 s a M m hQ hMl em
  have hbl : 2 * g * c0 ≤ b * l := by
    have h1 := ceil_ge (2 * g * c0) b hb
    have h2 : (2 * g * c0 + b - 1) / b ≤ l := by rw [el]; exact le_max_right _ _
    exact h1.trans (Nat.mul_le_mul_left b h2)
  have k17 := c17 ((u + 1) ^ (e + 2)) (u + 1) ell b k l g c0 T hb hg hc0 hQ hT hq1 hq2 hell
    (by omega) (by omega) H3 hbl
  have k6 : 1 ≤ M := by
    by_contra h
    have h0 : M = 0 := by omega
    rw [h0, Nat.mul_zero] at hMl
    omega
  exact ⟨by omega, hm2, by omega, by omega, by omega, k6, k7, k8, k9, k10, k11, k12, k13,
    by omega, hl2, by omega, k17⟩

end PEqualNP.Outside.L_clb_452_aux

theorem PEqualNP.Outside.L_clb_452 :
    ∀ d g b lam rho ell q : ℕ, 2 ≤ d → 1 ≤ g → 1 ≤ b → 1 ≤ lam → 1 ≤ ell → 2 ^ ell ≤ q → q < 2 ^ (ell + 1) →
      let c0 := d * (ell + 1)
      let t := 4 * lam * d
      let theta := Nat.log 2 (t / 3)
      let r := 3 * 2 ^ rho
      let a := ell + 2 - rho
      let m := 2 ^ a
      let P := (t - 1) * (t - 2) / 2
      let sigma := (4 * P * c0 + a - 1) / a
      let s := 2 * r + sigma
      let M := (2 + c0 * (s + 2) + a - 1) / a
      let l := max 2 ((2 * g * c0 + b - 1) / b)
      let k := s + l * (l - 1)
      let L := q ^ d * (q ^ d - 1) / (q * (q - 1)) / (2 * m)
      let T := Nat.log 2 L
      1 ≤ a →
      (3 * d - 1) * (ell + 1) + 3 ≤ r →
      ell + 1 ≤ lam * (ell + 3 + theta - 2 * rho) →
      2 ^ (b + 4) * k * l ^ 4 * (ell + 1) ^ 2 ≤ 2 ^ ell →
      7 ≤ ell + rho →
      2 ≤ d ∧ 2 ≤ m ∧ 2 ≤ r ∧ 3 ≤ t ∧ 2 ≤ s ∧ 1 ≤ M ∧
      2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
      16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
      4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r ∧
      4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) ∧
      M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) ∧
      4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M ∧
      2 ^ T ≤ L ∧ s < k ∧ 2 ≤ l ∧ l * (l - 1) ≤ k - s ∧
      (q ^ d * (q ^ d - 1) / 2) ^ g + T + 3 < (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l := by
  intro d g b lam rho ell q hd hg hb hlam hell hq1 hq2 c0 t theta r a m P sigma s M l k L T H0 H1 H2 H3 _
  exact PEqualNP.Outside.L_clb_452_aux.core d g b lam rho ell q c0 t theta r a m P sigma s M l k L T
    hd hg hb hlam hell hq1 hq2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl H0 H1 H2 H3
