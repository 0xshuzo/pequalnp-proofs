import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_391_aux

lemma growth (K n : ℕ) (hn : 8 * 4096 * K ≤ n) : K * (n + 1) ^ 4 ≤ 2 ^ n := by
  have h4 : n / 8 < 2 ^ (n / 8) := Nat.lt_two_pow_self
  have h5 : 2 ^ (n / 8) ≤ 2 ^ (4 * (n / 8)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h6 : 2 ^ (8 * (n / 8)) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc K * (n + 1) ^ 4 ≤ K * (8 * 2 ^ (n / 8)) ^ 4 := by gcongr; omega
    _ = (K * 4096) * 2 ^ (4 * (n / 8)) := by ring
    _ ≤ 2 ^ (4 * (n / 8)) * 2 ^ (4 * (n / 8)) := by gcongr; omega
    _ = 2 ^ (8 * (n / 8)) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ n := h6

lemma nl_lower (q X : ℕ) (hq : 2 ≤ q) (hX : 1 ≤ X) :
    X * X ≤ (X * q) * (X * q - 1) / (q * (q - 1)) := by
  have h0 : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
  rw [Nat.le_div_iff_mul_le h0]
  have h1 : 1 ≤ X * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  zify [h1, (by omega : 1 ≤ q)]
  have : (1 : ℤ) ≤ X := by exact_mod_cast hX
  have : (2 : ℤ) ≤ q := by exact_mod_cast hq
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℤ) ≤ X) (by linarith : (0:ℤ) ≤ q)) (by linarith : (0:ℤ) ≤ X - 1)]

lemma nl_upper (q X : ℕ) (hq : 2 ≤ q) (hX : 1 ≤ X) :
    (X * q) * (X * q - 1) / (q * (q - 1)) ≤ 2 * (X * X) := by
  apply Nat.div_le_of_le_mul
  have h1 : 1 ≤ X * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  zify [h1, (by omega : 1 ≤ q)]
  have : (1 : ℤ) ≤ X := by exact_mod_cast hX
  have : (2 : ℤ) ≤ q := by exact_mod_cast hq
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0:ℤ) ≤ X) (by linarith : (0:ℤ) ≤ X)) (by linarith : (0:ℤ) ≤ q)) (by linarith : (0:ℤ) ≤ q - 2), mul_nonneg (by linarith : (0:ℤ) ≤ X) (by linarith : (0:ℤ) ≤ q)]

lemma y_upper (q X : ℕ) (hq : 2 ≤ q) (hX : 1 ≤ X) :
    (X * q - 1) / (q - 1) ≤ 2 * X := by
  apply Nat.div_le_of_le_mul
  have h1 : 1 ≤ X * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  zify [h1, (by omega : 1 ≤ q)]
  have : (1 : ℤ) ≤ X := by exact_mod_cast hX
  have : (2 : ℤ) ≤ q := by exact_mod_cast hq
  nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ X) (by linarith : (0:ℤ) ≤ q - 2)]

lemma gap_ineq (d u : ℕ) (hd : 3 ≤ d) (hu : 1 ≤ u) :
    let r := 3 * d * u
    let t := 4 * d - 1
    let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
    let M := d * s + 2 * d + 1
    M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) := by
  intro r t s M
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 3 := ⟨d - 3, by omega⟩
  obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  have hA : (2 * (d' + 3) - 1) * (4 * (d' + 3) - 3) = (2 * d' + 5) * (4 * d' + 9) := by
    congr 1
  have ht1 : (t - 1) * (t - 2) / 2 = (2 * d' + 5) * (4 * d' + 9) := by
    have : (t - 1) * (t - 2) = 2 * ((2 * d' + 5) * (4 * d' + 9)) := by
      have e1 : t - 1 = 2 * (2 * d' + 5) := by omega
      have e2 : t - 2 = 4 * d' + 9 := by omega
      rw [e1, e2]; ring
    rw [this]; omega
  set A := (2 * d' + 5) * (4 * d' + 9) with hAdef
  have hs : s = 2 * (2 * (d' + 3) * A + r) := by
    show 4 * (d' + 3) * ((2 * (d' + 3) - 1) * (4 * (d' + 3) - 3)) + 2 * r = _
    rw [hA]; ring
  have hr1 : 1 ≤ r := by show 1 ≤ 3 * (d' + 3) * (u' + 1); nlinarith
  rw [ht1]
  have hss : s * (s - 1) / 2 = (2 * (d' + 3) * A + r) * (s - 1) := by
    rw [hs, mul_assoc]; omega
  rw [hss]
  have hA1 : 1 ≤ A := by rw [hAdef]; nlinarith
  have hM : M = (d' + 3) * s + 2 * (d' + 3) + 1 := rfl
  rw [hM, hs]
  set x := 2 * (d' + 3) * A with hx
  have hxA : A ≤ x := by rw [hx]; nlinarith
  have hin : 2 * (x + r) - 1 - 2 * (r - 1) = 2 * x + 1 := by omega
  rw [show 2 * (x + r) * (r - 1) = (x + r) * (2 * (r - 1)) by ring, ← Nat.mul_sub, hin]
  have hx2 : 2 * (d' + 3) * A = x := hx.symm
  nlinarith [hxA, hx2, Nat.mul_le_mul hxA hxA]

end PEqualNP.Outside.L_clb_391_aux

set_option maxHeartbeats 1000000 in
open PEqualNP.Outside.L_clb_391_aux in
theorem PEqualNP.Outside.L_clb_391 : (
  ∀ d c u : ℕ, 3 ≤ d → 1 ≤ u → ∃ q0 : ℕ, ∀ q : ℕ, q0 ≤ q →
    let e := Nat.log 2 q / u
    let m := q * 2 ^ e
    let T := (2 * d - 3) * Nat.log 2 q - e - 1
    let L := 2 ^ T
    let r := 3 * d * u
    let t := 4 * d - 1
    let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
    let M := d * s + 2 * d + 1
    let l := 2 * d * c + 2
    let k := s + l * (l - 1)
    2 ≤ m ∧ 2 ≤ r ∧ 3 ≤ t ∧ 2 ≤ s ∧ 1 ≤ M ∧
    2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
    16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
    4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r ∧
    4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) ∧
    M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) ∧
    4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M ∧
    2 ^ T ≤ L ∧ s < k ∧ 2 ≤ l ∧ l * (l - 1) ≤ k - s ∧
    ((2 * d - 3) * u - 1) * Nat.log 2 q ≤ u * (T + 1) ∧
    (q ^ d) ^ c + T + 3 < (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l
  ) := by
  intro d c u hd hu
  have hgapI := gap_ineq d u hd hu
  obtain ⟨s0, hs0⟩ : ∃ x : ℕ, x = 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * (3 * d * u) := ⟨_, rfl⟩
  obtain ⟨l0, hl0⟩ : ∃ x : ℕ, x = 2 * d * c + 2 := ⟨_, rfl⟩
  obtain ⟨k0, hk0⟩ : ∃ x : ℕ, x = s0 + l0 * (l0 - 1) := ⟨_, rfl⟩
  obtain ⟨D0, hD0⟩ : ∃ x : ℕ, x = 16 * k0 * l0 ^ 4 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ x : ℕ, x = D0 * (D0 + (2 ^ (d * c) + 2)) := ⟨_, rfl⟩
  refine ⟨2 ^ (8 * 4096 * K + 3 * d * u + 10), ?_⟩
  intro q hq e m T L r t s M l k
  have he : e = Nat.log 2 q / u := rfl
  have hm : m = q * 2 ^ e := rfl
  have hT : T = (2 * d - 3) * Nat.log 2 q - e - 1 := rfl
  have hL : L = 2 ^ T := rfl
  have hr : r = 3 * d * u := rfl
  have ht : t = 4 * d - 1 := rfl
  have hs : s = 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r := rfl
  have hM : M = d * s + 2 * d + 1 := rfl
  have hl : l = 2 * d * c + 2 := rfl
  have hk : k = s + l * (l - 1) := rfl
  have hgap : M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) := hgapI
  clear_value k l M s t r L T m e
  set n := Nat.log 2 q with hn
  have hq0 : q ≠ 0 := by
    have : 1 ≤ q := le_trans Nat.one_le_two_pow hq
    omega
  have hnB : 8 * 4096 * K + 3 * d * u + 10 ≤ n := Nat.le_log_of_pow_le (by norm_num) hq
  have hq1 : 2 ^ n ≤ q := Nat.pow_log_le_self 2 hq0
  have hq2 : q < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have hq16 : 16 ≤ q := by
    have : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hue : e * u ≤ n := he ▸ Nat.div_mul_le_self n u
  have hnu : n < u * (e + 1) := he ▸ Nat.lt_mul_div_succ n (by omega)
  have he_le : e ≤ n := he ▸ Nat.div_le_self n u
  set P := 2 ^ e with hP
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have hPu : P ^ u ≤ q := by
    rw [hP, ← pow_mul]; exact (Nat.pow_le_pow_right (by norm_num) hue).trans hq1
  have hPu2 : q < 2 ^ u * P ^ u := by
    calc q < 2 ^ (n + 1) := hq2
      _ ≤ 2 ^ (u * (e + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ u * P ^ u := by rw [hP, ← pow_mul]; ring
  have hPq : P ≤ q := (Nat.le_self_pow (by omega) P).trans hPu
  set X := q ^ (d - 1) with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hqd : q ^ d = X * q := by rw [hX, ← pow_succ]; congr 1; omega
  have hq2d : q ^ (2 * d - 2) = X * X := by rw [hX, ← pow_add]; congr 1; omega
  have hXq : q * q ≤ X := by
    rw [hX, ← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h8r : 8 * 2 ^ r ≤ q := by
    have : 2 ^ (r + 3) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 8 * 2 ^ r = 2 ^ (r + 3) := by ring
      _ ≤ q := this.trans hq1
  have hT1 : T + 1 + e = (2 * d - 3) * n := by
    have : n + 1 ≤ (2 * d - 3) * n := by
      have : 3 * n ≤ (2 * d - 3) * n := Nat.mul_le_mul_right n (by omega)
      omega
    omega
  have hNLlo := nl_lower q X (by omega) hX1
  have hNLhi := nl_upper q X (by omega) hX1
  have hY := y_upper q X (by omega) hX1
  subst hm hL
  have hr2 : 2 ≤ r := by
    rw [hr]
    calc 2 ≤ 3 * d * 1 := by omega
      _ ≤ 3 * d * u := Nat.mul_le_mul_left _ hu
  have hl2 : 2 ≤ l := by omega
  have hll : 2 ≤ l * (l - 1) := by
    calc 2 = 2 * 1 := by norm_num
      _ ≤ l * (l - 1) := Nat.mul_le_mul hl2 (by omega)
  refine ⟨le_trans (by omega : 2 ≤ q) (Nat.le_mul_of_pos_right q hP1), hr2, by omega, by omega, by omega, ?_, ?_, ?_, ?_, hgap, ?_, le_rfl,
    by omega, hl2, by omega, ?_, ?_⟩
  ·
    rw [hqd]
    refine le_trans ?_ hNLlo
    calc 2 * (q * P) * 2 ^ T = q * 2 ^ ((2 * d - 3) * n) := by rw [← hT1, hP]; ring
      _ ≤ q * q ^ (2 * d - 3) := by
          apply Nat.mul_le_mul_left q
          calc 2 ^ ((2 * d - 3) * n) = (2 ^ n) ^ (2 * d - 3) := by rw [← pow_mul, mul_comm]
            _ ≤ q ^ (2 * d - 3) := Nat.pow_le_pow_left hq1 _
      _ = X * X := by rw [← hq2d, ← pow_succ']; congr 1; omega
  ·
    rw [hqd]
    refine lt_of_lt_of_le ?_ hNLlo
    have h1 : q * P ≤ q * q := Nat.mul_le_mul_left q hPq
    have h2 : (q * q) * (q * q) ≤ X * X := Nat.mul_le_mul hXq hXq
    have h3 : 16 < q * q := by have := Nat.mul_le_mul hq16 hq16; omega
    calc 16 * (q * P) ≤ 16 * (q * q) := Nat.mul_le_mul_left 16 h1
      _ < (q * q) * (q * q) := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
      _ ≤ X * X := h2
  ·
    rw [hqd]
    have hq3d : (X * q) ^ 3 < 2 ^ r * P ^ r := by
      have := Nat.pow_lt_pow_left hPu2 (show 3 * d ≠ 0 by omega)
      calc (X * q) ^ 3 = q ^ (3 * d) := by rw [← hqd, ← pow_mul, mul_comm]
        _ < (2 ^ u * P ^ u) ^ (3 * d) := this
        _ = 2 ^ r * P ^ r := by rw [mul_pow, ← pow_mul, ← pow_mul, hr]; ring_nf
    have hkey : 8 * X ^ 3 * q ^ 2 < P ^ r := by
      have h2r : 0 < 2 ^ r := by positivity
      have : 8 * X ^ 3 * q ^ 2 * 2 ^ r < P ^ r * 2 ^ r := by
        calc 8 * X ^ 3 * q ^ 2 * 2 ^ r = X ^ 3 * q ^ 2 * (8 * 2 ^ r) := by ring
          _ ≤ X ^ 3 * q ^ 2 * q := Nat.mul_le_mul_left _ h8r
          _ = (X * q) ^ 3 := by ring
          _ < 2 ^ r * P ^ r := hq3d
          _ = P ^ r * 2 ^ r := by ring
      exact Nat.lt_of_mul_lt_mul_right this
    calc 4 * (X * q) ^ 2 * ((X * q - 1) / (q - 1)) * q.choose r
        ≤ 4 * (X * q) ^ 2 * (2 * X) * q ^ r := by
          gcongr
          exact Nat.choose_le_pow q r
      _ = (8 * X ^ 3 * q ^ 2) * q ^ r := by ring
      _ < P ^ r * q ^ r := Nat.mul_lt_mul_of_pos_right hkey (by positivity)
      _ = (q * P) ^ r := by ring
  ·
    rw [hqd]
    have hqt : q ^ t = X ^ 4 * q ^ 3 := by
      rw [hX, ← pow_mul, ← pow_add]; congr 1; omega
    calc 4 * (X * q) ^ 2 * ((X * q) * (X * q - 1) / (q * (q - 1))) * q.choose t
        ≤ 4 * (X * q) ^ 2 * (2 * (X * X)) * q ^ t := by
          gcongr
          exact Nat.choose_le_pow q t
      _ = (8 * X ^ 4 * q ^ 2) * q ^ t := by ring
      _ < (X ^ 4 * q ^ 3) * q ^ t := by
          apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
          have : 0 < X ^ 4 * q ^ 2 := by positivity
          calc 8 * X ^ 4 * q ^ 2 = X ^ 4 * q ^ 2 * 8 := by ring
            _ < X ^ 4 * q ^ 2 * q := Nat.mul_lt_mul_of_pos_left (by omega) this
            _ = X ^ 4 * q ^ 3 := by ring
      _ = q ^ t * q ^ t := by rw [hqt]
      _ = q ^ (2 * t) := by ring
      _ ≤ (q * P) ^ (2 * t) := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right q hP1) _
  ·
    rw [hqd]
    have hqM : q ^ M = (X * q) ^ s * (X * q) ^ 2 * q := by
      rw [← hqd, ← pow_mul, ← pow_mul, ← pow_add, ← pow_succ, hM]; congr 1; ring
    calc 4 * (X * q) ^ 2 * (X * q).choose s ≤ 4 * (X * q) ^ 2 * (X * q) ^ s := by
          gcongr; exact Nat.choose_le_pow _ _
      _ < (X * q) ^ s * (X * q) ^ 2 * q := by
          have : 0 < (X * q) ^ s * (X * q) ^ 2 := by positivity
          calc 4 * (X * q) ^ 2 * (X * q) ^ s = (X * q) ^ s * (X * q) ^ 2 * 4 := by ring
            _ < (X * q) ^ s * (X * q) ^ 2 * q := Nat.mul_lt_mul_of_pos_left (by omega) this
      _ = q ^ M := hqM.symm
      _ ≤ (q * P) ^ M := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right q hP1) _
  ·
    have hau : 1 ≤ (2 * d - 3) * u := Nat.mul_pos (by omega) (by omega)
    have h1 : ((2 * d - 3) * u - 1) * n + n = (2 * d - 3) * u * n := by
      rw [Nat.sub_mul, one_mul]
      have : n ≤ (2 * d - 3) * u * n := Nat.le_mul_of_pos_left n hau
      omega
    have h2 : u * (T + 1) + u * e = (2 * d - 3) * u * n := by
      rw [← mul_add, hT1]; ring
    have h3 : u * e ≤ n := by rw [mul_comm]; exact hue
    omega
  ·
    obtain ⟨D, hD⟩ : ∃ x : ℕ, x = 16 * k * l ^ 4 * (n + 1) ^ 2 := ⟨_, rfl⟩
    rw [← hD]
    have hkl : 16 * k * l ^ 4 = D0 := by rw [hD0, hk0, hk, hl, hl0, hs, hs0, hr]
    have hDD : D = D0 * (n + 1) ^ 2 := by rw [hD, hkl]
    have hD0pos : 1 ≤ D0 := by
      rw [← hkl]
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (pow_pos (by omega) _)
    have hDpos : 0 < D := by rw [hDD]; positivity
    set Z := 2 ^ (d * c) with hZ
    have hgrow : K * (n + 1) ^ 4 ≤ q := (growth K n (by omega)).trans hq1
    have hDE : (D + (Z + 2)) * D ≤ q := by
      refine le_trans ?_ hgrow
      rw [hK, hDD]
      have hn1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have : (D0 * (n + 1) ^ 2 + (Z + 2)) ≤ (D0 + (Z + 2)) * (n + 1) ^ 2 := by
        rw [add_mul]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hn1) _
      calc (D0 * (n + 1) ^ 2 + (Z + 2)) * (D0 * (n + 1) ^ 2)
          ≤ ((D0 + (Z + 2)) * (n + 1) ^ 2) * (D0 * (n + 1) ^ 2) := Nat.mul_le_mul_right _ this
        _ = D0 * (D0 + (Z + 2)) * (n + 1) ^ 4 := by ring
    set a := q / D with ha
    have haD : D + (Z + 2) ≤ a := (Nat.le_div_iff_mul_le hDpos).mpr hDE
    have hqa : q < D * (a + 1) := Nat.lt_mul_div_succ q hDpos
    clear_value a Z
    have ha1 : 1 ≤ a := le_trans (by omega : 1 ≤ D + (Z + 2)) haD
    have hq2a : q ≤ 2 * a * a := by
      have h1 : D * (a + 1) ≤ a * (a + 1) := Nat.mul_le_mul_right _ (le_trans (Nat.le_add_right D _) haD)
      have h2 : a * (a + 1) = a * a + a := by ring
      have h3 : 2 * a * a = a * a + a * a := by ring
      have h4 : a ≤ a * a := Nat.le_mul_self a
      omega
    have hpowc : (X * q) ^ c ≤ Z * (a ^ (2 * d * c)) := by
      rw [← hqd, ← pow_mul]
      calc q ^ (d * c) ≤ (2 * a * a) ^ (d * c) := Nat.pow_le_pow_left hq2a _
        _ = Z * a ^ (2 * d * c) := by rw [hZ, mul_assoc, mul_pow, ← pow_two, ← pow_mul]; ring_nf
    have hT3 : T + 3 ≤ D := by
      have h1 : T ≤ (2 * d - 3) * n := by omega
      have h2 : (2 * d - 3) * n ≤ 2 * (d * n) := by
        calc (2 * d - 3) * n ≤ (2 * d) * n := Nat.mul_le_mul_right n (by omega)
          _ = 2 * (d * n) := by ring
      have hkd : d ≤ k := by
        have : 3 * d ≤ r := by rw [hr]; exact Nat.le_mul_of_pos_right _ hu
        omega
      have hl4 : 1 ≤ l ^ 4 := Nat.one_le_pow _ _ (by omega)
      have h3 : 16 * k * (n + 1) ≤ D := by
        rw [hD]
        have : n + 1 ≤ (n + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
        calc 16 * k * (n + 1) = 16 * k * 1 * (n + 1) := by ring
          _ ≤ 16 * k * l ^ 4 * (n + 1) ^ 2 := by gcongr
      have h4 : d * n ≤ k * n := Nat.mul_le_mul_right n hkd
      have h5 : 16 * k * (n + 1) = 16 * (k * n) + 16 * k := by ring
      omega
    have hY1 : 1 ≤ a ^ (2 * d * c) := Nat.one_le_pow _ _ ha1
    have hlpow : a ^ l = a ^ (2 * d * c) * a * a := by rw [hl, pow_add]; ring
    rw [hlpow]
    set Y := a ^ (2 * d * c)
    have e1 : Y * a * (Z + 2) ≤ Y * a * a := Nat.mul_le_mul_left _ (by omega)
    have e2 : Z * Y ≤ Z * (Y * a) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right Y ha1)
    have e3 : a ≤ Y * a := Nat.le_mul_of_pos_left a hY1
    have hTa : T + 3 ≤ a := hT3.trans (le_trans (Nat.le_add_right _ _) haD)
    rw [hqd]
    calc (X * q) ^ c + T + 3 = (X * q) ^ c + (T + 3) := by ring
      _ ≤ Z * Y + a := Nat.add_le_add hpowc hTa
      _ < Z * (Y * a) + 2 * (Y * a) := by omega
      _ = Y * a * (Z + 2) := by ring
      _ ≤ Y * a * a := e1
