import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_435 : (
  (∀ d q : ℕ, 3 ≤ d → 3 ≤ q →
     let m := q
     let T := (2 * d - 3) * Nat.log 2 q - 1
     let L := 2 ^ T
     let r := 3 * d * (Nat.log 2 q + 1)
     let t := 4 * d - 1
     let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
     let M := d * s + 2 * d + 1
     let l := Nat.sqrt (Nat.log 2 q)
     let k := s + l * (l - 1)
     2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
     16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1))) ∧
  (∀ d q : ℕ, 3 ≤ d → 2 ≤ Nat.log 2 q →
     let m := q
     let T := (2 * d - 3) * Nat.log 2 q - 1
     let L := 2 ^ T
     let r := 3 * d * (Nat.log 2 q + 1)
     let t := 4 * d - 1
     let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
     let M := d * s + 2 * d + 1
     let l := Nat.sqrt (Nat.log 2 q)
     let k := s + l * (l - 1)
     4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r) ∧
  (∀ d q : ℕ, 3 ≤ d → 8 < q →
     let m := q
     let T := (2 * d - 3) * Nat.log 2 q - 1
     let L := 2 ^ T
     let r := 3 * d * (Nat.log 2 q + 1)
     let t := 4 * d - 1
     let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
     let M := d * s + 2 * d + 1
     let l := Nat.sqrt (Nat.log 2 q)
     let k := s + l * (l - 1)
     4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t)) ∧
  (∀ d q : ℕ, 3 ≤ d → 2 ≤ q →
     let m := q
     let T := (2 * d - 3) * Nat.log 2 q - 1
     let L := 2 ^ T
     let r := 3 * d * (Nat.log 2 q + 1)
     let t := 4 * d - 1
     let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
     let M := d * s + 2 * d + 1
     let l := Nat.sqrt (Nat.log 2 q)
     let k := s + l * (l - 1)
     M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1)) ∧
  (∀ d q : ℕ, 3 ≤ d → 4 < q →
     let m := q
     let T := (2 * d - 3) * Nat.log 2 q - 1
     let L := 2 ^ T
     let r := 3 * d * (Nat.log 2 q + 1)
     let t := 4 * d - 1
     let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
     let M := d * s + 2 * d + 1
     let l := Nat.sqrt (Nat.log 2 q)
     let k := s + l * (l - 1)
     4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M) ∧
  (∀ d c q : ℕ, 3 ≤ d → max 16 ((2 * d * c + 2) ^ 2) ≤ Nat.log 2 q →
     let m := q
     let T := (2 * d - 3) * Nat.log 2 q - 1
     let L := 2 ^ T
     let r := 3 * d * (Nat.log 2 q + 1)
     let t := 4 * d - 1
     let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
     let M := d * s + 2 * d + 1
     let l := Nat.sqrt (Nat.log 2 q)
     let k := s + l * (l - 1)
     2 ≤ d ∧
     2 ≤ m ∧
     2 ≤ r ∧
     3 ≤ t ∧
     2 ≤ s ∧
     1 ≤ M ∧
     2 ^ T ≤ L ∧
     s < k ∧
     2 ≤ l ∧
     l * (l - 1) ≤ k - s ∧
     (2 * d - 3) * Nat.log 2 q ≤ T + 1 ∧
     2 * d * c + 2 ≤ l) ∧
  (∀ d c : ℕ, 3 ≤ d → ∃ q0 : ℕ, ∀ q : ℕ, q0 ≤ q →
     let m := q
     let T := (2 * d - 3) * Nat.log 2 q - 1
     let L := 2 ^ T
     let r := 3 * d * (Nat.log 2 q + 1)
     let t := 4 * d - 1
     let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
     let M := d * s + 2 * d + 1
     let l := Nat.sqrt (Nat.log 2 q)
     let k := s + l * (l - 1)
     (q ^ d) ^ c + T + 3 < (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l)) →
∀ d c : ℕ, 3 ≤ d → ∃ q0 : ℕ, ∀ q : ℕ, q0 ≤ q →
  let m := q
  let T := (2 * d - 3) * Nat.log 2 q - 1
  let L := 2 ^ T
  let r := 3 * d * (Nat.log 2 q + 1)
  let t := 4 * d - 1
  let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
  let M := d * s + 2 * d + 1
  let l := Nat.sqrt (Nat.log 2 q)
  let k := s + l * (l - 1)
  2 ≤ d ∧ 2 ≤ m ∧ 2 ≤ r ∧ 3 ≤ t ∧ 2 ≤ s ∧ 1 ≤ M ∧
  2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
  16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
  4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r ∧
  4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) ∧
  M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) ∧
  4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M ∧
  2 ^ T ≤ L ∧ s < k ∧ 2 ≤ l ∧ l * (l - 1) ≤ k - s ∧
  (2 * d - 3) * Nat.log 2 q ≤ T + 1 ∧ 2 * d * c + 2 ≤ l ∧
  (q ^ d) ^ c + T + 3 < (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l := by
  intro ⟨h1, h2, h3, h4, h5, h6, h7⟩ d c hd
  obtain ⟨q0, hq0⟩ := h7 d c hd
  refine ⟨max q0 (2 ^ (max 16 ((2 * d * c + 2) ^ 2))), fun q hq => ?_⟩
  have hq0' : q0 ≤ q := le_of_max_le_left hq
  have hpow : 2 ^ (max 16 ((2 * d * c + 2) ^ 2)) ≤ q := le_of_max_le_right hq
  have hlog : max 16 ((2 * d * c + 2) ^ 2) ≤ Nat.log 2 q :=
    Nat.le_log_of_pow_le (by norm_num) hpow
  have h16 : (2:ℕ) ^ 16 ≤ q :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)) hpow
  have hq8 : 8 < q := by omega
  have hl2 : 2 ≤ Nat.log 2 q := by
    have := le_trans (le_max_left _ _) hlog
    omega
  obtain ⟨a1, a1'⟩ := h1 d q hd (by omega)
  have a2 := h2 d q hd hl2
  have a3 := h3 d q hd hq8
  have a4 := h4 d q hd (by omega)
  have a5 := h5 d q hd (by omega)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := h6 d c q hd hlog
  have a7 := hq0 q hq0'
  exact ⟨b1, b2, b3, b4, b5, b6, a1, a1', a2, a3, a4, a5, b7, b8, b9, b10, b11, b12, a7⟩
