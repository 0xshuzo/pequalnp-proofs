import Mathlib.Data.Nat.Log
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_464 : (
  (∀ d g q a : ℕ, 2 ≤ d → 1 ≤ g →
    let e := Nat.log 2 q
    let c0 := d * (e + 1)
    let m := 2 ^ a
    let r := 3 * 2 ^ (e + 2 - a)
    let t := 3 * 2 ^ (e + 2 - 2 * a)
    let P := (t - 1) * (t - 2) / 2
    let s := 2 * r + ((2 * P * c0 + a - 1) / a + 3)
    let M := (2 + c0 * (s + 2) + a - 1) / a
    let l := max 2 ((2 * g * c0 + 5) / 6)
    let k := s + l * (l - 1)
    let T := (2 * d - 2) * e - a - 1
    let L := 2 ^ T
    1 ≤ a → 2 * a ≤ e + 2 → a + 5 ≤ (2 * d - 2) * e → 4 * c0 + 2 ≤ t →
    1024 * k * l ^ 4 * (e + 1) ^ 2 ≤ 2 ^ e →
    2 ≤ d ∧ 2 ≤ m ∧ 2 ≤ r ∧ 3 ≤ t ∧ 2 ≤ s ∧ 1 ≤ M ∧
    2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
    16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
    4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r ∧
    4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) ∧
    M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) ∧
    4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M ∧
    2 ^ T ≤ L ∧ s < k ∧ 2 ≤ l ∧ l * (l - 1) ≤ k - s ∧
    (q ^ d * (q ^ d - 1) / 2) ^ g + T + 3 < (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l) ∧
  (∀ d g q : ℕ, 2 ≤ d → 1 ≤ g →
    let e := Nat.log 2 q
    let c0 := d * (e + 1)
    let a := (e + 16 + Nat.clog 2 (g ^ 4 * d ^ 5 * (e + 1) ^ 6)) / 4
    let m := 2 ^ a
    let r := 3 * 2 ^ (e + 2 - a)
    let t := 3 * 2 ^ (e + 2 - 2 * a)
    let P := (t - 1) * (t - 2) / 2
    let s := 2 * r + ((2 * P * c0 + a - 1) / a + 3)
    let M := (2 + c0 * (s + 2) + a - 1) / a
    let l := max 2 ((2 * g * c0 + 5) / 6)
    let k := s + l * (l - 1)
    let T := (2 * d - 2) * e - a - 1
    let L := 2 ^ T
    2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 ≤ 2 ^ e →
    1 ≤ a ∧ 2 * a ≤ e + 2 ∧ a + 5 ≤ (2 * d - 2) * e ∧ 4 * c0 + 2 ≤ t ∧
    1024 * k * l ^ 4 * (e + 1) ^ 2 ≤ 2 ^ e) ∧
  (∀ d g q : ℕ, 2 ≤ d → 1 ≤ g →
    let e := Nat.log 2 q
    let c0 := d * (e + 1)
    let a := (e + 16 + Nat.clog 2 (g ^ 4 * d ^ 5 * (e + 1) ^ 6)) / 4
    let m := 2 ^ a
    let r := 3 * 2 ^ (e + 2 - a)
    let t := 3 * 2 ^ (e + 2 - 2 * a)
    let P := (t - 1) * (t - 2) / 2
    let s := 2 * r + ((2 * P * c0 + a - 1) / a + 3)
    let M := (2 + c0 * (s + 2) + a - 1) / a
    let l := max 2 ((2 * g * c0 + 5) / 6)
    let k := s + l * (l - 1)
    let T := (2 * d - 2) * e - a - 1
    let L := 2 ^ T
    216 + 17 * Nat.clog 2 g + 16 * Nat.clog 2 d ≤ e →
    2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 ≤ 2 ^ e) →
  (∀ d g : ℕ, 2 ≤ d → 1 ≤ g → ∃ q0 : ℕ, ∀ q : ℕ, q0 ≤ q →
    let e := Nat.log 2 q
    let c0 := d * (e + 1)
    let a := (e + 16 + Nat.clog 2 (g ^ 4 * d ^ 5 * (e + 1) ^ 6)) / 4
    let m := 2 ^ a
    let r := 3 * 2 ^ (e + 2 - a)
    let t := 3 * 2 ^ (e + 2 - 2 * a)
    let P := (t - 1) * (t - 2) / 2
    let s := 2 * r + ((2 * P * c0 + a - 1) / a + 3)
    let M := (2 + c0 * (s + 2) + a - 1) / a
    let l := max 2 ((2 * g * c0 + 5) / 6)
    let k := s + l * (l - 1)
    let T := (2 * d - 2) * e - a - 1
    let L := 2 ^ T
    2 ≤ d ∧ 2 ≤ m ∧ 2 ≤ r ∧ 3 ≤ t ∧ 2 ≤ s ∧ 1 ≤ M ∧
    2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
    16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
    4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r ∧
    4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) ∧
    M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) ∧
    4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M ∧
    2 ^ T ≤ L ∧ s < k ∧ 2 ≤ l ∧ l * (l - 1) ≤ k - s ∧
    (q ^ d * (q ^ d - 1) / 2) ^ g + T + 3 < (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l)
  ) := by
  rintro ⟨h1, h2, h3⟩
  intro d g hd hg
  refine ⟨2 ^ (216 + 17 * Nat.clog 2 g + 16 * Nat.clog 2 d), ?_⟩
  intro q hq
  have he : 216 + 17 * Nat.clog 2 g + 16 * Nat.clog 2 d ≤ Nat.log 2 q :=
    Nat.le_log_of_pow_le (by decide) hq
  have h32 := h3 d g q hd hg he
  have h21 := h2 d g q hd hg h32
  obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := h21
  intro e c0 a m r t P s M l k T L
  exact h1 d g q a hd hg ha1 ha2 ha3 ha4 ha5
