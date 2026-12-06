import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace PEqualNP.Outside.L_lib_28378

def sum_shift (N : ℕ) (hN : 0 < N) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range N, f ((i + 1) % N) = ∑ i ∈ Finset.range N, f i := by
  apply Finset.sum_bij (fun i _ => (i + 1) % N)
  · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
  · intro i1 h1 i2 h2 heq
    have hi1 := Finset.mem_range.mp h1
    have hi2 := Finset.mem_range.mp h2
    by_cases c1 : i1 + 1 < N <;> by_cases c2 : i2 + 1 < N
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at heq; omega
    · have e2 : i2 + 1 = N := by omega
      rw [Nat.mod_eq_of_lt c1, e2, Nat.mod_self] at heq; omega
    · have e1 : i1 + 1 = N := by omega
      rw [e1, Nat.mod_self, Nat.mod_eq_of_lt c2] at heq; omega
    · omega
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    by_cases hk0 : k = 0
    · refine ⟨N - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have : N - 1 + 1 = N := by omega
      rw [this, Nat.mod_self, hk0]
    · refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have : k - 1 + 1 = k := by omega
      rw [this, Nat.mod_eq_of_lt hk']
  · intro _ _; rfl

def sum_even_odd (K : ℕ) (g : ℕ → ℤ) :
    ∑ k ∈ Finset.range K, (g (2 * k) + g (2 * k + 1)) = ∑ i ∈ Finset.range (2 * K), g i := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

def sum_mod3 (Q : ℕ) (t : ℕ → ℤ) :
    ∑ i ∈ Finset.range (3 * Q), t (i % 3) = (Q : ℤ) * (t 0 + t 1 + t 2) := by
  induction Q with
  | zero => simp
  | succ q ih =>
    have h3 : 3 * (q + 1) = ((3 * q + 1) + 1) + 1 := by omega
    rw [h3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have m0 : (3 * q) % 3 = 0 := by omega
    have m1 : (3 * q + 1) % 3 = 1 := by omega
    have m2 : ((3 * q + 1) + 1) % 3 = 2 := by omega
    rw [m0, m1, m2]
    push_cast
    ring

def dvd_sum_finset {α : Type*} (s : Finset α) (m : ℤ) (f : α → ℤ)
    (h : ∀ x ∈ s, m ∣ f x) : m ∣ ∑ x ∈ s, f x := by
  exact Finset.dvd_sum h

def part1 (j : ℕ) (E : List (ℕ × ℕ)) (hj : 1 ≤ j)
    (hE : ∀ a b : ℕ, (a, b) ∈ E ↔
       ((a < 3 ∧ b = (a + 1) % 3) ∨
        (∃ i : ℕ, i < 3 * 2 ^ j ∧
           ((a = 3 + i ∧ b = i % 3) ∨
            (a = 3 + i ∧ b = 3 + (i + 1) % (3 * 2 ^ j)) ∨
            (a = 3 + 3 * 2 ^ j + i ∧ b = 3 + 3 * 2 ^ j + (i + 1) % (3 * 2 ^ j)) ∨
            (a = 3 + i ∧ b = 3 + 3 * 2 ^ j + i) ∨
            (i % 2 = 0 ∧ a = 3 + 2 * (3 * 2 ^ j) ∧ b = 3 + 3 * 2 ^ j + i)))))
    (m : ℤ) (d : ℕ → ℕ → ℤ)
    (hanti : ∀ e ∈ E, m ∣ d e.2 e.1 + d e.1 e.2)
    (h4 : ∀ a b c f : ℕ,
       ((a, b) ∈ E ∨ (b, a) ∈ E) → ((b, c) ∈ E ∨ (c, b) ∈ E) →
       ((c, f) ∈ E ∨ (f, c) ∈ E) → ((f, a) ∈ E ∨ (a, f) ∈ E) →
       m ∣ d a b + d b c + d c f + d f a) :
    m ∣ (2 : ℤ) ^ j * (d 0 1 + d 1 2 + d 2 0) := by
  let R : ℕ := 3 * 2 ^ j
  have h2j_pos : 0 < 2 ^ j := Nat.pow_pos (by omega)
  have hR_pos : 0 < R := by dsimp [R]; omega
  have h2_pow : 2 ^ j = 2 * 2 ^ (j - 1) := by
    have : j = (j - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [pow_succ, mul_comm]
  have hR_even : R = 2 * (3 * 2 ^ (j - 1)) := by dsimp [R]; rw [h2_pow]; ring
  let K : ℕ := 3 * 2 ^ (j - 1)
  have hK_pos : 0 < K := by dsimp [K]; have := Nat.pow_pos (a := 2) (n := j - 1) (by omega); omega
  have hR_eq_2K : R = 2 * K := hR_even
  have hmod3_R : ∀ i : ℕ, ((i + 1) % R) % 3 = (i + 1) % 3 := by
    intro i
    have hdvd : 3 ∣ R := ⟨2 ^ j, rfl⟩
    exact Nat.mod_mod_of_dvd (i + 1) hdvd
  have htri : ∀ a : ℕ, a < 3 → (a, (a + 1) % 3) ∈ E := fun a ha =>
    (hE a ((a + 1) % 3)).mpr (Or.inl ⟨ha, rfl⟩)
  have hspoke : ∀ i : ℕ, i < R → (3 + i, i % 3) ∈ E := fun i hi =>
    (hE (3 + i) (i % 3)).mpr (Or.inr ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩)
  have hringA : ∀ i : ℕ, i < R → (3 + i, 3 + (i + 1) % R) ∈ E := fun i hi =>
    (hE (3 + i) (3 + (i + 1) % R)).mpr (Or.inr ⟨i, hi, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
  have hringB : ∀ i : ℕ, i < R → (3 + R + i, 3 + R + (i + 1) % R) ∈ E := fun i hi =>
    (hE (3 + R + i) (3 + R + (i + 1) % R)).mpr (Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
  have hrung : ∀ i : ℕ, i < R → (3 + i, 3 + R + i) ∈ E := fun i hi =>
    (hE (3 + i) (3 + R + i)).mpr (Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)
  have hhub : ∀ i : ℕ, i < R → i % 2 = 0 → (3 + 2 * R, 3 + R + i) ∈ E := fun i hi hev =>
    (hE (3 + 2 * R) (3 + R + i)).mpr (Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr ⟨hev, rfl, rfl⟩)))⟩)

  let S1 : ℤ := ∑ i ∈ Finset.range R,
    (d (i % 3) ((i + 1) % 3) + d ((i + 1) % 3) (3 + (i + 1) % R) +
     d (3 + (i + 1) % R) (3 + i) + d (3 + i) (i % 3))
  have hS1 : m ∣ S1 := by
    apply Finset.dvd_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h1 : (i % 3, (i + 1) % 3) ∈ E := by
      have : ((i % 3) + 1) % 3 = (i + 1) % 3 := by omega
      rw [← this]; exact htri (i % 3) (Nat.mod_lt _ (by omega))
    have h2 : (3 + (i + 1) % R, (i + 1) % 3) ∈ E := by
      rw [← hmod3_R i]; exact hspoke ((i + 1) % R) (Nat.mod_lt _ hR_pos)
    have h3 : (3 + i, 3 + (i + 1) % R) ∈ E := hringA i hi'
    have h4e : (3 + i, i % 3) ∈ E := hspoke i hi'
    exact h4 _ _ _ _ (Or.inl h1) (Or.inr h2) (Or.inr h3) (Or.inl h4e)

  let S2 : ℤ := ∑ i ∈ Finset.range R,
    (d (3 + i) (3 + (i + 1) % R) + d (3 + (i + 1) % R) (3 + R + (i + 1) % R) +
     d (3 + R + (i + 1) % R) (3 + R + i) + d (3 + R + i) (3 + i))
  have hS2 : m ∣ S2 := by
    apply Finset.dvd_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact h4 _ _ _ _
      (Or.inl (hringA i hi'))
      (Or.inl (hrung ((i + 1) % R) (Nat.mod_lt _ hR_pos)))
      (Or.inr (hringB i hi'))
      (Or.inr (hrung i hi'))

  let S3 : ℤ := ∑ k ∈ Finset.range K,
    (d (3 + R + 2 * k) (3 + R + (2 * k + 1)) +
     d (3 + R + (2 * k + 1)) (3 + R + (2 * k + 2) % R) +
     d (3 + R + (2 * k + 2) % R) (3 + 2 * R) +
     d (3 + 2 * R) (3 + R + 2 * k))
  have hS3 : m ∣ S3 := by
    apply Finset.dvd_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have h2k : 2 * k < R := by omega
    have h2k1 : 2 * k + 1 < R := by omega
    have e1 : (3 + R + 2 * k, 3 + R + (2 * k + 1)) ∈ E := by
      have hm : (2 * k + 1) % R = 2 * k + 1 := Nat.mod_eq_of_lt h2k1
      rw [← hm]; exact hringB (2 * k) h2k
    have e2 : (3 + R + (2 * k + 1), 3 + R + (2 * k + 2) % R) ∈ E := hringB (2 * k + 1) h2k1
    have hev2 : ((2 * k + 2) % R) % 2 = 0 := by
      have hdvd : 2 ∣ R := ⟨K, hR_eq_2K⟩
      rw [Nat.mod_mod_of_dvd _ hdvd]; omega
    have e3 : (3 + 2 * R, 3 + R + (2 * k + 2) % R) ∈ E := hhub ((2 * k + 2) % R) (Nat.mod_lt _ hR_pos) hev2
    have e4 : (3 + 2 * R, 3 + R + 2 * k) ∈ E := hhub (2 * k) h2k (by omega)
    exact h4 _ _ _ _ (Or.inl e1) (Or.inl e2) (Or.inr e3) (Or.inl e4)

  have htri_sum : ∑ i ∈ Finset.range R, d (i % 3) ((i + 1) % 3) =
      (2 : ℤ) ^ j * (d 0 1 + d 1 2 + d 2 0) := by
    have hcongr : ∑ i ∈ Finset.range R, d (i % 3) ((i + 1) % 3) =
        ∑ i ∈ Finset.range (3 * 2 ^ j), (fun r => d r ((r + 1) % 3)) (i % 3) := by
      apply Finset.sum_congr rfl; intro i _
      dsimp only
      have : ((i % 3) + 1) % 3 = (i + 1) % 3 := by omega
      rw [this]
    rw [hcongr, sum_mod3 (2 ^ j) (fun r => d r ((r + 1) % 3))]
    norm_num

  have hshift_spoke : ∑ i ∈ Finset.range R, d ((i + 1) % 3) (3 + (i + 1) % R) =
      ∑ i ∈ Finset.range R, d (i % 3) (3 + i) := by
    have hcongr : ∑ i ∈ Finset.range R, d ((i + 1) % 3) (3 + (i + 1) % R) =
        ∑ i ∈ Finset.range R, (fun r => d (r % 3) (3 + r)) ((i + 1) % R) := by
      apply Finset.sum_congr rfl; intro i _
      dsimp only; rw [hmod3_R i]
    rw [hcongr]
    exact sum_shift R hR_pos (fun r => d (r % 3) (3 + r))

  have hshift_rung : ∑ i ∈ Finset.range R, d (3 + (i + 1) % R) (3 + R + (i + 1) % R) =
      ∑ i ∈ Finset.range R, d (3 + i) (3 + R + i) :=
    sum_shift R hR_pos (fun r => d (3 + r) (3 + R + r))

  have hshift_hub : ∑ k ∈ Finset.range K, d (3 + R + (2 * k + 2) % R) (3 + 2 * R) =
      ∑ k ∈ Finset.range K, d (3 + R + 2 * k) (3 + 2 * R) := by
    have hcongr : ∑ k ∈ Finset.range K, d (3 + R + (2 * k + 2) % R) (3 + 2 * R) =
        ∑ k ∈ Finset.range K, (fun r => d (3 + R + 2 * r) (3 + 2 * R)) ((k + 1) % K) := by
      apply Finset.sum_congr rfl; intro k _
      dsimp only
      have : (2 * k + 2) % R = 2 * ((k + 1) % K) := by
        rw [hR_eq_2K, show 2 * k + 2 = 2 * (k + 1) by omega, Nat.mul_mod_mul_left]
      rw [this]
    rw [hcongr]
    exact sum_shift K hK_pos (fun r => d (3 + R + 2 * r) (3 + 2 * R))

  have hringB_join : ∑ k ∈ Finset.range K,
      (d (3 + R + 2 * k) (3 + R + (2 * k + 1)) + d (3 + R + (2 * k + 1)) (3 + R + (2 * k + 2) % R)) =
      ∑ i ∈ Finset.range R, d (3 + R + i) (3 + R + (i + 1) % R) := by
    have hcongr : ∑ k ∈ Finset.range K,
        (d (3 + R + 2 * k) (3 + R + (2 * k + 1)) + d (3 + R + (2 * k + 1)) (3 + R + (2 * k + 2) % R)) =
        ∑ k ∈ Finset.range K,
          ((fun i => d (3 + R + i) (3 + R + (i + 1) % R)) (2 * k) +
           (fun i => d (3 + R + i) (3 + R + (i + 1) % R)) (2 * k + 1)) := by
      apply Finset.sum_congr rfl; intro k hk
      have hk' := Finset.mem_range.mp hk
      dsimp only
      rw [Nat.mod_eq_of_lt (by omega : 2 * k + 1 < R)]
    rw [hcongr, sum_even_odd K (fun i => d (3 + R + i) (3 + R + (i + 1) % R)), ← hR_eq_2K]

  let P1 : ℤ := ∑ i ∈ Finset.range R, (d (i % 3) (3 + i) + d (3 + i) (i % 3))
  let P2 : ℤ := ∑ i ∈ Finset.range R, (d (3 + (i + 1) % R) (3 + i) + d (3 + i) (3 + (i + 1) % R))
  let P3 : ℤ := ∑ i ∈ Finset.range R, (d (3 + R + i) (3 + i) + d (3 + i) (3 + R + i))
  let P4 : ℤ := ∑ i ∈ Finset.range R, (d (3 + R + (i + 1) % R) (3 + R + i) + d (3 + R + i) (3 + R + (i + 1) % R))
  let P5 : ℤ := ∑ k ∈ Finset.range K, (d (3 + R + 2 * k) (3 + 2 * R) + d (3 + 2 * R) (3 + R + 2 * k))

  have hP1 : m ∣ P1 := Finset.dvd_sum (fun i hi => hanti _ (hspoke i (Finset.mem_range.mp hi)))
  have hP2 : m ∣ P2 := Finset.dvd_sum (fun i hi => hanti _ (hringA i (Finset.mem_range.mp hi)))
  have hP3 : m ∣ P3 := Finset.dvd_sum (fun i hi => hanti _ (hrung i (Finset.mem_range.mp hi)))
  have hP4 : m ∣ P4 := Finset.dvd_sum (fun i hi => hanti _ (hringB i (Finset.mem_range.mp hi)))
  have hP5 : m ∣ P5 := Finset.dvd_sum (fun k hk =>
    hanti _ (hhub (2 * k) (by have := Finset.mem_range.mp hk; omega) (by omega)))

  have htot : S1 + S2 + S3 = (2 : ℤ) ^ j * (d 0 1 + d 1 2 + d 2 0) + (P1 + P2 + P3 + P4 + P5) := by
    have eS1 : S1 = (∑ i ∈ Finset.range R, d (i % 3) ((i + 1) % 3)) +
        (∑ i ∈ Finset.range R, d ((i + 1) % 3) (3 + (i + 1) % R)) +
        (∑ i ∈ Finset.range R, d (3 + (i + 1) % R) (3 + i)) +
        (∑ i ∈ Finset.range R, d (3 + i) (i % 3)) := by
      dsimp only [S1]; simp only [Finset.sum_add_distrib]
    have eS2 : S2 = (∑ i ∈ Finset.range R, d (3 + i) (3 + (i + 1) % R)) +
        (∑ i ∈ Finset.range R, d (3 + (i + 1) % R) (3 + R + (i + 1) % R)) +
        (∑ i ∈ Finset.range R, d (3 + R + (i + 1) % R) (3 + R + i)) +
        (∑ i ∈ Finset.range R, d (3 + R + i) (3 + i)) := by
      dsimp only [S2]; simp only [Finset.sum_add_distrib]
    have eS3 : S3 = (∑ k ∈ Finset.range K,
          (d (3 + R + 2 * k) (3 + R + (2 * k + 1)) + d (3 + R + (2 * k + 1)) (3 + R + (2 * k + 2) % R))) +
        (∑ k ∈ Finset.range K, d (3 + R + (2 * k + 2) % R) (3 + 2 * R)) +
        (∑ k ∈ Finset.range K, d (3 + 2 * R) (3 + R + 2 * k)) := by
      dsimp only [S3]; simp only [Finset.sum_add_distrib]
    have eP1 : P1 = (∑ i ∈ Finset.range R, d (i % 3) (3 + i)) + (∑ i ∈ Finset.range R, d (3 + i) (i % 3)) := by
      dsimp only [P1]; exact Finset.sum_add_distrib
    have eP2 : P2 = (∑ i ∈ Finset.range R, d (3 + (i + 1) % R) (3 + i)) + (∑ i ∈ Finset.range R, d (3 + i) (3 + (i + 1) % R)) := by
      dsimp only [P2]; exact Finset.sum_add_distrib
    have eP3 : P3 = (∑ i ∈ Finset.range R, d (3 + R + i) (3 + i)) + (∑ i ∈ Finset.range R, d (3 + i) (3 + R + i)) := by
      dsimp only [P3]; exact Finset.sum_add_distrib
    have eP4 : P4 = (∑ i ∈ Finset.range R, d (3 + R + (i + 1) % R) (3 + R + i)) + (∑ i ∈ Finset.range R, d (3 + R + i) (3 + R + (i + 1) % R)) := by
      dsimp only [P4]; exact Finset.sum_add_distrib
    have eP5 : P5 = (∑ k ∈ Finset.range K, d (3 + R + 2 * k) (3 + 2 * R)) + (∑ k ∈ Finset.range K, d (3 + 2 * R) (3 + R + 2 * k)) := by
      dsimp only [P5]; exact Finset.sum_add_distrib
    rw [eS1, eS2, eS3, htri_sum, hshift_spoke, hshift_rung, hshift_hub, hringB_join, eP1, eP2, eP3, eP4, eP5]
    ring

  have hS : m ∣ S1 + S2 + S3 := dvd_add (dvd_add hS1 hS2) hS3
  have hP : m ∣ P1 + P2 + P3 + P4 + P5 := dvd_add (dvd_add (dvd_add (dvd_add hP1 hP2) hP3) hP4) hP5
  rw [htot] at hS
  exact (dvd_add_left hP).mp hS

def dFun (R : ℕ) (u v : ℕ) : ℤ :=
  if u = 0 ∧ v = 1 then 1
  else if u = 1 ∧ v = 0 then -1
  else if 3 ≤ u ∧ u < 3 + R ∧ 3 ≤ v ∧ v < 3 + R then
    if v - 3 = (u - 3 + 1) % R then (if (u - 3) % 3 = 0 then 1 else 0)
    else if u - 3 = (v - 3 + 1) % R then (if (v - 3) % 3 = 0 then -1 else 0)
    else 0
  else if 3 + R ≤ u ∧ u < 3 + 2 * R ∧ 3 + R ≤ v ∧ v < 3 + 2 * R then
    if v - (3 + R) = (u - (3 + R) + 1) % R then (if (u - (3 + R)) % 3 = 0 then 1 else 0)
    else if u - (3 + R) = (v - (3 + R) + 1) % R then (if (v - (3 + R)) % 3 = 0 then -1 else 0)
    else 0
  else if u = 3 + 2 * R ∧ 3 + R ≤ v ∧ v < 3 + 2 * R then ((v - (3 + R) + 2) / 3 : ℕ)
  else if v = 3 + 2 * R ∧ 3 + R ≤ u ∧ u < 3 + 2 * R then -(((u - (3 + R) + 2) / 3 : ℕ) : ℤ)
  else 0

theorem mod_succ_not_symm (R a b : ℕ) (hR : 3 ≤ R) (ha : a < R) (hb : b < R)
    (h1 : b = (a + 1) % R) (h2 : a = (b + 1) % R) : False := by
  by_cases c1 : a + 1 < R
  · rw [Nat.mod_eq_of_lt c1] at h1
    by_cases c2 : b + 1 < R
    · rw [Nat.mod_eq_of_lt c2] at h2; omega
    · have : b + 1 = R := by omega
      rw [this, Nat.mod_self] at h2; omega
  · have e1 : a + 1 = R := by omega
    rw [e1, Nat.mod_self] at h1
    rw [h1] at h2
    rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < R)] at h2
    omega

theorem dFun_anti (R : ℕ) (hR : 3 ≤ R) (u v : ℕ) : dFun R v u = - dFun R u v := by
  unfold dFun
  by_cases h01 : u = 0 ∧ v = 1
  · rcases h01 with ⟨rfl, rfl⟩; simp
  · by_cases h10 : u = 1 ∧ v = 0
    · rcases h10 with ⟨rfl, rfl⟩; simp
    · have h01' : ¬ (v = 0 ∧ u = 1) := fun ⟨a, b⟩ => h10 ⟨b, a⟩
      have h10' : ¬ (v = 1 ∧ u = 0) := fun ⟨a, b⟩ => h01 ⟨b, a⟩
      rw [if_neg h01, if_neg h10, if_neg h01', if_neg h10']
      by_cases hA : 3 ≤ u ∧ u < 3 + R ∧ 3 ≤ v ∧ v < 3 + R
      · have hA' : 3 ≤ v ∧ v < 3 + R ∧ 3 ≤ u ∧ u < 3 + R := ⟨hA.2.2.1, hA.2.2.2, hA.1, hA.2.1⟩
        rw [if_pos hA, if_pos hA']
        by_cases c1 : v - 3 = (u - 3 + 1) % R
        · have c2 : u - 3 ≠ (v - 3 + 1) % R := fun h =>
            mod_succ_not_symm R (u - 3) (v - 3) hR (by omega) (by omega) c1 h
          rw [if_pos c1, if_neg c2, if_pos c1]
          split_ifs <;> simp
        · by_cases c2 : u - 3 = (v - 3 + 1) % R
          · rw [if_neg c1, if_pos c2, if_pos c2]
            split_ifs <;> simp
          · rw [if_neg c1, if_neg c2, if_neg c2, if_neg c1]; simp
      · have hA' : ¬ (3 ≤ v ∧ v < 3 + R ∧ 3 ≤ u ∧ u < 3 + R) :=
          fun ⟨a, b, c, d⟩ => hA ⟨c, d, a, b⟩
        rw [if_neg hA, if_neg hA']
        by_cases hB : 3 + R ≤ u ∧ u < 3 + 2 * R ∧ 3 + R ≤ v ∧ v < 3 + 2 * R
        · have hB' : 3 + R ≤ v ∧ v < 3 + 2 * R ∧ 3 + R ≤ u ∧ u < 3 + 2 * R := ⟨hB.2.2.1, hB.2.2.2, hB.1, hB.2.1⟩
          rw [if_pos hB, if_pos hB']
          by_cases c1 : v - (3 + R) = (u - (3 + R) + 1) % R
          · have c2 : u - (3 + R) ≠ (v - (3 + R) + 1) % R := fun h =>
              mod_succ_not_symm R (u - (3 + R)) (v - (3 + R)) hR (by omega) (by omega) c1 h
            rw [if_pos c1, if_neg c2, if_pos c1]
            split_ifs <;> simp
          · by_cases c2 : u - (3 + R) = (v - (3 + R) + 1) % R
            · rw [if_neg c1, if_pos c2, if_pos c2]
              split_ifs <;> simp
            · rw [if_neg c1, if_neg c2, if_neg c2, if_neg c1]; simp
        · have hB' : ¬ (3 + R ≤ v ∧ v < 3 + 2 * R ∧ 3 + R ≤ u ∧ u < 3 + 2 * R) :=
            fun ⟨a, b, c, d⟩ => hB ⟨c, d, a, b⟩
          rw [if_neg hB, if_neg hB']
          by_cases hH1 : u = 3 + 2 * R ∧ 3 + R ≤ v ∧ v < 3 + 2 * R
          · have hH2 : ¬ (v = 3 + 2 * R ∧ 3 + R ≤ u ∧ u < 3 + 2 * R) := fun h => by omega
            rw [if_pos hH1, if_neg hH2, if_pos hH1]
          · by_cases hH2 : v = 3 + 2 * R ∧ 3 + R ≤ u ∧ u < 3 + 2 * R
            · rw [if_pos hH2, if_neg hH1, if_pos hH2]; simp
            · rw [if_neg hH1, if_neg hH2, if_neg hH2, if_neg hH1]; simp

def psi (R : ℕ) (u : ℕ) : ℤ :=
  if u < 3 + R then ((u - 3 + 2) / 3 : ℕ)
  else if u < 3 + 2 * R then ((u - (3 + R) + 2) / 3 : ℕ)
  else 0

def dT (x y : Fin 3) : ℤ :=
  if x = 0 ∧ y = 1 then 1 else if x = 1 ∧ y = 0 then -1 else 0

theorem fin3_walk4 (p0 p1 p2 p3 : Fin 3) (t0 t1 t2 t3 : Bool)
    (h0 : (p0 == p1) = (t0 != t1)) (h1 : (p1 == p2) = (t1 != t2))
    (h2 : (p2 == p3) = (t2 != t3)) (h3 : (p3 == p0) = (t3 != t0)) :
    dT p0 p1 + dT p1 p2 + dT p2 p3 + dT p3 p0 = 0 := by
  revert p0 p1 p2 p3 t0 t1 t2 t3 h0 h1 h2 h3
  decide

theorem div3_step (i : ℕ) :
    (((i + 1 + 2) / 3 : ℕ) : ℤ) - (((i + 2) / 3 : ℕ) : ℤ) = if i % 3 = 0 then 1 else 0 := by
  split_ifs with h <;> omega

theorem part2 (j : ℕ) (E : List (ℕ × ℕ)) (hj : 1 ≤ j)
    (hE : ∀ a b : ℕ, (a, b) ∈ E ↔
       ((a < 3 ∧ b = (a + 1) % 3) ∨
        (∃ i : ℕ, i < 3 * 2 ^ j ∧
           ((a = 3 + i ∧ b = i % 3) ∨
            (a = 3 + i ∧ b = 3 + (i + 1) % (3 * 2 ^ j)) ∨
            (a = 3 + 3 * 2 ^ j + i ∧ b = 3 + 3 * 2 ^ j + (i + 1) % (3 * 2 ^ j)) ∨
            (a = 3 + i ∧ b = 3 + 3 * 2 ^ j + i) ∨
            (i % 2 = 0 ∧ a = 3 + 2 * (3 * 2 ^ j) ∧ b = 3 + 3 * 2 ^ j + i))))) :
    ∃ d : ℕ → ℕ → ℤ,
       (∀ e ∈ E, d e.2 e.1 = - d e.1 e.2) ∧
       (∀ a b c f : ℕ,
          ((a, b) ∈ E ∨ (b, a) ∈ E) → ((b, c) ∈ E ∨ (c, b) ∈ E) →
          ((c, f) ∈ E ∨ (f, c) ∈ E) → ((f, a) ∈ E ∨ (a, f) ∈ E) →
          (2 : ℤ) ^ j ∣ d a b + d b c + d c f + d f a) ∧
       ¬ ((2 : ℤ) ^ j ∣ 2 ^ (j - 1) * (d 0 1 + d 1 2 + d 2 0)) := by
  let R : ℕ := 3 * 2 ^ j
  have hR_def : R = 3 * 2 ^ j := rfl
  have h2j_ge2 : 2 ≤ 2 ^ j := by
    have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
    simpa using this
  have hR_ge6 : 6 ≤ R := by dsimp [R]; omega
  let d := dFun R
  have hd_anti : ∀ u v : ℕ, d v u = - d u v := dFun_anti R (by omega)
  refine ⟨d, fun e _ => hd_anti e.1 e.2, ?_, ?_⟩
  · have hpsi_dir : ∀ u v : ℕ, 3 ≤ u → 3 ≤ v → (u, v) ∈ E →
        (2 : ℤ) ^ j ∣ d u v - (psi R v - psi R u) := by
      intro u v hu hv huv
      rcases (hE u v).mp huv with ⟨ha, _⟩ | ⟨i, hi, hcase⟩
      · omega
      · rcases hcase with ⟨_, hb⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · omega
        · have hlt : (i + 1) % R < R := Nat.mod_lt _ (by omega)
          have hduv : d (3 + i) (3 + (i + 1) % R) = if i % 3 = 0 then 1 else 0 := by
            dsimp only [d, dFun]
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            have heq : (3 + (i + 1) % R) - 3 = ((3 + i) - 3 + 1) % R := by
              rw [show (3 + i) - 3 = i by omega]; omega
            rw [if_pos heq]
            have : (3 + i) - 3 = i := by omega
            rw [this]
          have hpu : psi R (3 + i) = ((i + 2) / 3 : ℕ) := by
            dsimp only [psi]; rw [if_pos (by omega)]; congr 2; omega
          have hpv : psi R (3 + (i + 1) % R) = (((i + 1) % R + 2) / 3 : ℕ) := by
            dsimp only [psi]; rw [if_pos (by omega)]; congr 2; omega
          rw [hduv, hpu, hpv]
          by_cases hwrap : i + 1 < R
          · rw [Nat.mod_eq_of_lt hwrap, div3_step i, sub_self]; exact dvd_zero _
          · have hi_last : i = R - 1 := by omega
            have hmod0 : (i + 1) % R = 0 := by rw [show i + 1 = R by omega, Nat.mod_self]
            have hnot3 : i % 3 ≠ 0 := by dsimp [R] at hi_last; omega
            have hdiv : (i + 2) / 3 = 2 ^ j := by dsimp [R] at hi_last; omega
            rw [hmod0, if_neg hnot3, hdiv]
            have : (0 : ℤ) - ((((0 + 2) / 3 : ℕ) : ℤ) - ((2 ^ j : ℕ) : ℤ)) = (2 : ℤ) ^ j := by
              have h02 : (0 + 2) / 3 = 0 := by decide
              rw [h02]; push_cast; ring
            rw [this]
        · have hlt : (i + 1) % R < R := Nat.mod_lt _ (by omega)
          have hduv : d (3 + R + i) (3 + R + (i + 1) % R) = if i % 3 = 0 then 1 else 0 := by
            dsimp only [d, dFun]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            have heq : (3 + R + (i + 1) % R) - (3 + R) = ((3 + R + i) - (3 + R) + 1) % R := by
              rw [show (3 + R + i) - (3 + R) = i by omega]; omega
            rw [if_pos heq]
            have : (3 + R + i) - (3 + R) = i := by omega
            rw [this]
          have hpu : psi R (3 + R + i) = ((i + 2) / 3 : ℕ) := by
            dsimp only [psi]; rw [if_neg (by omega), if_pos (by omega)]; congr 2; omega
          have hpv : psi R (3 + R + (i + 1) % R) = (((i + 1) % R + 2) / 3 : ℕ) := by
            dsimp only [psi]; rw [if_neg (by omega), if_pos (by omega)]; congr 2; omega
          rw [hduv, hpu, hpv]
          by_cases hwrap : i + 1 < R
          · rw [Nat.mod_eq_of_lt hwrap, div3_step i, sub_self]; exact dvd_zero _
          · have hi_last : i = R - 1 := by omega
            have hmod0 : (i + 1) % R = 0 := by rw [show i + 1 = R by omega, Nat.mod_self]
            have hnot3 : i % 3 ≠ 0 := by dsimp [R] at hi_last; omega
            have hdiv : (i + 2) / 3 = 2 ^ j := by dsimp [R] at hi_last; omega
            rw [hmod0, if_neg hnot3, hdiv]
            have : (0 : ℤ) - ((((0 + 2) / 3 : ℕ) : ℤ) - ((2 ^ j : ℕ) : ℤ)) = (2 : ℤ) ^ j := by
              have h02 : (0 + 2) / 3 = 0 := by decide
              rw [h02]; push_cast; ring
            rw [this]
        · have hduv : d (3 + i) (3 + R + i) = 0 := by
            dsimp only [d, dFun]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_neg (by omega)]
          have hpu : psi R (3 + i) = ((i + 2) / 3 : ℕ) := by
            dsimp only [psi]; rw [if_pos (by omega)]; congr 2; omega
          have hpv : psi R (3 + R + i) = ((i + 2) / 3 : ℕ) := by
            dsimp only [psi]; rw [if_neg (by omega), if_pos (by omega)]; congr 2; omega
          rw [hduv, hpu, hpv, sub_self, sub_self]; exact dvd_zero _
        · have hduv : d (3 + 2 * R) (3 + R + i) = ((i + 2) / 3 : ℕ) := by
            dsimp only [d, dFun]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_pos (by omega)]
            congr 2; omega
          have hpu : psi R (3 + 2 * R) = 0 := by
            dsimp only [psi]; rw [if_neg (by omega), if_neg (by omega)]
          have hpv : psi R (3 + R + i) = ((i + 2) / 3 : ℕ) := by
            dsimp only [psi]; rw [if_neg (by omega), if_pos (by omega)]; congr 2; omega
          rw [hduv, hpu, hpv, sub_zero, sub_self]; exact dvd_zero _

    have hpsi_adj : ∀ u v : ℕ, 3 ≤ u → 3 ≤ v → ((u, v) ∈ E ∨ (v, u) ∈ E) →
        (2 : ℤ) ^ j ∣ d u v - (psi R v - psi R u) := by
      intro u v hu hv h
      rcases h with h1 | h2
      · exact hpsi_dir u v hu hv h1
      · have hrev := hpsi_dir v u hv hu h2
        have heq : d u v - (psi R v - psi R u) = -(d v u - (psi R u - psi R v)) := by
          rw [hd_anti v u]; ring
        rw [heq]; exact dvd_neg.mpr hrev

    let pi : ℕ → Fin 3 := fun u => ⟨if u < 3 then u else (u - 3) % 3, by split_ifs <;> omega⟩
    have hpi_dir : ∀ u v : ℕ, u < 3 + R → v < 3 + R → (u, v) ∈ E →
        d u v = dT (pi u) (pi v) ∧ (pi u == pi v) = (decide (u < 3) != decide (v < 3)) := by
      intro u v hu hv huv
      rcases (hE u v).mp huv with ⟨ha, rfl⟩ | ⟨i, hi, hcase⟩
      · have hu3 : u < 3 := ha
        have hv3 : (u + 1) % 3 < 3 := Nat.mod_lt _ (by omega)
        have hpiu : pi u = ⟨u, hu3⟩ := by dsimp [pi]; apply Fin.ext; simp [hu3]
        have hpiv : pi ((u + 1) % 3) = ⟨(u + 1) % 3, hv3⟩ := by dsimp [pi]; apply Fin.ext; simp [hv3]
        have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
        rcases hu_cases with rfl | rfl | rfl
        · have h0 : pi 0 = 0 := Fin.ext (by simp [pi])
          have h1 : pi ((0 + 1) % 3) = 1 := Fin.ext (by simp [pi])
          rw [h0, h1]
          constructor
          · dsimp only [d, dFun, dT]; simp
          · decide
        · have h1 : pi 1 = 1 := Fin.ext (by simp [pi])
          have h2 : pi ((1 + 1) % 3) = 2 := Fin.ext (by simp [pi])
          rw [h1, h2]
          constructor
          · dsimp only [d, dFun, dT]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_neg (by omega)]
            decide
          · decide
        · have h2 : pi 2 = 2 := Fin.ext (by simp [pi])
          have h0 : pi ((2 + 1) % 3) = 0 := Fin.ext (by simp [pi])
          rw [h2, h0]
          constructor
          · dsimp only [d, dFun, dT]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_neg (by omega)]
            decide
          · decide
      · rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl, _⟩
        · have hduv : d (3 + i) (i % 3) = 0 := by
            dsimp only [d, dFun]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_neg (by omega)]
          have hpieq : pi (3 + i) = pi (i % 3) := by
            apply Fin.ext; dsimp [pi]
            rw [if_neg (by omega), if_pos (Nat.mod_lt _ (by omega))]
            omega
          constructor
          · rw [hduv, hpieq]; dsimp only [dT]
            split_ifs with h1 h2
            · exfalso; exact absurd (h1.1.symm.trans h1.2) (by decide)
            · exfalso; exact absurd (h2.1.symm.trans h2.2) (by decide)
            · rfl
          · rw [hpieq, beq_self_eq_true]
            have h1 : decide (3 + i < 3) = false := decide_eq_false (by omega)
            have h2 : decide (i % 3 < 3) = true := decide_eq_true (Nat.mod_lt _ (by omega))
            rw [h1, h2]; rfl
        · have hlt : (i + 1) % R < R := Nat.mod_lt _ (by omega)
          have hduv : d (3 + i) (3 + (i + 1) % R) = if i % 3 = 0 then 1 else 0 := by
            dsimp only [d, dFun]
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            have heq : (3 + (i + 1) % R) - 3 = ((3 + i) - 3 + 1) % R := by
              rw [show (3 + i) - 3 = i by omega]; omega
            rw [if_pos heq]
            have : (3 + i) - 3 = i := by omega
            rw [this]
          have hmod3 : ((i + 1) % R) % 3 = (i + 1) % 3 := Nat.mod_mod_of_dvd (i + 1) ⟨2 ^ j, rfl⟩
          have hpiu : (pi (3 + i)).val = i % 3 := by dsimp [pi]; rw [if_neg (by omega)]; omega
          have hpiv : (pi (3 + (i + 1) % R)).val = (i + 1) % 3 := by
            dsimp [pi]; rw [if_neg (by omega)]
            have : 3 + (i + 1) % R - 3 = (i + 1) % R := by omega
            rw [this, hmod3]
          have hm3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
          constructor
          · rw [hduv]
            rcases hm3 with h0 | h1 | h2
            · have pu0 : pi (3 + i) = 0 := Fin.ext (by rw [hpiu, h0]; rfl)
              have pv1 : pi (3 + (i + 1) % R) = 1 := Fin.ext (by rw [hpiv]; change (i + 1) % 3 = 1; omega)
              rw [if_pos h0, pu0, pv1]; decide
            · have pu1 : pi (3 + i) = 1 := Fin.ext (by rw [hpiu, h1]; rfl)
              have pv2 : pi (3 + (i + 1) % R) = 2 := Fin.ext (by rw [hpiv]; change (i + 1) % 3 = 2; omega)
              rw [if_neg (by omega), pu1, pv2]; decide
            · have pu2 : pi (3 + i) = 2 := Fin.ext (by rw [hpiu, h2]; rfl)
              have pv0 : pi (3 + (i + 1) % R) = 0 := Fin.ext (by rw [hpiv]; change (i + 1) % 3 = 0; omega)
              rw [if_neg (by omega), pu2, pv0]; decide
          · have hne : pi (3 + i) ≠ pi (3 + (i + 1) % R) := by
              intro h; have := congrArg Fin.val h; rw [hpiu, hpiv] at this; omega
            have hbeq : (pi (3 + i) == pi (3 + (i + 1) % R)) = false := beq_false_of_ne hne
            have h1 : decide (3 + i < 3) = false := decide_eq_false (by omega)
            have h2 : decide (3 + (i + 1) % R < 3) = false := decide_eq_false (by omega)
            rw [hbeq, h1, h2]; rfl
        · omega
        · omega
        · omega

    have hpi_adj : ∀ u v : ℕ, u < 3 + R → v < 3 + R → ((u, v) ∈ E ∨ (v, u) ∈ E) →
        d u v = dT (pi u) (pi v) ∧ (pi u == pi v) = (decide (u < 3) != decide (v < 3)) := by
      intro u v hu hv h
      rcases h with h1 | h2
      · exact hpi_dir u v hu hv h1
      · obtain ⟨hd, hbeq⟩ := hpi_dir v u hv hu h2
        constructor
        · rw [hd_anti v u, hd]
          have hdT_anti : ∀ x y : Fin 3, - dT y x = dT x y := by decide
          exact hdT_anti (pi u) (pi v)
        · have hbc : ∀ x y : Fin 3, (x == y) = (y == x) := by decide
          have hbne : ∀ a b : Bool, (a != b) = (b != a) := by decide
          rw [hbc, hbeq, hbne]

    have hnbr_T : ∀ u v : ℕ, u < 3 → ((u, v) ∈ E ∨ (v, u) ∈ E) → v < 3 + R := by
      intro u v hu h
      rcases h with h1 | h2
      · rcases (hE u v).mp h1 with ⟨_, rfl⟩ | ⟨i, hi, hcase⟩
        · omega
        · rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
      · rcases (hE v u).mp h2 with ⟨ha, _⟩ | ⟨i, hi, hcase⟩
        · omega
        · rcases hcase with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega

    have hrung_uniq : ∀ u v : ℕ, u < 3 + R → 3 + R ≤ v → ((u, v) ∈ E ∨ (v, u) ∈ E) → u = v - R := by
      intro u v hu hv h
      rcases h with h1 | h2
      · rcases (hE u v).mp h1 with ⟨_, rfl⟩ | ⟨i, hi, hcase⟩
        · omega
        · have hml := Nat.mod_lt (i + 1) (by omega : 0 < 3 * 2 ^ j)
          rcases hcase with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨rfl, rfl⟩ | ⟨_, h, _⟩ <;> (dsimp [R] at *; omega)
      · rcases (hE v u).mp h2 with ⟨ha, _⟩ | ⟨i, hi, hcase⟩
        · omega
        · rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> (dsimp [R] at *; omega)

    have hwalk_T : ∀ a b c f : ℕ, a < 3 →
        ((a, b) ∈ E ∨ (b, a) ∈ E) → ((b, c) ∈ E ∨ (c, b) ∈ E) →
        ((c, f) ∈ E ∨ (f, c) ∈ E) → ((f, a) ∈ E ∨ (a, f) ∈ E) →
        (2 : ℤ) ^ j ∣ d a b + d b c + d c f + d f a := by
      intro a b c f ha hab hbc hcf hfa
      have hb : b < 3 + R := hnbr_T a b ha hab
      have hf : f < 3 + R := hnbr_T a f ha (Or.symm hfa)
      by_cases hc : c < 3 + R
      · obtain ⟨d1, e1⟩ := hpi_adj a b (by omega) hb hab
        obtain ⟨d2, e2⟩ := hpi_adj b c hb hc hbc
        obtain ⟨d3, e3⟩ := hpi_adj c f hc hf hcf
        obtain ⟨d4, e4⟩ := hpi_adj f a hf (by omega) hfa
        rw [d1, d2, d3, d4, fin3_walk4 (pi a) (pi b) (pi c) (pi f)
          (decide (a < 3)) (decide (b < 3)) (decide (c < 3)) (decide (f < 3)) e1 e2 e3 e4]
        exact dvd_zero _
      · have hbc_eq : b = c - R := hrung_uniq b c hb (by omega) hbc
        have hfc_eq : f = c - R := hrung_uniq f c hf (by omega) (Or.symm hcf)
        have hbf : b = f := hbc_eq.trans hfc_eq.symm
        subst hbf
        rw [hd_anti a b, hd_anti b c]
        have : d a b + d b c + -d b c + -d a b = 0 := by ring
        rw [this]; exact dvd_zero _

    intro a b c f hab hbc hcf hfa
    by_cases ha : a < 3
    · exact hwalk_T a b c f ha hab hbc hcf hfa
    · by_cases hb : b < 3
      · have h := hwalk_T b c f a hb hbc hcf hfa hab
        rwa [show d b c + d c f + d f a + d a b = d a b + d b c + d c f + d f a by ring] at h
      · by_cases hc : c < 3
        · have h := hwalk_T c f a b hc hcf hfa hab hbc
          rwa [show d c f + d f a + d a b + d b c = d a b + d b c + d c f + d f a by ring] at h
        · by_cases hf : f < 3
          · have h := hwalk_T f a b c hf hfa hab hbc hcf
            rwa [show d f a + d a b + d b c + d c f = d a b + d b c + d c f + d f a by ring] at h
          · have h1 := hpsi_adj a b (by omega) (by omega) hab
            have h2 := hpsi_adj b c (by omega) (by omega) hbc
            have h3 := hpsi_adj c f (by omega) (by omega) hcf
            have h4 := hpsi_adj f a (by omega) (by omega) hfa
            have hsum := dvd_add (dvd_add (dvd_add h1 h2) h3) h4
            rwa [show (d a b - (psi R b - psi R a)) + (d b c - (psi R c - psi R b)) +
                      (d c f - (psi R f - psi R c)) + (d f a - (psi R a - psi R f)) =
                      d a b + d b c + d c f + d f a by ring] at hsum
  · have hd01 : d 0 1 = 1 := by dsimp only [d, dFun]; simp
    have hd12 : d 1 2 = 0 := by
      dsimp only [d, dFun]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega)]
    have hd20 : d 2 0 = 0 := by
      dsimp only [d, dFun]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega)]
    rw [hd01, hd12, hd20]
    intro ⟨k, hk⟩
    have hpow : (2 : ℤ) ^ j = 2 * (2 : ℤ) ^ (j - 1) := by
      have : j = (j - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [pow_succ, mul_comm]
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (j - 1) := by positivity
    rw [show (2 : ℤ) ^ (j - 1) * (1 + 0 + 0) = (2 : ℤ) ^ (j - 1) by ring, hpow] at hk
    have h1 : (2 : ℤ) ^ (j - 1) * 1 = (2 : ℤ) ^ (j - 1) * (2 * k) := by linarith
    have h2 : (1 : ℤ) = 2 * k := mul_left_cancel₀ (ne_of_gt hpos) h1
    omega

end PEqualNP.Outside.L_lib_28378

theorem PEqualNP.Outside.L_lib_28378 : (
  ∀ (j : ℕ) (E : List (ℕ × ℕ)), 1 ≤ j →
    let R : ℕ := 3 * 2 ^ j
    (∀ a b : ℕ, (a, b) ∈ E ↔
       ((a < 3 ∧ b = (a + 1) % 3) ∨
        (∃ i : ℕ, i < R ∧
           ((a = 3 + i ∧ b = i % 3) ∨
            (a = 3 + i ∧ b = 3 + (i + 1) % R) ∨
            (a = 3 + R + i ∧ b = 3 + R + (i + 1) % R) ∨
            (a = 3 + i ∧ b = 3 + R + i) ∨
            (i % 2 = 0 ∧ a = 3 + 2 * R ∧ b = 3 + R + i))))) →
    (∀ (m : ℤ) (d : ℕ → ℕ → ℤ),
       (∀ e ∈ E, m ∣ d e.2 e.1 + d e.1 e.2) →
       (∀ a b c f : ℕ,
          ((a, b) ∈ E ∨ (b, a) ∈ E) → ((b, c) ∈ E ∨ (c, b) ∈ E) →
          ((c, f) ∈ E ∨ (f, c) ∈ E) → ((f, a) ∈ E ∨ (a, f) ∈ E) →
          m ∣ d a b + d b c + d c f + d f a) →
       m ∣ 2 ^ j * (d 0 1 + d 1 2 + d 2 0)) ∧
    (∃ d : ℕ → ℕ → ℤ,
       (∀ e ∈ E, d e.2 e.1 = - d e.1 e.2) ∧
       (∀ a b c f : ℕ,
          ((a, b) ∈ E ∨ (b, a) ∈ E) → ((b, c) ∈ E ∨ (c, b) ∈ E) →
          ((c, f) ∈ E ∨ (f, c) ∈ E) → ((f, a) ∈ E ∨ (a, f) ∈ E) →
          (2 : ℤ) ^ j ∣ d a b + d b c + d c f + d f a) ∧
       ¬ ((2 : ℤ) ^ j ∣ 2 ^ (j - 1) * (d 0 1 + d 1 2 + d 2 0)))
  ) := by
  intro j E hj R hE
  dsimp only [R] at hE
  exact ⟨PEqualNP.Outside.L_lib_28378.part1 j E hj hE, PEqualNP.Outside.L_lib_28378.part2 j E hj hE⟩
