import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1850

def K (n m j : ℕ) : ℕ := 3 * 4 ^ (m - 1 - j * (n - j)) * 2 ^ (j * (n - j))

def kap (n m p r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n - p - r + 1), (n - p - r).choose j * K n m (j + p)

theorem b_K_symm (n m i : ℕ) (hi : i ≤ n) : K n m (n - i) = K n m i := by
  unfold K
  have h1 : n - (n - i) = i := by omega
  rw [h1, mul_comm (n - i) i]

theorem b_K_mul (n m j : ℕ) (h : j * (n - j) + 1 ≤ m) :
    K n m j * 2 ^ (j * (n - j)) = 3 * 4 ^ (m - 1) := by
  unfold K
  generalize j * (n - j) = c at h ⊢
  have h1 : m - 1 = (m - 1 - c) + c := by omega
  have h4 : (4 : ℕ) ^ c = 2 ^ c * 2 ^ c := by
    have h2 : (4 : ℕ) = 2 * 2 := rfl
    rw [h2, mul_pow]
  calc 3 * 4 ^ (m - 1 - c) * 2 ^ c * 2 ^ c = 3 * (4 ^ (m - 1 - c) * 4 ^ c) := by
        rw [h4]
        ring
    _ = 3 * 4 ^ (m - 1) := by rw [← pow_add, ← h1]

theorem b_K_cast (n m j : ℕ) (h : j * (n - j) + 1 ≤ m) :
    ((K n m j : ℕ) : ℚ) = ((3 * 4 ^ (m - 1) : ℕ) : ℚ) / (2 : ℚ) ^ (j * (n - j)) := by
  rw [eq_div_iff (by positivity)]
  exact_mod_cast b_K_mul n m j h

theorem b_c_ge (n j : ℕ) (h1 : 1 ≤ j) (h2 : j + 1 ≤ n) : n - 1 ≤ j * (n - j) := by
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = a + 1 + (b + 1) := ⟨n - (a + 1) - 1, by omega⟩
  have h3 : a + 1 + (b + 1) - (a + 1) = b + 1 := by omega
  rw [h3]
  have h4 : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
  rw [h4]
  omega

theorem b_S_eq (L : ℕ) :
    ∑ i ∈ Finset.range (L + 2), ((L + 1).choose i : ℚ) / (2 : ℚ) ^ (i * (L + 1 - i))
      = 2 * ∑ j ∈ Finset.range (L + 1), (L.choose j : ℚ) / (2 : ℚ) ^ ((j + 1) * (L - j)) := by
  have hsub : ∀ i, L + 1 - (i + 1) = L - i := fun i => by omega
  have hA : ∑ j ∈ Finset.range (L + 1), (L.choose j : ℚ) / (2 : ℚ) ^ (j * (L + 1 - j))
      = ∑ j ∈ Finset.range (L + 1), (L.choose j : ℚ) / (2 : ℚ) ^ ((j + 1) * (L - j)) := by
    refine (Finset.sum_range_reflect (fun j => (L.choose j : ℚ) / (2 : ℚ) ^ (j * (L + 1 - j)))
      (L + 1)).symm.trans ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ L := by
      have := Finset.mem_range.mp hj
      omega
    show (L.choose (L + 1 - 1 - j) : ℚ) / (2 : ℚ) ^ ((L + 1 - 1 - j) * (L + 1 - (L + 1 - 1 - j)))
      = (L.choose j : ℚ) / (2 : ℚ) ^ ((j + 1) * (L - j))
    have h1 : L + 1 - 1 - j = L - j := by omega
    have h2 : L + 1 - (L - j) = j + 1 := by omega
    rw [h1, h2, Nat.choose_symm hj', mul_comm (L - j) (j + 1)]
  have hB : ∑ i ∈ Finset.range (L + 2), (L.choose i : ℚ) / (2 : ℚ) ^ (i * (L + 1 - i))
      = ∑ j ∈ Finset.range (L + 1), (L.choose j : ℚ) / (2 : ℚ) ^ (j * (L + 1 - j)) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self]
    simp
  have h1 : ∑ i ∈ Finset.range (L + 2), ((L + 1).choose i : ℚ) / (2 : ℚ) ^ (i * (L + 1 - i))
      = (∑ j ∈ Finset.range (L + 1), (L.choose j : ℚ) / (2 : ℚ) ^ ((j + 1) * (L - j)))
        + (∑ i ∈ Finset.range (L + 1), (L.choose (i + 1) : ℚ) / (2 : ℚ) ^ ((i + 1) * (L - i))) + 1 := by
    rw [Finset.sum_range_succ', ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsub, Nat.choose_succ_succ', Nat.cast_add, add_div]
    · simp
  have h2 : ∑ i ∈ Finset.range (L + 2), (L.choose i : ℚ) / (2 : ℚ) ^ (i * (L + 1 - i))
      = (∑ i ∈ Finset.range (L + 1), (L.choose (i + 1) : ℚ) / (2 : ℚ) ^ ((i + 1) * (L - i))) + 1 := by
    rw [Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsub]
    · simp
  rw [h1, add_assoc, ← h2, hB, hA]
  ring

theorem b_S_bounds (M : ℕ) :
    (2 : ℚ) ≤ ∑ i ∈ Finset.range (M + 2), ((M + 1).choose i : ℚ) / (2 : ℚ) ^ (i * (M + 1 - i)) ∧
    ∑ i ∈ Finset.range (M + 2), ((M + 1).choose i : ℚ) / (2 : ℚ) ^ (i * (M + 1 - i)) ≤ 4 := by
  have hsplit : ∑ i ∈ Finset.range (M + 2), ((M + 1).choose i : ℚ) / (2 : ℚ) ^ (i * (M + 1 - i))
      = (∑ i ∈ Finset.range M,
          ((M + 1).choose (i + 1) : ℚ) / (2 : ℚ) ^ ((i + 1) * (M + 1 - (i + 1)))) + 1 + 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp
  have hfull : ∑ i ∈ Finset.range (M + 2), ((M + 1).choose i : ℚ) = 2 ^ (M + 1) := by
    exact_mod_cast Nat.sum_range_choose (M + 1)
  have hmid : ∑ i ∈ Finset.range M, ((M + 1).choose (i + 1) : ℚ) ≤ 2 ^ (M + 1) := by
    rw [← hfull, Finset.sum_range_succ', Finset.sum_range_succ]
    have h1 : (0 : ℚ) ≤ ((M + 1).choose (M + 1) : ℚ) := Nat.cast_nonneg _
    have h2 : (0 : ℚ) ≤ ((M + 1).choose 0 : ℚ) := Nat.cast_nonneg _
    linarith
  have hterm : ∀ i ∈ Finset.range M,
      ((M + 1).choose (i + 1) : ℚ) / (2 : ℚ) ^ ((i + 1) * (M + 1 - (i + 1)))
        ≤ ((M + 1).choose (i + 1) : ℚ) / (2 : ℚ) ^ M := by
    intro i hi
    have hi' : i < M := Finset.mem_range.mp hi
    have he : M ≤ (i + 1) * (M + 1 - (i + 1)) :=
      le_trans (by omega) (b_c_ge (M + 1) (i + 1) (by omega) (by omega))
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by norm_num) he)
  have hsum2 : ∑ i ∈ Finset.range M,
      ((M + 1).choose (i + 1) : ℚ) / (2 : ℚ) ^ ((i + 1) * (M + 1 - (i + 1))) ≤ 2 := by
    calc ∑ i ∈ Finset.range M,
          ((M + 1).choose (i + 1) : ℚ) / (2 : ℚ) ^ ((i + 1) * (M + 1 - (i + 1)))
        ≤ ∑ i ∈ Finset.range M, ((M + 1).choose (i + 1) : ℚ) / (2 : ℚ) ^ M := Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range M, ((M + 1).choose (i + 1) : ℚ)) / (2 : ℚ) ^ M := by
          rw [Finset.sum_div]
      _ ≤ 2 ^ (M + 1) / (2 : ℚ) ^ M := div_le_div_of_nonneg_right hmid (by positivity)
      _ = 2 := by
          rw [pow_succ]
          exact mul_div_cancel_left₀ 2 (by positivity)
  have h0 : (0 : ℚ) ≤ ∑ i ∈ Finset.range M,
      ((M + 1).choose (i + 1) : ℚ) / (2 : ℚ) ^ ((i + 1) * (M + 1 - (i + 1))) :=
    Finset.sum_nonneg fun i _ => by positivity
  rw [hsplit]
  constructor <;> linarith

theorem b_kap00_cast (M m : ℕ) (hm : ∀ j, j ≤ M + 1 → j * (M + 1 - j) + 1 ≤ m) :
    ((kap (M + 1) m 0 0 : ℕ) : ℚ) = ((3 * 4 ^ (m - 1) : ℕ) : ℚ) *
      ∑ i ∈ Finset.range (M + 2), ((M + 1).choose i : ℚ) / (2 : ℚ) ^ (i * (M + 1 - i)) := by
  have h0 : kap (M + 1) m 0 0 = ∑ j ∈ Finset.range (M + 2), (M + 1).choose j * K (M + 1) m j := rfl
  rw [h0, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < M + 2 := Finset.mem_range.mp hj
  rw [Nat.cast_mul, b_K_cast (M + 1) m j (hm j (by omega))]
  ring

theorem b_kap11 (L m : ℕ) (hm : ∀ j, j ≤ L + 3 → j * (L + 3 - j) + 1 ≤ m) :
    ∃ T : ℚ, ((kap (L + 3) m 1 1 : ℕ) : ℚ) = ((3 * 4 ^ (m - 1) : ℕ) : ℚ) * T ∧ 0 ≤ T ∧ T ≤ 1 / 2 := by
  refine ⟨∑ j ∈ Finset.range (L + 2),
    ((L + 1).choose j : ℚ) / (2 : ℚ) ^ ((j + 1) * (L + 3 - (j + 1))), ?_, ?_, ?_⟩
  · have h0 : kap (L + 3) m 1 1
        = ∑ j ∈ Finset.range (L + 2), (L + 1).choose j * K (L + 3) m (j + 1) := rfl
    rw [h0, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < L + 2 := Finset.mem_range.mp hj
    rw [Nat.cast_mul, b_K_cast (L + 3) m (j + 1) (hm (j + 1) (by omega))]
    ring
  · exact Finset.sum_nonneg fun j _ => by positivity
  · have hfull : ∑ j ∈ Finset.range (L + 2), ((L + 1).choose j : ℚ) = 2 ^ (L + 1) := by
      exact_mod_cast Nat.sum_range_choose (L + 1)
    calc ∑ j ∈ Finset.range (L + 2), ((L + 1).choose j : ℚ) / (2 : ℚ) ^ ((j + 1) * (L + 3 - (j + 1)))
        ≤ ∑ j ∈ Finset.range (L + 2), ((L + 1).choose j : ℚ) / (2 : ℚ) ^ (L + 2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' : j < L + 2 := Finset.mem_range.mp hj
          have he : L + 2 ≤ (j + 1) * (L + 3 - (j + 1)) :=
            le_trans (by omega) (b_c_ge (L + 3) (j + 1) (by omega) (by omega))
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
            (pow_le_pow_right₀ (by norm_num) he)
      _ = (∑ j ∈ Finset.range (L + 2), ((L + 1).choose j : ℚ)) / (2 : ℚ) ^ (L + 2) := by
          rw [Finset.sum_div]
      _ = 1 / 2 := by
          rw [hfull, div_eq_div_iff (by positivity) (by norm_num)]
          ring

theorem b_kap21_cast (L m : ℕ) (hm : ∀ j, j ≤ L + 3 → j * (L + 3 - j) + 1 ≤ m) :
    ((kap (L + 3) m 2 1 : ℕ) : ℚ) * (2 : ℚ) ^ (L + 3) = ((3 * 4 ^ (m - 1) : ℕ) : ℚ) *
      (2 * ∑ j ∈ Finset.range (L + 1), (L.choose j : ℚ) / (2 : ℚ) ^ ((j + 1) * (L - j))) := by
  have h0 : kap (L + 3) m 2 1 = ∑ j ∈ Finset.range (L + 1), L.choose j * K (L + 3) m (j + 2) := rfl
  rw [h0, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < L + 1 := Finset.mem_range.mp hj
  have e4 : (j + 2) * (L + 3 - (j + 2)) = (j + 1) * (L - j) + (L + 2) := by
    obtain ⟨x, hx⟩ : ∃ x, L = j + x := ⟨L - j, by omega⟩
    have h1 : L + 3 - (j + 2) = x + 1 := by omega
    have h2 : L - j = x := by omega
    rw [h1, h2, hx]
    ring
  rw [Nat.cast_mul, b_K_cast (L + 3) m (j + 2) (hm (j + 2) (by omega)), e4, pow_add]
  have hp : (2 : ℚ) ^ (L + 3) = 2 * 2 ^ (L + 2) := by ring
  rw [hp]
  have hA : (2 : ℚ) ^ ((j + 1) * (L - j)) ≠ 0 := by positivity
  have hB : (2 : ℚ) ^ (L + 2) ≠ 0 := by positivity
  field_simp

theorem kap_symm (n m : ℕ) (hn : 3 ≤ n) : kap n m 1 2 = kap n m 2 1 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have h12 : kap (N + 3) m 1 2 = ∑ j ∈ Finset.range (N + 1), N.choose j * K (N + 3) m (j + 1) := rfl
  have h21 : kap (N + 3) m 2 1 = ∑ j ∈ Finset.range (N + 1), N.choose j * K (N + 3) m (j + 2) := rfl
  rw [h12, h21]
  refine (Finset.sum_range_reflect (fun j => N.choose j * K (N + 3) m (j + 1)) (N + 1)).symm.trans ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ N := by
    have := Finset.mem_range.mp hj
    omega
  show N.choose (N + 1 - 1 - j) * K (N + 3) m (N + 1 - 1 - j + 1) = N.choose j * K (N + 3) m (j + 2)
  have h3 : N + 1 - 1 - j = N - j := by omega
  have h4 : N - j + 1 = N + 3 - (j + 2) := by omega
  rw [h3, Nat.choose_symm hj', h4, b_K_symm (N + 3) m (j + 2) (by omega)]

theorem kap_gap (n m : ℕ) (hn : 3 ≤ n) (hm : ∀ j, j ≤ n → j * (n - j) + 1 ≤ m) :
    ((kap n m 2 1 : ℕ) : ℚ) * (2 : ℚ) ^ n = ((3 * 4 ^ (m - 1) : ℕ) : ℚ) *
      (Finset.range (n - 1)).sum (fun i => ((Nat.choose (n - 2) i : ℕ) : ℚ) / (2 : ℚ) ^ (i * (n - 2 - i))) := by
  obtain ⟨L, rfl⟩ : ∃ L, n = L + 3 := ⟨n - 3, by omega⟩
  have e1 : L + 3 - 1 = L + 2 := by omega
  have e2 : L + 3 - 2 = L + 1 := by omega
  rw [e1, e2, b_S_eq L]
  exact b_kap21_cast L m hm

theorem kap_bounds (n m : ℕ) (hn : 3 ≤ n) (hm : ∀ j, j ≤ n → j * (n - j) + 1 ≤ m) :
    kap n m 0 0 + 2 * kap n m 1 1 ≤ 4 * 2 ^ n * kap n m 2 1 ∧
    2 ^ n * kap n m 2 1 ≤ 2 * (kap n m 0 0 + 2 * kap n m 1 1) := by
  have hgap := kap_gap n m hn hm
  obtain ⟨L, rfl⟩ : ∃ L, n = L + 3 := ⟨n - 3, by omega⟩
  have e1 : L + 3 - 1 = L + 2 := by omega
  have e2 : L + 3 - 2 = L + 1 := by omega
  rw [e1, e2] at hgap
  have hW0 : (0 : ℚ) ≤ ((3 * 4 ^ (m - 1) : ℕ) : ℚ) := Nat.cast_nonneg _
  obtain ⟨S, hG, hS1, hS2⟩ : ∃ S : ℚ, ((kap (L + 3) m 2 1 : ℕ) : ℚ) * (2 : ℚ) ^ (L + 3)
      = ((3 * 4 ^ (m - 1) : ℕ) : ℚ) * S ∧ 2 ≤ S ∧ S ≤ 4 := ⟨_, hgap, b_S_bounds L⟩
  obtain ⟨T, h00, hT1, hT2⟩ : ∃ T : ℚ, ((kap (L + 3) m 0 0 : ℕ) : ℚ)
      = ((3 * 4 ^ (m - 1) : ℕ) : ℚ) * T ∧ 2 ≤ T ∧ T ≤ 4 :=
    ⟨_, b_kap00_cast (L + 2) m hm, b_S_bounds (L + 2)⟩
  obtain ⟨T1, h11, hT1a, hT1b⟩ := b_kap11 L m hm
  have a1 := mul_le_mul_of_nonneg_left hT2 hW0
  have a2 := mul_le_mul_of_nonneg_left hT1 hW0
  have a3 := mul_le_mul_of_nonneg_left hT1b hW0
  have a4 := mul_nonneg hW0 hT1a
  have a5 := mul_le_mul_of_nonneg_left hS1 hW0
  have a6 := mul_le_mul_of_nonneg_left hS2 hW0
  constructor
  · have h : ((kap (L + 3) m 0 0 + 2 * kap (L + 3) m 1 1 : ℕ) : ℚ)
        ≤ ((4 * 2 ^ (L + 3) * kap (L + 3) m 2 1 : ℕ) : ℚ) := by
      push_cast
      rw [h00, h11]
      linarith
    exact_mod_cast h
  · have h : ((2 ^ (L + 3) * kap (L + 3) m 2 1 : ℕ) : ℚ)
        ≤ ((2 * (kap (L + 3) m 0 0 + 2 * kap (L + 3) m 1 1) : ℕ) : ℚ) := by
      push_cast
      rw [h00, h11]
      linarith
    exact_mod_cast h

theorem mem_filter' {α : Type*} (p : α → Prop) (d : DecidablePred p) (s : Finset α) (a : α) :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem mem_erase' {α : Type*} (d : DecidableEq α) (s : Finset α) (b a : α) :
    a ∈ @Finset.erase α d s b ↔ a ≠ b ∧ a ∈ s := Finset.mem_erase

theorem mem_insert_sing {α : Type*} (d : DecidableEq α) (a b x : α) :
    x ∈ @insert α (Finset α) (@Finset.instInsert α d) a ({b} : Finset α) ↔ x = a ∨ x = b := by
  rw [Finset.mem_insert, Finset.mem_singleton]

theorem card_split {α : Type*} (s : Finset α) (p : α → Prop) (d1 : DecidablePred p)
    (d2 : DecidablePred fun a => ¬ p a) :
    (@Finset.filter α p d1 s).card + (@Finset.filter α (fun a => ¬ p a) d2 s).card = s.card :=
  @Finset.card_filter_add_card_filter_not α s p d1 d2

theorem cut_card (n : ℕ) (E : Finset (Fin n × Fin n)) (hE : ∀ e, e ∈ E ↔ e.1 < e.2) (X : Finset (Fin n)) :
    (E.filter (fun e => ¬ (e.1 ∈ X ↔ e.2 ∈ X))).card = X.card * (n - X.card) := by
  have h : (E.filter (fun e => ¬ (e.1 ∈ X ↔ e.2 ∈ X))).card = (X ×ˢ Xᶜ).card := by
    refine Finset.card_bij' (fun e _ => if e.1 ∈ X then (e.1, e.2) else (e.2, e.1))
      (fun p _ => if p.1 < p.2 then (p.1, p.2) else (p.2, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨u, v⟩ he
      rw [Finset.mem_filter, hE] at he
      obtain ⟨huv, hne⟩ := he
      by_cases hu : u ∈ X
      · have hv : v ∉ X := fun hv => hne ⟨fun _ => hv, fun _ => hu⟩
        simp [hu, hv]
      · have hv : v ∈ X := by
          by_contra hv
          exact hne ⟨fun h => absurd h hu, fun h => absurd h hv⟩
        simp [hu, hv]
    · rintro ⟨u, v⟩ hp
      rw [Finset.mem_product, Finset.mem_compl] at hp
      obtain ⟨hu, hv⟩ := hp
      have hne : u ≠ v := fun h => hv (h ▸ hu)
      by_cases huv : u < v
      · simp [huv, hE, hu, hv]
      · have hvu : v < u := lt_of_le_of_ne (not_lt.mp huv) (Ne.symm hne)
        simp [huv, hE, hu, hv, hvu]
    · rintro ⟨u, v⟩ he
      rw [Finset.mem_filter, hE] at he
      obtain ⟨huv, hne⟩ := he
      by_cases hu : u ∈ X
      · simp [hu, huv]
      · simp [hu, not_lt.mpr huv.le]
    · rintro ⟨u, v⟩ hp
      rw [Finset.mem_product, Finset.mem_compl] at hp
      obtain ⟨hu, hv⟩ := hp
      by_cases huv : u < v
      · simp [huv, hu]
      · simp [huv, hv]
  rw [h, Finset.card_product, Finset.card_compl, Fintype.card_fin]

theorem uncut_exists (n : ℕ) (hn : 3 ≤ n) (E : Finset (Fin n × Fin n)) (hE : ∀ e, e ∈ E ↔ e.1 < e.2)
    (X : Finset (Fin n)) : ∃ e ∈ E, (e.1 ∈ X ↔ e.2 ∈ X) := by
  obtain ⟨v0, v1, v2, h01, h12⟩ : ∃ v0 v1 v2 : Fin n, v0 < v1 ∧ v1 < v2 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.lt_def], by simp [Fin.lt_def]⟩
  by_cases hA : (v0 ∈ X ↔ v1 ∈ X)
  · exact ⟨(v0, v1), (hE _).mpr h01, hA⟩
  by_cases hB : (v1 ∈ X ↔ v2 ∈ X)
  · exact ⟨(v1, v2), (hE _).mpr h12, hB⟩
  · refine ⟨(v0, v2), (hE _).mpr (lt_trans h01 h12), ?_⟩
    show v0 ∈ X ↔ v2 ∈ X
    tauto

def sepf {n : ℕ} (x y : Fin n) (X : Finset (Fin n)) : ℕ := if (x ∈ X ↔ y ∈ X) then 1 else 2

theorem ite_inst {p : Prop} (d1 d2 : Decidable p) (a b : ℕ) : @ite ℕ p d1 a b = @ite ℕ p d2 a b := by
  cases d1 <;> cases d2 <;> first | rfl | contradiction

theorem mass_std (n : ℕ) (hn : 3 ≤ n) (E F : Finset (Fin n × Fin n)) (hE : ∀ e, e ∈ E ↔ e.1 < e.2)
    (x y : Fin n) (hxy : x < y) (hF : ∀ e, e ∈ F ↔ e ≠ (x, y) ∧ e ∈ E) (X : Finset (Fin n)) :
    3 ^ (E.card - F.card) * F.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then 4 else 2)
      = K n E.card X.card * sepf x y X := by
  have hFeq : F = E.erase (x, y) := Finset.ext fun e => by rw [hF, Finset.mem_erase]
  have hxyE : (x, y) ∈ E := (hE _).mpr hxy
  have hFc : F.card = E.card - 1 := by rw [hFeq, Finset.card_erase_of_mem hxyE]
  have hEpos : 0 < E.card := Finset.card_pos.mpr ⟨_, hxyE⟩
  have hprod : F.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then 4 else 2)
      = 4 ^ (F.filter (fun e => (e.1 ∈ X ↔ e.2 ∈ X))).card
        * 2 ^ (F.filter (fun e => ¬ (e.1 ∈ X ↔ e.2 ∈ X))).card := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hsum : (F.filter (fun e => (e.1 ∈ X ↔ e.2 ∈ X))).card
      + (F.filter (fun e => ¬ (e.1 ∈ X ↔ e.2 ∈ X))).card = F.card :=
    card_split _ (fun e : Fin n × Fin n => (e.1 ∈ X ↔ e.2 ∈ X)) _ _
  have hcut := cut_card n E hE X
  obtain ⟨e0, he0E, he0⟩ := uncut_exists n hn E hE X
  rw [hprod]
  have h3 : E.card - F.card = 1 := by omega
  rw [h3]
  unfold K sepf
  by_cases hsep : (x ∈ X ↔ y ∈ X)
  · rw [if_pos hsep, mul_one]
    have hc' : (F.filter (fun e => ¬ (e.1 ∈ X ↔ e.2 ∈ X))).card = X.card * (n - X.card) := by
      rw [← hcut]
      refine congrArg Finset.card (Finset.ext fun e => ?_)
      rw [Finset.mem_filter, Finset.mem_filter, hF]
      constructor
      · exact fun h => ⟨h.1.2, h.2⟩
      · intro h
        refine ⟨⟨fun he => h.2 ?_, h.1⟩, h.2⟩
        rw [he]
        exact hsep
    have hu : (F.filter (fun e => (e.1 ∈ X ↔ e.2 ∈ X))).card = E.card - 1 - X.card * (n - X.card) := by
      omega
    rw [hc', hu]
    ring
  · rw [if_neg hsep]
    have hmem : (x, y) ∈ E.filter (fun e => ¬ (e.1 ∈ X ↔ e.2 ∈ X)) := Finset.mem_filter.mpr ⟨hxyE, hsep⟩
    have hc' : (F.filter (fun e => ¬ (e.1 ∈ X ↔ e.2 ∈ X))).card = X.card * (n - X.card) - 1 := by
      rw [← hcut, ← Finset.card_erase_of_mem hmem]
      refine congrArg Finset.card (Finset.ext fun e => ?_)
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter, hF]
      tauto
    have hcpos : 0 < X.card * (n - X.card) := by
      rw [← hcut]
      exact Finset.card_pos.mpr ⟨_, hmem⟩
    have hupos : 0 < (F.filter (fun e => (e.1 ∈ X ↔ e.2 ∈ X))).card := by
      apply Finset.card_pos.mpr
      refine ⟨e0, Finset.mem_filter.mpr ⟨(hF e0).mpr ⟨?_, he0E⟩, he0⟩⟩
      intro h
      rw [h] at he0
      exact hsep he0
    obtain ⟨c, hc⟩ : ∃ c, X.card * (n - X.card) = c + 1 := ⟨X.card * (n - X.card) - 1, by omega⟩
    obtain ⟨u, hu⟩ : ∃ u, (F.filter (fun e => (e.1 ∈ X ↔ e.2 ∈ X))).card = u + 1 :=
      ⟨(F.filter (fun e => (e.1 ∈ X ↔ e.2 ∈ X))).card - 1, by omega⟩
    have hm1 : E.card - 1 - (c + 1) = u := by omega
    rw [hc', hu, hc, hm1]
    simp only [Nat.add_sub_cancel]
    ring

theorem mass_closed (n : ℕ) (hn : 3 ≤ n) (E F : Finset (Fin n × Fin n)) (hE : ∀ e, e ∈ E ↔ e.1 < e.2)
    (x y : Fin n) (hxy : x < y) (hF : ∀ e, e ∈ F ↔ e ≠ (x, y) ∧ e ∈ E)
    (X : Finset (Fin n)) (d : ∀ e : Fin n × Fin n, Decidable (e.1 ∈ X ↔ e.2 ∈ X)) :
    3 ^ (E.card - F.card) * F.prod (fun e => @ite ℕ (e.1 ∈ X ↔ e.2 ∈ X) (d e) 4 2)
      = K n E.card X.card * sepf x y X := by
  rw [← mass_std n hn E F hE x y hxy hF X]
  congr 1
  exact Finset.prod_congr rfl fun e _ => ite_inst _ _ 4 2

def A (n m : ℕ) (I O : Finset (Fin n)) : ℕ :=
  ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin n) => I ⊆ X ∧ Disjoint O X), K n m X.card

theorem A_not_disj (n m : ℕ) (I O : Finset (Fin n)) (h : ¬ Disjoint I O) : A n m I O = 0 := by
  unfold A
  rw [Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
  intro X _ hX
  exact h (Disjoint.mono_left hX.1 hX.2.symm)

theorem A_zero_of_mem (n m : ℕ) (I O : Finset (Fin n)) (z : Fin n) (hI : z ∈ I) (hO : z ∈ O) :
    A n m I O = 0 :=
  A_not_disj n m I O (Finset.not_disjoint_iff.mpr ⟨z, hI, hO⟩)

theorem A_mono (n m : ℕ) (I O I' O' : Finset (Fin n)) (hI : I' ⊆ I) (hO : O' ⊆ O) :
    A n m I O ≤ A n m I' O' := by
  unfold A
  refine Finset.sum_le_sum_of_subset ?_
  intro X hX
  rw [Finset.mem_filter] at hX ⊢
  exact ⟨hX.1, hI.trans hX.2.1, Disjoint.mono_left hO hX.2.2⟩

theorem A_split (n m : ℕ) (z : Fin n) (I O : Finset (Fin n)) :
    A n m I O = A n m (insert z I) O + A n m I (insert z O) := by
  unfold A
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.insert_subset_iff,
      Finset.disjoint_insert_left]
    tauto
  · rw [Finset.disjoint_left]
    intro X h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.insert_subset_iff,
      Finset.disjoint_insert_left] at h1 h2
    exact h2.2.1 h1.1.1

theorem A_disj (n m : ℕ) (I O : Finset (Fin n)) (h : Disjoint I O) :
    A n m I O = kap n m I.card O.card := by
  unfold A kap
  have hR : (I ∪ O)ᶜ.card = n - I.card - O.card := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint h, Nat.sub_sub]
  have h1 : ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin n) => I ⊆ X ∧ Disjoint O X), K n m X.card
      = ∑ Y ∈ (I ∪ O)ᶜ.powerset, K n m (Y.card + I.card) := by
    refine Finset.sum_bij' (fun X _ => X \ I) (fun Y _ => Y ∪ I) ?_ ?_ ?_ ?_ ?_
    · intro X hX
      rw [Finset.mem_filter] at hX
      rw [Finset.mem_powerset]
      intro z hz
      rw [Finset.mem_sdiff] at hz
      rw [Finset.mem_compl, Finset.mem_union]
      rintro (hzI | hzO)
      · exact hz.2 hzI
      · exact (Finset.disjoint_left.mp hX.2.2 hzO) hz.1
    · intro Y hY
      rw [Finset.mem_powerset] at hY
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.subset_union_right, ?_⟩
      rw [Finset.disjoint_union_right]
      refine ⟨?_, h.symm⟩
      rw [Finset.disjoint_left]
      intro z hzO hzY
      have h2 := hY hzY
      rw [Finset.mem_compl, Finset.mem_union] at h2
      exact h2 (Or.inr hzO)
    · intro X hX
      rw [Finset.mem_filter] at hX
      exact Finset.sdiff_union_of_subset hX.2.1
    · intro Y hY
      rw [Finset.mem_powerset] at hY
      apply Finset.union_sdiff_cancel_right
      rw [Finset.disjoint_left]
      intro z hzY hzI
      have h2 := hY hzY
      rw [Finset.mem_compl, Finset.mem_union] at h2
      exact h2 (Or.inl hzI)
    · intro X hX
      rw [Finset.mem_filter] at hX
      show K n m X.card = K n m ((X \ I).card + I.card)
      rw [Finset.card_sdiff_add_card_eq_card hX.2.1]
  rw [h1, Finset.sum_powerset_apply_card (fun j => K n m (j + I.card)), hR]
  simp only [smul_eq_mul]

theorem ans_std (n m : ℕ) (x y : Fin n) (I O : Finset (Fin n)) (CS : Finset (Finset (Fin n)))
    (hCS : ∀ X, X ∈ CS ↔ I ⊆ X ∧ Disjoint O X) :
    CS.sum (fun X => K n m X.card * sepf x y X)
      = A n m I O + A n m (insert x I) (insert y O) + A n m (insert y I) (insert x O) := by
  have hCSeq : CS = Finset.univ.filter (fun X : Finset (Fin n) => I ⊆ X ∧ Disjoint O X) :=
    Finset.ext fun X => by
      rw [hCS, Finset.mem_filter]
      exact (and_iff_right (Finset.mem_univ X)).symm
  have h1 : ∀ X : Finset (Fin n), K n m X.card * sepf x y X
      = K n m X.card + (if ¬ (x ∈ X ↔ y ∈ X) then K n m X.card else 0) := by
    intro X
    unfold sepf
    by_cases h : (x ∈ X ↔ y ∈ X)
    · rw [if_pos h, if_neg (not_not.mpr h), mul_one, add_zero]
    · rw [if_neg h, if_pos h, mul_two]
  have hA0 : ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin n) => I ⊆ X ∧ Disjoint O X), K n m X.card
      = A n m I O := rfl
  have hA1 : ∑ X ∈ (Finset.univ.filter (fun X : Finset (Fin n) => I ⊆ X ∧ Disjoint O X)).filter
        (fun X => ¬ (x ∈ X ↔ y ∈ X)), K n m X.card
      = A n m (insert x I) (insert y O) + A n m (insert y I) (insert x O) := by
    unfold A
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext X
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.insert_subset_iff,
        Finset.disjoint_insert_left]
      tauto
    · rw [Finset.disjoint_left]
      intro X h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.insert_subset_iff,
        Finset.disjoint_insert_left] at h1 h2
      exact h2.2.1 h1.1.1
  rw [Finset.sum_congr rfl fun X _ => h1 X, Finset.sum_add_distrib, ← Finset.sum_filter, hCSeq, hA0,
    hA1, add_assoc]

theorem ans_closed (n : ℕ) (hn : 3 ≤ n) (E F : Finset (Fin n × Fin n)) (hE : ∀ e, e ∈ E ↔ e.1 < e.2)
    (x y : Fin n) (hxy : x < y) (hF : ∀ e, e ∈ F ↔ e ≠ (x, y) ∧ e ∈ E)
    (d : ∀ (X : Finset (Fin n)) (e : Fin n × Fin n), Decidable (e.1 ∈ X ↔ e.2 ∈ X))
    (I O : Finset (Fin n)) (CS : Finset (Finset (Fin n))) (hCS : ∀ X, X ∈ CS ↔ I ⊆ X ∧ Disjoint O X) :
    CS.sum (fun X => 3 ^ (E.card - F.card) * F.prod (fun e => @ite ℕ (e.1 ∈ X ↔ e.2 ∈ X) (d X e) 4 2))
      = A n E.card I O + A n E.card (insert x I) (insert y O) + A n E.card (insert y I) (insert x O) := by
  rw [Finset.sum_congr rfl fun X _ => mass_closed n hn E F hE x y hxy hF X (d X)]
  exact ans_std n E.card x y I O CS hCS

theorem Z_eq (n m : ℕ) (a b : Fin n) (hab : a ≠ b) :
    A n m ∅ ∅ + A n m (insert a ∅) (insert b ∅) + A n m (insert b ∅) (insert a ∅)
      = kap n m 0 0 + 2 * kap n m 1 1 := by
  have h1 : Disjoint (insert a (∅ : Finset (Fin n))) (insert b ∅) := by
    rw [insert_empty_eq, insert_empty_eq, Finset.disjoint_singleton]
    exact hab
  rw [A_disj n m ∅ ∅ (Finset.disjoint_empty_left _), A_disj n m (insert a ∅) (insert b ∅) h1,
    A_disj n m (insert b ∅) (insert a ∅) h1.symm]
  simp only [Finset.card_empty, insert_empty_eq, Finset.card_singleton]
  ring

theorem gap_eq (n m : ℕ) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (P : Finset (Fin n))
    (hP : ∀ x, x ∈ P ↔ x = a ∨ x = b) :
    Nat.dist (A n m P ∅ + A n m (insert a P) (insert b ∅) + A n m (insert b P) (insert a ∅))
      (A n m P ∅ + A n m (insert a P) (insert c ∅) + A n m (insert c P) (insert a ∅)) = kap n m 2 1 := by
  have haP : a ∈ P := (hP a).mpr (Or.inl rfl)
  have hbP : b ∈ P := (hP b).mpr (Or.inr rfl)
  have hcP : c ∉ P := by
    intro h
    rcases (hP c).mp h with h | h
    · exact hac h.symm
    · exact hbc h.symm
  have hPc : P.card = 2 := by
    have h : P = {a, b} := Finset.ext fun x => by rw [hP, Finset.mem_insert, Finset.mem_singleton]
    rw [h, Finset.card_pair hab]
  have z1 : A n m (insert a P) (insert b ∅) = 0 :=
    A_zero_of_mem n m _ _ b (Finset.mem_insert_of_mem hbP) (Finset.mem_insert_self _ _)
  have z2 : A n m (insert b P) (insert a ∅) = 0 :=
    A_zero_of_mem n m _ _ a (Finset.mem_insert_of_mem haP) (Finset.mem_insert_self _ _)
  have z3 : A n m (insert c P) (insert a ∅) = 0 :=
    A_zero_of_mem n m _ _ a (Finset.mem_insert_of_mem haP) (Finset.mem_insert_self _ _)
  have z4 : A n m (insert a P) (insert c ∅) = kap n m 2 1 := by
    have hd : Disjoint P (insert c ∅) := by
      rw [insert_empty_eq, Finset.disjoint_singleton_right]
      exact hcP
    rw [Finset.insert_eq_of_mem haP, A_disj n m P (insert c ∅) hd, hPc, insert_empty_eq, Finset.card_singleton]
  rw [z1, z2, z3, z4]
  unfold Nat.dist
  omega

theorem A_le_21 (n m : ℕ) (u v z : Fin n) (huv : u ≠ v) (hzu : z ≠ u) (hzv : z ≠ v) (I O : Finset (Fin n))
    (hu : u ∈ I) (hv : v ∈ I) (hz : z ∈ O) : A n m I O ≤ kap n m 2 1 := by
  have hsub : ({u, v} : Finset (Fin n)) ⊆ I := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h
    · rw [h]
      exact hu
    · rw [h]
      exact hv
  have hd : Disjoint ({u, v} : Finset (Fin n)) {z} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton]
    exact fun h => h.elim hzu hzv
  have h := A_mono n m I O {u, v} {z} hsub (Finset.singleton_subset_iff.mpr hz)
  rw [A_disj n m {u, v} {z} hd, Finset.card_pair huv, Finset.card_singleton] at h
  exact h

theorem A_le_12 (n m : ℕ) (hn : 3 ≤ n) (u v z : Fin n) (hvz : v ≠ z) (huv : u ≠ v) (huz : u ≠ z)
    (I O : Finset (Fin n)) (hu : u ∈ I) (hv : v ∈ O) (hz : z ∈ O) : A n m I O ≤ kap n m 2 1 := by
  have hsub : ({v, z} : Finset (Fin n)) ⊆ O := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h
    · rw [h]
      exact hv
    · rw [h]
      exact hz
  have hd : Disjoint ({u} : Finset (Fin n)) {v, z} := by
    rw [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton]
    exact fun h => h.elim huv huz
  have h := A_mono n m I O {u} {v, z} (Finset.singleton_subset_iff.mpr hu) hsub
  rw [A_disj n m {u} {v, z} hd, Finset.card_singleton, Finset.card_pair hvz, kap_symm n m hn] at h
  exact h

theorem dist_bound (n m : ℕ) (hn : 3 ≤ n) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (I O : Finset (Fin n)) (hIO : Disjoint I O) :
    Nat.dist (A n m I O + A n m (insert a I) (insert b O) + A n m (insert b I) (insert a O))
      (A n m I O + A n m (insert a I) (insert c O) + A n m (insert c I) (insert a O)) ≤ kap n m 2 1 := by
  have s1 := A_split n m c (insert a I) (insert b O)
  have s2 := A_split n m b (insert a I) (insert c O)
  have s3 := A_split n m c (insert b I) (insert a O)
  have s4 := A_split n m b (insert c I) (insert a O)
  have e1 : insert c (insert b O) = insert b (insert c O) := Finset.insert_comm c b O
  have e2 : insert c (insert b I) = insert b (insert c I) := Finset.insert_comm c b I
  rw [e1] at s1
  rw [e2] at s3
  have hP1 : A n m (insert c (insert a I)) (insert b O) ≤ kap n m 2 1 :=
    A_le_21 n m a c b hac (Ne.symm hab) hbc _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self a I))
      (Finset.mem_insert_self c _) (Finset.mem_insert_self b O)
  have hN1 : A n m (insert b (insert a I)) (insert c O) ≤ kap n m 2 1 :=
    A_le_21 n m a b c hab (Ne.symm hac) (Ne.symm hbc) _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self a I))
      (Finset.mem_insert_self b _) (Finset.mem_insert_self c O)
  have hP2 : A n m (insert b I) (insert c (insert a O)) ≤ kap n m 2 1 :=
    A_le_12 n m hn b c a (Ne.symm hac) hbc (Ne.symm hab) _ _ (Finset.mem_insert_self b I)
      (Finset.mem_insert_self c _) (Finset.mem_insert_of_mem (Finset.mem_insert_self a O))
  have hN2 : A n m (insert c I) (insert b (insert a O)) ≤ kap n m 2 1 :=
    A_le_12 n m hn c b a (Ne.symm hab) (Ne.symm hbc) (Ne.symm hac) _ _ (Finset.mem_insert_self c I)
      (Finset.mem_insert_self b _) (Finset.mem_insert_of_mem (Finset.mem_insert_self a O))
  rw [s1, s2, s3, s4]
  unfold Nat.dist
  by_cases hbI : b ∈ I
  · have z1 : A n m (insert c (insert a I)) (insert b O) = 0 :=
      A_zero_of_mem n m _ _ b (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbI)) (Finset.mem_insert_self b O)
    have z2 : A n m (insert c I) (insert b (insert a O)) = 0 :=
      A_zero_of_mem n m _ _ b (Finset.mem_insert_of_mem hbI) (Finset.mem_insert_self b _)
    omega
  by_cases hbO : b ∈ O
  · have z1 : A n m (insert b I) (insert c (insert a O)) = 0 :=
      A_zero_of_mem n m _ _ b (Finset.mem_insert_self b I) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbO))
    have z2 : A n m (insert b (insert a I)) (insert c O) = 0 :=
      A_zero_of_mem n m _ _ b (Finset.mem_insert_self b _) (Finset.mem_insert_of_mem hbO)
    omega
  by_cases hcI : c ∈ I
  · have z1 : A n m (insert b I) (insert c (insert a O)) = 0 :=
      A_zero_of_mem n m _ _ c (Finset.mem_insert_of_mem hcI) (Finset.mem_insert_self c _)
    have z2 : A n m (insert b (insert a I)) (insert c O) = 0 :=
      A_zero_of_mem n m _ _ c (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hcI)) (Finset.mem_insert_self c O)
    omega
  by_cases hcO : c ∈ O
  · have z1 : A n m (insert c (insert a I)) (insert b O) = 0 :=
      A_zero_of_mem n m _ _ c (Finset.mem_insert_self c _) (Finset.mem_insert_of_mem hcO)
    have z2 : A n m (insert c I) (insert b (insert a O)) = 0 :=
      A_zero_of_mem n m _ _ c (Finset.mem_insert_self c I) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hcO))
    omega
  have hcaI : c ∉ insert a I := by
    rw [Finset.mem_insert]
    exact fun h => h.elim (Ne.symm hac) hcI
  have hbaI : b ∉ insert a I := by
    rw [Finset.mem_insert]
    exact fun h => h.elim (Ne.symm hab) hbI
  have hcaO : c ∉ insert a O := by
    rw [Finset.mem_insert]
    exact fun h => h.elim (Ne.symm hac) hcO
  have hbaO : b ∉ insert a O := by
    rw [Finset.mem_insert]
    exact fun h => h.elim (Ne.symm hab) hbO
  have h1 : A n m (insert c (insert a I)) (insert b O) = A n m (insert b (insert a I)) (insert c O) := by
    by_cases haO : a ∈ O
    · rw [A_zero_of_mem n m _ _ a (Finset.mem_insert_of_mem (Finset.mem_insert_self a I)) (Finset.mem_insert_of_mem haO),
        A_zero_of_mem n m _ _ a (Finset.mem_insert_of_mem (Finset.mem_insert_self a I)) (Finset.mem_insert_of_mem haO)]
    · have hd0 : Disjoint (insert a I) O := Finset.disjoint_insert_left.mpr ⟨haO, hIO⟩
      have hd1 : Disjoint (insert c (insert a I)) (insert b O) :=
        Finset.disjoint_insert_left.mpr ⟨by rw [Finset.mem_insert]; exact fun h => h.elim (Ne.symm hbc) hcO,
          Finset.disjoint_insert_right.mpr ⟨hbaI, hd0⟩⟩
      have hd2 : Disjoint (insert b (insert a I)) (insert c O) :=
        Finset.disjoint_insert_left.mpr ⟨by rw [Finset.mem_insert]; exact fun h => h.elim hbc hbO,
          Finset.disjoint_insert_right.mpr ⟨hcaI, hd0⟩⟩
      rw [A_disj n m _ _ hd1, A_disj n m _ _ hd2, Finset.card_insert_of_notMem hcaI,
        Finset.card_insert_of_notMem hbaI, Finset.card_insert_of_notMem hbO, Finset.card_insert_of_notMem hcO]
  have h2 : A n m (insert b I) (insert c (insert a O)) = A n m (insert c I) (insert b (insert a O)) := by
    by_cases haI : a ∈ I
    · rw [A_zero_of_mem n m _ _ a (Finset.mem_insert_of_mem haI) (Finset.mem_insert_of_mem (Finset.mem_insert_self a O)),
        A_zero_of_mem n m _ _ a (Finset.mem_insert_of_mem haI) (Finset.mem_insert_of_mem (Finset.mem_insert_self a O))]
    · have hd0 : Disjoint I (insert a O) := Finset.disjoint_insert_right.mpr ⟨haI, hIO⟩
      have hd1 : Disjoint (insert b I) (insert c (insert a O)) :=
        Finset.disjoint_insert_left.mpr ⟨by rw [Finset.mem_insert]; exact fun h => h.elim hbc hbaO,
          Finset.disjoint_insert_right.mpr ⟨hcI, hd0⟩⟩
      have hd2 : Disjoint (insert c I) (insert b (insert a O)) :=
        Finset.disjoint_insert_left.mpr ⟨by rw [Finset.mem_insert]; exact fun h => h.elim (Ne.symm hbc) hcaO,
          Finset.disjoint_insert_right.mpr ⟨hbI, hd0⟩⟩
      rw [A_disj n m _ _ hd1, A_disj n m _ _ hd2, Finset.card_insert_of_notMem hbI,
        Finset.card_insert_of_notMem hcI, Finset.card_insert_of_notMem hcaO, Finset.card_insert_of_notMem hbaO]
  omega

theorem edge_count (n : ℕ) (hn : 3 ≤ n) (E : Finset (Fin n × Fin n)) (hE : ∀ e, e ∈ E ↔ e.1 < e.2) :
    ∀ j, j ≤ n → j * (n - j) + 1 ≤ E.card := by
  intro j hj
  have hjc : j ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hj
  obtain ⟨X, _, hX⟩ := Finset.exists_subset_card_eq hjc
  have hcut := cut_card n E hE X
  obtain ⟨e0, he0E, he0⟩ := uncut_exists n hn E hE X
  have hsum : (E.filter (fun e => (e.1 ∈ X ↔ e.2 ∈ X))).card
      + (E.filter (fun e => ¬ (e.1 ∈ X ↔ e.2 ∈ X))).card = E.card :=
    card_split _ (fun e : Fin n × Fin n => (e.1 ∈ X ↔ e.2 ∈ X)) _ _
  have hpos : 0 < (E.filter (fun e => (e.1 ∈ X ↔ e.2 ∈ X))).card :=
    Finset.card_pos.mpr ⟨e0, Finset.mem_filter.mpr ⟨he0E, he0⟩⟩
  rw [hcut, hX] at hsum
  omega

end PEqualNP.Outside.L_lib_1850

theorem PEqualNP.Outside.L_lib_1850 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ n : Nat, 3 ≤ n →
  let V := Fin n
  let Edge := V × V
  let Mask := Finset V
  let E := (Finset.univ : Finset Edge).filter (fun e => e.1 < e.2)
  let m := E.card
  let mass := fun (F : Finset Edge) (X : Mask) =>
    3^(m-F.card) * F.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then 4 else 2)
  let ans := fun (F : Finset Edge) (I O : Mask) =>
    (Finset.univ.filter (fun X => I ⊆ X ∧ Disjoint O X)).sum (mass F)
  let W := 3 * 4^(m-1)
  let S := (Finset.range (n-1)).sum (fun i =>
    ((Nat.choose (n-2) i : Nat) : ℚ) / (2 : ℚ)^(i*(n-2-i)))
  ∀ a b c : V, a < b → b < c →
  let F := E.erase (a,b)
  let G := E.erase (a,c)
  let Z := ans F ∅ ∅
  let gap := Nat.dist (ans F {a,b} ∅) (ans G {a,b} ∅)
  Z = ans G ∅ ∅ ∧
  (∀ I O : Mask, Disjoint I O → Nat.dist (ans F I O) (ans G I O) ≤ gap) ∧
  (gap : ℚ) * (2 : ℚ)^n = (W : ℚ) * S ∧
  Z ≤ 4 * 2^n * gap ∧ 2^n * gap ≤ 2 * Z
  ) := by
  intro n hn V Edge Mask E m mass ans W S a b c hab hbc F G Z gap
  have hac : a < c := lt_trans hab hbc
  have hE : ∀ e : Fin n × Fin n, e ∈ E ↔ e.1 < e.2 := fun e =>
    (PEqualNP.Outside.L_lib_1850.mem_filter' _ _ Finset.univ e).trans (and_iff_right (Finset.mem_univ e))
  have hF : ∀ e : Fin n × Fin n, e ∈ F ↔ e ≠ (a, b) ∧ e ∈ E := fun e => PEqualNP.Outside.L_lib_1850.mem_erase' _ E (a, b) e
  have hG : ∀ e : Fin n × Fin n, e ∈ G ↔ e ≠ (a, c) ∧ e ∈ E := fun e => PEqualNP.Outside.L_lib_1850.mem_erase' _ E (a, c) e
  have hansF : ∀ I O : Finset (Fin n), ans F I O
      = PEqualNP.Outside.L_lib_1850.A n m I O + PEqualNP.Outside.L_lib_1850.A n m (insert a I) (insert b O) + PEqualNP.Outside.L_lib_1850.A n m (insert b I) (insert a O) :=
    fun I O => PEqualNP.Outside.L_lib_1850.ans_closed n hn E F hE a b hab hF _ I O _
      (fun X => (PEqualNP.Outside.L_lib_1850.mem_filter' _ _ Finset.univ X).trans (and_iff_right (Finset.mem_univ X)))
  have hansG : ∀ I O : Finset (Fin n), ans G I O
      = PEqualNP.Outside.L_lib_1850.A n m I O + PEqualNP.Outside.L_lib_1850.A n m (insert a I) (insert c O) + PEqualNP.Outside.L_lib_1850.A n m (insert c I) (insert a O) :=
    fun I O => PEqualNP.Outside.L_lib_1850.ans_closed n hn E G hE a c hac hG _ I O _
      (fun X => (PEqualNP.Outside.L_lib_1850.mem_filter' _ _ Finset.univ X).trans (and_iff_right (Finset.mem_univ X)))
  have hm : ∀ j, j ≤ n → j * (n - j) + 1 ≤ m := PEqualNP.Outside.L_lib_1850.edge_count n hn E hE
  have hZF : Z = PEqualNP.Outside.L_lib_1850.kap n m 0 0 + 2 * PEqualNP.Outside.L_lib_1850.kap n m 1 1 :=
    (hansF ∅ ∅).trans (PEqualNP.Outside.L_lib_1850.Z_eq n m a b (ne_of_lt hab))
  have hZG : ans G ∅ ∅ = PEqualNP.Outside.L_lib_1850.kap n m 0 0 + 2 * PEqualNP.Outside.L_lib_1850.kap n m 1 1 :=
    (hansG ∅ ∅).trans (PEqualNP.Outside.L_lib_1850.Z_eq n m a c (ne_of_lt hac))
  have hgap : gap = PEqualNP.Outside.L_lib_1850.kap n m 2 1 :=
    (congrArg₂ Nat.dist (hansF _ _) (hansG _ _)).trans
      (PEqualNP.Outside.L_lib_1850.gap_eq n m a b c (ne_of_lt hab) (ne_of_lt hac) (ne_of_lt hbc) _
        (fun x => PEqualNP.Outside.L_lib_1850.mem_insert_sing _ a b x))
  refine ⟨hZF.trans hZG.symm, ?_, ?_, ?_, ?_⟩
  · intro I O hIO
    rw [hgap, hansF, hansG]
    exact PEqualNP.Outside.L_lib_1850.dist_bound n m hn a b c (ne_of_lt hab) (ne_of_lt hac) (ne_of_lt hbc) I O hIO
  · have hW : W = ((3 * 4 ^ (m - 1) : ℕ) : ℚ) := by
      show (3 * 4 ^ (m - 1) : ℚ) = ((3 * 4 ^ (m - 1) : ℕ) : ℚ)
      norm_num
    rw [hgap, hW]
    exact PEqualNP.Outside.L_lib_1850.kap_gap n m hn hm
  · rw [hgap, hZF]
    exact (PEqualNP.Outside.L_lib_1850.kap_bounds n m hn hm).1
  · rw [hgap, hZF]
    exact (PEqualNP.Outside.L_lib_1850.kap_bounds n m hn hm).2
