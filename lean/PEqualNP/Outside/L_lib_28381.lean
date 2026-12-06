import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28381 : (
  let E : List (ℕ × ℕ) := (List.range 13).map (fun i => (i, (i + 1) % 13)) ++
    (List.range 13).map (fun i => (i, (i + 5) % 13))
  ∀ d : ℕ → ℕ → ℤ,
    (∀ e ∈ E, d e.2 e.1 = - d e.1 e.2) →
    (∀ a b c f : ℕ,
       ((a, b) ∈ E ∨ (b, a) ∈ E) → ((b, c) ∈ E ∨ (c, b) ∈ E) →
       ((c, f) ∈ E ∨ (f, c) ∈ E) → ((f, a) ∈ E ∨ (a, f) ∈ E) →
       d a b + d b c + d c f + d f a = 0) →
    (Finset.sum (Finset.range 13) (fun i => d i ((i + 1) % 13)) = 3 * (d 0 1 + d 1 2 + d 2 3 + d 3 8 + d 8 0) - 2 * (d 0 5 + d 5 10 + d 10 2 + d 2 1 + d 1 0)) ∧
    (Finset.sum (Finset.range 13) (fun i => d i ((i + 5) % 13)) = 2 * (d 0 1 + d 1 2 + d 2 3 + d 3 8 + d 8 0) + 3 * (d 0 5 + d 5 10 + d 10 2 + d 2 1 + d 1 0))
  ) := by
  intro E d h_skew h_4
  have hs0 : d 1 0 = - d 0 1 := h_skew (0, 1) (by decide)
  have hs1 : d 2 1 = - d 1 2 := h_skew (1, 2) (by decide)
  have hE1 : ∀ i < 13, (i, (i + 1) % 13) ∈ E := fun i hi =>
    List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  have hE5 : ∀ i < 13, (i, (i + 5) % 13) ∈ E := fun i hi =>
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  have hc : ∀ i < 13,
      d i ((i + 1) % 13) + d ((i + 1) % 13) ((i + 6) % 13) -
        d ((i + 5) % 13) ((i + 6) % 13) - d i ((i + 5) % 13) = 0 := by
    intro i hi
    have hi1 : (i + 1) % 13 < 13 := Nat.mod_lt _ (by omega)
    have hi5 : (i + 5) % 13 < 13 := Nat.mod_lt _ (by omega)
    have h16 : ((i + 1) % 13 + 5) % 13 = (i + 6) % 13 := by omega
    have h56 : ((i + 5) % 13 + 1) % 13 = (i + 6) % 13 := by omega
    have h' := h_4 i ((i + 1) % 13) ((i + 6) % 13) ((i + 5) % 13)
      (Or.inl (hE1 i hi))
      (Or.inl (h16 ▸ hE5 ((i + 1) % 13) hi1))
      (Or.inr (h56 ▸ hE1 ((i + 5) % 13) hi5))
      (Or.inr (hE5 i hi))
    have hsA := h_skew _ (h56 ▸ hE1 ((i + 5) % 13) hi5)
    have hsB := h_skew _ (hE5 i hi)
    dsimp at hsA hsB
    omega
  have h0 := hc 0 (by omega)
  have h1 := hc 1 (by omega)
  have h2 := hc 2 (by omega)
  have h3 := hc 3 (by omega)
  have h4 := hc 4 (by omega)
  have h5 := hc 5 (by omega)
  have h6 := hc 6 (by omega)
  have h7 := hc 7 (by omega)
  have h8 := hc 8 (by omega)
  have h9 := hc 9 (by omega)
  have h10 := hc 10 (by omega)
  have h11 := hc 11 (by omega)
  have h12 := hc 12 (by omega)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num
  constructor <;> linarith
