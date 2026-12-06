import Mathlib.Tactic.Linarith
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_461

theorem zero_of_admissible
    (E : List (Fin 6 × Fin 6)) (hE : E = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)])
    (τ : Fin 6 × Fin 6 → Finset (Fin 6) → Fin 6)
    (hτ : ∀ e ∈ E, ∀ I : Finset (Fin 6), (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) →
      (τ e I = e.1 ∨ τ e I = e.2) ∧ τ e I ∉ I)
    (c : Fin 6 × Fin 6 → ℚ)
    (hc : ∀ I : Finset (Fin 6), (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) →
      ∀ v : Fin 6, ((E.filter (fun e => τ e I = v)).map c).sum = 0) :
    ∀ e ∈ E, c e = 0 := by
  subst hE
  have hI0 : ∀ f ∈ ([(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)] : List (Fin 6 × Fin 6)), ¬ (f.1 ∈ ({0} : Finset (Fin 6)) ∧ f.2 ∈ ({0} : Finset (Fin 6))) := by decide
  have hI1 : ∀ f ∈ ([(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)] : List (Fin 6 × Fin 6)), ¬ (f.1 ∈ ({1} : Finset (Fin 6)) ∧ f.2 ∈ ({1} : Finset (Fin 6))) := by decide
  have hI2 : ∀ f ∈ ([(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)] : List (Fin 6 × Fin 6)), ¬ (f.1 ∈ ({2} : Finset (Fin 6)) ∧ f.2 ∈ ({2} : Finset (Fin 6))) := by decide
  -- For I = {0}, (0,3) is the only edge touching 3, and τ(0,3,{0}) = 3; similarly for {1} at 4 and {2} at 5.
  have t0_01 := hτ (0, 1) (by decide) {0} hI0
  have t0_02 := hτ (0, 2) (by decide) {0} hI0
  have t0_12 := hτ (1, 2) (by decide) {0} hI0
  have t0_03 := hτ (0, 3) (by decide) {0} hI0
  have t0_14 := hτ (1, 4) (by decide) {0} hI0
  have t0_25 := hτ (2, 5) (by decide) {0} hI0
  have t1_01 := hτ (0, 1) (by decide) {1} hI1
  have t1_02 := hτ (0, 2) (by decide) {1} hI1
  have t1_12 := hτ (1, 2) (by decide) {1} hI1
  have t1_03 := hτ (0, 3) (by decide) {1} hI1
  have t1_14 := hτ (1, 4) (by decide) {1} hI1
  have t1_25 := hτ (2, 5) (by decide) {1} hI1
  have t2_01 := hτ (0, 1) (by decide) {2} hI2
  have t2_02 := hτ (0, 2) (by decide) {2} hI2
  have t2_12 := hτ (1, 2) (by decide) {2} hI2
  have t2_03 := hτ (0, 3) (by decide) {2} hI2
  have t2_14 := hτ (1, 4) (by decide) {2} hI2
  have t2_25 := hτ (2, 5) (by decide) {2} hI2
  have h03_0 : τ (0, 3) {0} = 3 := by rcases t0_03 with ⟨h | h, hn⟩ <;> [simp [h] at hn; exact h]
  have h14_1 : τ (1, 4) {1} = 4 := by rcases t1_14 with ⟨h | h, hn⟩ <;> [simp [h] at hn; exact h]
  have h25_2 : τ (2, 5) {2} = 5 := by rcases t2_25 with ⟨h | h, hn⟩ <;> [simp [h] at hn; exact h]
  have c0_3 := hc {0} hI0 3
  have c1_4 := hc {1} hI1 4
  have c2_5 := hc {2} hI2 5
  have n01_03 : τ (0, 1) {0} ≠ 3 := by rcases t0_01.1 with h | h <;> rw [h] <;> decide
  have n02_03 : τ (0, 2) {0} ≠ 3 := by rcases t0_02.1 with h | h <;> rw [h] <;> decide
  have n12_03 : τ (1, 2) {0} ≠ 3 := by rcases t0_12.1 with h | h <;> rw [h] <;> decide
  have n14_03 : τ (1, 4) {0} ≠ 3 := by rcases t0_14.1 with h | h <;> rw [h] <;> decide
  have n25_03 : τ (2, 5) {0} ≠ 3 := by rcases t0_25.1 with h | h <;> rw [h] <;> decide
  have n01_14 : τ (0, 1) {1} ≠ 4 := by rcases t1_01.1 with h | h <;> rw [h] <;> decide
  have n02_14 : τ (0, 2) {1} ≠ 4 := by rcases t1_02.1 with h | h <;> rw [h] <;> decide
  have n12_14 : τ (1, 2) {1} ≠ 4 := by rcases t1_12.1 with h | h <;> rw [h] <;> decide
  have n03_14 : τ (0, 3) {1} ≠ 4 := by rcases t1_03.1 with h | h <;> rw [h] <;> decide
  have n25_14 : τ (2, 5) {1} ≠ 4 := by rcases t1_25.1 with h | h <;> rw [h] <;> decide
  have n01_25 : τ (0, 1) {2} ≠ 5 := by rcases t2_01.1 with h | h <;> rw [h] <;> decide
  have n02_25 : τ (0, 2) {2} ≠ 5 := by rcases t2_02.1 with h | h <;> rw [h] <;> decide
  have n12_25 : τ (1, 2) {2} ≠ 5 := by rcases t2_12.1 with h | h <;> rw [h] <;> decide
  have n03_25 : τ (0, 3) {2} ≠ 5 := by rcases t2_03.1 with h | h <;> rw [h] <;> decide
  have n14_25 : τ (1, 4) {2} ≠ 5 := by rcases t2_14.1 with h | h <;> rw [h] <;> decide
  simp [h03_0, h14_1, h25_2, n01_03, n02_03, n12_03, n14_03, n25_03,
    n01_14, n02_14, n12_14, n03_14, n25_14,
    n01_25, n02_25, n12_25, n03_25, n14_25] at c0_3 c1_4 c2_5
  -- Reduce tail sum over [(0,3), (1,4), (2,5)] to 0 and match L_meta_457 directly
  have hdrop : ∀ (P : Fin 6 × Fin 6 → Bool) (xs : List (Fin 6 × Fin 6)),
      (∀ e ∈ xs, c e = 0) → ((xs.filter P).map c).sum = 0 := by
    intro P xs hxs
    induction xs with
    | nil => simp
    | cons a l ih =>
      have hca := hxs a (by simp)
      have hcl := ih (fun e he => hxs e (by simp [he]))
      by_cases hp : P a = true <;> simp [List.filter_cons, hp, hca, hcl]
  have htail : ∀ e ∈ ([(0, 3), (1, 4), (2, 5)] : List (Fin 6 × Fin 6)), c e = 0 := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have hred : ∀ (I : Finset (Fin 6)) (v : Fin 6),
      (∀ f ∈ ([(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)] : List (Fin 6 × Fin 6)), ¬ (f.1 ∈ I ∧ f.2 ∈ I)) →
      ((([(0, 1), (0, 2), (1, 2)] : List (Fin 6 × Fin 6)).filter (fun e => decide (τ e I = v))).map c).sum = 0 := by
    intro I v hI
    have hfull := hc I hI v
    have hsp : ([(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)] : List (Fin 6 × Fin 6)) =
        [(0, 1), (0, 2), (1, 2)] ++ [(0, 3), (1, 4), (2, 5)] := rfl
    rw [hsp, List.filter_append, List.map_append, List.sum_append,
      hdrop (fun e => decide (τ e I = v)) [(0, 3), (1, 4), (2, 5)] htail, add_zero] at hfull
    exact hfull
  have c0_1 := hred {0} 1 hI0
  have c0_2 := hred {0} 2 hI0
  have c1_0 := hred {1} 0 hI1
  have c1_2 := hred {1} 2 hI1
  have c2_0 := hred {2} 0 hI2
  have c2_1 := hred {2} 1 hI2
  have h01_0 : τ (0, 1) {0} = 1 := by rcases t0_01 with ⟨h | h, hn⟩ <;> [simp [h] at hn; exact h]
  have h02_0 : τ (0, 2) {0} = 2 := by rcases t0_02 with ⟨h | h, hn⟩ <;> [simp [h] at hn; exact h]
  have h12_0 : τ (1, 2) {0} = 1 ∨ τ (1, 2) {0} = 2 := t0_12.1
  have h01_1 : τ (0, 1) {1} = 0 := by rcases t1_01 with ⟨h | h, hn⟩ <;> [exact h; simp [h] at hn]
  have h12_1 : τ (1, 2) {1} = 2 := by rcases t1_12 with ⟨h | h, hn⟩ <;> [simp [h] at hn; exact h]
  have h02_1 : τ (0, 2) {1} = 0 ∨ τ (0, 2) {1} = 2 := t1_02.1
  have h02_2 : τ (0, 2) {2} = 0 := by rcases t2_02 with ⟨h | h, hn⟩ <;> [exact h; simp [h] at hn]
  have h12_2 : τ (1, 2) {2} = 1 := by rcases t2_12 with ⟨h | h, hn⟩ <;> [exact h; simp [h] at hn]
  have h01_2 : τ (0, 1) {2} = 0 ∨ τ (0, 1) {2} = 1 := t2_01.1
  simp only [List.filter_cons, List.filter_nil] at c0_1 c0_2 c1_0 c1_2 c2_0 c2_1
  rcases h12_0 with h12a | h12a <;> rcases h02_1 with h02a | h02a <;> rcases h01_2 with h01a | h01a <;>
    simp [h01_0, h02_0, h12a, h01_1, h12_1, h02a, h02_2, h12_2, h01a] at c0_1 c0_2 c1_0 c1_2 c2_0 c2_1 <;>
    {
      have z01 : c (0, 1) = 0 := by linarith
      have z02 : c (0, 2) = 0 := by linarith
      have z12 : c (1, 2) = 0 := by linarith
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    }

end PEqualNP.Outside.L_meta_461

theorem PEqualNP.Outside.L_meta_461 :
    ∀ E : List (Fin 6 × Fin 6), E = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)] → ∀ τ : Fin 6 × Fin 6 → Finset (Fin 6) → Fin 6, (∀ e ∈ E, ∀ I : Finset (Fin 6), (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) → (τ e I = e.1 ∨ τ e I = e.2) ∧ τ e I ∉ I) → ∀ c : Fin 6 × Fin 6 → ℚ, (∀ I : Finset (Fin 6), (∀ f ∈ E, ¬ (f.1 ∈ I ∧ f.2 ∈ I)) → ∀ v : Fin 6, ((E.filter (fun e => τ e I = v)).map c).sum = 0) → ∀ e ∈ E, c e = 0 :=
  PEqualNP.Outside.L_meta_461.zero_of_admissible
