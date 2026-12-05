import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24741

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_lib_24741

theorem PEqualNP.Outside.L_lib_24741 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (¬ ∃ (k : ℕ) (c : ℕ → Fin n), 3 ≤ k ∧
        (∀ i j : ℕ, i < k → j < k → c i = c j → i = j) ∧
        ∀ i : ℕ, i < k → adj (c i) (c ((i + 1) % k)) = true) →
    ∀ S : Finset (Fin n), S.Nonempty →
      ∃ v ∈ S, (S.filter fun u : Fin n => adj v u = true).card ≤ 1
  ) := by
  intro n adj _ hirr hcyc S hS
  classical
  by_contra hcon
  push Not at hcon

  let P : ℕ → Prop := fun L => ∃ f : ℕ → Fin n, (∀ i < L, f i ∈ S) ∧
    (∀ i j, i < L → j < L → f i = f j → i = j) ∧ (∀ i, i + 1 < L → adj (f i) (f (i + 1)) = true)
  have hbound : ∀ L, P L → L ≤ n := by
    rintro L ⟨f, _, hinj, _⟩
    have h := Finset.card_le_card_of_injOn (s := Finset.range L) (t := (Finset.univ : Finset (Fin n))) f
      (fun i _ => Finset.mem_univ _)
      (fun i hi j hj hij => hinj i j (by simpa using hi) (by simpa using hj) hij)
    simpa using h

  have hstep : ∀ L, 1 ≤ L → P L → P (L + 1) := by
    rintro L hL ⟨f, hS', hinj, hadj⟩
    have hvS : f (L - 1) ∈ S := hS' _ (by omega)
    have hoff : ∃ u ∈ S, adj (f (L - 1)) u = true ∧ ∀ i < L, f i ≠ u := by
      by_contra hno
      push Not at hno
      have hsub : S.filter (fun u => adj (f (L - 1)) u = true) ⊆ {f (L - 2)} := by
        intro u hu
        rw [Finset.mem_filter] at hu
        obtain ⟨j, hj, hfj⟩ := hno u hu.1 hu.2
        rw [Finset.mem_singleton]
        have hj1 : j ≠ L - 1 := by
          rintro rfl
          have h2 := hu.2
          rw [← hfj, hirr] at h2
          exact Bool.false_ne_true h2
        by_cases hj2 : j = L - 2
        · rw [← hfj, hj2]
        · exfalso
          apply hcyc
          refine ⟨L - j, fun i => f (j + i), by omega, ?_, ?_⟩
          · intro a b ha hb hab
            have := hinj (j + a) (j + b) (by omega) (by omega) hab
            omega
          · intro i hi
            by_cases hlast : i + 1 < L - j
            · rw [Nat.mod_eq_of_lt hlast]
              show adj (f (j + i)) (f (j + (i + 1))) = true
              rw [← Nat.add_assoc]
              exact hadj (j + i) (by omega)
            · rw [show (i + 1) % (L - j) = 0 by rw [show i + 1 = L - j by omega, Nat.mod_self]]
              show adj (f (j + i)) (f (j + 0)) = true
              rw [show j + i = L - 1 by omega, Nat.add_zero, hfj]
              exact hu.2
      have h1 := Finset.card_le_card hsub
      have h2 := hcon (f (L - 1)) hvS
      rw [Finset.card_singleton] at h1
      omega
    obtain ⟨u, huS, hvu, hnot⟩ := hoff
    refine ⟨fun i => if i < L then f i else u, ?_, ?_, ?_⟩
    · intro i _
      by_cases h : i < L
      · simp only [h, ↓reduceIte]; exact hS' i h
      · simp only [h, ↓reduceIte]; exact huS
    · intro i j hi hj hij
      by_cases h1 : i < L <;> by_cases h2 : j < L <;> simp only [h1, h2, ↓reduceIte] at hij
      · exact hinj i j h1 h2 hij
      · exact absurd hij (hnot i h1)
      · exact absurd hij.symm (hnot j h2)
      · omega
    · intro i hi
      by_cases h : i + 1 < L
      · simp only [show i < L by omega, h, ↓reduceIte]; exact hadj i h
      · have hi' : i = L - 1 := by omega
        simp only [show i < L by omega, h, ↓reduceIte]
        rw [hi']; exact hvu
  obtain ⟨v0, hv0⟩ := hS
  have hP1 : P 1 := ⟨fun _ => v0, fun _ _ => hv0, fun i j hi hj _ => by omega,
    fun i hi => absurd hi (by omega)⟩
  have hall : ∀ L, P (L + 1) := by
    intro L
    induction L with
    | zero => exact hP1
    | succ L ih => exact hstep (L + 1) (by omega) ih
  have := hbound (n + 1) (hall n)
  omega
