import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24569 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3) (S : Finset (Fin n)),
  (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
  (∀ x y, x ∈ S → adj x y = true → c y = c x + 1 → y ∈ S) →
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true ∧
      (if p.1 ∈ S then c p.1 + 1 else c p.1) = (if p.2 ∈ S then c p.2 + 1 else c p.2)).card +
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true ∧ c p.1 = c p.2 ∧
      ¬(p.1 ∈ S ↔ p.2 ∈ S)).card =
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true ∧ c p.1 = c p.2).card) := by
  intro n adj c S hsym _ hclosed
  set A := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true ∧
      (if p.1 ∈ S then c p.1 + 1 else c p.1) = (if p.2 ∈ S then c p.2 + 1 else c p.2)
  set B := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true ∧ c p.1 = c p.2 ∧
      ¬(p.1 ∈ S ↔ p.2 ∈ S)
  set C := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true ∧ c p.1 = c p.2
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hpA hpB
    rcases hpA with ⟨_, _, hshift⟩
    rcases hpB with ⟨_, _, hcol, hcross⟩
    by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S
    · exact hcross ⟨fun _ => h2, fun _ => h1⟩
    · simp only [h1, h2, ↓reduceIte, hcol] at hshift
      exact h10 (by simpa using congrArg (fun z => z - c p.2) hshift)
    · simp only [h1, h2, ↓reduceIte, hcol] at hshift
      exact h10 (by simpa using congrArg (fun z => z - c p.2) hshift.symm)
    · exact hcross ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
  have hunion : A ∪ B = C := by
    ext p
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hlt, hadj, hshift⟩ | ⟨hlt, hadj, hcol, _⟩)
      · refine ⟨hlt, hadj, ?_⟩
        by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S
        · simp only [h1, h2, ↓reduceIte] at hshift
          exact add_right_cancel hshift
        · simp only [h1, h2, ↓reduceIte] at hshift
          exact absurd (hclosed p.1 p.2 h1 hadj hshift.symm) h2
        · simp only [h1, h2, ↓reduceIte] at hshift
          have hadj' : adj p.2 p.1 = true := by rw [hsym]; exact hadj
          exact absurd (hclosed p.2 p.1 h2 hadj' hshift) h1
        · simpa only [h1, h2, ↓reduceIte] using hshift
      · exact ⟨hlt, hadj, hcol⟩
    · rintro ⟨hlt, hadj, hcol⟩
      by_cases hcross : (p.1 ∈ S ↔ p.2 ∈ S)
      · left
        refine ⟨hlt, hadj, ?_⟩
        by_cases h1 : p.1 ∈ S
        · have h2 : p.2 ∈ S := hcross.mp h1
          simp [h1, h2, hcol]
        · have h2 : p.2 ∉ S := fun h => h1 (hcross.mpr h)
          simp [h1, h2, hcol]
      · right
        exact ⟨hlt, hadj, hcol, hcross⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

