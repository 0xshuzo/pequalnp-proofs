import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28874

def N : List (List ℕ) := [[1, 2, 5], [0, 2, 3], [1, 3, 4], [0, 4, 5], [1, 3, 5], [1, 2, 4]]

abbrev S : ℕ → Prop := fun w => w = 0 ∨ w = 3 ∨ w = 4 ∨ w = 5

lemma entries_lt : ∀ w : Fin 6, ∀ y ∈ N.getD w.val [], y < 6 := by
  decide

set_option maxRecDepth 100000 in
lemma unique : ∀ b : Fin 6 → Bool, b 0 = true → b 1 = false →
    (∀ w : Fin 6, ∃ y : Fin 6, y.val ∈ N.getD w.val [] ∧ b y = b w) →
    b = ![true, false, false, true, true, true] := by
  decide +kernel

end PEqualNP.Outside.L_lib_28874

theorem PEqualNP.Outside.L_lib_28874 : (
  let N : List (List ℕ) := [[1, 2, 5], [0, 2, 3], [1, 3, 4], [0, 4, 5], [1, 3, 5], [1, 2, 4]]
  (∃ A : ℕ → Prop, A 0 ∧ ¬ A 1 ∧
     ∀ w : ℕ, w < N.length → ∃ y : ℕ, y ∈ N.getD w [] ∧ (A y ↔ A w)) ∧
  (∀ A : ℕ → Prop, A 0 → ¬ A 1 →
     (∀ w : ℕ, w < N.length → ∃ y : ℕ, y ∈ N.getD w [] ∧ (A y ↔ A w)) →
     ∀ w : ℕ, w < N.length → (A w ↔ (w = 0 ∨ w = 3 ∨ w = 4 ∨ w = 5)))
  ) := by
  dsimp only
  constructor
  · refine ⟨PEqualNP.Outside.L_lib_28874.S, ?_, ?_, ?_⟩
    · decide
    · decide
    · intro w hw
      have hw6 : w < 6 := by simpa using hw
      interval_cases w
      · exact ⟨5, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨4, by decide, by decide⟩
      · exact ⟨3, by decide, by decide⟩
      · exact ⟨4, by decide, by decide⟩
  · intro A hA0 hA1 hc w hw
    classical
    have hw6 : w < 6 := by simpa using hw
    set b : Fin 6 → Bool := fun i => decide (A i.val) with hb
    have hbval : ∀ i : Fin 6, (b i = true ↔ A i.val) := by
      intro i
      simp [hb]
    have h0 : b 0 = true := (hbval 0).2 hA0
    have h1 : b 1 = false := by
      have hne : ¬ (b 1 = true) := fun he => hA1 ((hbval 1).1 he)
      simpa using hne
    have hgood : ∀ u : Fin 6, ∃ y : Fin 6, y.val ∈ PEqualNP.Outside.L_lib_28874.N.getD u.val [] ∧ b y = b u := by
      intro u
      obtain ⟨y, hy, hiff⟩ := hc u.val (by simp)
      have hy6 : y < 6 := PEqualNP.Outside.L_lib_28874.entries_lt u y (by simpa [PEqualNP.Outside.L_lib_28874.N] using hy)
      refine ⟨⟨y, hy6⟩, ?_, ?_⟩
      · simpa [PEqualNP.Outside.L_lib_28874.N] using hy
      · rw [Bool.eq_iff_iff, hbval, hbval]
        exact hiff
    have hb_eq : b = ![true, false, false, true, true, true] :=
      PEqualNP.Outside.L_lib_28874.unique b h0 h1 hgood
    have key : ∀ i : Fin 6, (b i = true ↔ (i.val = 0 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5)) := by
      intro i
      rw [hb_eq]
      fin_cases i <;> decide
    exact (hbval ⟨w, hw6⟩).symm.trans (key ⟨w, hw6⟩)

