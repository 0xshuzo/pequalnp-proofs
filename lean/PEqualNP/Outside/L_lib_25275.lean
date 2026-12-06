import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25275

abbrev good(k : ℕ) (p : ℕ → ℕ) (n : ℕ) (c : Fin (n + 1) → Fin k) : Prop :=
  ∀ u w : Fin (n + 1), 0 < w.val → u.val = p w.val → c u ≠ c w

lemma good_succ (k : ℕ) (p : ℕ → ℕ) (hp : ∀ w, 0 < w → p w < w) (n : ℕ)
    (c : Fin (n + 2) → Fin k) :
    good k p (n + 1) c ↔ good k p n (Fin.init c) ∧
      Fin.init c ⟨p (n + 1), by have := hp (n + 1) (by omega); omega⟩ ≠ c (Fin.last (n + 1)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro u w hw hu
      have := h (Fin.castSucc u) (Fin.castSucc w) hw hu
      simpa [Fin.init] using this
    · have := h (Fin.castSucc ⟨p (n + 1), by have := hp (n + 1) (by omega); omega⟩)
        (Fin.last (n + 1)) (by simp) (by simp)
      simpa [Fin.init] using this
  · rintro ⟨h1, h2⟩ u w hw hu
    rcases Fin.eq_castSucc_or_eq_last w with ⟨w', rfl⟩ | rfl
    · have hlt : u.val < n + 1 := by
        have := hp (w'.val) (by simpa using hw)
        have := w'.isLt
        simp at hu
        omega
      obtain ⟨u', rfl⟩ : ∃ u', u = Fin.castSucc u' := ⟨⟨u.val, hlt⟩, Fin.ext rfl⟩
      exact h1 u' w' (by simpa using hw) (by simpa using hu)
    · have : u = Fin.castSucc ⟨p (n + 1), by have := hp (n + 1) (by omega); omega⟩ := by
        apply Fin.ext
        simpa using hu
      rw [this]
      simpa [Fin.init] using h2

lemma step (k : ℕ) (p : ℕ → ℕ) (hp : ∀ w, 0 < w → p w < w) (n : ℕ) :
    (Finset.univ.filter fun c : Fin (n + 2) → Fin k => good k p (n + 1) c).card =
      (Finset.univ.filter fun c : Fin (n + 1) → Fin k => good k p n c).card * (k - 1) := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun c : Fin (n + 2) → Fin k => Fin.init c)
    (t := Finset.univ.filter fun c : Fin (n + 1) → Fin k => good k p n c)]
  · rw [Finset.sum_congr rfl (g := fun _ => k - 1)]
    · simp
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      set q : Fin (n + 1) := ⟨p (n + 1), by have := hp (n + 1) (by omega); omega⟩ with hq
      have : (Finset.univ.erase (b q)).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp
      rw [← this]
      apply Finset.card_nbij' (fun c => c (Fin.last (n + 1)))
        (fun v => Fin.snoc (α := fun _ => Fin k) b v)
      · intro c hc
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        obtain ⟨hc1, hc2⟩ := hc
        have := ((good_succ k p hp n c).1 hc1).2
        rw [hc2] at this
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
        exact fun h => this h.symm
      · intro v hv
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hv
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, by simp⟩
        rw [good_succ k p hp n]
        refine ⟨by simpa using hb, ?_⟩
        simpa [Fin.init_snoc, Fin.snoc_last] using fun h => hv h.symm
      · intro c hc
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp only
        rw [← hc.2]
        exact Fin.snoc_init_self c
      · intro v hv
        simp
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ((good_succ k p hp n c).1 hc).1

end PEqualNP.Outside.L_lib_25275

open PEqualNP.Outside.L_lib_25275 in

theorem PEqualNP.Outside.L_lib_25275 : (
  ∀ (n k : ℕ) (p : ℕ → ℕ), (∀ w, 0 < w → p w < w) →
    (Finset.univ.filter fun c : Fin (n + 1) → Fin k =>
        ∀ u w : Fin (n + 1), 0 < w.val → u.val = p w.val → c u ≠ c w).card = k * (k - 1) ^ n
  ) := by
  intro n k p hp
  show (Finset.univ.filter fun c : Fin (n + 1) → Fin k => good k p n c).card = _
  induction n with
  | zero =>
    have : (Finset.univ.filter fun c : Fin (0 + 1) → Fin k => good k p 0 c) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro c _ u w hw
      simp at hw
    rw [this]
    simp
  | succ n ih =>
    rw [step k p hp n, ih, pow_succ]
    ring
