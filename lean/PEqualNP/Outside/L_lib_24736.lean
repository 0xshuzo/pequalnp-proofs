import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24736 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (∃ v, v ∈ S) → (∃ v, v ∉ S) →
  (∀ u v, u ∈ S → v ∉ S → adj u v = true) →
  ((∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) ↔
   (((∀ u v, u ∈ S → v ∈ S → adj u v = false) ∧
      ∃ b : Fin n → Bool, ∀ u v, u ∉ S → v ∉ S → adj u v = true → b u ≠ b v) ∨
    ((∀ u v, u ∉ S → v ∉ S → adj u v = false) ∧
      ∃ b : Fin n → Bool, ∀ u v, u ∈ S → v ∈ S → adj u v = true → b u ≠ b v)))) := by
  intro n adj S hsym hirr ⟨s, hs⟩ ⟨t, ht⟩ hcross
  have key4' : ∀ a b c d : Fin 3, ¬ (a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) := by decide
  have key4 : ∀ a b c d : Fin 3, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d → False :=
    fun a b c d h1 h2 h3 h4 h5 h6 => key4' a b c d ⟨h1, h2, h3, h4, h5, h6⟩
  have key2 : ∀ x y z : Fin 3, y ≠ x → z ≠ x → y ≠ z → decide (y = x + 1) ≠ decide (z = x + 1) := by
    decide
  constructor
  · rintro ⟨c, hc⟩
    have hdisj : ∀ u v, u ∈ S → v ∉ S → c u ≠ c v := fun u v hu hv => hc u v (hcross u v hu hv)
    by_cases hA : ∀ u ∈ S, c u = c s
    · left
      refine ⟨fun u v hu hv => ?_, fun v => decide (c v = c s + 1), fun u v hu hv huv => ?_⟩
      · by_contra h
        have h' : adj u v = true := by simpa using h
        exact hc u v h' (by rw [hA u hu, hA v hv])
      · exact key2 (c s) (c u) (c v) (Ne.symm (hdisj s u hs hu)) (Ne.symm (hdisj s v hs hv)) (hc u v huv)
    · push Not at hA
      obtain ⟨u1, hu1, hne⟩ := hA
      have hB : ∀ v, v ∉ S → c v = c t := by
        intro v hv
        by_contra hne2
        exact key4 (c s) (c u1) (c t) (c v) (Ne.symm hne) (fun e => hne2 e.symm)
          (hdisj s t hs ht) (hdisj s v hs hv) (hdisj u1 t hu1 ht) (hdisj u1 v hu1 hv)
      right
      refine ⟨fun u v hu hv => ?_, fun v => decide (c v = c t + 1), fun u v hu hv huv => ?_⟩
      · by_contra h
        have h' : adj u v = true := by simpa using h
        exact hc u v h' (by rw [hB u hu, hB v hv])
      · exact key2 (c t) (c u) (c v) (hdisj u t hu ht) (hdisj v t hv ht) (hc u v huv)
  · clear hsym hirr
    rintro (⟨hE, b, hb⟩ | ⟨hE, b, hb⟩)
    · refine ⟨fun u => if u ∈ S then 0 else if b u then 1 else 2, fun u v huv => ?_⟩
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · exact absurd huv (by simp [hE u v hu hv])
      · simp only [hu, hv, ↓reduceIte]; cases b v <;> decide
      · simp only [hu, hv, ↓reduceIte]; cases b u <;> decide
      · have hbuv := hb u v hu hv huv
        simp only [hu, hv, ↓reduceIte]
        revert hbuv; cases b u <;> cases b v <;> decide
    · refine ⟨fun u => if u ∉ S then 0 else if b u then 1 else 2, fun u v huv => ?_⟩
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · have hbuv := hb u v hu hv huv
        simp only [hu, hv, not_true_eq_false, ↓reduceIte]
        revert hbuv; cases b u <;> cases b v <;> decide
      · simp only [hu, hv, not_true_eq_false, not_false_eq_true, ↓reduceIte]; cases b u <;> decide
      · simp only [hu, hv, not_true_eq_false, not_false_eq_true, ↓reduceIte]; cases b v <;> decide
      · exact absurd huv (by simp [hE u v hu hv])
