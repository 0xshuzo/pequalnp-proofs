import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_24734_aux

def rel {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsymm : ∀ u v, adj u v = adj v u) (hloop : ∀ u, adj u u = false)
    (htr : ∀ x y z, adj x y = false → adj y z = false → adj x z = false) :
    Setoid (Fin n) where
  r u v := adj u v = false
  iseqv := by
    refine ⟨fun u => hloop u, fun {u v} h => ?_, fun {u v w} h1 h2 => htr u v w h1 h2⟩
    rw [hsymm]; exact h

theorem backward {n k : ℕ} (adj : Fin n → Fin n → Bool)
    (hsymm : ∀ u v, adj u v = adj v u) (hloop : ∀ u, adj u u = false)
    (htr : ∀ x y z, adj x y = false → adj y z = false → adj x z = false)
    (hno : ¬ ∃ f : Fin (k + 1) → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true) :
    ∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v := by
  classical
  let S := rel adj hsymm hloop htr
  have hcard : Fintype.card (Quotient S) ≤ k := by
    by_contra hlt
    rw [not_le] at hlt
    have hle : Fintype.card (Fin (k + 1)) ≤ Fintype.card (Quotient S) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
    apply hno
    refine ⟨fun i => Quotient.out (e i), fun i j hij => ?_⟩
    by_contra hf
    have hf' : adj (Quotient.out (e i)) (Quotient.out (e j)) = false := by
      simpa using hf
    have hrel : S.r (Quotient.out (e i)) (Quotient.out (e j)) := hf'
    have heq : e i = e j := by
      rw [← Quotient.out_eq (e i), ← Quotient.out_eq (e j)]
      exact Quotient.sound hrel
    exact hij (e.injective heq)
  let en := Fintype.equivFin (Quotient S)
  refine ⟨fun u => Fin.castLE hcard (en (Quotient.mk S u)), fun u v huv hc => ?_⟩
  have h1 : en (Quotient.mk S u) = en (Quotient.mk S v) := Fin.castLE_injective hcard hc
  have h2 : Quotient.mk S u = Quotient.mk S v := en.injective h1
  have h3 : S.r u v := Quotient.exact h2
  have h4 : adj u v = false := h3
  rw [h4] at huv
  exact Bool.false_ne_true huv

theorem forward {n k : ℕ} (adj : Fin n → Fin n → Bool)
    (hc : ∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v) :
    ¬ ∃ f : Fin (k + 1) → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true := by
  rintro ⟨f, hf⟩
  obtain ⟨c, hc⟩ := hc
  have hinj : Function.Injective (fun i => c (f i)) := by
    intro i j hij
    by_contra hne
    exact hc (f i) (f j) (hf i j hne) hij
  have := Fintype.card_le_of_injective _ hinj
  simp at this

end PEqualNP.Outside.L_lib_24734_aux

theorem PEqualNP.Outside.L_lib_24734 :
∀ (n k : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (∀ x y z, adj x y = false → adj y z = false → adj x z = false) →
  ((∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v) ↔
   ¬ ∃ f : Fin (k + 1) → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true) := by
  intro n k adj hsymm hloop htr
  exact ⟨PEqualNP.Outside.L_lib_24734_aux.forward adj,
    PEqualNP.Outside.L_lib_24734_aux.backward adj hsymm hloop htr⟩
