import Mathlib

namespace PEqualNP.Outside.L_lib_25358_aux

def col (n u v : ℕ) (side : ℕ → Bool) (x : ℕ) : Fin 3 :=
  if x = n then 0 else if x = n + 1 then 1 else if x = u ∨ x = v then 2 else if side x = side u then 0 else 1

theorem four (x y z w : Fin 3) : x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w → False := by
  intro h1 h2 h3 h4 h5 h6
  have key : ∀ x y z w : Fin 3, ¬ (x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) := by decide
  exact key x y z w ⟨h1, h2, h3, h4, h5, h6⟩

theorem bool3 : ∀ x y z : Bool, x ≠ y → (if x = z then (0 : Fin 3) else 1) ≠ (if y = z then 0 else 1) := by
  decide

theorem two_ne : ∀ x z : Bool, (2 : Fin 3) ≠ (if x = z then 0 else 1) := by
  decide

theorem cls (n u v : ℕ) (side : ℕ → Bool) (hu : u < n) (hv : v < n) (x : ℕ) (hx : x < n + 2) :
    (x = n ∧ col n u v side x = 0) ∨ (x = n + 1 ∧ col n u v side x = 1) ∨
    ((x = u ∨ x = v) ∧ x < n ∧ col n u v side x = 2) ∨
    (x < n ∧ x ≠ u ∧ x ≠ v ∧ col n u v side x = (if side x = side u then 0 else 1)) := by
  by_cases h1 : x = n
  · left
    exact ⟨h1, by unfold col; rw [if_pos h1]⟩
  · by_cases h2 : x = n + 1
    · right; left
      exact ⟨h2, by unfold col; rw [if_neg h1, if_pos h2]⟩
    · by_cases h3 : x = u ∨ x = v
      · right; right; left
        refine ⟨h3, by omega, ?_⟩
        unfold col; rw [if_neg h1, if_neg h2, if_pos h3]
      · right; right; right
        refine ⟨by omega, fun h => h3 (Or.inl h), fun h => h3 (Or.inr h), ?_⟩
        unfold col; rw [if_neg h1, if_neg h2, if_neg h3]

end PEqualNP.Outside.L_lib_25358_aux

theorem PEqualNP.Outside.L_lib_25358 :
∀ (n : ℕ) (adj : ℕ → ℕ → Bool) (side : ℕ → Bool) (u v : ℕ), u < n → v < n →
  (∀ a b, adj a b = adj b a) → (∀ a, adj a a = false) →
  (∀ a b, a < n → b < n → adj a b = true → side a ≠ side b) → side u ≠ side v →
  adj n (n + 1) = true →
  (∀ a, a < n → (adj n a = true ↔ (a = u ∨ a = v))) →
  (∀ a, a < n → (adj (n + 1) a = true ↔ (a = u ∨ a = v))) →
  ((∃ c : ℕ → Fin 3, ∀ a b, a < n + 2 → b < n + 2 → adj a b = true → c a ≠ c b) ↔ adj u v = false) := by
  intro n adj side u v hu hv hsym hirr hbip hsuv hnn hn hn1
  constructor
  · rintro ⟨c, hc⟩
    cases huv : adj u v
    · rfl
    · exfalso
      have hun : adj u n = true := by rw [hsym]; exact (hn u hu).2 (Or.inl rfl)
      have hvn : adj v n = true := by rw [hsym]; exact (hn v hv).2 (Or.inr rfl)
      have hun1 : adj u (n + 1) = true := by rw [hsym]; exact (hn1 u hu).2 (Or.inl rfl)
      have hvn1 : adj v (n + 1) = true := by rw [hsym]; exact (hn1 v hv).2 (Or.inr rfl)
      exact PEqualNP.Outside.L_lib_25358_aux.four (c u) (c v) (c n) (c (n + 1))
        (hc u v (by omega) (by omega) huv) (hc u n (by omega) (by omega) hun)
        (hc u (n + 1) (by omega) (by omega) hun1) (hc v n (by omega) (by omega) hvn)
        (hc v (n + 1) (by omega) (by omega) hvn1) (hc n (n + 1) (by omega) (by omega) hnn)
  · intro huv
    refine ⟨PEqualNP.Outside.L_lib_25358_aux.col n u v side, ?_⟩
    intro a b ha hb hab
    have hba : adj b a = true := by rw [hsym]; exact hab
    rcases PEqualNP.Outside.L_lib_25358_aux.cls n u v side hu hv a ha with
      ⟨a1, ca⟩ | ⟨a1, ca⟩ | ⟨a1, a2, ca⟩ | ⟨a1, a2, a3, ca⟩ <;>
    rcases PEqualNP.Outside.L_lib_25358_aux.cls n u v side hu hv b hb with
      ⟨b1, cb⟩ | ⟨b1, cb⟩ | ⟨b1, b2, cb⟩ | ⟨b1, b2, b3, cb⟩ <;>
    rw [ca, cb]
    · subst a1; subst b1; rw [hirr] at hab; exact absurd hab (by decide)
    · decide
    · decide
    · exfalso; subst a1
      rcases (hn b b1).1 hab with h | h
      · exact b2 h
      · exact b3 h
    · decide
    · subst a1; subst b1; rw [hirr] at hab; exact absurd hab (by decide)
    · decide
    · exfalso; subst a1
      rcases (hn1 b b1).1 hab with h | h
      · exact b2 h
      · exact b3 h
    · decide
    · decide
    · exfalso
      rcases a1 with h1 | h1 <;> rcases b1 with h2 | h2 <;> subst h1 <;> subst h2
      · rw [hirr] at hab; exact absurd hab (by decide)
      · rw [huv] at hab; exact absurd hab (by decide)
      · rw [hsym, huv] at hab; exact absurd hab (by decide)
      · rw [hirr] at hab; exact absurd hab (by decide)
    · exact PEqualNP.Outside.L_lib_25358_aux.two_ne _ _
    · exfalso; subst b1
      rcases (hn a a1).1 hba with h | h
      · exact a2 h
      · exact a3 h
    · exfalso; subst b1
      rcases (hn1 a a1).1 hba with h | h
      · exact a2 h
      · exact a3 h
    · exact fun h => PEqualNP.Outside.L_lib_25358_aux.two_ne _ _ h.symm
    · exact PEqualNP.Outside.L_lib_25358_aux.bool3 _ _ _ (hbip a b a1 b1 hab)
