import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24957

theorem noloop {n : ℕ} (adj : Fin n → Fin n → Bool) (hl : ∀ u, adj u u = false)
    (a b p q x : Fin n) (hab : a ≠ b) (hpq : p ≠ q)
    (h : adj x x = true ∨ (x = a ∧ x = b) ∨ (x = b ∧ x = a) ∨ (x = p ∧ x = q) ∨ (x = q ∧ x = p)) :
    False := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hl] at h; exact Bool.false_ne_true h
  · exact hab (h1.symm.trans h2)
  · exact hab (h2.symm.trans h1)
  · exact hpq (h1.symm.trans h2)
  · exact hpq (h2.symm.trans h1)

theorem key {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hs : ∀ u v, adj u v = adj v u) (hl : ∀ u, adj u u = false)
    (ht : ∀ x y z, adj x y = true → adj y z = true → adj x z = false)
    (a b p q : Fin n) (hab : a ≠ b) (hpq : p ≠ q) (g : Fin 4 → Fin n)
    (hg : ∀ x y, x ≠ y →
      (adj (g x) (g y) = true ∨ (g x = a ∧ g y = b) ∨ (g x = b ∧ g y = a) ∨ (g x = p ∧ g y = q) ∨ (g x = q ∧ g y = p))) :
    adj a p = true ∧ adj a q = true ∧ adj b p = true ∧ adj b q = true := by
  have nl := noloop adj hl a b p q
  have h01 := hg 0 1 (by decide)
  have h02 := hg 0 2 (by decide)
  have h03 := hg 0 3 (by decide)
  have h12 := hg 1 2 (by decide)
  have h13 := hg 1 3 (by decide)
  have h23 := hg 2 3 (by decide)
  generalize g 0 = v0 at *
  generalize g 1 = v1 at *
  generalize g 2 = v2 at *
  generalize g 3 = v3 at *
  clear hg
  have n01 : v0 ≠ v1 := by rintro rfl; exact nl _ hab hpq h01
  have n02 : v0 ≠ v2 := by rintro rfl; exact nl _ hab hpq h02
  have n03 : v0 ≠ v3 := by rintro rfl; exact nl _ hab hpq h03
  have n12 : v1 ≠ v2 := by rintro rfl; exact nl _ hab hpq h12
  have n13 : v1 ≠ v3 := by rintro rfl; exact nl _ hab hpq h13
  have n23 : v2 ≠ v3 := by rintro rfl; exact nl _ hab hpq h23
  have t012 : adj v0 v1 = true → adj v1 v2 = true → adj v0 v2 = true → False := by
    intro h1 h2 h3; rw [ht _ _ _ h1 h2] at h3; exact Bool.false_ne_true h3
  have t013 : adj v0 v1 = true → adj v1 v3 = true → adj v0 v3 = true → False := by
    intro h1 h2 h3; rw [ht _ _ _ h1 h2] at h3; exact Bool.false_ne_true h3
  have t023 : adj v0 v2 = true → adj v2 v3 = true → adj v0 v3 = true → False := by
    intro h1 h2 h3; rw [ht _ _ _ h1 h2] at h3; exact Bool.false_ne_true h3
  have t123 : adj v1 v2 = true → adj v2 v3 = true → adj v1 v3 = true → False := by
    intro h1 h2 h3; rw [ht _ _ _ h1 h2] at h3; exact Bool.false_ne_true h3
  clear ht nl
  rcases h01 with h01 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases h02 with h02 | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
  (try subst h) <;> (try contradiction) <;>
  rcases h12 with h12 | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
  (try subst h) <;> (try subst h') <;> (try contradiction) <;>
  (try exact (t012 h01 h12 h02).elim) <;>
  rcases h03 with h03 | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
  (try subst h) <;> (try subst h') <;> (try contradiction) <;>
  rcases h13 with h13 | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
  (try subst h) <;> (try subst h') <;> (try contradiction) <;>
  (try exact (t013 h01 h13 h03).elim) <;>
  rcases h23 with h23 | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
  (try subst h) <;> (try subst h') <;> (try contradiction) <;>
  (try exact (t023 h02 h23 h03).elim) <;> (try exact (t123 h12 h23 h13).elim) <;>
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | assumption | rwa [hs]

end PEqualNP.Outside.L_lib_24957

theorem PEqualNP.Outside.L_lib_24957 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (∀ x y z, adj x y = true → adj y z = true → adj x z = false) →
  ∀ a b d e f : Fin n, a ≠ b → d ≠ e → e ≠ f →
    (∃ g : Fin 4 → Fin n, ∀ x y, x ≠ y →
      (adj (g x) (g y) = true ∨ (g x = a ∧ g y = b) ∨ (g x = b ∧ g y = a) ∨ (g x = d ∧ g y = e) ∨ (g x = e ∧ g y = d))) →
    (∃ g : Fin 4 → Fin n, ∀ x y, x ≠ y →
      (adj (g x) (g y) = true ∨ (g x = a ∧ g y = b) ∨ (g x = b ∧ g y = a) ∨ (g x = e ∧ g y = f) ∨ (g x = f ∧ g y = e))) →
    adj d f = false ∧ ¬ (d = a ∧ f = b) ∧ ¬ (d = b ∧ f = a)) := by
  intro n adj hs hl ht a b d e f hab hde hef ⟨g1, hg1⟩ ⟨g2, hg2⟩
  obtain ⟨had, -, hbd, -⟩ := PEqualNP.Outside.L_lib_24957.key adj hs hl ht a b d e hab hde g1 hg1
  obtain ⟨-, haf, -, -⟩ := PEqualNP.Outside.L_lib_24957.key adj hs hl ht a b e f hab hef g2 hg2
  refine ⟨?_, ?_, ?_⟩
  · exact ht d a f (by rw [hs]; exact had) haf
  · rintro ⟨rfl, -⟩
    rw [hl] at had
    exact Bool.false_ne_true had
  · rintro ⟨rfl, -⟩
    rw [hl] at hbd
    exact Bool.false_ne_true hbd
