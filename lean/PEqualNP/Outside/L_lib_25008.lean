import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25008 :
  ∀ (n : ℕ) (adj H : Fin n → Fin n → Bool) (v : Fin n),
    (∀ u w, adj u w = adj w u) → (∀ u, adj u u = false) →
    (∀ u w, H u w = H w u) → (∀ u, H u u = false) → (∀ u w, adj u w = true → H u w = true) →
    (∀ x y, x ≠ y → H v x = true → H v y = true → H x y = true) →
    (∀ a b c, H a b = true → H b c = true → adj a c = true → adj a b = false → adj b c = false → False) →
    (∀ a k, adj v a = true → H v k = true → adj v k = false → adj a k = true) ∧
    (∀ k l, H v k = true → H v l = true → adj v k = false → adj v l = false → adj k l = false) := by
  intro n adj H v hsym hirr hHsym hHirr hsub hclq hno
  constructor
  · intro a k hva hvk hvk'
    by_contra hak
    have hak' : adj a k = false := by simpa using hak
    have hak_ne : a ≠ k := by
      rintro rfl
      rw [hva] at hvk'
      exact absurd hvk' (by decide)
    have hHak : H a k = true := hclq a k hak_ne (hsub v a hva) hvk
    exact hno a k v hHak (by rw [hHsym]; exact hvk) (by rw [hsym]; exact hva) hak'
      (by rw [hsym]; exact hvk')
  · intro k l hvk hvl hvk' hvl'
    by_contra hkl
    have hkl' : adj k l = true := by simpa using hkl
    exact hno k v l (by rw [hHsym]; exact hvk) hvl hkl' (by rw [hsym]; exact hvk') hvl'
