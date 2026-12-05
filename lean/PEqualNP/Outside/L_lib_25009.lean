import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25009 : (∀ (n : ℕ) (adj H : Fin n → Fin n → Bool) (v k0 : Fin n) (col : Fin n → Fin 3),
  (∀ u w, adj u w = adj w u) → (∀ u, adj u u = false) →
  (∀ u w, H u w = H w u) → (∀ u, H u u = false) → (∀ u w, adj u w = true → H u w = true) →
  (∀ x y, x ≠ y → H v x = true → H v y = true → H x y = true) →
  (∀ a b c, H a b = true → H b c = true → adj a c = true → adj a b = false → adj b c = false → False) →
  (∀ u w, u ≠ v → w ≠ v → adj u w = true → col u ≠ col w) →
  (∀ u w, u ≠ v → w ≠ v → H u w = true → adj u w = false → col u = col w) →
  H v k0 = true → adj v k0 = false →
  let col' : Fin n → Fin 3 := fun u => if u = v then col k0 else col u
  (∀ u w, adj u w = true → col' u ≠ col' w) ∧ (∀ u w, H u w = true → adj u w = false → col' u = col' w)) := by
  intro n adj H v k0 col hs hirr Hs Hirr hsub hclq hrow hproper heq hHk hak col'
  have hk : k0 ≠ v := by
    intro h
    rw [h, Hirr] at hHk
    exact Bool.false_ne_true hHk

  have hnb : ∀ a, adj v a = true → col a ≠ col k0 := by
    intro a ha
    have hav : a ≠ v := by
      intro h
      rw [h, hirr] at ha
      exact Bool.false_ne_true ha
    have hak0 : a ≠ k0 := by
      intro h
      rw [h, hak] at ha
      exact Bool.false_ne_true ha
    have Hak : H a k0 = true := hclq a k0 hak0 (hsub _ _ ha) hHk
    have : adj a k0 = true := by
      by_contra hc
      rw [Bool.not_eq_true] at hc
      exact hrow a k0 v Hak (by rw [Hs]; exact hHk) (by rw [hs]; exact ha) hc (by rw [hs]; exact hak)
    exact hproper a k0 hav hk this

  have hmiss : ∀ w, w ≠ v → H v w = true → adj v w = false → col w = col k0 := by
    intro w hwv Hvw hvw
    by_cases hwk : w = k0
    · rw [hwk]
    have Hwk : H w k0 = true := hclq w k0 hwk Hvw hHk
    have : adj w k0 = false := by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      exact hrow w v k0 (by rw [Hs]; exact Hvw) hHk hc (by rw [hs]; exact hvw) hak
    exact heq w k0 hwv hk Hwk this
  constructor
  · intro u w huw
    by_cases hu : u = v
    · by_cases hw : w = v
      · rw [hu, hw, hirr] at huw
        exact absurd huw Bool.false_ne_true
      simp only [col', if_pos hu, if_neg hw]
      exact (hnb w (by rw [← hu]; exact huw)).symm
    by_cases hw : w = v
    · simp only [col', if_neg hu, if_pos hw]
      exact hnb u (by rw [hs, ← hw]; exact huw)
    simp only [col', if_neg hu, if_neg hw]
    exact hproper u w hu hw huw
  · intro u w Huw huw
    by_cases hu : u = v
    · by_cases hw : w = v
      · simp only [col', if_pos hu, if_pos hw]
      simp only [col', if_pos hu, if_neg hw]
      exact (hmiss w hw (by rw [← hu]; exact Huw) (by rw [← hu]; exact huw)).symm
    by_cases hw : w = v
    · simp only [col', if_neg hu, if_pos hw]
      exact hmiss u hu (by rw [Hs, ← hw]; exact Huw) (by rw [hs, ← hw]; exact huw)
    simp only [col', if_neg hu, if_neg hw]
    exact heq u w hu hw Huw huw
