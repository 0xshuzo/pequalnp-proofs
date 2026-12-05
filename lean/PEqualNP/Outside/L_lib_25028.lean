import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25028 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin 3) (k : ℕ) (f : ℕ → Fin n),
  (∀ u v, adj u v = true → c u ≠ c v) →
  (∀ i, i < k → ∃ a b, adj a b = true ∧ adj a (f i) = true ∧ adj b (f i) = true ∧
      adj a (f (i + 1)) = true ∧ adj b (f (i + 1)) = true) →
  c (f 0) = c (f k)) := by
  intro n adj c k f hcol hdiam
  have hv : ∀ x y : Fin n, adj x y = true → (c x).val ≠ (c y).val :=
    fun x y hxy h => hcol x y hxy (Fin.val_inj.mp h)
  have key : ∀ i, i < k → c (f i) = c (f (i + 1)) := by
    intro i hi
    obtain ⟨a, b, hab, hai, hbi, hai1, hbi1⟩ := hdiam i hi
    have h1 := hv a b hab
    have h2 := hv a (f i) hai
    have h3 := hv b (f i) hbi
    have h4 := hv a (f (i + 1)) hai1
    have h5 := hv b (f (i + 1)) hbi1
    have ha : (c a).val < 3 := (c a).isLt
    have hb : (c b).val < 3 := (c b).isLt
    have hi0 : (c (f i)).val < 3 := (c (f i)).isLt
    have hi1 : (c (f (i + 1))).val < 3 := (c (f (i + 1))).isLt
    exact Fin.val_inj.mp (by omega)
  have chain : ∀ j, j ≤ k → c (f 0) = c (f j) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [ih (by omega), key j (by omega)]
  exact chain k le_rfl
