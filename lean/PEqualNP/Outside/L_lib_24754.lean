import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24754

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_lib_24754

theorem PEqualNP.Outside.L_lib_24754 : (
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool), 0 < n →
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ x y z, adj x y = false → adj y z = false → adj x z = false) →
    ((∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v) ↔
     ∃ r : Fin k → Fin n, ∀ v, ∃ i, adj v (r i) = false)
  ) := by
  intro n k adj hn hsym _ htrans
  classical
  constructor
  ·
    rintro ⟨c, hc⟩
    refine ⟨fun i => if h : ∃ w, c w = i then h.choose else ⟨0, hn⟩, fun v => ⟨c v, ?_⟩⟩
    have h : ∃ w, c w = c v := ⟨v, rfl⟩
    show adj v (if h : ∃ w, c w = c v then h.choose else ⟨0, hn⟩) = false
    rw [dite_eq_left_of_eq_true (eq_true h)]
    by_contra hadj
    have hadj' : adj v h.choose = true := by simpa using hadj
    exact hc v h.choose hadj' h.choose_spec.symm
  ·
    rintro ⟨r, hr⟩
    refine ⟨fun v => (hr v).choose, fun u v huv hcuv => ?_⟩
    have hu : adj u (r (hr u).choose) = false := (hr u).choose_spec
    have hv : adj v (r (hr v).choose) = false := (hr v).choose_spec
    simp only at hcuv
    rw [hcuv] at hu
    have hv' : adj (r (hr v).choose) v = false := by rw [hsym]; exact hv
    have := htrans u _ v hu hv'
    rw [this] at huv
    exact Bool.false_ne_true huv
