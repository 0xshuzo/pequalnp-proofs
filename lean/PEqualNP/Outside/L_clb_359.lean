import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_359 : (
  ((Finset.univ : Finset (Finset (Fin 6))).filter (fun S =>
      S.card = 4 ∧ ({0, 1} : Finset (Fin 6)) ⊆ S ∧ ∃ e ∈ ({{2, 4}, {2, 5}, {3, 4}, {3, 5}} : Finset (Finset (Fin 6))), e ⊆ S)).card = 4
  ∧ ∀ S : Finset (Fin 6), S.card = 4 → ({0, 1} : Finset (Fin 6)) ⊆ S →
      (({{2, 4}, {2, 5}, {3, 4}, {3, 5}} : Finset (Finset (Fin 6))).filter (fun e => e ⊆ S)).card ≤ 1
  ) := by
  decide
