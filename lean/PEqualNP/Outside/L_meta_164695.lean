import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164695 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818339906322363 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [6, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
