import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163521 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15024237058824654848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [0]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [2, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
