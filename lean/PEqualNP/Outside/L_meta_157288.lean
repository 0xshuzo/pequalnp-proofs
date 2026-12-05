import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157288 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (822018303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
