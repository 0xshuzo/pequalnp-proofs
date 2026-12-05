import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150874 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422724142689157120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.and, [4, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [7, 12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
