import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169113 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1537158306928263167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
