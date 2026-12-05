import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169126 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738254668488559744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [1, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
