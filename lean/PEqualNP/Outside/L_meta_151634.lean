import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151634 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14770906276896230655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 1]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
