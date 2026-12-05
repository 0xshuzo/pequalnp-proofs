import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142578 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1296775004922253823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
