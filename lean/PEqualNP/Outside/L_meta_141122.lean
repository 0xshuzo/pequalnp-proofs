import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141122 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4042301600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
