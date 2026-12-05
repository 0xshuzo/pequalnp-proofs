import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169271 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289301308216109802 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 5]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
