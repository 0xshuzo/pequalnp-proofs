import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171325 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835269164740165696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
