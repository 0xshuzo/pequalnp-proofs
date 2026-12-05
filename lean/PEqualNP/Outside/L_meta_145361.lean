import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145361 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148826386708890885 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.and, [4, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
