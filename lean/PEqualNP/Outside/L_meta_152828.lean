import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152828 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744071830474751 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
