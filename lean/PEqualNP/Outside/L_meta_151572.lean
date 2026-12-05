import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151572 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868068832420101372 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
