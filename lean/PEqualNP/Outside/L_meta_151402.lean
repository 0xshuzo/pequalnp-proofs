import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151402 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069593541290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [2, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 5]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
