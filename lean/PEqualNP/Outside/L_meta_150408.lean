import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150408 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084522862130023628 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [4, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
