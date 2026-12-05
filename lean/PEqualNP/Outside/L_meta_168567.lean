import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168567 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229857997163156821 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
