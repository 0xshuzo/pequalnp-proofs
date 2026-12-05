import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166009 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15914595186656411648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 4]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
