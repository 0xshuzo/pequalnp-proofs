import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154145 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (31790110981812464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 2]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
