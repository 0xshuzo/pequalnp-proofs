import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157181 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518895732466210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [11, 7]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
