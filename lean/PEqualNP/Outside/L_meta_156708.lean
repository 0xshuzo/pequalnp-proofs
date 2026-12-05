import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156708 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18142807178179261184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [11, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
