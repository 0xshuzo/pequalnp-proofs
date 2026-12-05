import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149662 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441865175543491242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [0, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
