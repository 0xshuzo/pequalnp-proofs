import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166640 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835269165004410880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 2]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
