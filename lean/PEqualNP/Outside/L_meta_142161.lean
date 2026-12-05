import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142161 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835058059308695552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [9, 3]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
