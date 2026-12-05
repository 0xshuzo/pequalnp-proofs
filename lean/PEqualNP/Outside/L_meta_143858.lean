import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143858 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835282355654230016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 1]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
