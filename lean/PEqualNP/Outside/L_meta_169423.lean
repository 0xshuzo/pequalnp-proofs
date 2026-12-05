import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169423 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8102240645101449216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 4]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
