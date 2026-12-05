import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147570 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838394858963241096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
