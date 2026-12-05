import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144687 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427378598743323443 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
