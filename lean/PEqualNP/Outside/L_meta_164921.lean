import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164921 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170082422207283 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [4, 1]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
