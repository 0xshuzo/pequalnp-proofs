import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146065 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (17361654727019658492 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨⟨[⟨.and, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 2]⟩], 9⟩, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

