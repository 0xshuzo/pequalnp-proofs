import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154869 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422553765625859850 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
