import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_153068 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229719139968938224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6)) :=
  ⟨{ gates := [⟨.and, [0, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 2]⟩],
     output := 11 },
   by intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩,
   by decide +kernel,
   by decide +kernel⟩
