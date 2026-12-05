import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_152600 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5764695488001536160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6)) :=
  ⟨{ gates := [⟨.or, [0, 3]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 2]⟩],
     output := 11 },
   by intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩,
   by decide +kernel,
   by decide +kernel⟩
