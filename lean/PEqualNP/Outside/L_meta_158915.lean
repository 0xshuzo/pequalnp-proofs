import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_158915 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204022106673922112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7)) :=
  ⟨{ gates := [⟨.and, [0, 2]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [1, 0]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [8, 11]⟩],
     output := 12 },
   by intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩,
   by decide +kernel,
   by decide +kernel⟩
