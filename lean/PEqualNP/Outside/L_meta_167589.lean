import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_167589 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16544214027276 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7)) :=
  ⟨{ gates := [⟨.or, [5, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 6]⟩],
     output := 12 },
   by intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩,
   by decide +kernel,
   by decide +kernel⟩
