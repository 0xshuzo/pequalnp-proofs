import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_165440 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530246663417770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5)) :=
  ⟨{ gates := [⟨.or, [5, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 0]⟩],
     output := 10 },
   by intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩,
   by decide +kernel,
   by decide +kernel⟩
