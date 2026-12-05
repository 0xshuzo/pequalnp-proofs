import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_155705 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12966905611407307763 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5)) :=
  ⟨{ gates := [⟨.not, [3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 8]⟩],
     output := 10 },
   by intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩,
   by decide +kernel,
   by decide +kernel⟩
