import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_152056 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422724731082899456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8)) :=
  ⟨{ gates := [⟨.and, [5, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [8, 12]⟩],
     output := 13 },
   by intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩,
   by decide +kernel,
   by decide +kernel⟩
