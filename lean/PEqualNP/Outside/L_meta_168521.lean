import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_168521 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432070338528871855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8)) :=
  ⟨{ gates := [⟨.or, [4, 0]⟩, ⟨.not, [3]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 10]⟩],
     output := 13 },
   by intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩,
   by decide +kernel,
   by decide +kernel⟩
