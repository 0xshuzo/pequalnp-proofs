import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_171040 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395255531732736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8)) :=
  ⟨{ gates := [⟨.or, [5, 4]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [12, 7]⟩],
     output := 13 },
   by intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩,
   by decide +kernel,
   by decide +kernel⟩
