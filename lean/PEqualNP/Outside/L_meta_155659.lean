import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_155659 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374836016105162752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6)) :=
  ⟨{ gates := [⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 3]⟩],
     output := 11 },
   by intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩,
   by decide +kernel,
   by decide +kernel⟩
