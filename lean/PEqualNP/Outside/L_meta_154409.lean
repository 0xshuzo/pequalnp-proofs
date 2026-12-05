import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_154409 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072101077024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5)) :=
  ⟨{ gates := [⟨.not, [1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 5]⟩],
     output := 10 },
   by intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩,
   by decide +kernel,
   by decide +kernel⟩
