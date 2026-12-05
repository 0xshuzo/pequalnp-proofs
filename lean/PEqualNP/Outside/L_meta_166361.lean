import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_166361 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4279238495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6)) :=
  ⟨{ gates := [⟨.or, [4, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 10]⟩],
     output := 11 },
   by intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩,
   by decide +kernel,
   by decide +kernel⟩
