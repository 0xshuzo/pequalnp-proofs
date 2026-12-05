import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_170896 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2314885534321799408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7)) :=
  ⟨{ gates := [⟨.or, [2, 0]⟩, ⟨.not, [5]⟩, ⟨.not, [1]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 2]⟩],
     output := 12 },
   by intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩,
   by decide +kernel,
   by decide +kernel⟩
