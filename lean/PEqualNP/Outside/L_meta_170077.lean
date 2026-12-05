import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_170077 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527330842593656826 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7)) :=
  ⟨{ gates := [⟨.and, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [11, 0]⟩],
     output := 12 },
   by intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩,
   by decide +kernel,
   by decide +kernel⟩
