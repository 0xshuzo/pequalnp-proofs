import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_151568 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725308997431279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5)) :=
  ⟨{ gates := [⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [9, 4]⟩],
     output := 10 },
   by intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩,
   by decide +kernel,
   by decide +kernel⟩
