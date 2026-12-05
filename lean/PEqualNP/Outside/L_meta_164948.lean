import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_164948 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157106322606850047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6)) :=
  ⟨{ gates := [⟨.not, [1]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [10, 2]⟩],
     output := 11 },
   by intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩,
   by decide +kernel,
   by decide +kernel⟩
