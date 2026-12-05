import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_153005 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4575657218178809855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7)) :=
  ⟨{ gates := [⟨.or, [3, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [1]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩],
     output := 12 },
   by intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩,
   by decide +kernel,
   by decide +kernel⟩
