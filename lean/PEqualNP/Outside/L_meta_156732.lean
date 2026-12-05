import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_156732 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374873400937720320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8)) :=
  ⟨{ gates := [⟨.not, [5]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [12, 8]⟩],
     output := 13 },
   by intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩,
   by decide +kernel,
   by decide +kernel⟩
