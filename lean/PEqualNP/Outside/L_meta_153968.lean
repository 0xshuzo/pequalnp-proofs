import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153968

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.or, [5, 4]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_153968

open PEqualNP.Outside.L_meta_153968 in
theorem PEqualNP.Outside.L_meta_153968 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859418252083 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
