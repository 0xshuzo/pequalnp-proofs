import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165465_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [9, 5]⟩], 10⟩

end PEqualNP.Outside.L_meta_165465_aux

theorem PEqualNP.Outside.L_meta_165465 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414619136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_165465_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_165465_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
