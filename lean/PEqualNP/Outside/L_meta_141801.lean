import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141801_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [8, 1]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141801_aux

theorem PEqualNP.Outside.L_meta_141801 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462593578880204 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141801_aux.witness, PEqualNP.Outside.L_meta_141801_aux.basis, by decide, ?_⟩
  decide +kernel
