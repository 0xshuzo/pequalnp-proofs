import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141996_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141996_aux

theorem PEqualNP.Outside.L_meta_141996 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151729484121726815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141996_aux.witness, PEqualNP.Outside.L_meta_141996_aux.basis, by decide, ?_⟩
  decide +kernel
