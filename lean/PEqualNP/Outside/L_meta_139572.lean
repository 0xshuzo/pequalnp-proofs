import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139572_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139572_aux

theorem PEqualNP.Outside.L_meta_139572 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787214578665410815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139572_aux.witness, PEqualNP.Outside.L_meta_139572_aux.basis, by decide, ?_⟩
  decide +kernel
