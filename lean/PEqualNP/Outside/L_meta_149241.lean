import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149241_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149241_aux

theorem PEqualNP.Outside.L_meta_149241 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446686903394290688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149241_aux.witness, PEqualNP.Outside.L_meta_149241_aux.basis, by decide, ?_⟩
  decide +kernel
