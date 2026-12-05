import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164534_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164534_aux

theorem PEqualNP.Outside.L_meta_164534 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462598732844815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_164534_aux.witness, PEqualNP.Outside.L_meta_164534_aux.basis, by decide, ?_⟩
  decide +kernel
