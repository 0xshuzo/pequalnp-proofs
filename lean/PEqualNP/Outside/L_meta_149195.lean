import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149195_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149195_aux

theorem PEqualNP.Outside.L_meta_149195 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073457430776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149195_aux.witness, PEqualNP.Outside.L_meta_149195_aux.basis, by decide, ?_⟩
  decide +kernel
