import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139431_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139431_aux

theorem PEqualNP.Outside.L_meta_139431 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428941610357145792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139431_aux.witness, PEqualNP.Outside.L_meta_139431_aux.basis, by decide, ?_⟩
  decide +kernel
