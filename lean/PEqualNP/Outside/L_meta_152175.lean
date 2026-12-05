import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152175_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152175_aux

theorem PEqualNP.Outside.L_meta_152175 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107604377211699280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_152175_aux.witness, PEqualNP.Outside.L_meta_152175_aux.basis, by decide, ?_⟩
  decide +kernel
