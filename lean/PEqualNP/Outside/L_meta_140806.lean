import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140806_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [8, 6]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140806_aux

theorem PEqualNP.Outside.L_meta_140806 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709547008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140806_aux.witness, PEqualNP.Outside.L_meta_140806_aux.basis, by decide, ?_⟩
  decide +kernel
