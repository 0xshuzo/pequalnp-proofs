import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140263_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140263_aux

theorem PEqualNP.Outside.L_meta_140263 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12614493563184458764 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_140263_aux.witness, PEqualNP.Outside.L_meta_140263_aux.basis, by decide, ?_⟩
  decide +kernel
