import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159595_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159595_aux

theorem PEqualNP.Outside.L_meta_159595 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608419858368380992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159595_aux.witness, PEqualNP.Outside.L_meta_159595_aux.basis, by decide, ?_⟩
  decide +kernel
