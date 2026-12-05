import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171083_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 10]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171083_aux

theorem PEqualNP.Outside.L_meta_171083 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17506304165909029602 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_171083_aux.witness, PEqualNP.Outside.L_meta_171083_aux.basis, by decide, ?_⟩
  decide +kernel
