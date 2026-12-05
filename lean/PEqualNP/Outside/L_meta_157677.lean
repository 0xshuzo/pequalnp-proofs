import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157677_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157677_aux

theorem PEqualNP.Outside.L_meta_157677 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8319261163623019507 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_157677_aux.witness, PEqualNP.Outside.L_meta_157677_aux.basis, by decide, ?_⟩
  decide +kernel
