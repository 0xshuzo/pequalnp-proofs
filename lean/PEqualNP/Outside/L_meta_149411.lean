import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149411_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149411_aux

theorem PEqualNP.Outside.L_meta_149411 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838254676098326688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149411_aux.witness, PEqualNP.Outside.L_meta_149411_aux.basis, by decide, ?_⟩
  decide +kernel
