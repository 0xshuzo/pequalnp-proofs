import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159452_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159452_aux

theorem PEqualNP.Outside.L_meta_159452 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348810446943027 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159452_aux.witness, PEqualNP.Outside.L_meta_159452_aux.basis, by decide, ?_⟩
  decide +kernel
