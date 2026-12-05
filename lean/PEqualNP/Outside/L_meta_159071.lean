import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159071_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.or, [10, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159071_aux

theorem PEqualNP.Outside.L_meta_159071 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11565525179023032287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159071_aux.witness, PEqualNP.Outside.L_meta_159071_aux.basis, by decide, ?_⟩
  decide +kernel
