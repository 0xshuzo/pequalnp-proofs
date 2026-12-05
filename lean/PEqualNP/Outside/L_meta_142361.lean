import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142361_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142361_aux

theorem PEqualNP.Outside.L_meta_142361 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (584115552256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142361_aux.witness, PEqualNP.Outside.L_meta_142361_aux.basis, by decide, ?_⟩
  decide +kernel
