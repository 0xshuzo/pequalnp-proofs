import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159487_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.or, [11, 8]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159487_aux

theorem PEqualNP.Outside.L_meta_159487 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13455277667993190399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159487_aux.witness, PEqualNP.Outside.L_meta_159487_aux.basis, by decide, ?_⟩
  decide +kernel
