import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159476_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159476_aux

theorem PEqualNP.Outside.L_meta_159476 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073708498927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159476_aux.witness, PEqualNP.Outside.L_meta_159476_aux.basis, by decide, ?_⟩
  decide +kernel
