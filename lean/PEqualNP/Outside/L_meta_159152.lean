import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159152_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159152_aux

theorem PEqualNP.Outside.L_meta_159152 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93458488385280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159152_aux.witness, PEqualNP.Outside.L_meta_159152_aux.basis, by decide, ?_⟩
  decide +kernel
