import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147522_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.and, [0, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147522_aux

theorem PEqualNP.Outside.L_meta_147522 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249967598355131050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_147522_aux.witness, PEqualNP.Outside.L_meta_147522_aux.basis, by decide, ?_⟩
  decide +kernel
