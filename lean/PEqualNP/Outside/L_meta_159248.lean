import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159248_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159248_aux

theorem PEqualNP.Outside.L_meta_159248 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443353124014978035 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159248_aux.witness, PEqualNP.Outside.L_meta_159248_aux.basis, by decide, ?_⟩
  decide +kernel
