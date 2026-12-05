import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166932_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166932_aux

theorem PEqualNP.Outside.L_meta_166932 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18384537152372504354 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166932_aux.witness, PEqualNP.Outside.L_meta_166932_aux.basis, by decide, ?_⟩
  decide +kernel
