import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159336_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159336_aux

theorem PEqualNP.Outside.L_meta_159336 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872228115089678175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159336_aux.witness, PEqualNP.Outside.L_meta_159336_aux.basis, by decide, ?_⟩
  decide +kernel
