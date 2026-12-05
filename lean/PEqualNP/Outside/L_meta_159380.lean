import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159380_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159380_aux

theorem PEqualNP.Outside.L_meta_159380 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2449995581221773312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159380_aux.witness, PEqualNP.Outside.L_meta_159380_aux.basis, by decide, ?_⟩
  decide +kernel
