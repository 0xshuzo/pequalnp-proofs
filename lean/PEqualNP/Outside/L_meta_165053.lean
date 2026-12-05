import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165053_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [8, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165053_aux

theorem PEqualNP.Outside.L_meta_165053 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442465654921546956 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165053_aux.witness, PEqualNP.Outside.L_meta_165053_aux.basis, by decide, ?_⟩
  decide +kernel
