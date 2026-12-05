import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164827_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164827_aux

theorem PEqualNP.Outside.L_meta_164827 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424225044764819215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_164827_aux.witness, PEqualNP.Outside.L_meta_164827_aux.basis, by decide, ?_⟩
  decide +kernel
