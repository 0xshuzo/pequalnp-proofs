import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144442_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144442_aux

theorem PEqualNP.Outside.L_meta_144442 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144442_aux.witness, PEqualNP.Outside.L_meta_144442_aux.basis, by decide, ?_⟩
  decide +kernel
