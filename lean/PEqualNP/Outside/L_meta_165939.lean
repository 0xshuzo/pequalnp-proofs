import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165939_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165939_aux

theorem PEqualNP.Outside.L_meta_165939 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444492235241160704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165939_aux.witness, PEqualNP.Outside.L_meta_165939_aux.basis, by decide, ?_⟩
  decide +kernel
