import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165071_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [12, 1]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165071_aux

theorem PEqualNP.Outside.L_meta_165071 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437136395077156863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_165071_aux.witness, PEqualNP.Outside.L_meta_165071_aux.basis, by decide, ?_⟩
  decide +kernel
