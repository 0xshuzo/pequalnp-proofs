import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168506_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168506_aux

theorem PEqualNP.Outside.L_meta_168506 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521883202726570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168506_aux.witness, PEqualNP.Outside.L_meta_168506_aux.basis, by decide, ?_⟩
  decide +kernel
