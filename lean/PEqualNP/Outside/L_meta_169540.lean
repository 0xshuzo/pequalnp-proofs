import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169540_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169540_aux

theorem PEqualNP.Outside.L_meta_169540 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611474908720935152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169540_aux.witness, PEqualNP.Outside.L_meta_169540_aux.basis, by decide, ?_⟩
  decide +kernel
