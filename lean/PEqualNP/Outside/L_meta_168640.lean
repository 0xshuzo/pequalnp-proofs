import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168640_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [8, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168640_aux

theorem PEqualNP.Outside.L_meta_168640 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982377879770812416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168640_aux.witness, PEqualNP.Outside.L_meta_168640_aux.basis, by decide, ?_⟩
  decide +kernel
