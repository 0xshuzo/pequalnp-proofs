import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140168_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [8, 1]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140168_aux

theorem PEqualNP.Outside.L_meta_140168 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756264943834155208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140168_aux.witness, PEqualNP.Outside.L_meta_140168_aux.basis, by decide, ?_⟩
  decide +kernel
