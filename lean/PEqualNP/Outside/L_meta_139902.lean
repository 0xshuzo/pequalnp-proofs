import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139902_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [7, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139902_aux

theorem PEqualNP.Outside.L_meta_139902 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080880403494997760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139902_aux.witness, PEqualNP.Outside.L_meta_139902_aux.basis, by decide, ?_⟩
  decide +kernel
