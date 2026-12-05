import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159090_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159090_aux

theorem PEqualNP.Outside.L_meta_159090 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72057370716405708 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159090_aux.witness, PEqualNP.Outside.L_meta_159090_aux.basis, by decide, ?_⟩
  decide +kernel
