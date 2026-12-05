import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142402_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [8, 7]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142402_aux

theorem PEqualNP.Outside.L_meta_142402 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14956401104090288015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142402_aux.witness, PEqualNP.Outside.L_meta_142402_aux.basis, by decide, ?_⟩
  decide +kernel
