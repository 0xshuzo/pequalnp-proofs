import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149398_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149398_aux

theorem PEqualNP.Outside.L_meta_149398 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1011883480209948672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149398_aux.witness, PEqualNP.Outside.L_meta_149398_aux.basis, by decide, ?_⟩
  decide +kernel
