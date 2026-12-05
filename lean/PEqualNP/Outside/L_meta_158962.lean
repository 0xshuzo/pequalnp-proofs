import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158962_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158962_aux

theorem PEqualNP.Outside.L_meta_158962 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (36028797031546880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158962_aux.witness, PEqualNP.Outside.L_meta_158962_aux.basis, by decide, ?_⟩
  decide +kernel
