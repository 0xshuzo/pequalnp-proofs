import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159179_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159179_aux

theorem PEqualNP.Outside.L_meta_159179 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72339069300965376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159179_aux.witness, PEqualNP.Outside.L_meta_159179_aux.basis, by decide, ?_⟩
  decide +kernel
