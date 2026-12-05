import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159104_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 4]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159104_aux

theorem PEqualNP.Outside.L_meta_159104 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446532142843264895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159104_aux.witness, PEqualNP.Outside.L_meta_159104_aux.basis, by decide, ?_⟩
  decide +kernel
