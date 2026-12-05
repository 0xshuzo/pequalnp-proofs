import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159143_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159143_aux

theorem PEqualNP.Outside.L_meta_159143 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16557115703295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159143_aux.witness, PEqualNP.Outside.L_meta_159143_aux.basis, by decide, ?_⟩
  decide +kernel
