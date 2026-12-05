import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169339_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 3]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169339_aux

theorem PEqualNP.Outside.L_meta_169339 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124988953272540416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169339_aux.witness, PEqualNP.Outside.L_meta_169339_aux.basis, by decide, ?_⟩
  decide +kernel
