import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166462_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [9, 3]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166462_aux

theorem PEqualNP.Outside.L_meta_166462 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124983458432348160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_166462_aux.witness, PEqualNP.Outside.L_meta_166462_aux.basis, by decide, ?_⟩
  decide +kernel
