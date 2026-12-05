import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142194_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142194_aux

theorem PEqualNP.Outside.L_meta_142194 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (66991044457136128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142194_aux.witness, PEqualNP.Outside.L_meta_142194_aux.basis, by decide, ?_⟩
  decide +kernel
