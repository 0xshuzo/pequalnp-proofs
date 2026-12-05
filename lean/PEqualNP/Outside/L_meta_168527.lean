import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168527_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168527_aux

theorem PEqualNP.Outside.L_meta_168527 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313184910721279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_168527_aux.witness, PEqualNP.Outside.L_meta_168527_aux.basis, by decide, ?_⟩
  decide +kernel
