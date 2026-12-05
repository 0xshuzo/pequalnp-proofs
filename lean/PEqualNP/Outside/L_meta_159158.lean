import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159158_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 2]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159158_aux

theorem PEqualNP.Outside.L_meta_159158 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16186078351782346880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159158_aux.witness, PEqualNP.Outside.L_meta_159158_aux.basis, by decide, ?_⟩
  decide +kernel
