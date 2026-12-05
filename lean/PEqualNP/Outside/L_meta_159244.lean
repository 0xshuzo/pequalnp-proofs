import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159244_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159244_aux

theorem PEqualNP.Outside.L_meta_159244 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (64424509452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159244_aux.witness, PEqualNP.Outside.L_meta_159244_aux.basis, by decide, ?_⟩
  decide +kernel
