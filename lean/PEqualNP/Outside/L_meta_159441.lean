import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159441_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159441_aux

theorem PEqualNP.Outside.L_meta_159441 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427654227009696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159441_aux.witness, PEqualNP.Outside.L_meta_159441_aux.basis, by decide, ?_⟩
  decide +kernel
