import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161404_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [11, 6]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161404_aux

theorem PEqualNP.Outside.L_meta_161404 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259400838168707071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_161404_aux.witness, PEqualNP.Outside.L_meta_161404_aux.basis, by decide, ?_⟩
  decide +kernel
