import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169905_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169905_aux

theorem PEqualNP.Outside.L_meta_169905 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681743455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_169905_aux.witness, PEqualNP.Outside.L_meta_169905_aux.basis, by decide, ?_⟩
  decide +kernel
