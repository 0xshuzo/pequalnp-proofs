import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140299_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140299_aux

theorem PEqualNP.Outside.L_meta_140299 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446620446023454607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140299_aux.witness, PEqualNP.Outside.L_meta_140299_aux.basis, by decide, ?_⟩
  decide +kernel
