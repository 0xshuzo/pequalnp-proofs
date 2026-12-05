import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158983_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [12, 0]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158983_aux

theorem PEqualNP.Outside.L_meta_158983 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11822679169040554 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158983_aux.witness, PEqualNP.Outside.L_meta_158983_aux.basis, by decide, ?_⟩
  decide +kernel
