import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158401_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158401_aux

theorem PEqualNP.Outside.L_meta_158401 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (52982716571680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158401_aux.witness, PEqualNP.Outside.L_meta_158401_aux.basis, by decide, ?_⟩
  decide +kernel
