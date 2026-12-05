import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158352_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158352_aux

theorem PEqualNP.Outside.L_meta_158352 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297228900232069120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158352_aux.witness, PEqualNP.Outside.L_meta_158352_aux.basis, by decide, ?_⟩
  decide +kernel
