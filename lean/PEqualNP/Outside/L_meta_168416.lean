import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168416_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168416_aux

theorem PEqualNP.Outside.L_meta_168416 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085367509118353407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168416_aux.witness, PEqualNP.Outside.L_meta_168416_aux.basis, by decide, ?_⟩
  decide +kernel
