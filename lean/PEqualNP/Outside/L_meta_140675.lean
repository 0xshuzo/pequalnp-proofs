import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140675_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140675_aux

theorem PEqualNP.Outside.L_meta_140675 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229783960449520127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140675_aux.witness, PEqualNP.Outside.L_meta_140675_aux.basis, by decide, ?_⟩
  decide +kernel
