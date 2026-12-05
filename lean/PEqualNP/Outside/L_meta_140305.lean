import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140305_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [5, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140305_aux

theorem PEqualNP.Outside.L_meta_140305 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12317044736874512384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140305_aux.witness, PEqualNP.Outside.L_meta_140305_aux.basis, by decide, ?_⟩
  decide +kernel
