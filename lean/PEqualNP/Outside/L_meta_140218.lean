import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140218_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [0, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140218_aux

theorem PEqualNP.Outside.L_meta_140218 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47850746051952640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140218_aux.witness, PEqualNP.Outside.L_meta_140218_aux.basis, by decide, ?_⟩
  decide +kernel
