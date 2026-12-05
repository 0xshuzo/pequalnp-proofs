import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142822_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [7, 3]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142822_aux

theorem PEqualNP.Outside.L_meta_142822 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12610271374108307200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142822_aux.witness, PEqualNP.Outside.L_meta_142822_aux.basis, by decide, ?_⟩
  decide +kernel
