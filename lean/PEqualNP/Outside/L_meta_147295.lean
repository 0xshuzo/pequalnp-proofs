import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147295_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147295_aux

theorem PEqualNP.Outside.L_meta_147295 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085086035455377408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_147295_aux.witness, PEqualNP.Outside.L_meta_147295_aux.basis, by decide, ?_⟩
  decide +kernel
