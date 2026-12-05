import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147488_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147488_aux

theorem PEqualNP.Outside.L_meta_147488 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (75788992922862 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_147488_aux.witness, PEqualNP.Outside.L_meta_147488_aux.basis, by decide, ?_⟩
  decide +kernel
