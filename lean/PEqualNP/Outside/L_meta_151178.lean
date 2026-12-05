import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151178_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [9, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151178_aux

theorem PEqualNP.Outside.L_meta_151178 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977905739893250 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_151178_aux.witness, PEqualNP.Outside.L_meta_151178_aux.basis, by decide, ?_⟩
  decide +kernel
