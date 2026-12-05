import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151123_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [5, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [7, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151123_aux

theorem PEqualNP.Outside.L_meta_151123 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395259018166464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_151123_aux.witness, PEqualNP.Outside.L_meta_151123_aux.basis, by decide, ?_⟩
  decide +kernel
