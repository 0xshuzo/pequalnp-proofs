import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150153_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.not, [1]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [4, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150153_aux

theorem PEqualNP.Outside.L_meta_150153 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6129680568114282496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_150153_aux.witness, PEqualNP.Outside.L_meta_150153_aux.basis, by decide, ?_⟩
  decide +kernel
