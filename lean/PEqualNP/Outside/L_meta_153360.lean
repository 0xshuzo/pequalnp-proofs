import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153360_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩, ⟨.not, [2]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [5]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153360_aux

theorem PEqualNP.Outside.L_meta_153360 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12587185659963244543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_153360_aux.witness, PEqualNP.Outside.L_meta_153360_aux.basis, by decide, ?_⟩
  decide +kernel
