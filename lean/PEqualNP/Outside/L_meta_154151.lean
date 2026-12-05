import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154151_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [1]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154151_aux

theorem PEqualNP.Outside.L_meta_154151 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2314885530818458419 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_154151_aux.witness, PEqualNP.Outside.L_meta_154151_aux.basis, by decide, ?_⟩
  decide +kernel
