import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150717_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [3]⟩, ⟨.not, [1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [0, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150717_aux

theorem PEqualNP.Outside.L_meta_150717 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459565875924172834 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_150717_aux.witness, PEqualNP.Outside.L_meta_150717_aux.basis, by decide, ?_⟩
  decide +kernel
