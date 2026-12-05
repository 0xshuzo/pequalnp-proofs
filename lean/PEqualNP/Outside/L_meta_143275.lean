import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143275_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143275_aux

theorem PEqualNP.Outside.L_meta_143275 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027742805 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_143275_aux.witness, PEqualNP.Outside.L_meta_143275_aux.basis, by decide, ?_⟩
  decide +kernel
