import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146995_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩, ⟨.not, [4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [5, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146995_aux

theorem PEqualNP.Outside.L_meta_146995 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414649852 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_146995_aux.witness, PEqualNP.Outside.L_meta_146995_aux.basis, by decide, ?_⟩
  decide +kernel
