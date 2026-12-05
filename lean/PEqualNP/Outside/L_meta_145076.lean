import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145076_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [7, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145076_aux

theorem PEqualNP.Outside.L_meta_145076 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422801795697868800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_145076_aux.C0, PEqualNP.Outside.L_meta_145076_aux.fan, by decide, by decide +kernel⟩
