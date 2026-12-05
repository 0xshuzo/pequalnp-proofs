import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146943_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 6]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146943_aux

theorem PEqualNP.Outside.L_meta_146943 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445331179776309760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146943_aux.C0, PEqualNP.Outside.L_meta_146943_aux.fan, by decide, by decide +kernel⟩
