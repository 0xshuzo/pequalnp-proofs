import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141845_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141845_aux

theorem PEqualNP.Outside.L_meta_141845 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16561393827840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_141845_aux.C0, PEqualNP.Outside.L_meta_141845_aux.fan, by decide, by decide +kernel⟩
