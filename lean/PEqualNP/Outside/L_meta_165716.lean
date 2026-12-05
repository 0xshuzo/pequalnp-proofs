import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165716_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165716_aux

theorem PEqualNP.Outside.L_meta_165716 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365863666186977520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165716_aux.C0, PEqualNP.Outside.L_meta_165716_aux.fan, by decide, by decide +kernel⟩

