import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157099_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157099_aux

theorem PEqualNP.Outside.L_meta_157099 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459847355766350371 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_157099_aux.C0, PEqualNP.Outside.L_meta_157099_aux.fan, by decide, by decide +kernel⟩
