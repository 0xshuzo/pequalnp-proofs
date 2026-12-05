import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165563_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165563_aux

theorem PEqualNP.Outside.L_meta_165563 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859414937760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165563_aux.C0, PEqualNP.Outside.L_meta_165563_aux.fan, by decide, by decide +kernel⟩
