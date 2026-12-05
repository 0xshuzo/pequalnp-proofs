import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165258_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165258_aux

theorem PEqualNP.Outside.L_meta_165258 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216773196283266048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165258_aux.C0, PEqualNP.Outside.L_meta_165258_aux.fan, by decide, by decide +kernel⟩

