import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146897_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146897_aux

theorem PEqualNP.Outside.L_meta_146897 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578658688384433404 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146897_aux.C0, PEqualNP.Outside.L_meta_146897_aux.fan, by decide, by decide +kernel⟩
