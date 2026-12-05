import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166573_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [0]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [12, 10]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166573_aux

theorem PEqualNP.Outside.L_meta_166573 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18253367814021774672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_166573_aux.C0, PEqualNP.Outside.L_meta_166573_aux.fan, by decide, by decide +kernel⟩
