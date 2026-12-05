import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168618_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168618_aux

theorem PEqualNP.Outside.L_meta_168618 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (55834574847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168618_aux.C0, PEqualNP.Outside.L_meta_168618_aux.fan, by decide, by decide +kernel⟩
