import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157705_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [0]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157705_aux

theorem PEqualNP.Outside.L_meta_157705 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446556426588345845 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157705_aux.C0, PEqualNP.Outside.L_meta_157705_aux.fan, by decide, by decide +kernel⟩
