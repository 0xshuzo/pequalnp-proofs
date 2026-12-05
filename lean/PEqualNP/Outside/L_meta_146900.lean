import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146900_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [0]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146900_aux

theorem PEqualNP.Outside.L_meta_146900 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948747482542200149 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146900_aux.C0, PEqualNP.Outside.L_meta_146900_aux.fan, by decide, by decide +kernel⟩
