import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163546_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_163546_aux

theorem PEqualNP.Outside.L_meta_163546 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872399205111931040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_163546_aux.C0, PEqualNP.Outside.L_meta_163546_aux.fan, by decide, by decide +kernel⟩
