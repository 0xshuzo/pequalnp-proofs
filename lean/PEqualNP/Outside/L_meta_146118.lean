import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146118_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 5]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146118_aux

theorem PEqualNP.Outside.L_meta_146118 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446567460359372800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_146118_aux.C0, PEqualNP.Outside.L_meta_146118_aux.fan, by decide, by decide +kernel⟩
