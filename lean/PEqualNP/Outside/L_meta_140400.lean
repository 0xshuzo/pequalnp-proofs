import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140400_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 7]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140400_aux

theorem PEqualNP.Outside.L_meta_140400 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777192819753210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_140400_aux.C0, PEqualNP.Outside.L_meta_140400_aux.fan, by decide, by decide +kernel⟩
