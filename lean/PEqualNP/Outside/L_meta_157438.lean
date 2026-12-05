import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157438_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [12, 0]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157438_aux

theorem PEqualNP.Outside.L_meta_157438 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072282352298 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_157438_aux.C0, PEqualNP.Outside.L_meta_157438_aux.fan, by decide, by decide +kernel⟩
