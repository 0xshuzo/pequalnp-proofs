import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157949_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.not, [1]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [10, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157949_aux

theorem PEqualNP.Outside.L_meta_157949 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8646686105724203827 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_157949_aux.C0, PEqualNP.Outside.L_meta_157949_aux.fan, by decide, by decide +kernel⟩
