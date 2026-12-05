import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147799_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147799_aux

theorem PEqualNP.Outside.L_meta_147799 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249940522881253376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_147799_aux.C0, PEqualNP.Outside.L_meta_147799_aux.fan, by decide, by decide +kernel⟩
