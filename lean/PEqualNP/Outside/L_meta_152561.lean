import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152561_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152561_aux

theorem PEqualNP.Outside.L_meta_152561 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17195005750957613216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_152561_aux.C0, PEqualNP.Outside.L_meta_152561_aux.fan, by decide, by decide +kernel⟩
