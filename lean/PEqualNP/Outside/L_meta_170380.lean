import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170380_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170380_aux

theorem PEqualNP.Outside.L_meta_170380 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446688024386325765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170380_aux.C0, PEqualNP.Outside.L_meta_170380_aux.fan, by decide, by decide +kernel⟩
