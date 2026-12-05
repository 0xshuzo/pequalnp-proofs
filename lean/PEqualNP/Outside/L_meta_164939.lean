import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164939_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164939_aux

theorem PEqualNP.Outside.L_meta_164939 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8607917609187637109 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164939_aux.C0, PEqualNP.Outside.L_meta_164939_aux.fan, by decide, by decide +kernel⟩

