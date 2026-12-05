import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152728_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152728_aux

theorem PEqualNP.Outside.L_meta_152728 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196672346724477610 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_152728_aux.C0, PEqualNP.Outside.L_meta_152728_aux.fan, by decide, by decide +kernel⟩
