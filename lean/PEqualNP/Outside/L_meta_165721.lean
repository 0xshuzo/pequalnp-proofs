import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165721_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165721_aux

theorem PEqualNP.Outside.L_meta_165721 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9007886451605664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165721_aux.C0, PEqualNP.Outside.L_meta_165721_aux.fan, by decide, by decide +kernel⟩

