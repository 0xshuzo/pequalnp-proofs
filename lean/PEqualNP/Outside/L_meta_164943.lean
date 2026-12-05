import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164943_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 4]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164943_aux

theorem PEqualNP.Outside.L_meta_164943 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681743530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164943_aux.C0, PEqualNP.Outside.L_meta_164943_aux.fan, by decide, by decide +kernel⟩

