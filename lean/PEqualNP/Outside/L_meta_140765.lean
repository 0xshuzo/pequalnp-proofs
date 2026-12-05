import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140765_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 6]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140765_aux

theorem PEqualNP.Outside.L_meta_140765 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289300204493729518 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_140765_aux.C0, PEqualNP.Outside.L_meta_140765_aux.fan, by decide, by decide +kernel⟩
