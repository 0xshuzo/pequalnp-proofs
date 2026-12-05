import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156857_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156857_aux

theorem PEqualNP.Outside.L_meta_156857 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592576393215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_156857_aux.C0, PEqualNP.Outside.L_meta_156857_aux.fan, by decide, by decide +kernel⟩
