import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145210_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 2]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145210_aux

theorem PEqualNP.Outside.L_meta_145210 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365019232600653052 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_145210_aux.C0, PEqualNP.Outside.L_meta_145210_aux.fan, by decide, by decide +kernel⟩
