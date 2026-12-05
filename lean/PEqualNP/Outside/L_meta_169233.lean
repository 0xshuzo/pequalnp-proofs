import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169233_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169233_aux

theorem PEqualNP.Outside.L_meta_169233 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13763210472243396352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_169233_aux.C0, PEqualNP.Outside.L_meta_169233_aux.fan, by decide, by decide +kernel⟩
