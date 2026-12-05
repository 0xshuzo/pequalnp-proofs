import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166603_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166603_aux

theorem PEqualNP.Outside.L_meta_166603 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (49540626704761072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_166603_aux.C0, PEqualNP.Outside.L_meta_166603_aux.fan, by decide, by decide +kernel⟩
