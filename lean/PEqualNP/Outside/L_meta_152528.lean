import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152528_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [5, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152528_aux

theorem PEqualNP.Outside.L_meta_152528 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072837189130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152528_aux.C0, PEqualNP.Outside.L_meta_152528_aux.fan, by decide, by decide +kernel⟩
