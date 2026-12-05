import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152031_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [5, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152031_aux

theorem PEqualNP.Outside.L_meta_152031 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073692577791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_152031_aux.C0, PEqualNP.Outside.L_meta_152031_aux.fan, by decide, by decide +kernel⟩
