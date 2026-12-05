import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156874_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [12, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156874_aux

theorem PEqualNP.Outside.L_meta_156874 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1548767312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_156874_aux.C0, PEqualNP.Outside.L_meta_156874_aux.fan, by decide, by decide +kernel⟩
