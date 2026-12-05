import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156296_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [5]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156296_aux

theorem PEqualNP.Outside.L_meta_156296 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069599898539 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_156296_aux.C0, PEqualNP.Outside.L_meta_156296_aux.fan, by decide, by decide +kernel⟩
