import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147515_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [1]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [10, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147515_aux

theorem PEqualNP.Outside.L_meta_147515 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557412124086708778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  exact ⟨PEqualNP.Outside.L_meta_147515_aux.C0, PEqualNP.Outside.L_meta_147515_aux.fan, by decide, by decide +kernel⟩
