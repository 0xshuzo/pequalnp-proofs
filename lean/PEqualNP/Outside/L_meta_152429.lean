import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152429_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152429_aux

theorem PEqualNP.Outside.L_meta_152429 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196777161106394895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_152429_aux.C0, PEqualNP.Outside.L_meta_152429_aux.fan, by decide, by decide +kernel⟩
