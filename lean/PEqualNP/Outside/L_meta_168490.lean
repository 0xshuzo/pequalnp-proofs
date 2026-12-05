import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168490_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168490_aux

theorem PEqualNP.Outside.L_meta_168490 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462611617742848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_168490_aux.C0, PEqualNP.Outside.L_meta_168490_aux.fan, by decide, by decide +kernel⟩
