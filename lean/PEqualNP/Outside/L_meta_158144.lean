import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158144_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.not, [0]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158144_aux

theorem PEqualNP.Outside.L_meta_158144 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073693101828 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158144_aux.C0, PEqualNP.Outside.L_meta_158144_aux.fan, by decide, by decide +kernel⟩
