import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156367_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156367_aux

theorem PEqualNP.Outside.L_meta_156367 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744071132610559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_156367_aux.C0, PEqualNP.Outside.L_meta_156367_aux.fan, by decide, by decide +kernel⟩
