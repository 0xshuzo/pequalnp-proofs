import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159029_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159029_aux

theorem PEqualNP.Outside.L_meta_159029 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650323163349009 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_159029_aux.C0, PEqualNP.Outside.L_meta_159029_aux.fan, by decide, by decide +kernel⟩
