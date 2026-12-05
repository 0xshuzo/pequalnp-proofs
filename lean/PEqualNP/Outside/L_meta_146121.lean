import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146121_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146121_aux

theorem PEqualNP.Outside.L_meta_146121 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361654671235664896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_146121_aux.C0, PEqualNP.Outside.L_meta_146121_aux.fan, by decide, by decide +kernel⟩
