import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146467_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146467_aux

theorem PEqualNP.Outside.L_meta_146467 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521936173793276 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146467_aux.C0, PEqualNP.Outside.L_meta_146467_aux.fan, by decide, by decide +kernel⟩
