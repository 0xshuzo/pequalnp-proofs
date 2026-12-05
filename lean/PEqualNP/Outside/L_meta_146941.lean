import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146941_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.not, [5]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 7]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146941_aux

theorem PEqualNP.Outside.L_meta_146941 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914329027608575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146941_aux.C0, PEqualNP.Outside.L_meta_146941_aux.fan, by decide, by decide +kernel⟩
