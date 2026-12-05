import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157036_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157036_aux

theorem PEqualNP.Outside.L_meta_157036 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443928915919896480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_157036_aux.C0, PEqualNP.Outside.L_meta_157036_aux.fan, by decide, by decide +kernel⟩
