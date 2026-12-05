import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156256_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156256_aux

theorem PEqualNP.Outside.L_meta_156256 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073692573388 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156256_aux.C0, PEqualNP.Outside.L_meta_156256_aux.fan, by decide, by decide +kernel⟩
