import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170405_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170405_aux

theorem PEqualNP.Outside.L_meta_170405 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073707519982 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170405_aux.C0, PEqualNP.Outside.L_meta_170405_aux.fan, by decide, by decide +kernel⟩
