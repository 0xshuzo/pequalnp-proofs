import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170428_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 1]⟩, ⟨.and, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170428_aux

theorem PEqualNP.Outside.L_meta_170428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4899991454568432708 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170428_aux.C0, PEqualNP.Outside.L_meta_170428_aux.fan, by decide, by decide +kernel⟩
