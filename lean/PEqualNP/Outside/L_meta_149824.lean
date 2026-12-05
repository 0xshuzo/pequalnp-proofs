import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149824_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [5, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149824_aux

theorem PEqualNP.Outside.L_meta_149824 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297834877167861760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_149824_aux.C0, PEqualNP.Outside.L_meta_149824_aux.fan, by decide, by decide +kernel⟩
