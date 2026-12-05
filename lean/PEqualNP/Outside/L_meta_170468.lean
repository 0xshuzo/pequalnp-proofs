import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170468_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [0]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [10, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170468_aux

theorem PEqualNP.Outside.L_meta_170468 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263507191124176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_170468_aux.C0, PEqualNP.Outside.L_meta_170468_aux.fan, by decide, by decide +kernel⟩
