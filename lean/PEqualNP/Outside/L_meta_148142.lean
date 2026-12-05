import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148142_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 1]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148142_aux

theorem PEqualNP.Outside.L_meta_148142 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395255545089228 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148142_aux.C0, PEqualNP.Outside.L_meta_148142_aux.fan, by decide, by decide +kernel⟩
