import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170813_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170813_aux

theorem PEqualNP.Outside.L_meta_170813 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557430891173694668 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_170813_aux.C0, PEqualNP.Outside.L_meta_170813_aux.fan, by decide, by decide +kernel⟩
