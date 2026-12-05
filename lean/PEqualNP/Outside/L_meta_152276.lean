import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152276_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152276_aux

theorem PEqualNP.Outside.L_meta_152276 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4127192575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_152276_aux.C0, PEqualNP.Outside.L_meta_152276_aux.fan, by decide, by decide +kernel⟩
