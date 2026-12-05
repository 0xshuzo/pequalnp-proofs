import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170450_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [4, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170450_aux

theorem PEqualNP.Outside.L_meta_170450 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259400836164354048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170450_aux.C0, PEqualNP.Outside.L_meta_170450_aux.fan, by decide, by decide +kernel⟩
