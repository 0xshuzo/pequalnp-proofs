import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165705_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165705_aux

theorem PEqualNP.Outside.L_meta_165705 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6144035791640199168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165705_aux.C0, PEqualNP.Outside.L_meta_165705_aux.fan, by decide, by decide +kernel⟩

