import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144195_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 0]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144195_aux

theorem PEqualNP.Outside.L_meta_144195 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818334185269930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_144195_aux.C0, PEqualNP.Outside.L_meta_144195_aux.fan, by decide, by decide +kernel⟩
