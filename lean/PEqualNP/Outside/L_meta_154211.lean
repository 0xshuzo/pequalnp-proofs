import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154211_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154211_aux

theorem PEqualNP.Outside.L_meta_154211 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723554386839688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_154211_aux.C0, PEqualNP.Outside.L_meta_154211_aux.fan, by decide, by decide +kernel⟩
