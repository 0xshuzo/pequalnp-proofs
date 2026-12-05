import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154970_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154970_aux

theorem PEqualNP.Outside.L_meta_154970 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249969110183617024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_154970_aux.C0, PEqualNP.Outside.L_meta_154970_aux.fan, by decide, by decide +kernel⟩
