import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155002_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [3, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155002_aux

theorem PEqualNP.Outside.L_meta_155002 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14772031081586674688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_155002_aux.C0, PEqualNP.Outside.L_meta_155002_aux.fan, by decide, by decide +kernel⟩
