import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151816_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151816_aux

theorem PEqualNP.Outside.L_meta_151816 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (55169937262248140 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_151816_aux.C0, PEqualNP.Outside.L_meta_151816_aux.fan, by decide, by decide +kernel⟩
