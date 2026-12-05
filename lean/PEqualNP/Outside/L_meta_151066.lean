import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151066_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151066_aux

theorem PEqualNP.Outside.L_meta_151066 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14180850651588493448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_151066_aux.C0, PEqualNP.Outside.L_meta_151066_aux.fan, by decide, by decide +kernel⟩
