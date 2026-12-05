import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146484_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.not, [5]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146484_aux

theorem PEqualNP.Outside.L_meta_146484 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (54044024204488944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146484_aux.C0, PEqualNP.Outside.L_meta_146484_aux.fan, by decide, by decide +kernel⟩
