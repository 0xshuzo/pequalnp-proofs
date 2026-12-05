import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151745_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151745_aux

theorem PEqualNP.Outside.L_meta_151745 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18052866611610167944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_151745_aux.C0, PEqualNP.Outside.L_meta_151745_aux.fan, by decide, by decide +kernel⟩
