import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168358_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 6]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168358_aux

theorem PEqualNP.Outside.L_meta_168358 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700030292769439658 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_168358_aux.C0, PEqualNP.Outside.L_meta_168358_aux.fan, by decide, by decide +kernel⟩
