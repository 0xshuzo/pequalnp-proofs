import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146175_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146175_aux

theorem PEqualNP.Outside.L_meta_146175 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446741793081916908 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_146175_aux.C0, PEqualNP.Outside.L_meta_146175_aux.fan, by decide, by decide +kernel⟩
