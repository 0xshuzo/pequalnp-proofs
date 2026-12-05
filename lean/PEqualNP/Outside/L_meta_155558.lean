import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155558_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155558_aux

theorem PEqualNP.Outside.L_meta_155558 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978482405120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_155558_aux.C0, PEqualNP.Outside.L_meta_155558_aux.fan, by decide, by decide +kernel⟩
