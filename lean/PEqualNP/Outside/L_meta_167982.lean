import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167982_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [5, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167982_aux

theorem PEqualNP.Outside.L_meta_167982 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414913285 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_167982_aux.C0, PEqualNP.Outside.L_meta_167982_aux.fan, by decide, by decide +kernel⟩
