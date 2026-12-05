import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163230_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_163230_aux

theorem PEqualNP.Outside.L_meta_163230 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446720747386235592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_163230_aux.C0, PEqualNP.Outside.L_meta_163230_aux.fan, by decide, by decide +kernel⟩
