import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168381_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168381_aux

theorem PEqualNP.Outside.L_meta_168381 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446722774966725792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_168381_aux.C0, PEqualNP.Outside.L_meta_168381_aux.fan, by decide, by decide +kernel⟩
