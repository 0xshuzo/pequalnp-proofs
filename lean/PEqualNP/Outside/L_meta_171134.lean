import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171134_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 3]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171134_aux

theorem PEqualNP.Outside.L_meta_171134 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8070714416917704704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_171134_aux.C0, PEqualNP.Outside.L_meta_171134_aux.fan, by decide, by decide +kernel⟩
