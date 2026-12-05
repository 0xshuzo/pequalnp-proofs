import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152362

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [11, 8]⟩, ⟨.not, [12]⟩], 13⟩

def fanInTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem fanInTwoB_sound (C : Circuit) (h : fanInTwoB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem main : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374910784321945395 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨C_, fanInTwoB_sound C_ (by decide +kernel), by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_152362

theorem PEqualNP.Outside.L_meta_152362 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374910784321945395 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  PEqualNP.Outside.L_meta_152362.main
