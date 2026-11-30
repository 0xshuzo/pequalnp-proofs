import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_25014_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness : Circuit := ⟨[
  ⟨.or, [9, 4]⟩,
  ⟨.or, [11, 1]⟩,
  ⟨.or, [5, 8]⟩,
  ⟨.or, [10, 0]⟩,
  ⟨.or, [16, 17]⟩,
  ⟨.or, [14, 3]⟩,
  ⟨.or, [7, 15]⟩,
  ⟨.or, [22, 16]⟩,
  ⟨.or, [2, 13]⟩,
  ⟨.and, [12, 6]⟩,
  ⟨.or, [24, 22]⟩,
  ⟨.and, [23, 17]⟩,
  ⟨.or, [26, 23]⟩,
  ⟨.or, [6, 12]⟩,
  ⟨.or, [28, 21]⟩,
  ⟨.and, [30, 18]⟩,
  ⟨.or, [20, 24]⟩,
  ⟨.or, [19, 29]⟩,
  ⟨.or, [26, 19]⟩,
  ⟨.and, [34, 21]⟩,
  ⟨.or, [35, 25]⟩,
  ⟨.or, [27, 33]⟩,
  ⟨.and, [37, 32]⟩,
  ⟨.or, [31, 38]⟩,
  ⟨.or, [39, 36]⟩], 40⟩

def monoTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem monoTwoB_sound (C : Circuit) (h : monoTwoB C = true) : Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

end PEqualNP.Outside.L_meta_25014_aux

theorem PEqualNP.Outside.L_meta_25014 : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 8 => (5276778530373736042 : ℕ).testBit (8 * u.val + v.val)) 25 :=
  ⟨PEqualNP.Outside.L_meta_25014_aux.witness, PEqualNP.Outside.L_meta_25014_aux.monoTwoB_sound _ (by decide +kernel), by decide, by decide +kernel⟩
