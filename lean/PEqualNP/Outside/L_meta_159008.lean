import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159008

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ { op := GateOp.and, inputs := [4, 0] },
        { op := GateOp.or, inputs := [6, 3] },
        { op := GateOp.or, inputs := [7, 1] },
        { op := GateOp.or, inputs := [7, 8] },
        { op := GateOp.or, inputs := [2, 0] },
        { op := GateOp.and, inputs := [9, 10] } ],
    output := 11 }

def ok_op : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | GateOp.not => true
  | _ => false

lemma ok_op_mem (o : GateOp) (h : ok_op o = true) :
    o ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) := by
  cases o <;> simp_all [ok_op]

lemma all_ok : ∀ g ∈ circ.gates, ok_op g.op = true ∧ g.inputs.length ≤ 2 := by
  decide

lemma fan : FanInTwo circ := by
  intro g hg
  exact ⟨ok_op_mem _ (all_ok g hg).1, (all_ok g hg).2⟩

lemma size_le : circ.size ≤ 6 := by
  decide

lemma correct : ∀ x : Fin 6 → Bool,
    circ.eval (List.ofFn x) =
      (18080539395142384328 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_159008

theorem PEqualNP.Outside.L_meta_159008 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (18080539395142384328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_159008.circ,
    PEqualNP.Outside.L_meta_159008.fan,
    PEqualNP.Outside.L_meta_159008.size_le,
    PEqualNP.Outside.L_meta_159008.correct⟩
