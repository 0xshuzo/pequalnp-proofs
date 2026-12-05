import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147218

private abbrev hcs6Target : (Fin 6 → Bool) → Bool := (fun x : Fin 6 → Bool => (15929793955203514163 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))

section hcuCert
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def hcuWords : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]

private def hcuBit (r w : Nat) : Bool := w.testBit r

private def hcuTarget : (Fin 6 → Bool) → Bool := hcs6Target

private def hcuInputOk (x : Fin 6 → Bool) : Prop :=
  hcuBit (tableIndex x) 18446744073709551615 = true ∧
    hcuWords.map (hcuBit (tableIndex x)) = List.ofFn x ∧
    hcuBit (tableIndex x) 15929793955203514163 = hcuTarget x

private theorem hcuRows : ∀ a b c d e f : Bool, hcuInputOk ![a, b, c, d, e, f] := by
  unfold hcuInputOk
  decide +kernel

private theorem hcuAll (P : (Fin 6 → Bool) → Prop)
    (h : ∀ a b c d e f : Bool, P ![a, b, c, d, e, f]) (x : Fin 6 → Bool) : P x := by
  have he : ![x 0, x 1, x 2, x 3, x 4, x 5] = x := by
    funext i
    fin_cases i <;> rfl
  exact he ▸ h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

private def hcuAllowed : GateOp → Bool
  | .and | .or => true
  | .not => true
  | _ => false

private def hcuLegal (g : Gate) : Bool :=
  hcuAllowed g.op && decide (g.inputs.length ≤ 2)

private theorem hcuBasis (C : Circuit) (ok : C.gates.all hcuLegal = true) : FanInTwo C := by
  intro g hg
  have ha := List.all_eq_true.mp ok g hg
  obtain ⟨op, js⟩ := g
  cases op <;> simp_all [hcuLegal, hcuAllowed]

private def hcuWordOp : GateOp → List Nat → Nat
  | .and, vs => vs.foldr (· &&& ·) 18446744073709551615
  | .or, vs => vs.foldr (· ||| ·) 0
  | .not, vs => vs.headD 0 ^^^ 18446744073709551615
  | _, _ => 0

private theorem hcuWordAt (r : Nat) (hr : hcuBit r 18446744073709551615 = true)
    (op : GateOp) (vs : List Nat) (h : hcuAllowed op = true) :
    hcuBit r (hcuWordOp op vs) = op.eval (vs.map (hcuBit r)) := by
  cases op with
  | and =>
    induction vs with
    | nil => exact hr
    | cons a t ih => exact (Nat.testBit_and _ _ _).trans (congrArg (fun b => hcuBit r a && b) ih)
  | or =>
    induction vs with
    | nil => exact Nat.zero_testBit r
    | cons a t ih => exact (Nat.testBit_or _ _ _).trans (congrArg (fun b => hcuBit r a || b) ih)
  | not =>
    change Nat.testBit 18446744073709551615 r = true at hr
    cases vs <;> simp [hcuWordOp, hcuBit, GateOp.eval, hr]
  | mod _ => cases h
  | maj => cases h

private theorem hcuGet (w : List Nat) (r i : Nat) :
    (w.map (hcuBit r)).getD i false = hcuBit r (w.getD i 0) := by
  simpa only [hcuBit, Nat.zero_testBit] using (List.getD_map w 0 (n := i) (hcuBit r))

private def hcuStep (w : List Nat) (g : Gate) : List Nat :=
  w ++ [hcuWordOp g.op (g.inputs.map fun i => w.getD i 0)]

private def hcuBoolStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem hcuStepAt (r : Nat) (hr : hcuBit r 18446744073709551615 = true) (w : List Nat)
    (g : Gate) (hg : hcuAllowed g.op = true) :
    (hcuStep w g).map (hcuBit r) = hcuBoolStep (w.map (hcuBit r)) g := by
  simp only [hcuStep, hcuBoolStep, List.map_append, List.map_cons, List.map_nil,
    hcuWordAt r hr g.op _ hg, List.map_map, Function.comp_def, hcuGet]

private theorem hcuRun (r : Nat) (hr : hcuBit r 18446744073709551615 = true) (gs : List Gate)
    (w : List Nat) (ok : gs.all hcuLegal = true) :
    (gs.foldl hcuStep w).map (hcuBit r) = gs.foldl hcuBoolStep (w.map (hcuBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have ⟨hg, hs⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.foldl_cons, List.foldl_cons, ih _ hs, hcuStepAt r hr _ _ (Bool.and_eq_true_iff.mp hg).1]

private def hcuCircuit : Circuit := ⟨[⟨.and, [0, 4]⟩,
   ⟨.not, [3]⟩,
   ⟨.not, [1]⟩,
   ⟨.and, [6, 8]⟩,
   ⟨.and, [1, 7]⟩,
   ⟨.or, [9, 10]⟩,
   ⟨.not, [11]⟩], 12⟩

private theorem hcuMask : (hcuCircuit.gates.foldl hcuStep hcuWords).getD hcuCircuit.output 0
    = 15929793955203514163 := by decide +kernel

lemma hcs6Upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (hcs6Target) 9 := by
  have ok : hcuCircuit.gates.all hcuLegal = true := by decide +kernel
  refine ⟨hcuCircuit, hcuBasis _ ok, by decide +kernel, ?_⟩
  intro x
  obtain ⟨hr, hin, ht⟩ := hcuAll hcuInputOk hcuRows x
  have h := hcuRun (tableIndex x) hr hcuCircuit.gates hcuWords ok
  change (hcuCircuit.gates.foldl hcuBoolStep (List.ofFn x)).getD hcuCircuit.output false = hcuTarget x
  calc
    _ = hcuBit (tableIndex x) 15929793955203514163 := by rw [← hin, ← h, hcuGet, hcuMask]
    _ = hcuTarget x := ht

end hcuCert


end PEqualNP.Outside.L_meta_147218

theorem PEqualNP.Outside.L_meta_147218 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15929793955203514163 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  exact PEqualNP.Outside.L_meta_147218.hcs6Upper
