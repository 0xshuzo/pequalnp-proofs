import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_262

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private abbrev V5 := Bool × Bool × Bool × Bool × Bool

private def vZero : V5 := (false, false, false, false, false)

private def vOne : V5 := (true, true, true, true, true)

private def vTarget : V5 := (true, false, false, true, true)

private def vNot (a : V5) : V5 :=
  (!a.1, !a.2.1, !a.2.2.1, !a.2.2.2.1, !a.2.2.2.2)

private def vAnd (a b : V5) : V5 :=
  (a.1 && b.1, a.2.1 && b.2.1, a.2.2.1 && b.2.2.1, a.2.2.2.1 && b.2.2.2.1, a.2.2.2.2 && b.2.2.2.2)

private def vOr (a b : V5) : V5 :=
  (a.1 || b.1, a.2.1 || b.2.1, a.2.2.1 || b.2.2.1, a.2.2.2.1 || b.2.2.2.1, a.2.2.2.2 || b.2.2.2.2)

private lemma vAnd_self (a : V5) : vAnd a a = a := by
  rcases a with ⟨a0, a1, a2, a3, a4⟩
  simp [vAnd]

private lemma vOr_self (a : V5) : vOr a a = a := by
  rcases a with ⟨a0, a1, a2, a3, a4⟩
  simp [vOr]

private lemma vAnd_comm (a b : V5) : vAnd a b = vAnd b a := by
  rcases a with ⟨a0, a1, a2, a3, a4⟩
  rcases b with ⟨b0, b1, b2, b3, b4⟩
  simp [vAnd, Bool.and_comm]

private lemma vOr_comm (a b : V5) : vOr a b = vOr b a := by
  rcases a with ⟨a0, a1, a2, a3, a4⟩
  rcases b with ⟨b0, b1, b2, b3, b4⟩
  simp [vOr, Bool.or_comm]

private def base : List V5 :=
  [ (false, false, false, false, false),
    (true, true, false, false, false),
    (false, false, true, true, true),
    (true, false, true, false, false),
    (false, true, false, true, false),
    (false, false, false, false, true) ]

private def g1 : List V5 :=
  [ (false, false, false, false, false),
    (false, false, false, false, true),
    (false, false, false, true, false),
    (false, false, true, false, false),
    (false, false, true, true, true),
    (false, true, false, false, false),
    (false, true, false, true, false),
    (false, true, false, true, true),
    (false, true, true, true, true),
    (true, false, false, false, false),
    (true, false, true, false, false),
    (true, false, true, false, true),
    (true, false, true, true, true),
    (true, true, false, false, false),
    (true, true, false, false, true),
    (true, true, false, true, false),
    (true, true, true, false, false),
    (true, true, true, true, false),
    (true, true, true, true, true) ]

private def memB (l : List V5) (x : V5) : Bool :=
  l.any (fun z => z == x)

private lemma mem_of_memB {l : List V5} {x : V5} (h : memB l x = true) : x ∈ l := by
  simp only [memB, List.any_eq_true, beq_iff_eq] at h
  rcases h with ⟨z, hz, rfl⟩
  exact hz

private def OneStep (S : List V5) (y : V5) : Prop :=
  (∃ a ∈ S, y = vNot a) ∨ (∃ a ∈ S, ∃ b ∈ S, y = vAnd a b ∨ y = vOr a b)

private lemma oneStep_of_mem {S : List V5} {y : V5} (hy : y ∈ S) : OneStep S y :=
  Or.inr ⟨y, hy, y, hy, Or.inl (vAnd_self y).symm⟩

private def usesHead (S : List V5) (h t : V5) : Bool :=
  (t == h) || (t == vNot h) || S.any (fun x => (t == vAnd h x) || (t == vOr h x))

private lemma oneStep_cons {S : List V5} {h t : V5} (hstep : OneStep (h :: S) t) :
    OneStep S t ∨ usesHead S h t = true := by
  rcases hstep with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, hEq⟩
  · simp only [List.mem_cons] at ha
    rcases ha with rfl | haS
    · right
      simp [usesHead]
    · left
      exact Or.inl ⟨a, haS, rfl⟩
  · simp only [List.mem_cons] at ha hb
    rcases ha with rfl | haS
    · rcases hb with rfl | hbS
      · right
        rcases hEq with rfl | rfl
        · simp [usesHead, vAnd_self]
        · simp [usesHead, vOr_self]
      · right
        simp only [usesHead, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
        right
        exact ⟨b, hbS, hEq⟩
    · rcases hb with rfl | hbS
      · right
        simp only [usesHead, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
        right
        refine ⟨a, haS, ?_⟩
        rcases hEq with rfl | rfl
        · exact Or.inl (vAnd_comm a b)
        · exact Or.inr (vOr_comm a b)
      · left
        exact Or.inr ⟨a, haS, b, hbS, hEq⟩

private def new2 (y1 : V5) : List V5 :=
  vNot y1 :: (base.map (vAnd y1) ++ base.map (vOr y1))

private lemma mem_g1_of_oneStep_base {y : V5} (hy : OneStep base y) : y ∈ g1 := by
  have hcheck :
      base.all (fun a =>
        memB g1 (vNot a) &&
        base.all (fun b => memB g1 (vAnd a b) && memB g1 (vOr a b))) = true := by
    decide
  simp only [List.all_eq_true, Bool.and_eq_true] at hcheck
  rcases hy with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl | rfl⟩
  · exact mem_of_memB (hcheck a ha).1
  · exact mem_of_memB ((hcheck a ha).2 b hb).1
  · exact mem_of_memB ((hcheck a ha).2 b hb).2

private lemma vTarget_not_mem_g1 : vTarget ∉ g1 := by
  decide

private lemma not_usesHead_base_of_mem_g1 {y1 : V5} (hy1 : y1 ∈ g1) :
    usesHead base y1 vTarget = false := by
  have hcheck : g1.all (fun y => !(usesHead base y vTarget)) = true := by
    decide
  simp only [List.all_eq_true, Bool.not_eq_true'] at hcheck
  exact hcheck y1 hy1

private lemma not_oneStep_cons_base_vTarget {y1 : V5} (hy1 : y1 ∈ g1) :
    ¬ OneStep (y1 :: base) vTarget := by
  intro hstep
  rcases oneStep_cons hstep with hbase | hhead
  · exact vTarget_not_mem_g1 (mem_g1_of_oneStep_base hbase)
  · rw [not_usesHead_base_of_mem_g1 hy1] at hhead
    cases hhead

private lemma not_pair_g1_vTarget {y1 y2 : V5} (hy1 : y1 ∈ g1) (hy2 : y2 ∈ g1) :
    vTarget ≠ vAnd y2 y1 ∧ vTarget ≠ vOr y2 y1 := by
  have hcheck :
      g1.all (fun a =>
        g1.all (fun b => !(vTarget == vAnd b a) && !(vTarget == vOr b a))) = true := by
    decide
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hcheck
  exact hcheck y1 hy1 y2 hy2

private lemma not_usesHead_new2_vTarget {y1 y2 : V5} (hy1 : y1 ∈ g1) (hy2 : y2 ∈ new2 y1) :
    usesHead (y1 :: base) y2 vTarget = false := by
  have hcheck :
      g1.all (fun a =>
        (new2 a).all (fun b => !(usesHead (a :: base) b vTarget))) = true := by
    decide
  simp only [List.all_eq_true, Bool.not_eq_true'] at hcheck
  exact hcheck y1 hy1 y2 hy2

private lemma not_reachable3 (y1 y2 y3 : V5)
    (h1 : OneStep base y1)
    (h2 : OneStep (y1 :: base) y2)
    (h3 : OneStep (y2 :: y1 :: base) y3) :
    y3 ≠ vTarget := by
  intro hEq
  subst hEq
  have hy1 : y1 ∈ g1 := mem_g1_of_oneStep_base h1
  rcases oneStep_cons h3 with h12 | hhead3
  · exact not_oneStep_cons_base_vTarget hy1 h12
  · rcases oneStep_cons h2 with h2base | hhead2
    · have hy2 : y2 ∈ g1 := mem_g1_of_oneStep_base h2base
      have hnb := not_usesHead_base_of_mem_g1 hy2
      have hpair := not_pair_g1_vTarget hy1 hy2
      simp only [usesHead, List.any_cons, Bool.or_eq_true, beq_iff_eq] at hhead3
      simp only [usesHead, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnb
      rcases hhead3 with ((hEq | hNot) | (hPair | hBase))
      · exact hnb.1.1 hEq
      · exact hnb.1.2 hNot
      · rcases hPair with hA | hO
        · exact hpair.1 hA
        · exact hpair.2 hO
      · rw [hnb.2] at hBase
        cases hBase
    · simp only [usesHead, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hhead2
      rcases hhead2 with (rfl | rfl) | ⟨b, hb, rfl | rfl⟩
      · have hnb := not_usesHead_base_of_mem_g1 hy1
        have hpair := not_pair_g1_vTarget hy1 hy1
        simp only [usesHead, List.any_cons, Bool.or_eq_true, beq_iff_eq] at hhead3
        simp only [usesHead, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnb
        rcases hhead3 with ((hEq | hNot) | (hPair | hBase))
        · exact hnb.1.1 hEq
        · exact hnb.1.2 hNot
        · rcases hPair with hA | hO
          · exact hpair.1 hA
          · exact hpair.2 hO
        · rw [hnb.2] at hBase
          cases hBase
      · have hmem : vNot y1 ∈ new2 y1 := by
          simp [new2]
        rw [not_usesHead_new2_vTarget hy1 hmem] at hhead3
        cases hhead3
      · have hmem : vAnd y1 b ∈ new2 y1 := by
          simp only [new2, List.mem_cons, List.mem_append, List.mem_map]
          right; left; exact ⟨b, hb, rfl⟩
        rw [not_usesHead_new2_vTarget hy1 hmem] at hhead3
        cases hhead3
      · have hmem : vOr y1 b ∈ new2 y1 := by
          simp only [new2, List.mem_cons, List.mem_append, List.mem_map]
          right; right; exact ⟨b, hb, rfl⟩
        rw [not_usesHead_new2_vTarget hy1 hmem] at hhead3
        cases hhead3

private def p0 : List Bool := oneEach (3 : Fin 5) (0 : Fin 5)
private def p1 : List Bool := oneEach (3 : Fin 5) (1 : Fin 5)
private def p2 : List Bool := oneEach (4 : Fin 5) (0 : Fin 5)
private def p3 : List Bool := oneEach (4 : Fin 5) (1 : Fin 5)
private def p4 : List Bool := oneEach (4 : Fin 5) (2 : Fin 5)

private def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def runGates (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl stepWire x

private lemma runGates_length (gs : List Gate) (x : List Bool) :
    (runGates gs x).length = x.length + gs.length := by
  unfold runGates
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [stepWire, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma runGates_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    runGates (gs ++ [g]) x = stepWire (runGates gs x) g := by
  simp [runGates]

private lemma getD_append_left (l₁ l₂ : List Bool) (i : ℕ) (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i false = l₁.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_singleton_length (l : List Bool) (b : Bool) :
    (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

private lemma getD_eq_false_of_le (l : List Bool) (i : ℕ) (hi : l.length ≤ i) :
    l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private def wireVec (gs : List Gate) (i : ℕ) : V5 :=
  ((runGates gs p0).getD i false,
   (runGates gs p1).getD i false,
   (runGates gs p2).getD i false,
   (runGates gs p3).getD i false,
   (runGates gs p4).getD i false)

private lemma wireVec_nil_lt : ∀ i : Fin 10, wireVec [] i.val ∈ base := by
  decide

private lemma vZero_mem_base : vZero ∈ base := by
  decide

private lemma p0_len : p0.length = 10 := by decide
private lemma p1_len : p1.length = 10 := by decide
private lemma p2_len : p2.length = 10 := by decide
private lemma p3_len : p3.length = 10 := by decide
private lemma p4_len : p4.length = 10 := by decide

private lemma wireVec_nil (i : ℕ) : wireVec [] i ∈ base := by
  by_cases hi : i < 10
  · exact wireVec_nil_lt ⟨i, hi⟩
  · have hge : 10 ≤ i := by omega
    have h0 : p0.getD i false = false := getD_eq_false_of_le p0 i (by rw [p0_len]; exact hge)
    have h1 : p1.getD i false = false := getD_eq_false_of_le p1 i (by rw [p1_len]; exact hge)
    have h2 : p2.getD i false = false := getD_eq_false_of_le p2 i (by rw [p2_len]; exact hge)
    have h3 : p3.getD i false = false := getD_eq_false_of_le p3 i (by rw [p3_len]; exact hge)
    have h4 : p4.getD i false = false := getD_eq_false_of_le p4 i (by rw [p4_len]; exact hge)
    have hEq : wireVec [] i = vZero := by
      unfold wireVec runGates vZero
      simp only [List.foldl_nil]
      rw [h0, h1, h2, h3, h4]
    rw [hEq]
    exact vZero_mem_base

private lemma eval_gate_oneStep (w0 w1 w2 w3 w4 : List Bool) (g : Gate) (S : List V5)
    (hS : ∀ i : ℕ, (w0.getD i false, w1.getD i false, w2.getD i false, w3.getD i false, w4.getD i false) ∈ S)
    (h0 : vZero ∈ S)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) :
    OneStep S
      (g.op.eval (g.inputs.map fun i => w0.getD i false),
       g.op.eval (g.inputs.map fun i => w1.getD i false),
       g.op.eval (g.inputs.map fun i => w2.getD i false),
       g.op.eval (g.inputs.map fun i => w3.getD i false),
       g.op.eval (g.inputs.map fun i => w4.getD i false)) := by
  rcases g with ⟨op, inps⟩
  rcases inps with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rcases hop with rfl | rfl | rfl
    · exact Or.inl ⟨vZero, h0, rfl⟩
    · exact Or.inr ⟨vZero, h0, vZero, h0, Or.inl rfl⟩
    · exact Or.inl ⟨vZero, h0, rfl⟩
  · rcases hop with rfl | rfl | rfl
    · refine Or.inr ⟨_, hS a, _, hS a, Or.inl ?_⟩
      simp [GateOp.eval, vAnd]
    · refine Or.inr ⟨_, hS a, _, hS a, Or.inr ?_⟩
      simp [GateOp.eval, vOr]
    · refine Or.inl ⟨_, hS a, ?_⟩
      simp [GateOp.eval, vNot]
  · rcases hop with rfl | rfl | rfl
    · refine Or.inr ⟨_, hS a, _, hS b, Or.inl ?_⟩
      simp [GateOp.eval, vAnd]
    · refine Or.inr ⟨_, hS a, _, hS b, Or.inr ?_⟩
      simp [GateOp.eval, vOr]
    · refine Or.inl ⟨_, hS a, ?_⟩
      simp [GateOp.eval, vNot]
  · simp at hlen

private lemma wireVec_append_one (gs : List Gate) (g : Gate) (S : List V5)
    (hS : ∀ i : ℕ, wireVec gs i ∈ S)
    (h0 : vZero ∈ S)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) :
    ∃ y : V5, OneStep S y ∧ ∀ i : ℕ, wireVec (gs ++ [g]) i ∈ y :: S := by
  have hl0 : (runGates gs p0).length = 10 + gs.length := by rw [runGates_length, p0_len]
  have hl1 : (runGates gs p1).length = 10 + gs.length := by rw [runGates_length, p1_len]
  have hl2 : (runGates gs p2).length = 10 + gs.length := by rw [runGates_length, p2_len]
  have hl3 : (runGates gs p3).length = 10 + gs.length := by rw [runGates_length, p3_len]
  have hl4 : (runGates gs p4).length = 10 + gs.length := by rw [runGates_length, p4_len]
  refine ⟨wireVec (gs ++ [g]) (10 + gs.length), ?_, ?_⟩
  · have hEq :
        wireVec (gs ++ [g]) (10 + gs.length) =
          (g.op.eval (g.inputs.map fun i => (runGates gs p0).getD i false),
           g.op.eval (g.inputs.map fun i => (runGates gs p1).getD i false),
           g.op.eval (g.inputs.map fun i => (runGates gs p2).getD i false),
           g.op.eval (g.inputs.map fun i => (runGates gs p3).getD i false),
           g.op.eval (g.inputs.map fun i => (runGates gs p4).getD i false)) := by
      unfold wireVec
      rw [runGates_append_singleton, runGates_append_singleton, runGates_append_singleton,
        runGates_append_singleton, runGates_append_singleton]
      unfold stepWire
      rw [← hl0, getD_append_singleton_length,
        hl0, ← hl1, getD_append_singleton_length,
        hl1, ← hl2, getD_append_singleton_length,
        hl2, ← hl3, getD_append_singleton_length,
        hl3, ← hl4, getD_append_singleton_length]
    rw [hEq]
    exact eval_gate_oneStep _ _ _ _ _ g S hS h0 hop hlen
  · intro i
    by_cases hlt : i < 10 + gs.length
    · right
      have hEq : wireVec (gs ++ [g]) i = wireVec gs i := by
        unfold wireVec
        rw [runGates_append_singleton, runGates_append_singleton, runGates_append_singleton,
          runGates_append_singleton, runGates_append_singleton]
        unfold stepWire
        rw [getD_append_left _ _ i (by omega),
          getD_append_left _ _ i (by omega),
          getD_append_left _ _ i (by omega),
          getD_append_left _ _ i (by omega),
          getD_append_left _ _ i (by omega)]
      rw [hEq]
      exact hS i
    · by_cases heq : i = 10 + gs.length
      · rw [heq]
        exact List.mem_cons_self
      · right
        have hgt : 10 + gs.length + 1 ≤ i := by omega
        have hEq : wireVec (gs ++ [g]) i = vZero := by
          unfold wireVec vZero
          have hm0 : (runGates (gs ++ [g]) p0).length ≤ i := by
            rw [runGates_length, p0_len, List.length_append, List.length_singleton]; omega
          have hm1 : (runGates (gs ++ [g]) p1).length ≤ i := by
            rw [runGates_length, p1_len, List.length_append, List.length_singleton]; omega
          have hm2 : (runGates (gs ++ [g]) p2).length ≤ i := by
            rw [runGates_length, p2_len, List.length_append, List.length_singleton]; omega
          have hm3 : (runGates (gs ++ [g]) p3).length ≤ i := by
            rw [runGates_length, p3_len, List.length_append, List.length_singleton]; omega
          have hm4 : (runGates (gs ++ [g]) p4).length ≤ i := by
            rw [runGates_length, p4_len, List.length_append, List.length_singleton]; omega
          rw [getD_eq_false_of_le _ i hm0, getD_eq_false_of_le _ i hm1,
            getD_eq_false_of_le _ i hm2, getD_eq_false_of_le _ i hm3,
            getD_eq_false_of_le _ i hm4]
        rw [hEq]
        exact h0

private def witnessCircuit : Circuit :=
  { gates :=
      [ { op := GateOp.not, inputs := [5] },
        { op := GateOp.and, inputs := [3, 5] },
        { op := GateOp.and, inputs := [4, 10] },
        { op := GateOp.or, inputs := [11, 12] } ],
    output := 13 }

private lemma witnessCircuit_fanInTwo : FanInTwo witnessCircuit := by
  intro g hg
  simp only [witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

private lemma witnessCircuit_represents :
    Represents (fun u v : Fin 5 => (31490048 : ℕ).testBit (5 * u.val + v.val)) witnessCircuit := by
  decide

private lemma lower_bound (C : Circuit) (hfan : FanInTwo C)
    (hrep : Represents (fun u v : Fin 5 => (31490048 : ℕ).testBit (5 * u.val + v.val)) C) :
    4 ≤ C.size := by
  have hout : wireVec C.gates C.output = vTarget := by
    unfold wireVec vTarget
    have h0 : (runGates C.gates p0).getD C.output false = true := hrep 3 0
    have h1 : (runGates C.gates p1).getD C.output false = false := hrep 3 1
    have h2 : (runGates C.gates p2).getD C.output false = false := hrep 4 0
    have h3 : (runGates C.gates p3).getD C.output false = true := hrep 4 1
    have h4 : (runGates C.gates p4).getD C.output false = true := hrep 4 2
    rw [h0, h1, h2, h3, h4]
  rcases hgs : C.gates with _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, rest⟩⟩⟩⟩
  · rw [hgs] at hout
    have hmem : vTarget ∈ base := by
      rw [← hout]
      exact wireVec_nil C.output
    exact absurd rfl (not_reachable3 vTarget vTarget vTarget
      (oneStep_of_mem hmem)
      (oneStep_of_mem List.mem_cons_self)
      (oneStep_of_mem List.mem_cons_self))
  · rw [hgs] at hout
    have hg1 : g1 ∈ C.gates := by rw [hgs]; simp
    obtain ⟨y1, hy1, hS1⟩ := wireVec_append_one [] g1 base wireVec_nil vZero_mem_base
      (hfan g1 hg1).1 (hfan g1 hg1).2
    have hmem : vTarget ∈ y1 :: base := by
      rw [← hout]
      exact hS1 C.output
    exact absurd rfl (not_reachable3 y1 vTarget vTarget hy1
      (oneStep_of_mem hmem)
      (oneStep_of_mem List.mem_cons_self))
  · rw [hgs] at hout
    have hg1 : g1 ∈ C.gates := by rw [hgs]; simp
    have hg2 : g2 ∈ C.gates := by rw [hgs]; simp
    obtain ⟨y1, hy1, hS1⟩ := wireVec_append_one [] g1 base wireVec_nil vZero_mem_base
      (hfan g1 hg1).1 (hfan g1 hg1).2
    obtain ⟨y2, hy2, hS2⟩ := wireVec_append_one [g1] g2 (y1 :: base) hS1
      (List.mem_cons_of_mem y1 vZero_mem_base) (hfan g2 hg2).1 (hfan g2 hg2).2
    have hmem : vTarget ∈ y2 :: y1 :: base := by
      rw [← hout]
      exact hS2 C.output
    exact absurd rfl (not_reachable3 y1 y2 vTarget hy1 hy2 (oneStep_of_mem hmem))
  · rw [hgs] at hout
    have hg1 : g1 ∈ C.gates := by rw [hgs]; simp
    have hg2 : g2 ∈ C.gates := by rw [hgs]; simp
    have hg3 : g3 ∈ C.gates := by rw [hgs]; simp
    obtain ⟨y1, hy1, hS1⟩ := wireVec_append_one [] g1 base wireVec_nil vZero_mem_base
      (hfan g1 hg1).1 (hfan g1 hg1).2
    obtain ⟨y2, hy2, hS2⟩ := wireVec_append_one [g1] g2 (y1 :: base) hS1
      (List.mem_cons_of_mem y1 vZero_mem_base) (hfan g2 hg2).1 (hfan g2 hg2).2
    obtain ⟨y3, hy3, hS3⟩ := wireVec_append_one [g1, g2] g3 (y2 :: y1 :: base) hS2
      (List.mem_cons_of_mem y2 (List.mem_cons_of_mem y1 vZero_mem_base))
      (hfan g3 hg3).1 (hfan g3 hg3).2
    have hmem : vTarget ∈ y3 :: y2 :: y1 :: base := by
      rw [← hout]
      exact hS3 C.output
    rcases List.mem_cons.mp hmem with rfl | hmem2
    · exact absurd rfl (not_reachable3 y1 y2 vTarget hy1 hy2 hy3)
    · exact absurd rfl (not_reachable3 y1 y2 vTarget hy1 hy2 (oneStep_of_mem hmem2))
  · simp [Circuit.size, hgs]

end PEqualNP.Outside.L_clb_262

theorem PEqualNP.Outside.L_clb_262 :
    let A : Fin 5 → Fin 5 → Bool := fun u v => (31490048 : ℕ).testBit (5 * u.val + v.val)
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size = 4 ∧ PEqualNP.Represents.Represents A C) ∧
      ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents A C → 4 ≤ C.size := by
  refine ⟨⟨PEqualNP.Outside.L_clb_262.witnessCircuit,
    PEqualNP.Outside.L_clb_262.witnessCircuit_fanInTwo, rfl,
    PEqualNP.Outside.L_clb_262.witnessCircuit_represents⟩, ?_⟩
  exact PEqualNP.Outside.L_clb_262.lower_bound
