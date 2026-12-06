import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_271

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private def targetA : Fin 5 → Fin 5 → Bool :=
  fun u v => (32472001 : ℕ).testBit (5 * u.val + v.val)

private def witnessCircuit : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 5]⟩
      , ⟨GateOp.not, [10]⟩
      , ⟨GateOp.and, [0, 5]⟩
      , ⟨GateOp.or, [11, 12]⟩
      ]
    output := 13 }

private lemma witness_fanInTwo : FanInTwo witnessCircuit := by
  intro g hg
  simp only [witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

private lemma witness_size : witnessCircuit.size = 4 := rfl

private lemma witness_represents : Represents targetA witnessCircuit := by
  decide

private structure Vec6 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool

private def vFalse : Vec6 := ⟨false, false, false, false, false, false⟩

private def vTrue : Vec6 := ⟨true, true, true, true, true, true⟩

private def vNot (x : Vec6) : Vec6 :=
  ⟨!x.b0, !x.b1, !x.b2, !x.b3, !x.b4, !x.b5⟩

private def vAnd (x y : Vec6) : Vec6 :=
  ⟨x.b0 && y.b0, x.b1 && y.b1, x.b2 && y.b2, x.b3 && y.b3, x.b4 && y.b4, x.b5 && y.b5⟩

private def vOr (x y : Vec6) : Vec6 :=
  ⟨x.b0 || y.b0, x.b1 || y.b1, x.b2 || y.b2, x.b3 || y.b3, x.b4 || y.b4, x.b5 || y.b5⟩

private def vEq (x y : Vec6) : Bool :=
  (x.b0 == y.b0) && (x.b1 == y.b1) && (x.b2 == y.b2) &&
    (x.b3 == y.b3) && (x.b4 == y.b4) && (x.b5 == y.b5)

private lemma vEq_self (x : Vec6) : vEq x x = true := by
  cases x
  simp [vEq]

private lemma vEq_eq_true_iff (x y : Vec6) : vEq x y = true ↔ x = y := by
  cases x
  cases y
  simp [vEq, and_assoc]

private lemma vAnd_self (x : Vec6) : vAnd x x = x := by
  cases x
  simp [vAnd]

private lemma vOr_self (x : Vec6) : vOr x x = x := by
  cases x
  simp [vOr]

private lemma vAnd_comm (x y : Vec6) : vAnd x y = vAnd y x := by
  cases x
  cases y
  simp [vAnd, Bool.and_comm]

private lemma vOr_comm (x y : Vec6) : vOr x y = vOr y x := by
  cases x
  cases y
  simp [vOr, Bool.or_comm]

private lemma vNot_vFalse : vNot vFalse = vTrue := rfl

private def target6 : Vec6 := ⟨true, false, false, true, false, true⟩

private def base6 : List Vec6 :=
  [ ⟨false, false, false, false, false, false⟩
  , ⟨true, true, false, false, false, false⟩
  , ⟨false, false, true, true, false, false⟩
  , ⟨true, false, true, false, true, false⟩
  , ⟨false, true, false, true, false, true⟩
  , ⟨false, false, false, false, true, true⟩
  ]

private def step1 : List Vec6 :=
  [ ⟨false, false, false, false, false, false⟩
  , ⟨true, false, false, false, false, false⟩
  , ⟨false, true, false, false, false, false⟩
  , ⟨true, true, false, false, false, false⟩
  , ⟨false, false, true, false, false, false⟩
  , ⟨false, false, false, true, false, false⟩
  , ⟨false, false, true, true, false, false⟩
  , ⟨true, true, true, true, false, false⟩
  , ⟨false, false, false, false, true, false⟩
  , ⟨true, false, true, false, true, false⟩
  , ⟨true, true, true, false, true, false⟩
  , ⟨true, false, true, true, true, false⟩
  , ⟨false, false, false, false, false, true⟩
  , ⟨false, true, false, true, false, true⟩
  , ⟨true, true, false, true, false, true⟩
  , ⟨false, true, true, true, false, true⟩
  , ⟨false, false, false, false, true, true⟩
  , ⟨true, true, false, false, true, true⟩
  , ⟨true, false, true, false, true, true⟩
  , ⟨false, true, false, true, true, true⟩
  , ⟨false, false, true, true, true, true⟩
  , ⟨true, true, true, true, true, true⟩
  ]

private def mem6 (v : Vec6) (xs : List Vec6) : Bool :=
  xs.any (vEq v)

private lemma mem_of_mem6_eq_true {v : Vec6} {xs : List Vec6} (h : mem6 v xs = true) : v ∈ xs := by
  simp only [mem6, List.any_eq_true, vEq_eq_true_iff] at h
  rcases h with ⟨y, hy, rfl⟩
  exact hy

private lemma mem6_eq_true_of_mem {v : Vec6} {xs : List Vec6} (h : v ∈ xs) : mem6 v xs = true := by
  simp only [mem6, List.any_eq_true, vEq_eq_true_iff]
  exact ⟨v, h, rfl⟩

private def OneStep (S : List Vec6) (v : Vec6) : Prop :=
  (∃ a ∈ S, v = vNot a) ∨ (∃ a ∈ S, ∃ b ∈ S, v = vAnd a b ∨ v = vOr a b)

private lemma oneStep_of_mem {S : List Vec6} {v : Vec6} (hv : v ∈ S) : OneStep S v :=
  Or.inr ⟨v, hv, v, hv, Or.inl (vAnd_self v).symm⟩

private def UsesHead (x : Vec6) (S : List Vec6) (t : Vec6) : Prop :=
  t = vNot x ∨ ∃ b ∈ S, t = vAnd x b ∨ t = vOr x b

private lemma oneStep_cons {x : Vec6} {S : List Vec6} {t : Vec6} (h : OneStep (x :: S) t) :
    t = x ∨ OneStep S t ∨ UsesHead x S t := by
  rcases h with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, hab⟩
  · rcases List.mem_cons.mp ha with hax | ha'
    · rw [hax]
      exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl (Or.inl ⟨a, ha', rfl⟩))
  · rcases List.mem_cons.mp ha with hax | ha' <;> rcases List.mem_cons.mp hb with hbx | hb'
    · rw [hax, hbx] at hab
      rcases hab with rfl | rfl
      · exact Or.inl (vAnd_self x)
      · exact Or.inl (vOr_self x)
    · rw [hax] at hab
      exact Or.inr (Or.inr (Or.inr ⟨b, hb', hab⟩))
    · rw [hbx] at hab
      rcases hab with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨a, ha', Or.inl (vAnd_comm a x)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a, ha', Or.inr (vOr_comm a x)⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨a, ha', b, hb', hab⟩))

private def canUse (x : Vec6) (S : List Vec6) (t : Vec6) : Bool :=
  vEq (vNot x) t || S.any (fun b => vEq (vAnd x b) t || vEq (vOr x b) t)

private lemma canUse_of_usesHead {x : Vec6} {S : List Vec6} {t : Vec6} (h : UsesHead x S t) :
    canUse x S t = true := by
  rcases h with rfl | ⟨b, hb, rfl | rfl⟩
  · simp [canUse, vEq_self]
  · simp only [canUse, Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨b, hb, Or.inl (vEq_self _)⟩
  · simp only [canUse, Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨b, hb, Or.inr (vEq_self _)⟩

private def step2List (g1 : Vec6) : List Vec6 :=
  vNot g1 :: (base6.map (vAnd g1) ++ base6.map (vOr g1) ++ step1)

private def checkStep1Closed : Bool :=
  base6.all (fun a => mem6 (vNot a) step1) &&
    base6.all (fun a => base6.all (fun b => mem6 (vAnd a b) step1 && mem6 (vOr a b) step1))

private lemma checkStep1Closed_eq_true : checkStep1Closed = true := by decide

private lemma mem_step1_of_oneStep {v : Vec6} (h : OneStep base6 v) : v ∈ step1 := by
  have hc := checkStep1Closed_eq_true
  simp only [checkStep1Closed, Bool.and_eq_true, List.all_eq_true] at hc
  rcases h with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl | rfl⟩
  · exact mem_of_mem6_eq_true (hc.1 a ha)
  · exact mem_of_mem6_eq_true (hc.2 a ha b hb).1
  · exact mem_of_mem6_eq_true (hc.2 a ha b hb).2

private lemma target6_not_mem_step1 : target6 ∉ step1 := by
  intro h
  have h1 : mem6 target6 step1 = true := mem6_eq_true_of_mem h
  have h2 : mem6 target6 step1 = false := by decide
  rw [h2] at h1
  exact Bool.noConfusion h1

private def checkNo2 : Bool :=
  step1.all (fun g1 => !canUse g1 base6 target6)

private lemma checkNo2_eq_true : checkNo2 = true := by decide

private def checkNo3 : Bool :=
  step1.all (fun g1 => (step2List g1).all (fun g2 => !canUse g2 (g1 :: base6) target6))

private lemma checkNo3_eq_true : checkNo3 = true := by decide

private lemma not_oneStep_base6_target6 : ¬ OneStep base6 target6 :=
  fun h => target6_not_mem_step1 (mem_step1_of_oneStep h)

private lemma not_oneStep_1_target6 {g1 : Vec6} (hg1 : g1 ∈ step1) :
    ¬ OneStep (g1 :: base6) target6 := by
  intro h
  rcases oneStep_cons h with rfl | hbase | huse
  · exact target6_not_mem_step1 hg1
  · exact not_oneStep_base6_target6 hbase
  · have h1 := canUse_of_usesHead huse
    have hc := checkNo2_eq_true
    simp only [checkNo2, List.all_eq_true, Bool.not_eq_true'] at hc
    rw [hc g1 hg1] at h1
    exact Bool.noConfusion h1

private lemma mem_step2List {g1 g2 : Vec6} (hg1 : g1 ∈ step1) (h2 : OneStep (g1 :: base6) g2) :
    g2 ∈ step2List g1 := by
  rcases oneStep_cons h2 with rfl | hbase | huse
  · simp [step2List, hg1]
  · simp [step2List, mem_step1_of_oneStep hbase]
  · rcases huse with rfl | ⟨b, hb, rfl | rfl⟩
    · simp [step2List]
    · simp only [step2List, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inl (Or.inl ⟨b, hb, rfl⟩))
    · simp only [step2List, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inl (Or.inr ⟨b, hb, rfl⟩))

private lemma not_oneStep_2_target6 {g1 g2 : Vec6}
    (h1 : OneStep base6 g1) (h2 : OneStep (g1 :: base6) g2) :
    ¬ OneStep (g2 :: g1 :: base6) target6 := by
  have hg1 : g1 ∈ step1 := mem_step1_of_oneStep h1
  have hg2 : g2 ∈ step2List g1 := mem_step2List hg1 h2
  intro h3
  rcases oneStep_cons h3 with rfl | h12 | huse
  · exact not_oneStep_1_target6 hg1 h2
  · exact not_oneStep_1_target6 hg1 h12
  · have hu := canUse_of_usesHead huse
    have hc := checkNo3_eq_true
    simp only [checkNo3, List.all_eq_true, Bool.not_eq_true'] at hc
    rw [hc g1 hg1 g2 hg2] at hu
    exact Bool.noConfusion hu

private def gateStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private def evalWires (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl gateStep x

private lemma evalWires_length (gs : List Gate) (x : List Bool) :
    (evalWires gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [evalWires]
  | cons g gs ih =>
    simp only [evalWires, List.foldl_cons] at ih ⊢
    rw [ih, gateStep, List.length_append, List.length_cons, List.length_nil, List.length_cons]
    omega

private lemma evalWires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    evalWires (gs ++ [g]) x = gateStep (evalWires gs x) g := by
  simp [evalWires, List.foldl_append]

private lemma oneEach_length (u v : Fin 5) : (oneEach u v).length = 10 := by
  simp [oneEach]

private lemma getD_append_singleton {w : List Bool} {b : Bool} {i : ℕ} :
    (w ++ [b]).getD i false =
      if i < w.length then w.getD i false
      else if i = w.length then b
      else false := by
  by_cases hlt : i < w.length
  · simp only [hlt, ite_true]
    rw [List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left hlt, List.getD_eq_getElem _ _ hlt]
  · simp only [hlt, ite_false]
    by_cases heq : i = w.length
    · subst heq
      simp only [ite_true]
      rw [List.getD_eq_getElem _ _ (by simp),
        List.getElem_append_right (le_refl _)]
      simp
    · simp only [heq, ite_false]
      rw [List.getD_eq_default _ _ (by simp; omega)]

private def wireVec (gs : List Gate) (i : ℕ) : Vec6 :=
  ⟨(evalWires gs (oneEach (0 : Fin 5) (0 : Fin 5))).getD i false,
   (evalWires gs (oneEach (0 : Fin 5) (1 : Fin 5))).getD i false,
   (evalWires gs (oneEach (1 : Fin 5) (0 : Fin 5))).getD i false,
   (evalWires gs (oneEach (1 : Fin 5) (1 : Fin 5))).getD i false,
   (evalWires gs (oneEach (2 : Fin 5) (0 : Fin 5))).getD i false,
   (evalWires gs (oneEach (2 : Fin 5) (1 : Fin 5))).getD i false⟩

private def gateVec (gs : List Gate) (g : Gate) : Vec6 :=
  ⟨g.op.eval (g.inputs.map (fun i => (evalWires gs (oneEach (0 : Fin 5) (0 : Fin 5))).getD i false)),
   g.op.eval (g.inputs.map (fun i => (evalWires gs (oneEach (0 : Fin 5) (1 : Fin 5))).getD i false)),
   g.op.eval (g.inputs.map (fun i => (evalWires gs (oneEach (1 : Fin 5) (0 : Fin 5))).getD i false)),
   g.op.eval (g.inputs.map (fun i => (evalWires gs (oneEach (1 : Fin 5) (1 : Fin 5))).getD i false)),
   g.op.eval (g.inputs.map (fun i => (evalWires gs (oneEach (2 : Fin 5) (0 : Fin 5))).getD i false)),
   g.op.eval (g.inputs.map (fun i => (evalWires gs (oneEach (2 : Fin 5) (1 : Fin 5))).getD i false))⟩

private lemma wireVec_append_singleton (gs : List Gate) (g : Gate) (i : ℕ) :
    wireVec (gs ++ [g]) i =
      if i < 10 + gs.length then wireVec gs i
      else if i = 10 + gs.length then gateVec gs g
      else vFalse := by
  have hlen : ∀ u v : Fin 5, (evalWires gs (oneEach u v)).length = 10 + gs.length := fun u v => by
    rw [evalWires_length, oneEach_length]
  by_cases hlt : i < 10 + gs.length
  · simp only [hlt, ite_true, wireVec, evalWires_append_singleton, gateStep, getD_append_singleton,
      hlen]
  · by_cases heq : i = 10 + gs.length
    · subst heq
      simp only [Nat.lt_irrefl, ite_false, ite_true, wireVec, gateVec, evalWires_append_singleton,
        gateStep, getD_append_singleton, hlen]
    · simp only [hlt, heq, ite_false, wireVec, vFalse, evalWires_append_singleton, gateStep,
        getD_append_singleton, hlen]

private lemma gateVec_oneStep {gs : List Gate} {g : Gate} {S : List Vec6}
    (h0 : vFalse ∈ S)
    (hS : ∀ i : ℕ, wireVec gs i ∈ S)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    OneStep S (gateVec gs g) := by
  rcases hg with ⟨hop, hlen⟩
  rcases g with ⟨op, ins⟩
  dsimp only at hop hlen
  match ins with
  | [] =>
    rcases hop with rfl | rfl | rfl
    · refine Or.inl ⟨vFalse, h0, ?_⟩
      rfl
    · refine Or.inr ⟨vFalse, h0, vFalse, h0, Or.inl ?_⟩
      rfl
    · refine Or.inl ⟨vFalse, h0, ?_⟩
      rfl
  | [a] =>
    rcases hop with rfl | rfl | rfl
    · refine Or.inr ⟨wireVec gs a, hS a, wireVec gs a, hS a, Or.inl ?_⟩
      simp [gateVec, wireVec, GateOp.eval, vAnd]
    · refine Or.inr ⟨wireVec gs a, hS a, wireVec gs a, hS a, Or.inr ?_⟩
      simp [gateVec, wireVec, GateOp.eval, vOr]
    · refine Or.inl ⟨wireVec gs a, hS a, ?_⟩
      simp [gateVec, wireVec, GateOp.eval, vNot]
  | [a, b] =>
    rcases hop with rfl | rfl | rfl
    · refine Or.inr ⟨wireVec gs a, hS a, wireVec gs b, hS b, Or.inl ?_⟩
      simp [gateVec, wireVec, GateOp.eval, vAnd]
    · refine Or.inr ⟨wireVec gs a, hS a, wireVec gs b, hS b, Or.inr ?_⟩
      simp [gateVec, wireVec, GateOp.eval, vOr]
    · refine Or.inl ⟨wireVec gs a, hS a, ?_⟩
      simp [gateVec, wireVec, GateOp.eval, vNot]
  | _ :: _ :: _ :: _ =>
    simp at hlen

private lemma wireVec_append_mem {gs : List Gate} {g : Gate} {S : List Vec6}
    (h0 : vFalse ∈ S) (hS : ∀ i : ℕ, wireVec gs i ∈ S) (i : ℕ) :
    wireVec (gs ++ [g]) i ∈ gateVec gs g :: S := by
  rw [wireVec_append_singleton]
  split_ifs
  · exact List.mem_cons_of_mem _ (hS i)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ h0

private lemma wireVec_nil_mem (i : ℕ) : wireVec [] i ∈ base6 := by
  by_cases hi : i < 10
  · interval_cases i <;> exact mem_of_mem6_eq_true (by decide)
  · have hge : ∀ u v : Fin 5, (oneEach u v).length ≤ i := fun u v => by
      rw [oneEach_length]; omega
    have hEq : wireVec [] i = vFalse := by
      simp only [wireVec, evalWires, List.foldl_nil, vFalse]
      rw [List.getD_eq_default _ _ (hge 0 0),
        List.getD_eq_default _ _ (hge 0 1),
        List.getD_eq_default _ _ (hge 1 0),
        List.getD_eq_default _ _ (hge 1 1),
        List.getD_eq_default _ _ (hge 2 0),
        List.getD_eq_default _ _ (hge 2 1)]
    rw [hEq]
    simp [base6, vFalse]

private lemma wireVec_of_represents {C : Circuit} (hrep : Represents targetA C) :
    wireVec C.gates C.output = target6 := by
  have h00 : (evalWires C.gates (oneEach 0 0)).getD C.output false = targetA 0 0 := hrep 0 0
  have h01 : (evalWires C.gates (oneEach 0 1)).getD C.output false = targetA 0 1 := hrep 0 1
  have h10 : (evalWires C.gates (oneEach 1 0)).getD C.output false = targetA 1 0 := hrep 1 0
  have h11 : (evalWires C.gates (oneEach 1 1)).getD C.output false = targetA 1 1 := hrep 1 1
  have h20 : (evalWires C.gates (oneEach 2 0)).getD C.output false = targetA 2 0 := hrep 2 0
  have h21 : (evalWires C.gates (oneEach 2 1)).getD C.output false = targetA 2 1 := hrep 2 1
  simp only [wireVec, h00, h01, h10, h11, h20, h21]
  exact (vEq_eq_true_iff _ _).mp (by decide)

private lemma lower_bound (C : Circuit) (hfan : FanInTwo C) (hrep : Represents targetA C) :
    4 ≤ C.size := by
  have h0 : vFalse ∈ base6 := by simp [base6, vFalse]
  have hout : wireVec C.gates C.output = target6 := wireVec_of_represents hrep
  rcases C with ⟨gs, out⟩
  dsimp only [Circuit.size] at hout ⊢
  dsimp only [FanInTwo] at hfan
  match gs with
  | [] =>
    have hm : target6 ∈ base6 := hout ▸ wireVec_nil_mem out
    exact False.elim (not_oneStep_base6_target6 (oneStep_of_mem hm))
  | [g0] =>
    have hg0 := hfan g0 (by simp)
    have hs0 : OneStep base6 (gateVec [] g0) := gateVec_oneStep h0 wireVec_nil_mem hg0
    have hm : target6 ∈ gateVec [] g0 :: base6 := by
      have := wireVec_append_mem (gs := []) (g := g0) h0 wireVec_nil_mem out
      simpa [hout] using this
    exact False.elim (not_oneStep_1_target6 (mem_step1_of_oneStep hs0) (oneStep_of_mem hm))
  | [g0, g1] =>
    have hg0 := hfan g0 (by simp)
    have hg1 := hfan g1 (by simp)
    have hs0 : OneStep base6 (gateVec [] g0) := gateVec_oneStep h0 wireVec_nil_mem hg0
    have hw1 : ∀ i, wireVec [g0] i ∈ gateVec [] g0 :: base6 := fun i =>
      wireVec_append_mem (gs := []) (g := g0) h0 wireVec_nil_mem i
    have h01 : vFalse ∈ gateVec [] g0 :: base6 := List.mem_cons_of_mem _ h0
    have hs1 : OneStep (gateVec [] g0 :: base6) (gateVec [g0] g1) :=
      gateVec_oneStep h01 hw1 hg1
    have hm : target6 ∈ gateVec [g0] g1 :: gateVec [] g0 :: base6 := by
      have := wireVec_append_mem (gs := [g0]) (g := g1) h01 hw1 out
      simpa [hout] using this
    exact False.elim (not_oneStep_2_target6 hs0 hs1 (oneStep_of_mem hm))
  | [g0, g1, g2] =>
    have hg0 := hfan g0 (by simp)
    have hg1 := hfan g1 (by simp)
    have hg2 := hfan g2 (by simp)
    have hs0 : OneStep base6 (gateVec [] g0) := gateVec_oneStep h0 wireVec_nil_mem hg0
    have hw1 : ∀ i, wireVec [g0] i ∈ gateVec [] g0 :: base6 := fun i =>
      wireVec_append_mem (gs := []) (g := g0) h0 wireVec_nil_mem i
    have h01 : vFalse ∈ gateVec [] g0 :: base6 := List.mem_cons_of_mem _ h0
    have hs1 : OneStep (gateVec [] g0 :: base6) (gateVec [g0] g1) :=
      gateVec_oneStep h01 hw1 hg1
    have hw2 : ∀ i, wireVec [g0, g1] i ∈ gateVec [g0] g1 :: gateVec [] g0 :: base6 := fun i =>
      wireVec_append_mem (gs := [g0]) (g := g1) h01 hw1 i
    have h02 : vFalse ∈ gateVec [g0] g1 :: gateVec [] g0 :: base6 := List.mem_cons_of_mem _ h01
    have hs2 : OneStep (gateVec [g0] g1 :: gateVec [] g0 :: base6) (gateVec [g0, g1] g2) :=
      gateVec_oneStep h02 hw2 hg2
    have hm : target6 ∈ gateVec [g0, g1] g2 :: gateVec [g0] g1 :: gateVec [] g0 :: base6 := by
      have := wireVec_append_mem (gs := [g0, g1]) (g := g2) h02 hw2 out
      simpa [hout] using this
    rcases List.mem_cons.mp hm with hEq | hrest
    · exact False.elim (not_oneStep_2_target6 hs0 hs1 (hEq ▸ hs2))
    · exact False.elim (not_oneStep_2_target6 hs0 hs1 (oneStep_of_mem hrest))
  | _ :: _ :: _ :: _ :: _ =>
    simp

end PEqualNP.Outside.L_clb_271

theorem PEqualNP.Outside.L_clb_271 :
  let A : Fin 5 → Fin 5 → Bool := fun u v => (32472001 : ℕ).testBit (5 * u.val + v.val)
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size = 4 ∧ PEqualNP.Represents.Represents A C) ∧
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents A C → 4 ≤ C.size := by
  exact ⟨⟨PEqualNP.Outside.L_clb_271.witnessCircuit,
    PEqualNP.Outside.L_clb_271.witness_fanInTwo,
    PEqualNP.Outside.L_clb_271.witness_size,
    PEqualNP.Outside.L_clb_271.witness_represents⟩,
    PEqualNP.Outside.L_clb_271.lower_bound⟩
