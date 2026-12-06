import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_265

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private def tableA : Fin 5 → Fin 5 → Bool :=
  fun u v => (31491105 : ℕ).testBit (5 * u.val + v.val)

private def witness : Circuit :=
  { gates :=
      [ { op := GateOp.or, inputs := [4, 5] },
        { op := GateOp.and, inputs := [4, 5] },
        { op := GateOp.not, inputs := [11] },
        { op := GateOp.and, inputs := [10, 12] } ],
    output := 13 }

private lemma witness_fanInTwo : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

private lemma witness_represents : Represents tableA witness := by
  decide

private lemma upper :
    ∃ C : Circuit, FanInTwo C ∧ C.size = 4 ∧ Represents tableA C :=
  ⟨witness, witness_fanInTwo, rfl, witness_represents⟩

private abbrev V6 := Bool × Bool × Bool × Bool × Bool × Bool

private def vFalse : V6 := (false, false, false, false, false, false)

private def vNot (a : V6) : V6 :=
  (!a.1, !a.2.1, !a.2.2.1, !a.2.2.2.1, !a.2.2.2.2.1, !a.2.2.2.2.2)

private def vAnd (a b : V6) : V6 :=
  (a.1 && b.1, a.2.1 && b.2.1, a.2.2.1 && b.2.2.1,
   a.2.2.2.1 && b.2.2.2.1, a.2.2.2.2.1 && b.2.2.2.2.1, a.2.2.2.2.2 && b.2.2.2.2.2)

private def vOr (a b : V6) : V6 :=
  (a.1 || b.1, a.2.1 || b.2.1, a.2.2.1 || b.2.2.1,
   a.2.2.2.1 || b.2.2.2.1, a.2.2.2.2.1 || b.2.2.2.2.1, a.2.2.2.2.2 || b.2.2.2.2.2)

private def vEq (a b : V6) : Bool :=
  (a.1 == b.1) && (a.2.1 == b.2.1) && (a.2.2.1 == b.2.2.1) &&
  (a.2.2.2.1 == b.2.2.2.1) && (a.2.2.2.2.1 == b.2.2.2.2.1) && (a.2.2.2.2.2 == b.2.2.2.2.2)

private lemma vEq_iff (a b : V6) : vEq a b = true ↔ a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6⟩
  simp [vEq, Prod.mk.injEq, and_assoc]

private lemma vAnd_self (a : V6) : vAnd a a = a := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6⟩
  simp [vAnd]

private lemma vOr_self (a : V6) : vOr a a = a := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6⟩
  simp [vOr]

private lemma vAnd_comm (a b : V6) : vAnd a b = vAnd b a := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6⟩
  simp [vAnd, Bool.and_comm]

private lemma vOr_comm (a b : V6) : vOr a b = vOr b a := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6⟩
  simp [vOr, Bool.or_comm]

private def target6 : V6 := (true, false, true, false, false, true)

private def base6 : List V6 :=
  [ (false, false, false, false, false, false),
    (true,  true,  false, false, false, false),
    (false, false, true,  true,  false, false),
    (true,  false, true,  false, true,  false),
    (false, true,  false, true,  false, true),
    (false, false, false, false, true,  true) ]

private def g1New : List V6 :=
  [ (true,  false, false, false, false, false),
    (false, true,  false, false, false, false),
    (false, false, true,  false, false, false),
    (false, false, false, true,  false, false),
    (true,  true,  true,  true,  false, false),
    (false, false, false, false, true,  false),
    (true,  true,  true,  false, true,  false),
    (true,  false, true,  true,  true,  false),
    (false, false, false, false, false, true),
    (true,  true,  false, true,  false, true),
    (false, true,  true,  true,  false, true),
    (true,  true,  false, false, true,  true),
    (true,  false, true,  false, true,  true),
    (false, true,  false, true,  true,  true),
    (false, false, true,  true,  true,  true),
    (true,  true,  true,  true,  true,  true) ]

private def oneGate (S : List V6) (y : V6) : Prop :=
  (∃ a ∈ S, y = vNot a) ∨
  (∃ a ∈ S, ∃ b ∈ S, y = vAnd a b ∨ y = vOr a b)

private lemma oneGate_of_mem {S : List V6} {y : V6} (hy : y ∈ S) : oneGate S y :=
  Or.inr ⟨y, hy, y, hy, Or.inl (vAnd_self y).symm⟩

private lemma oneGate_mono {S T : List V6} (hST : ∀ x ∈ S, x ∈ T) {y : V6}
    (hy : oneGate S y) : oneGate T y := by
  rcases hy with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, h⟩
  · exact Or.inl ⟨a, hST a ha, rfl⟩
  · exact Or.inr ⟨a, hST a ha, b, hST b hb, h⟩

private def pairsAll {α : Type} : List α → (α → α → Bool) → Bool
  | [], _ => true
  | a :: t, p => t.all (fun b => p a b) && pairsAll t p

private lemma pairsAll_sound {α : Type} {S : List α} {p : α → α → Bool}
    (hsym : ∀ a b, p a b = p b a)
    (hdiag : ∀ a ∈ S, p a a = true)
    (hp : pairsAll S p = true) :
    ∀ a ∈ S, ∀ b ∈ S, p a b = true := by
  induction S with
  | nil =>
    intro a ha
    cases ha
  | cons x t ih =>
    simp only [pairsAll, Bool.and_eq_true, List.all_eq_true] at hp
    intro a ha b hb
    rcases List.mem_cons.mp ha with rfl | hat
    · rcases List.mem_cons.mp hb with rfl | hbt
      · exact hdiag _ (List.mem_cons_self ..)
      · exact hp.1 b hbt
    · rcases List.mem_cons.mp hb with rfl | hbt
      · rw [hsym]
        exact hp.1 a hat
      · exact ih (fun c hc => hdiag c (List.mem_cons_of_mem x hc)) hp.2 a hat b hbt

private def oneGateAll (S : List V6) (p : V6 → Bool) : Bool :=
  S.all (fun a => p a && p (vNot a)) &&
  pairsAll S (fun a b => p (vAnd a b) && p (vOr a b))

private lemma oneGateAll_mem {S : List V6} {p : V6 → Bool}
    (h : oneGateAll S p = true) {a : V6} (ha : a ∈ S) : p a = true := by
  simp only [oneGateAll, Bool.and_eq_true, List.all_eq_true] at h
  exact (h.1 a ha).1

private lemma oneGateAll_sound {S : List V6} {p : V6 → Bool}
    (h : oneGateAll S p = true) {y : V6} (hy : oneGate S y) : p y = true := by
  simp only [oneGateAll, Bool.and_eq_true, List.all_eq_true] at h
  have hpairs : ∀ a ∈ S, ∀ b ∈ S, (p (vAnd a b) && p (vOr a b)) = true := by
    apply pairsAll_sound
    · intro a b
      rw [vAnd_comm, vOr_comm]
    · intro a ha
      rw [vAnd_self, vOr_self, (h.1 a ha).1]
      rfl
    · exact h.2
  rcases hy with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl | rfl⟩
  · exact (h.1 a ha).2
  · exact (Bool.and_eq_true _ _ |>.mp (hpairs a ha b hb)).1
  · exact (Bool.and_eq_true _ _ |>.mp (hpairs a ha b hb)).2

private def badX2 (S : List V6) (x : V6) : Bool :=
  vEq (vNot x) target6 || vEq x target6 ||
  S.any (fun a => vEq (vAnd x a) target6 || vEq (vOr x a) target6)

private def inG1 (x : V6) : Bool :=
  base6.any (vEq x) || g1New.any (vEq x)

private def checkS (S : List V6) : Bool :=
  oneGateAll S (fun x => !badX2 S x)

private def checkAll : Bool :=
  oneGateAll base6 inG1 && checkS base6 && g1New.all (fun x => checkS (x :: base6))

private lemma checkAll_true : checkAll = true := by
  decide

private lemma not_oneGate_target_of_checkS {S : List V6} (hS : checkS S = true) :
    ¬ oneGate S target6 := by
  intro ht
  rcases ht with ⟨a, ha, heq⟩ | ⟨a, ha, b, hb, heq⟩
  · have hfa : badX2 S a = false := by
      have := oneGateAll_mem hS ha
      simpa using this
    have hta : badX2 S a = true := by
      simp [badX2, (vEq_iff _ _).mpr heq.symm]
    exact Bool.false_ne_true (hfa.symm.trans hta)
  · have hfa : badX2 S a = false := by
      have := oneGateAll_mem hS ha
      simpa using this
    have hta : badX2 S a = true := by
      simp only [badX2, Bool.or_eq_true, List.any_eq_true]
      right
      refine ⟨b, hb, ?_⟩
      rcases heq with h | h
      · left
        exact (vEq_iff _ _).mpr h.symm
      · right
        exact (vEq_iff _ _).mpr h.symm
    exact Bool.false_ne_true (hfa.symm.trans hta)

private lemma badX2_of_cons {S : List V6} {y2 : V6}
    (hno : ¬ oneGate S target6) (h3 : oneGate (y2 :: S) target6) :
    badX2 S y2 = true := by
  rcases h3 with ⟨a, ha, heq⟩ | ⟨a, ha, b, hb, heq⟩
  · rcases List.mem_cons.mp ha with rfl | haS
    · simp [badX2, (vEq_iff _ _).mpr heq.symm]
    · exact False.elim (hno (Or.inl ⟨a, haS, heq⟩))
  · rcases List.mem_cons.mp ha with rfl | haS
    · rcases List.mem_cons.mp hb with rfl | hbS
      · rcases heq with h | h
        · rw [vAnd_self] at h
          simp [badX2, (vEq_iff _ _).mpr h.symm]
        · rw [vOr_self] at h
          simp [badX2, (vEq_iff _ _).mpr h.symm]
      · simp only [badX2, Bool.or_eq_true, List.any_eq_true]
        right
        refine ⟨b, hbS, ?_⟩
        rcases heq with h | h
        · left
          exact (vEq_iff _ _).mpr h.symm
        · right
          exact (vEq_iff _ _).mpr h.symm
    · rcases List.mem_cons.mp hb with rfl | hbS
      · simp only [badX2, Bool.or_eq_true, List.any_eq_true]
        right
        refine ⟨a, haS, ?_⟩
        rcases heq with h | h
        · left
          rw [vAnd_comm] at h
          exact (vEq_iff _ _).mpr h.symm
        · right
          rw [vOr_comm] at h
          exact (vEq_iff _ _).mpr h.symm
      · exact False.elim (hno (Or.inr ⟨a, haS, b, hbS, heq⟩))

private lemma checkS_sound {S : List V6} (hS : checkS S = true) {y2 : V6}
    (h2 : oneGate S y2) (h3 : oneGate (y2 :: S) target6) : False := by
  have hno := not_oneGate_target_of_checkS hS
  have htrue := badX2_of_cons hno h3
  have hfalse : badX2 S y2 = false := by
    have := oneGateAll_sound hS h2
    simpa using this
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

private lemma not_reachable3 {y1 y2 : V6}
    (h1 : oneGate base6 y1)
    (h2 : oneGate (y1 :: base6) y2)
    (h3 : oneGate (y2 :: y1 :: base6) target6) : False := by
  have hAll := checkAll_true
  simp only [checkAll, Bool.and_eq_true, List.all_eq_true] at hAll
  have hg1 : inG1 y1 = true := oneGateAll_sound hAll.1.1 h1
  simp only [inG1, Bool.or_eq_true, List.any_eq_true] at hg1
  rcases hg1 with ⟨b, hb, hEq⟩ | ⟨b, hb, hEq⟩
  · have hy1 : y1 ∈ base6 := ((vEq_iff _ _).mp hEq).symm ▸ hb
    have hsub : ∀ x ∈ y1 :: base6, x ∈ base6 := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hy1
      · exact hx'
    have h2' : oneGate base6 y2 := oneGate_mono hsub h2
    have hsub2 : ∀ x ∈ y2 :: y1 :: base6, x ∈ y2 :: base6 := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem y2 (hsub x hx')
    have h3' : oneGate (y2 :: base6) target6 := oneGate_mono hsub2 h3
    exact checkS_sound hAll.1.2 h2' h3'
  · have hy1 : y1 ∈ g1New := ((vEq_iff _ _).mp hEq).symm ▸ hb
    exact checkS_sound (hAll.2 y1 hy1) h2 h3

private def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma getD_append_singleton (w : List Bool) (b : Bool) (i : ℕ) :
    (w ++ [b]).getD i false =
      if i < w.length then w.getD i false
      else if i = w.length then b
      else false := by
  induction w generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ k => rfl
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons,
        Nat.succ_lt_succ_iff, Nat.add_right_cancel_iff]
      exact ih k

private lemma getD_eq_false_of_le (w : List Bool) {i : ℕ} (h : w.length ≤ i) :
    w.getD i false = false := by
  induction w generalizing i with
  | nil => rfl
  | cons a t ih =>
    cases i with
    | zero => simp at h
    | succ k =>
      simp only [List.getD_cons_succ]
      exact ih (Nat.le_of_succ_le_succ h)

private def wire6 (w00 w01 w10 w11 w40 w41 : List Bool) (i : ℕ) : V6 :=
  (w00.getD i false, w01.getD i false, w10.getD i false,
   w11.getD i false, w40.getD i false, w41.getD i false)

private lemma step_gate_v6
    {w00 w01 w10 w11 w40 w41 : List Bool} {S : List V6}
    (h0 : vFalse ∈ S)
    (hw : ∀ i, wire6 w00 w01 w10 w11 w40 w41 i ∈ S)
    {g : Gate}
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) :
    oneGate S
      (g.op.eval (g.inputs.map fun i => w00.getD i false),
       g.op.eval (g.inputs.map fun i => w01.getD i false),
       g.op.eval (g.inputs.map fun i => w10.getD i false),
       g.op.eval (g.inputs.map fun i => w11.getD i false),
       g.op.eval (g.inputs.map fun i => w40.getD i false),
       g.op.eval (g.inputs.map fun i => w41.getD i false)) := by
  have hinputs : g.inputs = [] ∨ (∃ i, g.inputs = [i]) ∨ (∃ i j, g.inputs = [i, j]) := by
    cases hi : g.inputs with
    | nil => exact Or.inl rfl
    | cons i t =>
      cases ht : t with
      | nil => exact Or.inr (Or.inl ⟨i, rfl⟩)
      | cons j r =>
        cases hr : r with
        | nil => exact Or.inr (Or.inr ⟨i, j, rfl⟩)
        | cons _ _ =>
          rw [hi, ht, hr] at hlen
          simp at hlen
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · rw [hop]
    rcases hinputs with h | ⟨i, h⟩ | ⟨i, j, h⟩
    · rw [h]
      exact Or.inl ⟨vFalse, h0, rfl⟩
    · rw [h]
      simpa [GateOp.eval, wire6] using oneGate_of_mem (hw i)
    · rw [h]
      exact Or.inr ⟨wire6 w00 w01 w10 w11 w40 w41 i, hw i,
        wire6 w00 w01 w10 w11 w40 w41 j, hw j, Or.inl (by simp [GateOp.eval, vAnd, wire6])⟩
  · rw [hop]
    rcases hinputs with h | ⟨i, h⟩ | ⟨i, j, h⟩
    · rw [h]
      simpa [GateOp.eval, vFalse] using oneGate_of_mem h0
    · rw [h]
      simpa [GateOp.eval, wire6] using oneGate_of_mem (hw i)
    · rw [h]
      exact Or.inr ⟨wire6 w00 w01 w10 w11 w40 w41 i, hw i,
        wire6 w00 w01 w10 w11 w40 w41 j, hw j, Or.inr (by simp [GateOp.eval, vOr, wire6])⟩
  · rw [hop]
    rcases hinputs with h | ⟨i, h⟩ | ⟨i, j, h⟩
    · rw [h]
      exact Or.inl ⟨vFalse, h0, rfl⟩
    · rw [h]
      exact Or.inl ⟨wire6 w00 w01 w10 w11 w40 w41 i, hw i,
        by simp [GateOp.eval, vNot, wire6]⟩
    · rw [h]
      exact Or.inl ⟨wire6 w00 w01 w10 w11 w40 w41 i, hw i,
        by simp [GateOp.eval, vNot, wire6]⟩

private lemma step_invariant
    {w00 w01 w10 w11 w40 w41 : List Bool} {L : ℕ} {S : List V6}
    (hl00 : w00.length = L) (hl01 : w01.length = L) (hl10 : w10.length = L)
    (hl11 : w11.length = L) (hl40 : w40.length = L) (hl41 : w41.length = L)
    (h0 : vFalse ∈ S)
    (hw : ∀ i, wire6 w00 w01 w10 w11 w40 w41 i ∈ S)
    {g : Gate}
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) :
    ∃ y : V6, oneGate S y ∧
      (stepW w00 g).length = L + 1 ∧ (stepW w01 g).length = L + 1 ∧
      (stepW w10 g).length = L + 1 ∧ (stepW w11 g).length = L + 1 ∧
      (stepW w40 g).length = L + 1 ∧ (stepW w41 g).length = L + 1 ∧
      ∀ i, wire6 (stepW w00 g) (stepW w01 g) (stepW w10 g)
        (stepW w11 g) (stepW w40 g) (stepW w41 g) i ∈ y :: S := by
  let y : V6 :=
    (g.op.eval (g.inputs.map fun i => w00.getD i false),
     g.op.eval (g.inputs.map fun i => w01.getD i false),
     g.op.eval (g.inputs.map fun i => w10.getD i false),
     g.op.eval (g.inputs.map fun i => w11.getD i false),
     g.op.eval (g.inputs.map fun i => w40.getD i false),
     g.op.eval (g.inputs.map fun i => w41.getD i false))
  refine ⟨y, step_gate_v6 h0 hw hop hlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [stepW, hl00]
  · simp [stepW, hl01]
  · simp [stepW, hl10]
  · simp [stepW, hl11]
  · simp [stepW, hl40]
  · simp [stepW, hl41]
  · intro i
    simp only [wire6, stepW, getD_append_singleton, hl00, hl01, hl10, hl11, hl40, hl41]
    by_cases hlt : i < L
    · simp only [hlt, ite_true]
      exact List.mem_cons_of_mem y (hw i)
    · simp only [hlt, ite_false]
      by_cases heq : i = L
      · simp only [heq, ite_true]
        exact List.mem_cons_self ..
      · simp only [heq, ite_false]
        exact List.mem_cons_of_mem y h0

private def x00 : List Bool := oneEach (0 : Fin 5) (0 : Fin 5)
private def x01 : List Bool := oneEach (0 : Fin 5) (1 : Fin 5)
private def x10 : List Bool := oneEach (1 : Fin 5) (0 : Fin 5)
private def x11 : List Bool := oneEach (1 : Fin 5) (1 : Fin 5)
private def x40 : List Bool := oneEach (4 : Fin 5) (0 : Fin 5)
private def x41 : List Bool := oneEach (4 : Fin 5) (1 : Fin 5)

private lemma x00_len : x00.length = 10 := by decide
private lemma x01_len : x01.length = 10 := by decide
private lemma x10_len : x10.length = 10 := by decide
private lemma x11_len : x11.length = 10 := by decide
private lemma x40_len : x40.length = 10 := by decide
private lemma x41_len : x41.length = 10 := by decide

private lemma base_wire6 (i : ℕ) : wire6 x00 x01 x10 x11 x40 x41 i ∈ base6 := by
  by_cases hi : i < 10
  · interval_cases i <;> decide
  · have hle : 10 ≤ i := Nat.le_of_not_lt hi
    have h00 : x00.getD i false = false := getD_eq_false_of_le x00 (x00_len.symm ▸ hle)
    have h01 : x01.getD i false = false := getD_eq_false_of_le x01 (x01_len.symm ▸ hle)
    have h10 : x10.getD i false = false := getD_eq_false_of_le x10 (x10_len.symm ▸ hle)
    have h11 : x11.getD i false = false := getD_eq_false_of_le x11 (x11_len.symm ▸ hle)
    have h40 : x40.getD i false = false := getD_eq_false_of_le x40 (x40_len.symm ▸ hle)
    have h41 : x41.getD i false = false := getD_eq_false_of_le x41 (x41_len.symm ▸ hle)
    simp only [wire6, h00, h01, h10, h11, h40, h41]
    exact List.mem_cons_self ..

private lemma rep_wire6 {C : Circuit} (hrep : Represents tableA C) :
    wire6 (C.wires x00) (C.wires x01) (C.wires x10)
      (C.wires x11) (C.wires x40) (C.wires x41) C.output = target6 := by
  have h00 : C.eval x00 = true := (hrep 0 0).trans (by decide)
  have h01 : C.eval x01 = false := (hrep 0 1).trans (by decide)
  have h10 : C.eval x10 = true := (hrep 1 0).trans (by decide)
  have h11 : C.eval x11 = false := (hrep 1 1).trans (by decide)
  have h40 : C.eval x40 = false := (hrep 4 0).trans (by decide)
  have h41 : C.eval x41 = true := (hrep 4 1).trans (by decide)
  change (C.eval x00, C.eval x01, C.eval x10, C.eval x11, C.eval x40, C.eval x41) = target6
  rw [h00, h01, h10, h11, h40, h41]
  rfl

private lemma lower (C : Circuit) (hfan : FanInTwo C) (hrep : Represents tableA C) :
    4 ≤ C.size := by
  have hv0 : vFalse ∈ base6 := List.mem_cons_self ..
  have htarget := rep_wire6 hrep
  rcases C with ⟨gs, out⟩
  cases gs with
  | nil =>
    have hmem : target6 ∈ base6 := by
      rw [← htarget]
      exact base_wire6 out
    exact False.elim (not_reachable3 (oneGate_of_mem hv0)
      (oneGate_of_mem (List.mem_cons_self ..))
      (oneGate_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))))
  | cons g1 gs1 =>
    have hg1 := hfan g1 (List.mem_cons_self ..)
    obtain ⟨y1, hy1, l100, l101, l110, l111, l140, l141, hw1⟩ :=
      step_invariant x00_len x01_len x10_len x11_len x40_len x41_len hv0 base_wire6 hg1.1 hg1.2
    cases gs1 with
    | nil =>
      have hmem : target6 ∈ y1 :: base6 := by
        rw [← htarget]
        exact hw1 out
      exact False.elim (not_reachable3 hy1
        (oneGate_of_mem (List.mem_cons_of_mem y1 hv0))
        (oneGate_of_mem (List.mem_cons_of_mem _ hmem)))
    | cons g2 gs2 =>
      have hg2 := hfan g2 (List.mem_cons_of_mem g1 (List.mem_cons_self ..))
      obtain ⟨y2, hy2, l200, l201, l210, l211, l240, l241, hw2⟩ :=
        step_invariant l100 l101 l110 l111 l140 l141 (List.mem_cons_of_mem y1 hv0) hw1 hg2.1 hg2.2
      cases gs2 with
      | nil =>
        have hmem : target6 ∈ y2 :: y1 :: base6 := by
          rw [← htarget]
          exact hw2 out
        exact False.elim (not_reachable3 hy1 hy2 (oneGate_of_mem hmem))
      | cons g3 gs3 =>
        have hg3 := hfan g3 (List.mem_cons_of_mem g1 (List.mem_cons_of_mem g2 (List.mem_cons_self ..)))
        obtain ⟨y3, hy3, _, _, _, _, _, _, hw3⟩ :=
          step_invariant l200 l201 l210 l211 l240 l241
            (List.mem_cons_of_mem y2 (List.mem_cons_of_mem y1 hv0)) hw2 hg3.1 hg3.2
        cases gs3 with
        | nil =>
          have hmem : target6 ∈ y3 :: y2 :: y1 :: base6 := by
            rw [← htarget]
            exact hw3 out
          rcases List.mem_cons.mp hmem with hEq | hmem'
          · exact False.elim (not_reachable3 hy1 hy2 (hEq ▸ hy3))
          · exact False.elim (not_reachable3 hy1 hy2 (oneGate_of_mem hmem'))
        | cons g4 gs4 =>
          simp [Circuit.size]

end PEqualNP.Outside.L_clb_265

theorem PEqualNP.Outside.L_clb_265 :
    let A : Fin 5 → Fin 5 → Bool := fun u v => (31491105 : ℕ).testBit (5 * u.val + v.val)
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size = 4 ∧ PEqualNP.Represents.Represents A C) ∧
      ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents A C → 4 ≤ C.size := by
  exact ⟨PEqualNP.Outside.L_clb_265.upper, PEqualNP.Outside.L_clb_265.lower⟩
