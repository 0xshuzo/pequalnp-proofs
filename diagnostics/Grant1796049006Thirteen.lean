import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17645

namespace Routing


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge PEqualNP.TopForm

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

lemma foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepWire]
    omega

lemma foldl_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma foldl_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stepWire w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (gs.foldl stepWire w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : w.length < (stepWire w g).length := by simp [stepWire]
      rw [Nat.add_zero, foldl_getD_lt gs (stepWire w g) w.length h1]
      simp only [List.getElem_cons_zero]
      have h2 : (stepWire w g).getD w.length false =
          g.op.eval (g.inputs.map fun i => w.getD i false) := by
        simp [stepWire, List.getD_eq_getElem?_getD]
      rw [h2]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [ite_eq_left hi, foldl_getD_lt gs (stepWire w g) i (by simp [stepWire]; omega)]
        simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [ite_eq_right hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (stepWire w g) j hj'
      have hl : (stepWire w g).length = w.length + 1 := by simp [stepWire]
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false
lemma gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

lemma val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := by
  unfold val; rw [wires_eq_foldl]; exact foldl_getD_lt _ _ _ (by omega)

lemma val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := by
  unfold val; apply getD_ge; rw [wires_eq_foldl, foldl_length]; omega

lemma val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact foldl_getD_gate C.gates x j hj
lemma val_or {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.or) :
    val C x (n + r) = true ↔ ∃ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases hlt : i < n + r
    · rw [ite_eq_left hlt] at h; exact ⟨i, hi, hlt, h⟩
    · rw [ite_eq_right hlt] at h; cases h
  · rintro ⟨i, hi, hlt, h⟩
    exact ⟨i, hi, by rw [ite_eq_left hlt]; exact h⟩

lemma val_and {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.and) :
    val C x (n + r) = true ↔ ∀ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
  constructor
  · intro h i hi
    have h' := h i hi
    by_cases hlt : i < n + r
    · rw [ite_eq_left hlt] at h'; exact ⟨hlt, h'⟩
    · rw [ite_eq_right hlt] at h'; cases h'
  · intro h i hi
    rw [ite_eq_left (h i hi).1]; exact (h i hi).2
lemma val_ofFn {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : Fin n) :
    val C (List.ofFn x) u.val = x u := by
  rw [val_input (n := n) (by simp) u.isLt]
  simp [List.getD_eq_getElem?_getD]

lemma gateVal_eq_val (n : ℕ) (C : Circuit) (j : ℕ) (x : Fin n → Bool) :
    PEqualNP.EdgeOwnership.gateVal n C j x = val C (List.ofFn x) (n + j) := rfl

def OrStep (n : ℕ) (C : Circuit) (w w' : ℕ) : Prop :=
  ∃ k, k < C.gates.length ∧ w = n + k ∧ (gateAt C k).op = GateOp.or ∧
    w' ∈ (gateAt C k).inputs ∧ w' < n + k

lemma orStep_up {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {w w' : ℕ}
    (h : Relation.ReflTransGen (OrStep n C) w w') (hv : val C x w' = true) :
    val C x w = true := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hv
  | head hstep _ ih =>
    obtain ⟨k, hk, rfl, hop, hin, hlt⟩ := hstep
    exact (val_or hx hk hop).mpr ⟨_, hin, hlt, ih⟩

lemma or_trace {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) :
    ∀ w : ℕ, val C x w = true →
      ∃ w', Relation.ReflTransGen (OrStep n C) w w' ∧ val C x w' = true ∧
        (w' < n ∨ ∃ h, h < C.gates.length ∧ w' = n + h ∧ (gateAt C h).op ≠ GateOp.or) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hv
    by_cases hw : w < n
    · exact ⟨w, Relation.ReflTransGen.refl, hv, Or.inl hw⟩
    · by_cases hlen : n + C.gates.length ≤ w
      · rw [val_ge hx hlen] at hv; cases hv
      · obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
        have hk : k < C.gates.length := by omega
        by_cases hop : (gateAt C k).op = GateOp.or
        · obtain ⟨i, hin, hlt, hi⟩ := (val_or hx hk hop).mp hv
          obtain ⟨w', hr, hv', hw'⟩ := ih i hlt hi
          exact ⟨w', Relation.ReflTransGen.head ⟨k, hk, rfl, hop, hin, hlt⟩ hr, hv', hw'⟩
        · exact ⟨n + k, Relation.ReflTransGen.refl, hv, Or.inr ⟨k, hk, rfl, hop⟩⟩

lemma pairInput_left {n : ℕ} (u v : Fin n) : pairInput u v u = true := by
  simp [pairInput]

lemma pairInput_right {n : ℕ} (u v : Fin n) : pairInput u v v = true := by
  simp [pairInput]

lemma pairInput_true {n : ℕ} (u v w : Fin n) : pairInput u v w = true ↔ w = u ∨ w = v := by
  simp [pairInput]

lemma graphFun_pair {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    graphFun G ∅ (pairInput u v) = true ↔ G.Adj u v := by
  simp only [graphFun, Finset.notMem_empty, false_and, exists_false, decide_false,
    Bool.false_or, decide_eq_true_eq, pairInput_true]
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (G.irrefl hab).elim
    · exact hab
    · exact hab.symm
    · exact (G.irrefl hab).elim
  · intro h
    exact ⟨u, v, h, Or.inl rfl, Or.inr rfl⟩
lemma operand_trace {n : ℕ} {C : Circuit} (u v : Fin n) (p : ℕ)
    (hv : val C (List.ofFn (pairInput u v)) p = true) :
    (∃ t : Fin n, (t = u ∨ t = v) ∧ Relation.ReflTransGen (OrStep n C) p t.val) ∨
    (∃ h, h < C.gates.length ∧ (gateAt C h).op ≠ GateOp.or ∧
      Relation.ReflTransGen (OrStep n C) p (n + h) ∧
      val C (List.ofFn (pairInput u v)) (n + h) = true) := by
  obtain ⟨w', hr, hv', hw'⟩ := or_trace (n := n) (C := C) (x := List.ofFn (pairInput u v))
    (by simp) p hv
  rcases hw' with hlt | ⟨h, hh, rfl, hop⟩
  · left
    refine ⟨⟨w', hlt⟩, ?_, hr⟩
    have h1 := val_ofFn C (pairInput u v) ⟨w', hlt⟩
    rw [show (⟨w', hlt⟩ : Fin n).val = w' from rfl, hv'] at h1
    exact (pairInput_true u v _).mp h1.symm
  · right
    exact ⟨h, hh, hop, hr, hv'⟩

lemma reach_var_val {n : ℕ} {C : Circuit} (x : Fin n → Bool) (p : ℕ) (t : Fin n)
    (hr : Relation.ReflTransGen (OrStep n C) p t.val) (ht : x t = true) :
    val C (List.ofFn x) p = true :=
  orStep_up (n := n) (by simp) hr (by rw [val_ofFn]; exact ht)
lemma edge_trace {n : ℕ} (G : SimpleGraph (Fin n)) {C : Circuit} (F : (Fin n → Bool) → Bool)
    (hF : ∀ u v : Fin n, F (pairInput u v) = true → G.Adj u v)
    (hout : ∀ x : Fin n → Bool, val C (List.ofFn x) C.output = F x)
    (u v : Fin n) (huv : F (pairInput u v) = true) :
    ∃ a, a < C.gates.length ∧ (gateAt C a).op ≠ GateOp.or ∧
      Relation.ReflTransGen (OrStep n C) C.output (n + a) ∧
      val C (List.ofFn (pairInput u v)) (n + a) = true := by
  rcases operand_trace (C := C) u v C.output (by rw [hout]; exact huv) with
    ⟨t, _, hr⟩ | h
  · exfalso
    have h1 := reach_var_val (pairInput t t) _ t hr (pairInput_left t t)
    rw [hout] at h1
    exact G.irrefl (hF t t h1)
  · exact h

lemma below_of_reach {n : ℕ} {C : Circuit} (F : (Fin n → Bool) → Bool)
    (hout : ∀ x : Fin n → Bool, val C (List.ofFn x) C.output = F x) (a : ℕ)
    (hr : Relation.ReflTransGen (OrStep n C) C.output (n + a)) (x : Fin n → Bool)
    (hv : val C (List.ofFn x) (n + a) = true) : F x = true := by
  rw [← hout]
  exact orStep_up (n := n) (by simp) hr hv
lemma cones_len (n : ℕ) (gs : List Gate) (cs : List (List ℕ)) :
    (gs.foldl (coneStep n) cs).length = cs.length + gs.length := by
  induction gs generalizing cs with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [coneStep]
    omega

lemma cones_char (n : ℕ) (gs : List Gate) :
    ∀ i j, i ∈ (gs.foldl (coneStep n) []).getD j [] ↔
      j < gs.length ∧ ∃ w ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, n ≤ w ∧ w < n + j ∧
        (i = w - n ∨ i ∈ (gs.foldl (coneStep n) []).getD (w - n) []) := by
  induction gs using List.reverseRecOn with
  | nil => intro i j; simp
  | append_singleton gs g ih =>
    intro i j
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlen : (gs.foldl (coneStep n) []).length = gs.length := by
      rw [cones_len]; simp
    have key : ∀ k, k < gs.length →
        (coneStep n (gs.foldl (coneStep n) []) g).getD k [] =
          (gs.foldl (coneStep n) []).getD k [] := by
      intro k hk
      simp only [coneStep, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    rcases Nat.lt_trichotomy j gs.length with h | h | h
    · have e1 : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left h]
      rw [key j h, ih i j, e1]
      constructor
      · rintro ⟨_, w, hw, h1, h2, h3⟩
        refine ⟨by simp; omega, w, hw, h1, h2, ?_⟩
        rw [key (w - n) (by omega)]
        exact h3
      · rintro ⟨_, w, hw, h1, h2, h3⟩
        refine ⟨h, w, hw, h1, h2, ?_⟩
        rw [key (w - n) (by omega)] at h3
        exact h3
    · subst h
      have e1 : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by
        simp [List.getD_eq_getElem?_getD]
      have e2 : (coneStep n (gs.foldl (coneStep n) []) g).getD gs.length [] =
          (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + gs.length))).flatMap
            (fun w => (w - n) :: (gs.foldl (coneStep n) []).getD (w - n) []) := by
        simp only [coneStep, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega)]
        simp [hlen]
      rw [e2, e1]
      simp only [List.mem_flatMap, List.mem_filter, List.mem_cons, decide_eq_true_eq]
      constructor
      · rintro ⟨w, ⟨hw, h1, h2⟩, h3⟩
        refine ⟨by simp, w, hw, h1, h2, ?_⟩
        rw [key (w - n) (by omega)]
        exact h3
      · rintro ⟨_, w, hw, h1, h2, h3⟩
        rw [key (w - n) (by omega)] at h3
        exact ⟨w, ⟨hw, h1, h2⟩, h3⟩
    · have e0 : (coneStep n (gs.foldl (coneStep n) []) g).getD j [] = [] := by
        simp only [coneStep, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl
      rw [e0]
      constructor
      · intro h0; simp at h0
      · rintro ⟨h0, _⟩
        simp at h0
        omega

lemma inCone_iff (n : ℕ) (C : Circuit) (i j : ℕ) :
    InCone n C i j ↔ j < C.gates.length ∧ ∃ k, k < j ∧ n + k ∈ (gateAt C j).inputs ∧
      (i = k ∨ InCone n C i k) := by
  have h := cones_char n C.gates i j
  unfold InCone cones gateAt
  rw [h]
  constructor
  · rintro ⟨h0, w, hw, h1, h2, h3⟩
    refine ⟨h0, w - n, by omega, ?_, h3⟩
    have : n + (w - n) = w := by omega
    rw [this]
    exact hw
  · rintro ⟨h0, k, hk, hw, h3⟩
    refine ⟨h0, n + k, hw, by omega, by omega, ?_⟩
    have : n + k - n = k := by omega
    rw [this]
    exact h3

lemma orStep_le {n : ℕ} {C : Circuit} {w w' : ℕ}
    (h : Relation.ReflTransGen (OrStep n C) w w') : w' ≤ w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | head hstep _ ih =>
    obtain ⟨k, _, rfl, _, _, hlt⟩ := hstep
    omega

lemma orStep_cone {n : ℕ} {C : Circuit} {w w' : ℕ}
    (h : Relation.ReflTransGen (OrStep n C) w w') :
    ∀ k h', w = n + k → w' = n + h' → h' = k ∨ InCone n C h' k := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro k h' h1 h2; left; omega
  | @head a c hstep hrest ih =>
    intro k h' h1 h2
    obtain ⟨k0, hk0, e, _, hin, hlt⟩ := hstep
    have hk : k0 = k := by omega
    subst hk
    have hle := orStep_le hrest
    obtain ⟨k1, hk1⟩ : ∃ k1, c = n + k1 := ⟨c - n, by omega⟩
    subst hk1
    right
    rw [inCone_iff]
    exact ⟨hk0, k1, by omega, hin, ih k1 h' rfl h2⟩

lemma operand_cone {n : ℕ} {C : Circuit} {a p h : ℕ} (ha : a < C.gates.length)
    (hin : p ∈ (gateAt C a).inputs) (hp : p < n + a)
    (hr : Relation.ReflTransGen (OrStep n C) p (n + h)) : InCone n C h a := by
  have hle := orStep_le hr
  obtain ⟨k1, rfl⟩ : ∃ k1, p = n + k1 := ⟨p - n, by omega⟩
  rw [inCone_iff]
  exact ⟨ha, k1, by omega, hin, orStep_cone hr k1 h rfl rfl⟩
lemma orSets_len (n : ℕ) (gs : List Gate) (cs : List (List ℕ)) :
    (gs.foldl (orStep n) cs).length = cs.length + gs.length := by
  induction gs generalizing cs with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [orStep]
    omega

lemma orSets_char (n : ℕ) (gs : List Gate) :
    ∀ i j, i ∈ (gs.foldl (orStep n) []).getD j [] ↔
      j < gs.length ∧ (i = j ∨ ((gs.getD j ⟨GateOp.or, []⟩).op = GateOp.or ∧
        ∃ w ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, n ≤ w ∧ w < n + j ∧
          i ∈ (gs.foldl (orStep n) []).getD (w - n) [])) := by
  induction gs using List.reverseRecOn with
  | nil => intro i j; simp
  | append_singleton gs g ih =>
    intro i j
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlen : (gs.foldl (orStep n) []).length = gs.length := by
      rw [orSets_len]; simp
    have key : ∀ k, k < gs.length →
        (orStep n (gs.foldl (orStep n) []) g).getD k [] =
          (gs.foldl (orStep n) []).getD k [] := by
      intro k hk
      simp only [orStep, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    rcases Nat.lt_trichotomy j gs.length with h | h | h
    · have e1 : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left h]
      rw [key j h, ih i j, e1]
      constructor
      · rintro ⟨_, h3⟩
        refine ⟨by simp; omega, ?_⟩
        rcases h3 with h3 | ⟨hop, w, hw, h1, h2, h3⟩
        · exact Or.inl h3
        · refine Or.inr ⟨hop, w, hw, h1, h2, ?_⟩
          rw [key (w - n) (by omega)]
          exact h3
      · rintro ⟨_, h3⟩
        refine ⟨h, ?_⟩
        rcases h3 with h3 | ⟨hop, w, hw, h1, h2, h3⟩
        · exact Or.inl h3
        · rw [key (w - n) (by omega)] at h3
          exact Or.inr ⟨hop, w, hw, h1, h2, h3⟩
    · subst h
      have e1 : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by
        simp [List.getD_eq_getElem?_getD]
      rw [e1]
      by_cases hop : g.op = GateOp.or
      · have e2 : (orStep n (gs.foldl (orStep n) []) g).getD gs.length [] =
            gs.length :: (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + gs.length))).flatMap
              (fun w => (gs.foldl (orStep n) []).getD (w - n) []) := by
          simp only [orStep, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega)]
          simp [hlen, hop]
        rw [e2]
        simp only [List.mem_cons, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro (h3 | ⟨w, ⟨hw, h1, h2⟩, h3⟩)
          · exact ⟨by simp, Or.inl h3⟩
          · refine ⟨by simp, Or.inr ⟨hop, w, hw, h1, h2, ?_⟩⟩
            rw [key (w - n) (by omega)]
            exact h3
        · rintro ⟨_, h3 | ⟨_, w, hw, h1, h2, h3⟩⟩
          · exact Or.inl h3
          · rw [key (w - n) (by omega)] at h3
            exact Or.inr ⟨w, ⟨hw, h1, h2⟩, h3⟩
      · have e2 : (orStep n (gs.foldl (orStep n) []) g).getD gs.length [] = [gs.length] := by
          simp only [orStep, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega)]
          simp [hlen, hop]
        rw [e2]
        simp only [List.mem_singleton]
        constructor
        · intro h3
          exact ⟨by simp, Or.inl h3⟩
        · rintro ⟨_, h3 | ⟨hop2, _⟩⟩
          · exact h3
          · exact (hop hop2).elim
    · have e0 : (orStep n (gs.foldl (orStep n) []) g).getD j [] = [] := by
        simp only [orStep, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl
      rw [e0]
      constructor
      · intro h0; simp at h0
      · rintro ⟨h0, _⟩
        simp at h0
        omega

lemma orReaches_iff (n : ℕ) (C : Circuit) (k g : ℕ) :
    OrReaches n C (n + k) g ↔ k < C.gates.length ∧ (g = k ∨ ((gateAt C k).op = GateOp.or ∧
      ∃ i ∈ (gateAt C k).inputs, i < n + k ∧ OrReaches n C i g)) := by
  have h := orSets_char n C.gates g k
  unfold OrReaches orSets gateAt
  have e : n + k - n = k := by omega
  rw [e, h]
  constructor
  · rintro ⟨_, hk, h3⟩
    refine ⟨hk, ?_⟩
    rcases h3 with h3 | ⟨hop, w, hw, h1, h2, h3⟩
    · exact Or.inl h3
    · exact Or.inr ⟨hop, w, hw, h2, h1, h3⟩
  · rintro ⟨hk, h3⟩
    refine ⟨by omega, hk, ?_⟩
    rcases h3 with h3 | ⟨hop, w, hw, h2, h1, h3⟩
    · exact Or.inl h3
    · exact Or.inr ⟨hop, w, hw, h1, h2, h3⟩

lemma reach_orReaches {n : ℕ} {C : Circuit} {w w2 : ℕ}
    (h : Relation.ReflTransGen (OrStep n C) w w2) :
    ∀ g, w2 = n + g → g < C.gates.length → OrReaches n C w g := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro g h1 hg
    subst h1
    exact (orReaches_iff n C g g).mpr ⟨hg, Or.inl rfl⟩
  | @head a c hstep hrest ih =>
    intro g h1 hg
    obtain ⟨k, hk, rfl, hop, hin, hlt⟩ := hstep
    exact (orReaches_iff n C k g).mpr ⟨hk, Or.inr ⟨hop, c, hin, hlt, ih g h1 hg⟩⟩

lemma orReaches_reach {n : ℕ} {C : Circuit} (g : ℕ) :
    ∀ w, OrReaches n C w g →
      Relation.ReflTransGen (OrStep n C) w (n + g) ∧ g < C.gates.length := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro h
    have hnw : n ≤ w := h.1
    obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
    obtain ⟨hk, h3⟩ := (orReaches_iff n C k g).mp h
    rcases h3 with rfl | ⟨hop, i, hi, hlt, hr⟩
    · exact ⟨Relation.ReflTransGen.refl, hk⟩
    · obtain ⟨hr2, hg⟩ := ih i hlt hr
      exact ⟨Relation.ReflTransGen.head ⟨k, hk, rfl, hop, hi, hlt⟩ hr2, hg⟩

lemma mem_orIn_reach {n : ℕ} {C : Circuit} {p : ℕ} (u : Fin n)
    (hu : u ∈ PEqualNP.TopForm.orIn n C p) :
    Relation.ReflTransGen (OrStep n C) p u.val := by
  simp only [PEqualNP.TopForm.orIn, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with h | ⟨k, hk, hr, hop, hin⟩
  · rw [h]
  · exact (orReaches_reach k p hr).1.tail ⟨k, hk, rfl, hop, hin, by omega⟩

lemma reach_mem_orIn {n : ℕ} {C : Circuit} {p : ℕ} (u : Fin n)
    (hr : Relation.ReflTransGen (OrStep n C) p u.val) :
    u ∈ PEqualNP.TopForm.orIn n C p := by
  simp only [PEqualNP.TopForm.orIn, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases Relation.ReflTransGen.cases_tail hr with h | ⟨c, hpc, hstep⟩
  · exact Or.inl h
  · obtain ⟨k, hk, rfl, hop, hin, _⟩ := hstep
    exact Or.inr ⟨k, hk, reach_orReaches hpc k rfl hk, hop, hin⟩

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Circuit}

theorem topData {a : ℕ} (ha : a ∈ tops G C) :
    a < C.gates.length ∧ (gateAt C a).op = GateOp.and ∧ BelowF G C a := by
  simpa only [tops, gatesWhere, Finset.mem_filter, Finset.mem_range] using ha
theorem junkData {a : ℕ} (ha : a ∈ junk G C) :
    a < C.gates.length ∧ (gateAt C a).op = GateOp.and ∧
      ∃ x : Fin n → Bool, gateVal n C a x = true ∧ graphFun G ∅ x = false := by
  rcases Finset.mem_filter.mp ha with ⟨hr, hop, hal, hd⟩
  exact ⟨hal, hop, hd⟩
theorem binaryInputs (hAO : IsAO2 n C) {a : ℕ} (ha : a < C.gates.length) :
    ∃ p q, (gateAt C a).inputs = [p, q] :=
  List.length_eq_two.mp (hAO.2.2 _ (gateAt_mem ha))
theorem opndMem (hAO : IsAO2 n C) {a : ℕ} (ha : a < C.gates.length) (b : Fin 2) :
    opnd C a b ∈ (gateAt C a).inputs := by
  obtain ⟨p, q, hpq⟩ := binaryInputs hAO ha
  fin_cases b <;> simp [opnd, hpq]
theorem opndBound (hAO : IsAO2 n C) {a : ℕ} (ha : a < C.gates.length) (b : Fin 2) :
    opnd C a b < n + a :=
  hAO.2.1 a ha _ (opndMem hAO ha b)
theorem andValBoth (hAO : IsAO2 n C) {a : ℕ} (ha : a < C.gates.length)
    (hop : (gateAt C a).op = GateOp.and) (x : Fin n → Bool) :
    gateVal n C a x = true ↔
      val C (List.ofFn x) (opnd C a 0) = true ∧
      val C (List.ofFn x) (opnd C a 1) = true := by
  rw [gateVal_eq_val, val_and (n := n) (by simp) ha hop]
  constructor
  · intro h
    exact ⟨(h _ (opndMem hAO ha 0)).2, (h _ (opndMem hAO ha 1)).2⟩
  · intro h i hi
    refine ⟨hAO.2.1 a ha i hi, ?_⟩
    obtain ⟨p, q, hpq⟩ := binaryInputs hAO ha
    rcases List.mem_cons.mp (hpq ▸ hi) with rfl | hq
    · simpa [opnd, hpq] using h.1
    · have e : i = q := List.mem_singleton.mp hq
      subst i
      simpa [opnd, hpq] using h.2
theorem andValOperands (hAO : IsAO2 n C) {a : ℕ} (ha : a < C.gates.length)
    (hop : (gateAt C a).op = GateOp.and) (x : Fin n → Bool) :
    gateVal n C a x = true ↔ ∀ b : Fin 2, val C (List.ofFn x) (opnd C a b) = true := by
  rw [andValBoth hAO ha hop]
  constructor
  · intro h b
    fin_cases b
    · exact h.1
    · exact h.2
  · intro h
    exact ⟨h 0, h 1⟩
theorem operandReachCone (hAO : IsAO2 n C) {a h : ℕ} (ha : a < C.gates.length)
    {b : Fin 2} (hr : OrReaches n C (opnd C a b) h) :
    InCone n C h a :=
  operand_cone ha (opndMem hAO ha b) (opndBound hAO ha b)
    (orReaches_reach h _ hr).1
theorem operandOrAndJunk (hAO : IsAO2 n C) (hT : TopForm G C) {a h : ℕ}
    (ha : a < C.gates.length) (hop : (gateAt C a).op = GateOp.and)
    {b : Fin 2} (hr : OrReaches n C (opnd C a b) h)
    (hh : (gateAt C h).op = GateOp.and) : h ∈ junk G C := by
  have hlen := (orReaches_reach h _ hr).2
  have hnb : ¬ BelowF G C h :=
    fun hb => hT h hlen a ha hh hb hop (operandReachCone hAO ha hr)
  have hdirty : ∃ x : Fin n → Bool, gateVal n C h x = true ∧ graphFun G ∅ x = false := by
    by_contra hne
    apply hnb
    intro x hx
    by_contra hf
    exact hne ⟨x, hx, Bool.eq_false_iff.mpr hf⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlen, hh, hlen, hdirty⟩
theorem inputsAsOpnd (hAO : IsAO2 n C) {m z : ℕ} (hm : m < C.gates.length)
    (hz : z ∈ (gateAt C m).inputs) : ∃ b : Fin 2, z = opnd C m b := by
  obtain ⟨p, q, hpq⟩ := binaryInputs hAO hm
  rcases List.mem_cons.mp (hpq ▸ hz) with rfl | hq
  · exact ⟨0, by simp [opnd, hpq]⟩
  · have e : z = q := List.mem_singleton.mp hq
    exact ⟨1, by simpa [opnd, hpq] using e⟩
lemma sideVal {a : ℕ} {b : Fin 2} {x : Fin n → Bool} {t : Fin n}
    (ht : t ∈ side (n := n) C a b) (hx : x t = true) :
    val C (List.ofFn x) (opnd C a b) = true :=
  reach_var_val x _ t (mem_orIn_reach t ht) hx

lemma andFromInputs (hAO : IsAO2 n C) {a : ℕ} (ha : a < C.gates.length)
    (hop : (gateAt C a).op = GateOp.and) {x : Fin n → Bool}
    {u v : Fin n} (hu : u ∈ side (n := n) C a 0) (hv : v ∈ side (n := n) C a 1)
    (xu : x u = true) (xv : x v = true) : gateVal n C a x = true :=
  (andValBoth hAO ha hop x).mpr ⟨sideVal hu xu, sideVal hv xv⟩

lemma topAdj (hAO : IsAO2 n C) {a : ℕ} (ha : a ∈ tops G C)
    {u v : Fin n} (hu : u ∈ side (n := n) C a 0) (hv : v ∈ side (n := n) C a 1) :
    G.Adj u v := by
  obtain ⟨hl, ho, hb⟩ := topData ha
  exact (graphFun_pair G u v).mp
    (hb _ (andFromInputs hAO hl ho hu hv (pairInput_left u v) (pairInput_right u v)))

lemma acceptedTop (hL : IsLeastAO G C) {u v : Fin n} (hadj : G.Adj u v) :
    ∃ a ∈ tops G C, gateVal n C a (pairInput u v) = true := by
  have hout (x : Fin n → Bool) : val C (List.ofFn x) C.output = graphFun G ∅ x :=
    congrFun hL.2.1 x
  obtain ⟨a, hl, ho, hr, hv⟩ :=
    edge_trace G (graphFun G ∅) (fun k l => (graphFun_pair G k l).mp)
      hout u v ((graphFun_pair G u v).mpr hadj)
  have hand := (hL.1.1 _ (gateAt_mem hl)).resolve_right ho
  have hb : BelowF G C a := fun x hx =>
    below_of_reach (graphFun G ∅) hout a hr x (gateVal_eq_val n C a x ▸ hx)
  refine ⟨a, ?_, hv⟩
  simpa only [tops, gatesWhere, Finset.mem_filter, Finset.mem_range] using
    And.intro hl (And.intro hand hb)

lemma operandSupport (hAO : IsAO2 n C) (hT : TopForm G C) {a : ℕ}
    (ha : a < C.gates.length) (ho : (gateAt C a).op = GateOp.and) {b : Fin 2}
    {u v : Fin n} (h : val C (List.ofFn (pairInput u v)) (opnd C a b) = true) :
    (∃ t ∈ side (n := n) C a b, t = u ∨ t = v) ∨
      ∃ j ∈ junk G C, OrReaches n C (opnd C a b) j ∧
        gateVal n C j (pairInput u v) = true := by
  rcases operand_trace (C := C) u v _ h with ⟨t, ht, hr⟩ | ⟨j, hj, hn, hr, hv⟩
  · exact .inl ⟨t, reach_mem_orIn t hr, ht⟩
  · have hr' := reach_orReaches hr j rfl hj
    exact .inr ⟨j, operandOrAndJunk hAO hT ha ho hr'
      ((hAO.1 _ (gateAt_mem hj)).resolve_right hn), hr', hv⟩

lemma andRawEmpty {j : ℕ} (hj : (gateAt C j).op = GateOp.and) :
    orIn n C (n + j) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  simp only [orIn, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rcases hv with he | ⟨k, _, hr, ho, _⟩
  · have := v.isLt
    omega
  · rcases (orReaches_iff n C j k).mp hr with ⟨_, he | ⟨hof, _⟩⟩
    · subst k
      rw [hj] at ho
      cases ho
    · rw [hj] at hof
      cases hof

lemma lastOrBefore {j w : ℕ} (hr : Relation.ReflTransGen (OrStep n C) w (n + j)) :
    w = n + j ∨ ∃ m, m < C.gates.length ∧ (gateAt C m).op = GateOp.or ∧
      n + j ∈ (gateAt C m).inputs ∧ n + j < n + m ∧
      Relation.ReflTransGen (OrStep n C) w (n + m) := by
  rcases Relation.ReflTransGen.cases_tail hr with eq | ⟨z, hz, hstep⟩
  · exact .inl eq.symm
  · obtain ⟨m, hm, rfl, ho, hi, hb⟩ := hstep
    exact .inr ⟨m, hm, ho, hi, hb, hz⟩

lemma lastOrOutside {j m : ℕ} (hAO : IsAO2 n C) (hj : j ∈ junk G C)
    (hm : m < C.gates.length) (ho : (gateAt C m).op = GateOp.or)
    (hi : n + j ∈ (gateAt C m).inputs) (hb : n + j < n + m) :
    m ∈ orN G C \ lam G C := by
  obtain ⟨_, hjop, x, hjx, hx⟩ := junkData hj
  have hNotBelow : ¬ BelowF G C m := by
    intro h
    have hvm : gateVal n C m x = true := (val_or (n := n) (by simp) hm ho).mpr
      ⟨n + j, hi, hb, hjx⟩
    exact Bool.noConfusion (hx.symm.trans (h x hvm))
  apply Finset.mem_sdiff.mpr
  refine ⟨?_, ?_⟩
  · simpa only [orN, gatesWhere, Finset.mem_filter, Finset.mem_range] using
      And.intro hm (And.intro ho hNotBelow)
  · intro hl
    obtain ⟨_, h0, h1, _⟩ := Finset.mem_filter.mp hl
    obtain ⟨b, be⟩ := inputsAsOpnd hAO hm hi
    have hnonempty : (orIn n C (opnd C m b)).Nonempty := by
      fin_cases b
      · exact h0
      · exact h1
    rw [← be, andRawEmpty (n := n) hjop] at hnonempty
    exact Finset.not_nonempty_empty hnonempty

lemma residualTrace (hL : IsLeastAO G C) (hT : TopForm G C) {u v : Fin n}
    (he : s(u,v) ∈ Ustar G C) :
    ∃ a ∈ tops G C, ∃ b : Fin 2, ∃ j ∈ junk G C,
      gateVal n C a (pairInput u v) = true ∧ OrReaches n C (opnd C a b) j ∧ gateVal n C j (pairInput u v) = true := by
  obtain ⟨adj, miss⟩ := Finset.mem_sdiff.mp he
  have adj' : G.Adj u v := SimpleGraph.mem_edgeFinset.mp adj
  obtain ⟨a, ha, hv⟩ := acceptedTop hL adj'
  obtain ⟨hl, ho, _⟩ := topData ha
  have h := (andValOperands hL.1 hl ho _).mp hv
  rcases operandSupport hL.1 hT hl ho (b := 0) (h 0) with ⟨x, hx, hex⟩ | ⟨j, hj, hr, hjv⟩
  · rcases operandSupport hL.1 hT hl ho (b := 1) (h 1) with ⟨y, hy, hey⟩ | ⟨j, hj, hr, hjv⟩
    · have hxy : x ≠ y := (topAdj hL.1 ha hx hy).ne
      apply (miss ?_).elim
      unfold starEdges
      refine Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr
        ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, ?_⟩⟩
      rcases hex with rfl | rfl <;> rcases hey with rfl | rfl
      · exact (hxy rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hxy rfl).elim
    · exact ⟨a, ha, 1, j, hj, hv, hr, hjv⟩
  · exact ⟨a, ha, 0, j, hj, hv, hr, hjv⟩

lemma opposite (b c : Fin 2) : c = b ∨ c = 1 - b := by
  revert b c
  decide

lemma fromWire {j w : ℕ} {x : Fin n → Bool} (r : OrReaches n C w j)
    (h : gateVal n C j x = true) : val C (List.ofFn x) w = true :=
  orStep_up (n:=n) (by simp) (orReaches_reach j w r).1 (by rwa [← gateVal_eq_val n C j x])

theorem guarded_or_two {u v : Fin n} (least : IsLeastAO G C) (normal : TopForm G C)
    (offstar : s(u,v) ∈ Ustar G C) :
    (∃ j ∈ junk G C, s(u,v) ∈ gammaE G C j ∧ ∃ t ∈ wmax G C j, t ∈ s(u,v)) ∨
    (∃ j ∈ junk G C, ∃ k ∈ junk G C, j ≠ k ∧
      s(u,v) ∈ gammaE G C j ∧ s(u,v) ∈ gammaE G C k ∧
      ∀ x, gateVal n C j x = true → gateVal n C k x = true → graphFun G ∅ x = true) := by
  classical
  have gm (k) (on : gateVal n C k (pairInput u v) = true) : s(u,v) ∈ gammaE G C k :=
    Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp offstar).1,u,v,rfl,on⟩
  obtain ⟨a,ha,b,j,hj,ta,route,jOn⟩ := residualTrace least normal offstar
  obtain ⟨hl,hop,safe⟩ := topData ha
  have other := (andValOperands least.1 hl hop _).mp ta (1-b)
  rcases operandSupport least.1 normal hl hop other with ⟨t,ht,huv⟩ | ⟨k,hk,rk,kOn⟩
  · left
    refine ⟨j,hj,gm j jOn,t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · intro x jx tx
      apply safe x
      apply (andValOperands least.1 hl hop x).mpr
      intro c
      rcases opposite b c with rfl | rfl
      · exact fromWire route jx
      · exact sideVal ht tx
    · rcases huv with rfl | rfl <;> simp
  · right
    have both (x : Fin n → Bool) (jx : gateVal n C j x=true) (kx : gateVal n C k x=true) :
        graphFun G ∅ x=true := by
      apply safe x
      apply (andValOperands least.1 hl hop x).mpr
      intro c
      rcases opposite b c with rfl | rfl
      · exact fromWire route jx
      · exact fromWire rk kx
    have ne : j ≠ k := by
      rintro rfl
      obtain ⟨_,_,x,hx,hfalse⟩ := junkData hj
      rw [both x hx hx] at hfalse
      contradiction
    exact ⟨j,hj,k,hk,ne,gm j jOn,gm k kOn,both⟩

theorem partition_guard {S : Finset (Sym2 (Fin n))} {I : Finset ℕ}
    (least : IsLeastAO G C) (normal : TopForm G C) (sub : S ⊆ Ustar G C)
    (dis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S ∩ gammaE G C i) (S ∩ gammaE G C j))
    {e : Sym2 (Fin n)} (he : e ∈ S) {i : ℕ} (hi : i ∈ I) (own : e ∈ gammaE G C i) :
    (∃ t ∈ wmax G C i, t ∈ e) ∨ (∃ j ∈ junk G C \ I, e ∈ gammaE G C j) := by
  classical
  obtain ⟨⟨u,v⟩,rfl⟩ := Sym2.mk_surjective e
  by_cases hit : ∃ t ∈ wmax G C i, t ∈ s(u,v)
  · exact Or.inl hit
  right
  by_contra noOther
  have unique (j : ℕ) (hj : j ∈ junk G C) (fires : s(u,v) ∈ gammaE G C j) : i = j := by
    by_contra ne
    by_cases h : j ∈ I
    · exact Finset.disjoint_left.mp (dis i hi j h ne) (Finset.mem_inter.mpr ⟨he,own⟩)
        (Finset.mem_inter.mpr ⟨he,fires⟩)
    · exact noOther ⟨j,Finset.mem_sdiff.mpr ⟨hj,h⟩,fires⟩
  rcases guarded_or_two least normal (sub he) with ⟨j,hj,f,t,ht,ht'⟩ | ⟨j,hj,k,hk,ne,f,g,_⟩
  · obtain rfl := unique j hj f
    exact hit ⟨t,ht,ht'⟩
  · exact ne ((unique j hj f).symm.trans (unique k hk g))

end Routing
end PEqualNP.Outside.L_meta_17645

namespace PEqualNP.Outside.L_meta_17645.Raw


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge PEqualNP.TopForm

-- Circuit evaluation and OR reachability follow L_meta_1490 and L_meta_4901.
def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

lemma foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepWire]
    omega

lemma foldl_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma foldl_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stepWire w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (gs.foldl stepWire w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : w.length < (stepWire w g).length := by simp [stepWire]
      rw [Nat.add_zero, foldl_getD_lt gs (stepWire w g) w.length h1]
      simp only [List.getElem_cons_zero]
      have h2 : (stepWire w g).getD w.length false =
          g.op.eval (g.inputs.map fun i => w.getD i false) := by
        simp [stepWire, List.getD_eq_getElem?_getD]
      rw [h2]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [ite_eq_left hi, foldl_getD_lt gs (stepWire w g) i (by simp [stepWire]; omega)]
        simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [ite_eq_right hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (stepWire w g) j hj'
      have hl : (stepWire w g).length = w.length + 1 := by simp [stepWire]
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false
lemma gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

lemma val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := by
  unfold val; rw [wires_eq_foldl]; exact foldl_getD_lt _ _ _ (by omega)

lemma val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := by
  unfold val; apply getD_ge; rw [wires_eq_foldl, foldl_length]; omega

lemma val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact foldl_getD_gate C.gates x j hj
lemma val_or {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.or) :
    val C x (n + r) = true ↔ ∃ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases hlt : i < n + r
    · rw [ite_eq_left hlt] at h; exact ⟨i, hi, hlt, h⟩
    · rw [ite_eq_right hlt] at h; cases h
  · rintro ⟨i, hi, hlt, h⟩
    exact ⟨i, hi, by rw [ite_eq_left hlt]; exact h⟩

lemma val_and {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.and) :
    val C x (n + r) = true ↔ ∀ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
  constructor
  · intro h i hi
    have h' := h i hi
    by_cases hlt : i < n + r
    · rw [ite_eq_left hlt] at h'; exact ⟨hlt, h'⟩
    · rw [ite_eq_right hlt] at h'; cases h'
  · intro h i hi
    rw [ite_eq_left (h i hi).1]; exact (h i hi).2
lemma val_ofFn {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : Fin n) :
    val C (List.ofFn x) u.val = x u := by
  rw [val_input (n := n) (by simp) u.isLt]
  simp [List.getD_eq_getElem?_getD]

lemma gateVal_eq_val (n : ℕ) (C : Circuit) (j : ℕ) (x : Fin n → Bool) :
    PEqualNP.EdgeOwnership.gateVal n C j x = val C (List.ofFn x) (n + j) := rfl

def OrStep (n : ℕ) (C : Circuit) (w w' : ℕ) : Prop :=
  ∃ k, k < C.gates.length ∧ w = n + k ∧ (gateAt C k).op = GateOp.or ∧
    w' ∈ (gateAt C k).inputs ∧ w' < n + k

lemma orStep_up {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {w w' : ℕ}
    (h : Relation.ReflTransGen (OrStep n C) w w') (hv : val C x w' = true) :
    val C x w = true := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hv
  | head hstep _ ih =>
    obtain ⟨k, hk, rfl, hop, hin, hlt⟩ := hstep
    exact (val_or hx hk hop).mpr ⟨_, hin, hlt, ih⟩

lemma or_trace {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) :
    ∀ w : ℕ, val C x w = true →
      ∃ w', Relation.ReflTransGen (OrStep n C) w w' ∧ val C x w' = true ∧
        (w' < n ∨ ∃ h, h < C.gates.length ∧ w' = n + h ∧ (gateAt C h).op ≠ GateOp.or) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hv
    by_cases hw : w < n
    · exact ⟨w, Relation.ReflTransGen.refl, hv, Or.inl hw⟩
    · by_cases hlen : n + C.gates.length ≤ w
      · rw [val_ge hx hlen] at hv; cases hv
      · obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
        have hk : k < C.gates.length := by omega
        by_cases hop : (gateAt C k).op = GateOp.or
        · obtain ⟨i, hin, hlt, hi⟩ := (val_or hx hk hop).mp hv
          obtain ⟨w', hr, hv', hw'⟩ := ih i hlt hi
          exact ⟨w', Relation.ReflTransGen.head ⟨k, hk, rfl, hop, hin, hlt⟩ hr, hv', hw'⟩
        · exact ⟨n + k, Relation.ReflTransGen.refl, hv, Or.inr ⟨k, hk, rfl, hop⟩⟩

lemma cones_len (n : ℕ) (gs : List Gate) (cs : List (List ℕ)) :
    (gs.foldl (coneStep n) cs).length = cs.length + gs.length := by
  induction gs generalizing cs with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [coneStep]
    omega

lemma cones_char (n : ℕ) (gs : List Gate) :
    ∀ i j, i ∈ (gs.foldl (coneStep n) []).getD j [] ↔
      j < gs.length ∧ ∃ w ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, n ≤ w ∧ w < n + j ∧
        (i = w - n ∨ i ∈ (gs.foldl (coneStep n) []).getD (w - n) []) := by
  induction gs using List.reverseRecOn with
  | nil => intro i j; simp
  | append_singleton gs g ih =>
    intro i j
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlen : (gs.foldl (coneStep n) []).length = gs.length := by
      rw [cones_len]; simp
    have key : ∀ k, k < gs.length →
        (coneStep n (gs.foldl (coneStep n) []) g).getD k [] =
          (gs.foldl (coneStep n) []).getD k [] := by
      intro k hk
      simp only [coneStep, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    rcases Nat.lt_trichotomy j gs.length with h | h | h
    · have e1 : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left h]
      rw [key j h, ih i j, e1]
      constructor
      · rintro ⟨_, w, hw, h1, h2, h3⟩
        refine ⟨by simp; omega, w, hw, h1, h2, ?_⟩
        rw [key (w - n) (by omega)]
        exact h3
      · rintro ⟨_, w, hw, h1, h2, h3⟩
        refine ⟨h, w, hw, h1, h2, ?_⟩
        rw [key (w - n) (by omega)] at h3
        exact h3
    · subst h
      have e1 : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by
        simp [List.getD_eq_getElem?_getD]
      have e2 : (coneStep n (gs.foldl (coneStep n) []) g).getD gs.length [] =
          (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + gs.length))).flatMap
            (fun w => (w - n) :: (gs.foldl (coneStep n) []).getD (w - n) []) := by
        simp only [coneStep, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega)]
        simp [hlen]
      rw [e2, e1]
      simp only [List.mem_flatMap, List.mem_filter, List.mem_cons, decide_eq_true_eq]
      constructor
      · rintro ⟨w, ⟨hw, h1, h2⟩, h3⟩
        refine ⟨by simp, w, hw, h1, h2, ?_⟩
        rw [key (w - n) (by omega)]
        exact h3
      · rintro ⟨_, w, hw, h1, h2, h3⟩
        rw [key (w - n) (by omega)] at h3
        exact ⟨w, ⟨hw, h1, h2⟩, h3⟩
    · have e0 : (coneStep n (gs.foldl (coneStep n) []) g).getD j [] = [] := by
        simp only [coneStep, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl
      rw [e0]
      constructor
      · intro h0; simp at h0
      · rintro ⟨h0, _⟩
        simp at h0
        omega

lemma inCone_iff (n : ℕ) (C : Circuit) (i j : ℕ) :
    InCone n C i j ↔ j < C.gates.length ∧ ∃ k, k < j ∧ n + k ∈ (gateAt C j).inputs ∧
      (i = k ∨ InCone n C i k) := by
  have h := cones_char n C.gates i j
  unfold InCone cones gateAt
  rw [h]
  constructor
  · rintro ⟨h0, w, hw, h1, h2, h3⟩
    refine ⟨h0, w - n, by omega, ?_, h3⟩
    have : n + (w - n) = w := by omega
    rw [this]
    exact hw
  · rintro ⟨h0, k, hk, hw, h3⟩
    refine ⟨h0, n + k, hw, by omega, by omega, ?_⟩
    have : n + k - n = k := by omega
    rw [this]
    exact h3

lemma orStep_le {n : ℕ} {C : Circuit} {w w' : ℕ}
    (h : Relation.ReflTransGen (OrStep n C) w w') : w' ≤ w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | head hstep _ ih =>
    obtain ⟨k, _, rfl, _, _, hlt⟩ := hstep
    omega

lemma orStep_cone {n : ℕ} {C : Circuit} {w w' : ℕ}
    (h : Relation.ReflTransGen (OrStep n C) w w') :
    ∀ k h', w = n + k → w' = n + h' → h' = k ∨ InCone n C h' k := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro k h' h1 h2; left; omega
  | @head a c hstep hrest ih =>
    intro k h' h1 h2
    obtain ⟨k0, hk0, e, _, hin, hlt⟩ := hstep
    have hk : k0 = k := by omega
    subst hk
    have hle := orStep_le hrest
    obtain ⟨k1, hk1⟩ : ∃ k1, c = n + k1 := ⟨c - n, by omega⟩
    subst hk1
    right
    rw [inCone_iff]
    exact ⟨hk0, k1, by omega, hin, ih k1 h' rfl h2⟩

lemma operand_cone {n : ℕ} {C : Circuit} {a p h : ℕ} (ha : a < C.gates.length)
    (hin : p ∈ (gateAt C a).inputs) (hp : p < n + a)
    (hr : Relation.ReflTransGen (OrStep n C) p (n + h)) : InCone n C h a := by
  have hle := orStep_le hr
  obtain ⟨k1, rfl⟩ : ∃ k1, p = n + k1 := ⟨p - n, by omega⟩
  rw [inCone_iff]
  exact ⟨ha, k1, by omega, hin, orStep_cone hr k1 h rfl rfl⟩
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Circuit}

lemma gateAnd (ha : IsAO2 n C) {j : ℕ} (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.and) (x : Fin n → Bool) :
    gateVal n C j x = true ↔ ∀ w ∈ (gateAt C j).inputs, val C (List.ofFn x) w = true := by
  rw [gateVal_eq_val, val_and (n := n) (by simp) hj hop]
  exact ⟨fun h w hw => (h w hw).2, fun h w hw => ⟨ha.2.1 j hj w hw, h w hw⟩⟩

lemma inputsTwo (ha : IsAO2 n C) {j : ℕ} (hj : j < C.gates.length) :
    ∃ p q, (gateAt C j).inputs = [p,q] :=
  List.length_eq_two.mp (ha.2.2 _ (gateAt_mem hj))

lemma wireAllTrue (ha : IsAO2 n C) :
    ∀ w < n + C.gates.length, val C (List.ofFn (fun _ : Fin n => true)) w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases h : w < n
    · exact val_ofFn C _ ⟨w,h⟩
    · obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w-n, by omega⟩
      have hj : j < C.gates.length := by omega
      rcases ha.1 _ (gateAt_mem hj) with hop | hop
      · apply (val_and (n := n) (by simp) hj hop).mpr
        intro i hi
        have hi' := ha.2.1 j hj i hi
        exact ⟨hi', ih i hi' (by omega)⟩
      · obtain ⟨p,q,hpq⟩ := inputsTwo ha hj
        have hp : p ∈ (gateAt C j).inputs := by simp [hpq]
        have hp' := ha.2.1 j hj p hp
        exact (val_or (n := n) (by simp) hj hop).mpr ⟨p,hp,hp',ih p hp' (by omega)⟩

lemma junkData {j : ℕ} (hj : j ∈ junk G C) :
    j < C.gates.length ∧ (gateAt C j).op = GateOp.and ∧
      ∃ x : Fin n → Bool, gateVal n C j x = true ∧ graphFun G ∅ x = false := by
  obtain ⟨_, hop, hlt, hx⟩ := Finset.mem_filter.mp hj
  exact ⟨hlt, hop, hx⟩

lemma topData {j : ℕ} (hj : j ∈ tops G C) :
    j < C.gates.length ∧ (gateAt C j).op = GateOp.and ∧ BelowF G C j := by
  simpa only [tops, gatesWhere, Finset.mem_filter, Finset.mem_range] using hj

lemma coneLt {i j : ℕ} (h : InCone n C i j) : i < j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    obtain ⟨_, k, hkj, _, hik⟩ := (inCone_iff n C i j).mp h
    rcases hik with rfl | hik
    · exact hkj
    · exact (ih k hkj hik).trans hkj

lemma coneTrans {i j k : ℕ} (hij : InCone n C i j) (hjk : InCone n C j k) :
    InCone n C i k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨hk,l,hl,hm,hjl⟩ := (inCone_iff n C j k).mp hjk
    apply (inCone_iff n C i k).mpr
    refine ⟨hk,l,hl,hm,Or.inr ?_⟩
    rcases hjl with rfl | hjl
    · exact hij
    · exact ih l hl hjl

lemma lowerAndJunk (ht : TopForm G C) {i j : ℕ}
    (hj : (gateAt C j).op = GateOp.and) (hi : (gateAt C i).op = GateOp.and)
    (hcone : InCone n C i j) : i ∈ junk G C := by
  classical
  have hj' := ((inCone_iff n C i j).mp hcone).1
  have hi' := (coneLt hcone).trans hj'
  have hnb : ¬ BelowF G C i := fun h => ht i hi' j hj' hi h hj hcone
  have hex : ∃ x : Fin n → Bool, gateVal n C i x = true ∧ graphFun G ∅ x = false := by
    by_contra h
    exact hnb (fun x hx => Bool.eq_true_of_not_eq_false fun hf => h ⟨x,hx,hf⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi', hi, hi', hex⟩

lemma pairMember {i j k : ℕ} (h : junk G C = {j,k}) (hi : i ∈ junk G C) :
    i = j ∨ i = k := by
  simpa only [h, Finset.mem_insert, Finset.mem_singleton] using hi

def OrPath (n : ℕ) (C : Circuit) (p q : ℕ) : Prop :=
  Relation.ReflTransGen (OrStep n C) p q

lemma gateFromOr (ha : IsAO2 n C) (ht : TopForm G C)
    {j t : ℕ}
    (hblock : ∀ k ∈ junk G C, ¬ InCone n C j k)
    (hto : (gateAt C t).op = GateOp.and) (hit : InCone n C j t) :
    ∃ w ∈ (gateAt C t).inputs, OrPath n C w (n+j) := by
  have route : ∀ i, InCone n C i t → InCone n C j i → OrPath n C (n+i) (n+j) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi hji
      obtain ⟨hil,k,hki,hk,hjk⟩ := (inCone_iff n C j i).mp hji
      have hor : (gateAt C i).op = GateOp.or := by
        rcases ha.1 _ (gateAt_mem hil) with hia | hio
        · exact (hblock i (lowerAndJunk ht hto hia hi) hji).elim
        · exact hio
      apply Relation.ReflTransGen.head (r := OrStep n C)
        ⟨i,hil,rfl,hor,hk,by omega⟩
      rcases hjk with rfl | hjk
      · exact Relation.ReflTransGen.refl
      · have hkt : InCone n C k t :=
          coneTrans ((inCone_iff n C k i).mpr ⟨hil,k,hki,hk,Or.inl rfl⟩) hi
        exact ih k hki hkt hjk
  obtain ⟨htl,k,hkt,hk,hjk⟩ := (inCone_iff n C j t).mp hit
  refine ⟨n+k,hk,?_⟩
  rcases hjk with rfl | hjk
  · exact Relation.ReflTransGen.refl
  · exact route k ((inCone_iff n C k t).mpr ⟨htl,k,hkt,hk,Or.inl rfl⟩) hjk

lemma noConeJunk {j k : ℕ} (h : junk G C = {j,k}) (hn : ¬ InCone n C j k) :
    ∀ i ∈ junk G C, ¬ InCone n C j i := by
  intro i hi hi'
  rcases pairMember h hi with rfl | rfl
  · exact (Nat.lt_irrefl _ (coneLt hi'))
  · exact hn hi'

lemma noJunkBelow {j k : ℕ} (h : junk G C = {j,k}) (hn : ¬ InCone n C k j) :
    ∀ i ∈ junk G C, ¬ InCone n C i j := by
  intro i hi hi'
  rcases pairMember h hi with rfl | rfl
  · exact (Nat.lt_irrefl _ (coneLt hi'))
  · exact hn hi'

lemma wireSupport (ha : IsAO2 n C) {w : ℕ} {x : Fin n → Bool}
    (hx : val C (List.ofFn x) w = true) :
    (∃ v : Fin n, OrPath n C w v.val ∧ x v = true) ∨
    (∃ i < C.gates.length, (gateAt C i).op = GateOp.and ∧
      OrPath n C w (n+i) ∧ gateVal n C i x = true) := by
  obtain ⟨z,hp,hz,ht⟩ := or_trace (n := n) (by simp) w hx
  rcases ht with h | ⟨i,hi,rfl,ho⟩
  · left
    refine ⟨⟨z,h⟩,hp,?_⟩
    exact (val_ofFn C x ⟨z,h⟩).symm.trans hz
  · exact Or.inr ⟨i,hi,(ha.1 _ (gateAt_mem hi)).resolve_right ho,hp,hz⟩

def fires {n : ℕ} (a b : Fin n → Bool) (x : Fin n → Bool) : Prop :=
  (∃ u, a u = true ∧ x u = true) ∧ (∃ v, b v = true ∧ x v = true)

lemma pureJunk (ha : IsAO2 n C) (ht : TopForm G C) {j : ℕ}
    (hj : j ∈ junk G C) (hn : ∀ i ∈ junk G C, ¬ InCone n C i j) :
    ∃ a b : Fin n → Bool, ∀ x, gateVal n C j x = true ↔ fires a b x := by
  classical
  obtain ⟨hjl,hjo,_⟩ := junkData hj
  obtain ⟨p,q,hpq⟩ := inputsTwo ha hjl
  let A (w : ℕ) (v : Fin n) : Bool := decide (OrPath n C w v.val)
  have wire (w : ℕ) (hw : w ∈ (gateAt C j).inputs) (x : Fin n → Bool) :
      val C (List.ofFn x) w = true ↔ ∃ v, A w v = true ∧ x v = true := by
    constructor
    · intro h
      rcases wireSupport ha h with ⟨v,hr,hv⟩ | ⟨i,hi,hop,hr,_⟩
      · exact ⟨v,decide_eq_true hr,hv⟩
      · have hc := operand_cone hjl hw (ha.2.1 j hjl w hw) hr
        exact (hn i (lowerAndJunk ht hjo hop hc) hc).elim
    · rintro ⟨v,hr,hv⟩
      exact orStep_up (n := n) (by simp) (of_decide_eq_true hr)
        ((val_ofFn C x v).trans hv)
  refine ⟨A p,A q,fun x => ?_⟩
  rw [gateAnd ha hjl hjo, hpq]
  have hp : p ∈ (gateAt C j).inputs := by simp [hpq]
  have hq : q ∈ (gateAt C j).inputs := by simp [hpq]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  rw [wire p hp, wire q hq]
  rfl


end PEqualNP.Outside.L_meta_17645.Raw

namespace PEqualNP.Outside.L_meta_17645.Chart

open PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership PEqualNP.TopForm
abbrev Vertex := Fin 11
abbrev EdgeRow := Fin 16
abbrev graph := edgeGraph 11 [(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),(4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
def edgeRow : EdgeRow → Vertex × Vertex := ![(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),(4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
def unpack (m : BitVec 16) : Finset EdgeRow := Finset.univ.filter fun e => m.getLsbD e.val = true
def bits (m : Nat) (v:Vertex) := m.testBit v.val
def neg : Fin 7 → Fin 4 → Vertex → Bool := ![![bits 177,bits 596,bits 1408,bits 1546],![bits 113,bits 389,bits 540,bits 1186],![bits 71,bits 540,bits 1066,bits 1408],![bits 57,bits 325,bits 1186,bits 1546],![bits 43,bits 113,bits 540,bits 582],![bits 99,bits 325,bits 1186,bits 1408],![bits 149,bits 389,bits 582,bits 1066]]
def pr : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def opts : Fin 7 → Fin 6 → BitVec 16 := ![![42990,63741,46456,3295,56731,16247],![60143,63406,52729,15998,64453,46411],![65466,57229,53205,62923,15455,64375],![64175,64889,62968,52165,24468,46975],![65467,63466,63406,63406,63466,65467],![64487,53245,52213,52165,53213,64503],![65279,45050,64841,12278,64325,55183]]
set_option maxHeartbeats 0 in
theorem allOff : ∀ g i, graphFun graph ∅ (neg g i)=false := by decide +kernel

theorem indexPair : ∀ i j : Fin 4, i<j → ∃ k, pr k=(i,j) := by decide +kernel

set_option maxHeartbeats 0 in
theorem optionsCorrect : ∀ g k r, (let x := (edgeRow r).1; let y := (edgeRow r).2;
  ¬ ((neg g (pr k).1 x = true ∨ neg g (pr k).2 x = true) ∧
      (neg g (pr k).1 y = true ∨ neg g (pr k).2 y = true))) → r ∈ unpack (opts g k) := by
  decide +kernel

theorem prune {X : Finset EdgeRow} {p q r : BitVec 16}
    (hp : X ⊆ unpack p) (hq : X ⊆ unpack q)
    (mask : (p &&& q) &&& r = (p &&& q)) : X ⊆ unpack r := by
  intro i hi
  have a := (Finset.mem_filter.mp (hp hi)).2
  have b := (Finset.mem_filter.mp (hq hi)).2
  have h := congrArg (fun m : BitVec 16 => m.getLsbD i.val) mask
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  simpa only [BitVec.getLsbD_and,a,b,Bool.true_and] using h
def env1 : Fin 6 → BitVec 16 := opts 0
def data2 : Array (BitVec 16) := #[42926,59629,15990,52633,63685,41710,51449,54666,14118,61612,14460,15173,10855,9838,55681,51339,38155,46376,13635,41924,46408,42314,2255,3289,3166,34280,3441,34168,13432,7194,45129,1099]
def env2 (i : Fin 32) := data2[i.val]!
def idx2 : Array (Fin 32) := #[5,0,25,13,19,21,1,9,6,10,4,30,1,17,27,28,20,20,22,0,23,24,1,31,15,7,3,29,14,16,12,8,26,2,11,18]
def next2 (i : Fin 6) (k : Fin 6) := idx2[i.val*6+k.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem step2 : ∀ i k, (env1 i &&& opts 1 k) &&& env2 (next2 i k) = (env1 i &&& opts 1 k) := by decide +kernel
def data3 : Array (BitVec 16) := #[14966,42922,15922,63557,15446,59493,10855,15173,52617,54666,52625,52632,14428,3166,41574,51313,55429,51341,59560,61608,51384,61633,51397,57545,51409,38155,14114,41766,13094,46376,13635,46408,42314,55681,34700,7194,61476,14392,13368,10317,9294,2127,3668,3161,13400,63616,51338,49291,53388,41162,3281,45129,34104,41796,3409,2417,33732,34248,51203,7684,203,1225,5892,3376,34128,33136,1099,41408]
def env3 (i : Fin 68) := data3[i.val]!
def idx3 : Array (Fin 68) := #[1,34,34,1,40,27,18,17,22,23,39,5,2,59,42,4,4,0,11,8,10,8,43,10,45,16,22,21,3,3,1,34,56,49,40,14,20,8,24,23,43,15,9,9,8,9,9,9,26,62,34,26,4,28,19,48,16,19,12,36,37,12,0,12,12,0,7,7,7,7,3,7,0,6,6,6,6,6,1,34,42,32,40,0,33,33,8,33,3,33,46,8,8,47,41,58,9,25,8,25,25,25,29,9,1,29,29,29,26,25,30,30,30,30,1,34,56,67,0,53,29,9,31,31,31,31,1,1,31,32,32,32,46,17,22,60,41,6,11,8,50,61,43,15,13,13,4,13,13,0,1,1,57,57,13,65,63,8,54,30,43,55,52,1,64,31,13,65,38,9,4,31,44,0,35,35,2,9,35,0,19,25,3,51,51,3,1,8,30,66,66,6]
def next3 (i : Fin 32) (k : Fin 6) := idx3[i.val*6+k.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem step3 : ∀ i k, (env2 i &&& opts 2 k) &&& env3 (next3 i k) = (env2 i &&& opts 2 k) := by decide +kernel
def data4 : Array (BitVec 16) := #[12918,42794,63493,59429,63553,59489,51313,55429,51341,59560,61608,51397,14886,10791,41574,8807,41642,41766,13094,13125,13398,52489,38155,52497,52504,46376,13635,46408,42314,54664,50584,42408,13874,14114,61476,51256,14392,45125,57417,14424,12380,41061,14448,61569,53386,53388,57481,51338,49291,49336,61632,57544,55553,14657,2417,51585,14853,63616,2885,41796,33732,15408,13368,9294,15440,3161,13400,1118,34104,3409,19856,34248,45129,34572,14348,2063,10313,8269,79,49360,33136,22912,10253,41408,6676,33420,6916,7188,7192,5146,1099,3376,34128,7684,7696,3604,51203,1620,5892,1924,6154,1232]
def env4 (i : Fin 102) := data4[i.val]!
def idx4 : Array (Fin 102) := #[12,42,0,58,84,0,16,1,31,60,99,1,12,61,32,12,94,32,2,4,4,11,2,37,12,64,20,11,87,20,3,5,5,11,2,41,13,5,0,58,12,15,56,53,19,58,86,19,8,21,29,55,70,21,44,29,29,29,29,22,7,23,30,55,70,23,8,24,30,55,70,24,74,39,39,11,84,40,75,65,65,11,87,67,14,5,5,14,0,14,3,6,6,4,6,6,7,2,7,7,7,2,8,8,8,7,7,8,9,9,9,7,7,1,10,10,10,7,7,10,9,35,49,7,70,35,43,4,50,11,7,4,7,4,11,11,7,11,46,38,51,11,7,38,7,6,79,11,70,6,22,22,22,21,22,22,0,25,25,1,33,33,14,1,1,17,17,17,0,18,18,17,18,18,10,25,25,1,22,25,26,26,26,19,22,26,10,27,27,27,22,27,1,27,27,27,1,28,7,52,29,55,81,22,85,1,29,60,99,73,100,88,62,2,61,89,34,10,10,2,2,34,36,36,36,2,36,36,10,62,62,0,20,62,82,76,27,11,2,77,63,27,27,0,20,63,75,65,27,11,2,78,12,64,20,58,95,97,8,65,65,4,23,65,10,66,66,0,20,66,57,2,10,7,7,2,47,8,8,7,7,1,48,8,8,7,7,22,45,10,10,7,7,45,16,27,51,11,7,28,7,65,101,11,70,65,72,72,27,4,0,72,1,68,68,1,23,68,14,27,27,59,17,59,2,69,69,53,23,69,3,54,54,53,23,54,60,27,60,60,60,59,8,27,71,60,29,27,96,2,2,2,2,22,12,61,20,12,93,93,48,38,51,11,7,78,8,65,71,11,29,65,0,22,22,17,98,98,3,91,68,21,23,68,1,92,92,27,23,92,1,80,80,27,23,80,22,65,27,4,1,90,9,27,83,60,29,27]
def next4 (i : Fin 68) (k : Fin 6) := idx4[i.val*6+k.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem step4 : ∀ i k, (env3 i &&& opts 3 k) &&& env4 (next4 i k) = (env3 i &&& opts 3 k) := by decide +kernel
def data5 : Array (BitVec 16) := #[42794,13874,59560,61608,41642,52489,38155,52497,52504,14114,41766,13094,46376,46408,42314,54664,50584,42408,63489,59425,14882,10787,61476,51249,15408,51256,14392,13368,12898,41570,55425,61569,63616,51337,53386,53388,57481,51338,49291,49336,61632,57544,13571,55553,34572,34104,13634,51585,19856,34248,14849,13318,9230,3097,7192,5146,51203,57440,33420,13057,14593,2353,3376,13120,41792,7696,33668,22912,1924,45065,33728,41408,5892,12300,2059,6154,2817,33120,10249,6912,1600]
def env5 (i : Fin 81) := data5[i.val]!
def idx5 : Array (Fin 81) := #[1,28,11,11,28,1,0,0,0,0,0,0,18,3,22,22,3,18,19,2,22,22,2,19,18,40,3,3,40,18,19,57,2,2,57,19,23,57,2,2,57,23,30,3,35,35,3,30,33,2,35,35,2,33,2,2,2,2,2,2,3,3,3,3,3,3,30,40,35,35,40,30,20,1,11,11,1,20,21,0,10,10,0,21,0,29,10,10,29,0,21,28,10,10,28,21,4,4,4,4,4,4,0,0,10,10,0,0,9,9,11,11,9,9,59,63,11,11,63,59,1,46,51,51,46,1,5,5,5,5,5,5,6,6,6,6,6,6,7,5,5,5,5,7,8,5,5,5,5,8,12,12,12,12,12,12,42,46,9,9,46,42,12,13,12,12,13,12,0,14,0,0,14,0,15,15,15,15,15,15,16,15,15,15,15,16,17,17,17,17,17,17,1,1,1,1,1,1,9,9,9,9,9,9,3,3,22,22,3,3,25,2,2,2,2,25,26,3,3,3,3,26,18,13,22,22,13,18,36,41,2,2,41,36,26,13,3,3,13,26,26,13,73,73,13,26,19,29,10,10,29,19,24,28,1,1,28,24,31,3,3,3,3,31,34,34,34,34,34,34,3,3,35,35,3,3,36,2,2,2,2,36,37,34,34,34,34,37,38,34,34,34,34,38,39,2,2,2,2,39,3,40,3,3,40,3,2,41,2,2,41,2,43,15,15,15,15,43,60,13,9,9,13,60,61,77,0,0,77,61,47,15,15,15,15,47,50,1,11,11,1,50,32,3,3,3,3,32,76,63,10,10,63,76,0,64,10,10,64,0,66,70,66,66,70,66,24,1,1,1,1,24,27,12,12,12,12,27,0,14,52,52,14,0,24,13,1,1,13,24,53,13,0,0,13,53,27,13,12,12,13,27,55,14,52,52,14,55,45,0,0,0,0,45,7,13,0,0,13,7,48,15,15,15,15,48,15,49,15,15,49,15,69,13,3,3,13,69,0,0,44,44,0,0,26,3,73,73,3,26,74,0,52,52,0,74,78,13,0,0,13,78,36,13,52,52,13,36,6,14,52,52,14,6,16,40,2,2,40,16,45,77,0,0,77,45,67,15,15,15,15,67,78,0,52,52,0,78,17,71,17,17,71,17,65,1,11,11,1,65,4,4,58,58,4,4,79,9,11,11,9,79,24,1,51,51,1,24,54,6,6,6,6,54,55,6,6,6,6,55,6,14,0,0,14,6,62,0,0,0,0,62,7,13,0,0,13,7,65,1,72,72,1,65,65,1,1,1,1,65,65,0,44,44,0,65,56,34,34,34,34,56,1,80,44,44,80,1,9,9,72,72,9,9,68,68,68,68,68,68,75,6,6,6,6,75,16,49,15,15,49,16]
def next5 (i : Fin 102) (k : Fin 6) := idx5[i.val*6+k.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem step5 : ∀ i k, (env4 i &&& opts 4 k) &&& env5 (next5 i k) = (env4 i &&& opts 4 k) := by decide +kernel
def data6 : Array (BitVec 16) := #[52489,52497,52504,41766,13094,50584,63489,59425,10787,61476,14882,12850,51249,51256,12898,41570,55425,61569,63616,51337,59552,61600,41634,51368,49336,61632,34572,34600,34104,51585,19856,34216,34248,55553,14849,3097,14384,51203,57440,53380,49292,33420,49283,13057,33448,49352,14593,51330,37123,12547,53378,45344,2353,3376,45376,41282,12610,13120,41792,53632,33668,22912,1924,41376,33728,41408,1584,3600,2817,33120,6672,6912,1600]
def env6 (i : Fin 73) := data6[i.val]!
def idx6 : Array (Fin 73) := #[3,27,3,3,26,3,4,66,11,3,66,11,20,23,20,16,19,20,21,23,20,5,5,21,22,44,22,22,41,22,0,0,0,0,0,0,48,0,0,0,0,48,0,1,1,0,1,1,0,2,1,0,2,1,4,27,3,3,26,4,3,3,3,3,3,3,4,3,3,3,3,4,51,27,3,0,0,51,54,32,32,32,32,54,55,32,32,32,32,55,59,5,5,5,5,59,5,5,5,5,5,5,63,31,31,5,5,63,6,0,0,0,0,6,7,7,7,0,0,7,10,8,8,8,8,10,8,8,8,8,8,8,9,9,9,9,9,9,7,12,12,0,1,12,10,53,12,0,1,36,7,13,12,0,2,12,10,13,12,0,2,36,4,28,11,0,2,11,14,14,14,14,14,14,15,15,15,15,15,15,16,16,16,16,16,16,17,16,16,16,16,17,18,16,16,16,16,18,16,19,16,16,19,16,50,5,5,5,5,50,39,40,39,39,40,39,17,19,16,16,19,17,47,19,16,16,19,47,42,19,16,16,19,42,20,24,24,5,5,24,25,25,25,25,25,25,25,45,25,25,45,25,49,0,0,0,0,49,33,0,0,0,0,33,3,26,3,3,26,3,3,28,28,0,2,28,56,32,32,32,32,56,29,29,29,29,29,29,29,30,30,29,30,30,32,32,32,32,32,32,34,8,8,8,8,34,4,26,3,3,26,4,3,26,3,3,26,3,0,35,1,0,35,1,6,2,1,0,2,36,4,2,1,0,2,11,37,0,0,0,0,37,38,38,38,25,25,38,41,41,41,41,41,41,43,43,43,43,43,43,46,0,0,0,0,46,52,52,52,0,1,52,52,53,52,0,1,52,57,57,57,57,57,57,58,58,58,58,58,58,10,67,67,8,67,70,60,60,60,60,60,60,61,29,29,29,29,61,60,62,60,60,62,60,6,0,0,0,0,6,64,64,64,64,64,64,65,32,32,32,32,65,4,26,3,3,26,4,4,26,3,3,26,4,8,0,0,0,0,8,10,0,0,0,0,10,68,68,68,68,68,68,69,69,69,32,32,69,6,0,0,0,0,6,71,68,68,68,68,71,14,72,14,14,72,14]
def next6 (i : Fin 81) (k : Fin 6) := idx6[i.val*6+k.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem step6 : ∀ i k, (env5 i &&& opts 5 k) &&& env6 (next6 i k) = (env5 i &&& opts 5 k) := by decide +kernel
def data7 : Array (BitVec 16) := #[52489,63489,52241,52248,59425,10787,61476,41510,12838,14882,51249,12850,51256,12898,41570,55425,61569,63616,51337,50328,59552,61600,41634,51368,49336,61632,34572,36120,41762,8998,34600,34104,50568,34200,34216,34248,55553,3097,14384,51203,57440,53632,19600,49292,33420,49283,13057,33448,13060,49352,14593,51330,41732,33542,4870,53378,53380,3376,45376,41282,41792,49537,33668,3472,37123,41376,33728,41408,1924,14849,13120,3600,1584,6672,2817,33120,35200,12291,6912,1600]
def env7 (i : Fin 80) := data7[i.val]!
def idx7 : Array (Fin 80) := #[0,0,0,0,0,0,2,27,0,27,0,0,3,27,0,27,0,0,7,28,28,29,52,53,8,28,46,29,48,54,19,33,0,33,0,32,1,1,1,1,1,1,4,4,1,4,1,0,5,5,1,5,5,5,6,4,1,6,6,6,9,5,1,5,9,8,11,11,1,11,8,8,10,10,0,10,0,0,12,12,0,10,0,0,13,13,13,13,13,8,14,14,14,13,14,7,15,15,1,15,1,15,16,16,1,16,1,15,17,17,1,17,1,15,18,18,0,15,0,18,20,20,1,20,1,15,21,20,1,20,1,15,22,22,1,22,7,22,23,23,0,20,0,18,24,24,0,24,0,18,25,25,25,25,25,15,26,26,0,26,26,26,30,30,0,30,26,26,31,31,0,31,0,0,15,76,0,63,0,61,42,63,0,63,0,32,34,34,0,34,0,32,35,35,35,35,35,32,1,0,36,0,36,36,69,5,1,5,69,46,37,3,0,2,0,0,38,38,1,38,1,1,39,39,0,5,0,39,40,14,25,13,25,0,56,15,1,43,6,56,43,18,0,43,6,43,44,44,0,44,7,44,45,22,0,22,0,45,46,28,46,28,46,46,47,47,0,22,7,44,49,35,49,25,25,18,1,50,50,50,50,36,51,51,0,51,0,45,64,28,36,28,36,64,77,28,46,28,46,64,55,22,1,22,1,55,6,28,58,28,58,36,10,57,0,57,0,0,57,57,0,57,0,0,25,58,58,58,58,36,14,59,58,59,58,28,13,59,58,59,58,54,13,60,58,60,70,46,14,60,58,60,60,26,15,32,36,32,36,41,44,62,0,62,26,62,15,63,36,63,36,41,68,68,0,68,26,68,20,65,28,65,28,32,66,66,35,66,60,62,25,67,58,67,58,32,72,72,0,72,5,26,71,71,0,71,5,26,5,74,0,74,74,46,14,75,35,75,35,0,73,71,1,71,9,8,9,74,36,74,78,46,79,79,35,79,13,26]
def next7 (i : Fin 73) (k : Fin 6) := idx7[i.val*6+k.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem step7 : ∀ i k, (env6 i &&& opts 6 k) &&& env7 (next7 i k) = (env6 i &&& opts 6 k) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem small : ∀ i, (unpack (env7 i)).card ≤ 6 ∨ env7 i = 52489 := by decide +kernel
theorem chart_bound (X : Finset EdgeRow) (adm : ∀ g, ∃ k, X ⊆ unpack (opts g k)) : X.card ≤ 6 ∨ X ⊆ unpack 52489 := by
  obtain ⟨k0,g0⟩ := adm 0
  obtain ⟨k1,g1⟩ := adm 1
  obtain ⟨k2,g2⟩ := adm 2
  obtain ⟨k3,g3⟩ := adm 3
  obtain ⟨k4,g4⟩ := adm 4
  obtain ⟨k5,g5⟩ := adm 5
  obtain ⟨k6,g6⟩ := adm 6
  have h1 : X ⊆ unpack (env1 k0) := g0
  have h2 := prune h1 g1 (step2 _ k1)
  have h3 := prune h2 g2 (step3 _ k2)
  have h4 := prune h3 g3 (step4 _ k3)
  have h5 := prune h4 g4 (step5 _ k4)
  have h6 := prune h5 g5 (step6 _ k5)
  have h7 := prune h6 g6 (step7 _ k6)
  rcases small (next7 (next6 (next5 (next4 (next3 (next2 k0 k1) k2) k3) k4) k5) k6) with sm|eq
  · exact Or.inl ((Finset.card_le_card h7).trans sm)
  · exact Or.inr (eq ▸ h7)
theorem three_clause_bound (A : Fin 3 → Finset Vertex) (X : Finset EdgeRow)
    (edges : ∀ e∈X, ∀ k, ∃ v∈A k, v=(edgeRow e).1 ∨ v=(edgeRow e).2)
    (clean : ∀ x : Vertex → Bool, (∀ k, ∃ v∈A k, x v=true) → graphFun graph ∅ x=true) :
    X.card ≤ 6 ∨ X ⊆ unpack 52489 := by
  classical
  apply chart_bound
  intro g
  have misses (i : Fin 4) : ∃ k, ∀ v∈A k, neg g i v ≠ true := by
    by_contra! h
    have h1 := clean (neg g i) h
    rw [allOff] at h1
    contradiction
  choose color off using misses
  have bad : ¬Function.Injective color := by
    intro hinj
    have h := Fintype.card_le_of_injective color hinj
    simp at h
  unfold Function.Injective at bad
  push_neg at bad
  obtain ⟨i,j,same,neq⟩ := bad
  have solve (i j : Fin 4) (ord : i<j) (same : color i=color j) :
      ∃ k, X ⊆ unpack (opts g k) := by
    obtain ⟨k,hk⟩ := indexPair i j ord
    refine ⟨k,fun r hr => optionsCorrect g k r ?_⟩
    dsimp only
    rw [hk]
    intro blocked
    obtain ⟨v,hv,hv'⟩ := edges r hr (color i)
    have hvi := off i v hv
    have hvj := off j v (same ▸ hv)
    rcases hv' with rfl | rfl
    · exact blocked.1.elim hvi hvj
    · exact blocked.2.elim hvi hvj
  rcases lt_or_gt_of_ne neq with h | h
  · exact solve i j h same
  · exact solve j i h same.symm

end PEqualNP.Outside.L_meta_17645.Chart

namespace PEqualNP.Outside.L_meta_17645
open PEqualNP.TopForm PEqualNP.CircuitLowerBounds PEqualNP.EdgeOwnership PEqualNP.MetaComplexity.NestedCover
open Chart

abbrev edge (e : EdgeRow) : Sym2 Vertex := s((edgeRow e).1,(edgeRow e).2)

set_option maxRecDepth 4096 in
theorem coveredBoard : graph.edgeFinset ⊆ Finset.univ.image edge := by decide +kernel

noncomputable def guardedRows (C : Circuit) (j : ℕ) : Finset EdgeRow :=
  Finset.univ.filter fun r => gateVal 11 C j (pairInput (edgeRow r).1 (edgeRow r).2) = true ∧
    ((edgeRow r).1 ∈ wmax graph C j ∨ (edgeRow r).2 ∈ wmax graph C j)

theorem oneShape (C : Circuit) (j : ℕ) {a b : Vertex → Bool}
    (raw : ∀ x, gateVal 11 C j x=true ↔ Raw.fires a b x) :
    (guardedRows C j).card ≤ 6 ∨ guardedRows C j ⊆ unpack 52489 := by
  classical
  let A : Fin 3 → Finset Vertex := ![Finset.univ.filter (fun v => a v = true),
    Finset.univ.filter (fun v => b v = true),wmax graph C j]
  apply three_clause_bound A
  · intro r hr k
    obtain ⟨go,guard⟩ := (Finset.mem_filter.mp hr).2
    obtain ⟨⟨v,av,xv⟩,w,bw,xw⟩ := (raw _).mp go
    fin_cases k
    · exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,av⟩,(Routing.pairInput_true _ _ _).mp xv⟩
    · exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bw⟩,(Routing.pairInput_true _ _ _).mp xw⟩
    · rcases guard with h|h
      · exact ⟨(edgeRow r).1,h,Or.inl rfl⟩
      · exact ⟨(edgeRow r).2,h,Or.inr rfl⟩
  · intro x hit
    obtain ⟨v,hv,xv⟩ := hit 0
    obtain ⟨w,hw,xw⟩ := hit 1
    obtain ⟨z,hz,xz⟩ := hit 2
    change v ∈ Finset.univ.filter (fun t => a t = true) at hv
    change w ∈ Finset.univ.filter (fun t => b t = true) at hw
    change z ∈ wmax graph C j at hz
    exact (Finset.mem_filter.mp hz).2 x
      ((raw x).mpr ⟨⟨v,(Finset.mem_filter.mp hv).2,xv⟩,⟨w,(Finset.mem_filter.mp hw).2,xw⟩⟩) xz

lemma combineShapes (X Y : Finset EdgeRow)
    (a : X.card ≤ 6 ∨ X ⊆ unpack 52489) (b : Y.card ≤ 6 ∨ Y ⊆ unpack 52489) :
    (X ∪ Y).card ≤ 13 := by
  have h : (unpack 52489).card = 7 := by decide
  have sum := Finset.card_union_le X Y
  rcases a with hx|hx <;> rcases b with hy|hy
  · omega
  · have := Finset.card_le_card hy
    omega
  · have := Finset.card_le_card hx
    omega
  · have := Finset.card_le_card (Finset.union_subset hx hy)
    omega

theorem privateThirteen (C : Circuit) {j k : ℕ}
    (least : IsLeastAO graph C) (top : TopForm graph C) (pair : junk graph C = {j,k})
    (jk : ¬ InCone 11 C j k) (kj : ¬ InCone 11 C k j)
    (dis : ∀ i ∈ junk graph C, ∀ l ∈ junk graph C, i ≠ l →
      Disjoint (Ustar graph C ∩ gammaE graph C i) (Ustar graph C ∩ gammaE graph C l)) :
    (Ustar graph C).card ≤ 13 := by
  classical
  have hj : j ∈ junk graph C := by simp [pair]
  have hk : k ∈ junk graph C := by simp [pair]
  have pair' : junk graph C = {k,j} := pair.trans (Finset.pair_comm _ _)
  obtain ⟨a,b,raw⟩ := Raw.pureJunk least.1 top hj (Raw.noJunkBelow pair kj)
  obtain ⟨c,d,raw'⟩ := Raw.pureJunk least.1 top hk (Raw.noJunkBelow pair' jk)
  have bound := combineShapes _ _ (oneShape C j raw) (oneShape C k raw')
  have sub : Ustar graph C ⊆ (guardedRows C j ∪ guardedRows C k).image edge := by
    intro e he
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp (coveredBoard (Finset.mem_sdiff.mp he).1)
    obtain ⟨a,ha,b,i,hi,_,_,on⟩ := Routing.residualTrace least top he
    have gmem : edge r ∈ gammaE graph C i := Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp he).1,(edgeRow r).1,(edgeRow r).2,rfl,on⟩
    rcases Routing.partition_guard (I:=junk graph C) least top (fun _ h => h) dis he hi gmem
      with ⟨t,ht,mem⟩ | ⟨h,hn,_⟩
    · have guard : (edgeRow r).1 ∈ wmax graph C i ∨ (edgeRow r).2 ∈ wmax graph C i := by
        rcases Sym2.mem_iff.mp mem with h|h
        · exact Or.inl (h ▸ ht)
        · exact Or.inr (h ▸ ht)
      have row : r ∈ guardedRows C i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,on,guard⟩
      refine Finset.mem_image.mpr ⟨r,?_,rfl⟩
      rw [pair] at hi
      rcases Finset.mem_insert.mp hi with h|h
      · exact Finset.mem_union_left _ (h ▸ row)
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mp h ▸ row)
    · exact ((Finset.mem_sdiff.mp hn).2 (Finset.mem_sdiff.mp hn).1).elim
  exact (Finset.card_le_card sub).trans ((Finset.card_image_le).trans bound)
end PEqualNP.Outside.L_meta_17645
