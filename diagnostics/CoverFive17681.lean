import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.TopForm

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem PEqualNP.Outside.L_meta_17681.pinOne : ∀ (x1 : ℕ) (x2 : Fin x1) (x3 : ℕ) (x4 : PEqualNP.CircuitLowerBounds.Circuit), x4.size = x3 → PEqualNP.TopForm.IsAO2 x1 x4 → (∃ (x7 : Fin x1 → Bool) (x8 : Fin x1 → Bool), x4.eval (List.ofFn (Function.update x7 x2 Bool.false)) ≠ x4.eval (List.ofFn (Function.update x8 x2 Bool.false))) → ∃ (x8 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsAO2 x1 x8 ∧ x8.size ≤ x4.size ∧ ((∃ (x9 : Fin x1 → Bool), x4.eval (List.ofFn x9) ≠ x4.eval (List.ofFn (Function.update x9 x2 Bool.false))) → x8.size < x4.size) ∧ ∀ (x9 : Fin x1 → Bool), x8.eval (List.ofFn x9) = x4.eval (List.ofFn (Function.update x9 x2 Bool.false)) := by
  classical
  have evalAnd (xs : List Bool) : GateOp.and.eval xs = xs.all id := rfl
  have evalOr (xs : List Bool) : GateOp.or.eval xs = xs.any id := rfl

  let stepWire (w : List Bool) (g : Gate) : List Bool :=
    w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

  have wires_eq_foldl (C : Circuit) (x : List Bool) :
      C.wires x = C.gates.foldl stepWire x := rfl

  have foldl_length (gs : List Gate) (w : List Bool) :
      (gs.foldl stepWire w).length = w.length + gs.length := by
    induction gs generalizing w with
    | nil => simp (config := {congrConsts := false})
    | cons g gs ih =>
      rw [List.foldl_cons, ih]
      simp (config := {congrConsts := false}) [stepWire]
      omega

  have foldl_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
      (gs.foldl stepWire w).getD i false = w.getD i false := by
    induction gs generalizing w with
    | nil => rfl
    | cons g gs ih =>
      simp (config := {congrConsts := false}) only [List.foldl_cons]
      have hlt : i < (stepWire w g).length := by simp (config := {congrConsts := false}) [stepWire]; omega
      rw [ih (stepWire w g) hlt]
      simp (config := {congrConsts := false}) [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

  have getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
    simp (config := {congrConsts := false}) [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

  have foldl_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
      (gs.foldl stepWire w).getD (w.length + j) false =
        (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
          if i < w.length + j then (gs.foldl stepWire w).getD i false else false) := by
    induction gs generalizing w j with
    | nil => simp (config := {congrConsts := false}) at hj
    | cons g gs ih =>
      rw [List.foldl_cons]
      cases j with
      | zero =>
        have h1 : w.length < (stepWire w g).length := by simp (config := {congrConsts := false}) [stepWire]
        rw [Nat.add_zero, foldl_getD_lt gs (stepWire w g) w.length h1]
        simp (config := {congrConsts := false}) only [List.getElem_cons_zero]
        have h2 : (stepWire w g).getD w.length false =
            g.op.eval (g.inputs.map fun i => w.getD i false) := by
          simp (config := {congrConsts := false}) [stepWire, List.getD_eq_getElem?_getD]
        rw [h2]
        congr 1
        apply List.map_congr_left
        intro i _
        by_cases hi : i < w.length
        · rw [ite_eq_left hi, foldl_getD_lt gs (stepWire w g) i (by simp (config := {congrConsts := false}) [stepWire]; omega)]
          simp (config := {congrConsts := false}) [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
        · rw [ite_eq_right hi]; exact getD_ge w i (by omega)
      | succ j =>
        have hj' : j < gs.length := by simpa (config := {congrConsts := false}) using hj
        have key := ih (stepWire w g) j hj'
        have hl : (stepWire w g).length = w.length + 1 := by simp (config := {congrConsts := false}) [stepWire]
        rw [hl] at key
        have e : w.length + (j + 1) = w.length + 1 + j := by omega
        simp (config := {congrConsts := false}) only [List.getElem_cons_succ]
        rw [e]
        exact key

  let val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false

  have eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

  have gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
    change C.gates.getD j ⟨GateOp.or, []⟩ = C.gates[j]
    simp (config := {congrConsts := false}) [List.getD_eq_getElem?_getD, hj]

  have gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
    rw [gateAt_eq hj]; exact List.getElem_mem hj

  have val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
      val C x u = x.getD u false := by
    unfold val; rw [wires_eq_foldl]; exact foldl_getD_lt _ _ _ (by omega)

  have val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
      (hu : n + C.gates.length ≤ u) : val C x u = false := by
    unfold val; apply getD_ge; rw [wires_eq_foldl, foldl_length]; omega

  have val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
      (hj : j < C.gates.length) :
      val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
        if i < n + j then val C x i else false) := by
    subst hx
    rw [gateAt_eq hj]
    exact foldl_getD_gate C.gates x j hj

  let OpMono (R : Bool → Bool → Prop) : Prop :=
    ∀ (op : GateOp), (op = GateOp.and ∨ op = GateOp.or) → ∀ (l : List ℕ) (f g : ℕ → Bool),
      (∀ i ∈ l, R (f i) (g i)) → R (op.eval (l.map f)) (op.eval (l.map g))

  have opMono_eq : OpMono Eq := by
    intro op _ l f g h
    rw [List.map_congr_left h]

  have opMono_imp : OpMono (fun a b => a = true → b = true) := by
    intro op hop l f g h
    rcases hop with rfl | rfl
    · simp (config := {congrConsts := false}) only [evalAnd, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
      intro h1 i hi; exact h i hi (h1 i hi)
    · simp (config := {congrConsts := false}) only [evalOr, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
      rintro ⟨i, hi, h1⟩; exact ⟨i, hi, h i hi h1⟩

  have val_or {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
      (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.or) :
      val C x (n + r) = true ↔ ∃ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
    rw [val_gate hx hr, hop]
    simp (config := {congrConsts := false}) only [evalOr, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    constructor
    · rintro ⟨i, hi, h⟩
      by_cases hlt : i < n + r
      · rw [ite_eq_left hlt] at h; exact ⟨i, hi, hlt, h⟩
      · rw [ite_eq_right hlt] at h; cases h
    · rintro ⟨i, hi, hlt, h⟩
      exact ⟨i, hi, by rw [ite_eq_left hlt]; exact h⟩

  have val_and {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
      (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.and) :
      val C x (n + r) = true ↔ ∀ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
    rw [val_gate hx hr, hop]
    simp (config := {congrConsts := false}) only [evalAnd, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    constructor
    · intro h i hi
      have h' := h i hi
      by_cases hlt : i < n + r
      · rw [ite_eq_left hlt] at h'; exact ⟨hlt, h'⟩
      · rw [ite_eq_right hlt] at h'; cases h'
    · intro h i hi
      rw [ite_eq_left (h i hi).1]; exact (h i hi).2

  have val_prefix {n : ℕ} {C D : Circuit} {x : List Bool} (hx : x.length = n) {m : ℕ}
      (hmC : m ≤ C.gates.length) (hmD : m ≤ D.gates.length)
      (hg : ∀ k < m, gateAt D k = gateAt C k) : ∀ u, u < n + m → val D x u = val C x u := by
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro hu
      by_cases hun : u < n
      · rw [val_input hx hun, val_input hx hun]
      · obtain ⟨k, rfl⟩ : ∃ k, u = n + k := ⟨u - n, by omega⟩
        have hk : k < m := by omega
        rw [val_gate hx (by omega), val_gate hx (by omega), hg k hk]
        congr 1
        apply List.map_congr_left
        intro i _
        by_cases hi : i < n + k
        · rw [ite_eq_left hi, ite_eq_left hi]; exact ih i hi (by omega)
        · rw [ite_eq_right hi, ite_eq_right hi]

  let aliasWire (w i u : ℕ) : ℕ := if u = w then i else if w < u then u - 1 else u

  let aliasGate (w i : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (aliasWire w i)⟩

  let bypass (n : ℕ) (C : Circuit) (r i : ℕ) : Circuit :=
    ⟨(List.range (C.gates.length - 1)).map (fun k =>
        if k < r then gateAt C k else aliasGate (n + r) i (gateAt C (k + 1))),
      aliasWire (n + r) i C.output⟩

  have bypass_length (n : ℕ) (C : Circuit) (r i : ℕ) :
      (bypass n C r i).gates.length = C.gates.length - 1 := by simp (config := {congrConsts := false}) [bypass]

  have bypass_output (n : ℕ) (C : Circuit) (r i : ℕ) :
      (bypass n C r i).output = aliasWire (n + r) i C.output := rfl

  have gateAt_bypass {n : ℕ} {C : Circuit} {r i k : ℕ} (hk : k < C.gates.length - 1) :
      gateAt (bypass n C r i) k =
        if k < r then gateAt C k else aliasGate (n + r) i (gateAt C (k + 1)) := by
    have hk' : k < (bypass n C r i).gates.length := by rw [bypass_length]; exact hk
    rw [gateAt_eq hk']
    simp (config := {congrConsts := false}) [bypass]

  have bypass_val_lt {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r i : ℕ}
      (hr : r < C.gates.length) : ∀ u, u < n + r → val (bypass n C r i) x u = val C x u := by
    apply val_prefix hx (by omega) (by rw [bypass_length]; omega)
    intro k hk
    rw [gateAt_bypass (by omega), ite_eq_left hk]

  have aliasWire_self (w i : ℕ) : aliasWire w i w = i := by simp (config := {congrConsts := false}) [aliasWire]

  have aliasWire_lt_self {w i u : ℕ} (hu : u < w) : aliasWire w i u = u := by
    unfold aliasWire; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

  have aliasWire_gt_self {w i u : ℕ} (hu : w < u) : aliasWire w i u = u - 1 := by
    unfold aliasWire; rw [ite_eq_right (by omega), ite_eq_left hu]

  have bypass_rel {R : Bool → Bool → Prop} (hrefl : ∀ b, R b b) (hmono : OpMono R)
      {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n)
      (hAO : ∀ k < C.gates.length,
        (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or)
      {r i : ℕ} (hr : r < C.gates.length) (hi : i < n + r ∨ n + C.gates.length ≤ i)
      (hR : (∃ k, k < C.gates.length ∧ n + r ∈ (gateAt C k).inputs) →
        R (val C x (n + r)) (val C x i)) :
      ∀ u, u ≠ n + r → R (val C x u) (val (bypass n C r i) x (aliasWire (n + r) i u)) := by
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro hne
      by_cases hlt : u < n + r
      · rw [aliasWire_lt_self hlt, bypass_val_lt hx hr u hlt]; exact hrefl _
      · rw [aliasWire_gt_self (by omega)]
        by_cases hge : n + C.gates.length ≤ u
        · rw [val_ge hx hge, val_ge hx (by rw [bypass_length]; omega)]; exact hrefl _
        · obtain ⟨k, rfl⟩ : ∃ k, u = n + (k + 1) := ⟨u - n - 1, by omega⟩
          have hk1 : k + 1 < C.gates.length := by omega
          have hkr : ¬ k < r := by omega
          have e : n + (k + 1) - 1 = n + k := by omega
          rw [e, val_gate hx hk1, val_gate hx (by rw [bypass_length]; omega),
            gateAt_bypass (by omega), ite_eq_right hkr]
          simp (config := {congrConsts := false}) only [aliasGate, List.map_map]
          refine hmono _ (hAO _ hk1) _ _ _ ?_
          intro i' hi'
          simp (config := {congrConsts := false}) only [Function.comp_apply]
          by_cases h1 : i' = n + r
          · subst h1
            rw [aliasWire_self, ite_eq_left (by omega)]
            have hgi : (if i < n + k then val (bypass n C r i) x i else false) = val C x i := by
              rcases hi with hi | hi
              · rw [ite_eq_left (by omega), bypass_val_lt hx hr i hi]
              · rw [ite_eq_right (by omega), val_ge hx hi]
            rw [hgi]
            exact hR ⟨k + 1, hk1, hi'⟩
          · by_cases h2 : i' < n + r
            · rw [aliasWire_lt_self h2, ite_eq_left (by omega), ite_eq_left (by omega),
                bypass_val_lt hx hr i' h2]
              exact hrefl _
            · by_cases h3 : i' < n + (k + 1)
              · have key := ih i' h3 h1
                rw [aliasWire_gt_self (by omega)] at key
                rw [aliasWire_gt_self (by omega), ite_eq_left h3, ite_eq_left (by omega)]
                exact key
              · rw [aliasWire_gt_self (by omega), ite_eq_right h3, ite_eq_right (by omega)]
                exact hrefl _

  have bypass_eval_rel {R : Bool → Bool → Prop} (hrefl : ∀ b, R b b) (hmono : OpMono R)
      {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n)
      (hAO : ∀ k < C.gates.length,
        (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or)
      {r i : ℕ} (hr : r < C.gates.length) (hi : i < n + r ∨ n + C.gates.length ≤ i)
      (hR : R (val C x (n + r)) (val C x i)) :
      R (C.eval x) ((bypass n C r i).eval x) := by
    rw [eval_eq_val, eval_eq_val, bypass_output]
    by_cases h : C.output = n + r
    · have hgi : val (bypass n C r i) x i = val C x i := by
        rcases hi with hi | hi
        · exact bypass_val_lt hx hr i hi
        · rw [val_ge hx hi, val_ge hx (by rw [bypass_length]; omega)]
      rw [h, aliasWire_self, hgi]; exact hR
    · exact bypass_rel hrefl hmono hx hAO hr hi (fun _ => hR) _ h

  have bypass_eval_eq {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n)
      (hAO : ∀ k < C.gates.length,
        (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or)
      {r i : ℕ} (hr : r < C.gates.length) (hi : i < n + r ∨ n + C.gates.length ≤ i)
      (hR : val C x (n + r) = val C x i) :
      (bypass n C r i).eval x = C.eval x :=
    (bypass_eval_rel (R := Eq) (fun _ => rfl) opMono_eq hx hAO hr hi hR).symm

  have bypass_eval_unread {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n)
      (hAO : ∀ k < C.gates.length,
        (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or)
      {r i : ℕ} (hr : r < C.gates.length) (hi : i < n + r ∨ n + C.gates.length ≤ i)
      (hout : C.output ≠ n + r)
      (hno : ∀ k < C.gates.length, n + r ∉ (gateAt C k).inputs) :
      (bypass n C r i).eval x = C.eval x := by
    rw [eval_eq_val, eval_eq_val, bypass_output]
    exact (bypass_rel (R := Eq) (fun _ => rfl) opMono_eq hx hAO hr hi
      (fun h => h.elim fun k hk => absurd hk.2 (hno k hk.1)) _ hout).symm

  have bypass_AO {n : ℕ} {C : Circuit} {r i : ℕ} (hr : r < C.gates.length)
      (hAO : ∀ k < C.gates.length,
        (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or) :
      ∀ k < (bypass n C r i).gates.length,
        (gateAt (bypass n C r i) k).op = GateOp.and ∨
          (gateAt (bypass n C r i) k).op = GateOp.or := by
    intro k hk
    rw [bypass_length] at hk
    rw [gateAt_bypass hk]
    split_ifs with h
    · exact hAO k (by omega)
    · exact hAO (k + 1) (by omega)

  have bypass_mem {n : ℕ} {C : Circuit} {r i : ℕ} :
      ∀ g ∈ (bypass n C r i).gates, ∃ g' ∈ C.gates, g.op = g'.op ∧
        g.inputs.length = g'.inputs.length := by
    intro g hg
    simp (config := {congrConsts := false}) only [bypass, List.mem_map, List.mem_range] at hg
    obtain ⟨k, hk, rfl⟩ := hg
    split_ifs with h
    · exact ⟨gateAt C k, gateAt_mem (by omega), rfl, rfl⟩
    · exact ⟨gateAt C (k + 1), gateAt_mem (by omega), rfl, by simp (config := {congrConsts := false}) [aliasGate]⟩

  have aliasWire_lt {w i u m : ℕ} (hi : i < w) (hwm : w ≤ m) (hu : u < m + 1) :
      aliasWire w i u < m := by
    unfold aliasWire; split_ifs <;> omega

  have bypass_readsBack {n : ℕ} {C : Circuit} {r i : ℕ} (hi : i < n + r)
      (hRB : ∀ k < C.gates.length, ∀ u ∈ (gateAt C k).inputs, u < n + k) :
      ∀ k < (bypass n C r i).gates.length,
        ∀ u ∈ (gateAt (bypass n C r i) k).inputs, u < n + k := by
    intro k hk u hu
    rw [bypass_length] at hk
    rw [gateAt_bypass hk] at hu
    split_ifs at hu with h
    · exact hRB k (by omega) u hu
    · simp (config := {congrConsts := false}) only [aliasGate, List.mem_map] at hu
      obtain ⟨u', hu', rfl⟩ := hu
      have := hRB (k + 1) (by omega) u' hu'
      exact aliasWire_lt hi (by omega) (by omega)

  -- Erase gates one at a time on the zero restriction. Any false output of a
  -- removed gate can be redirected to the pinned input during this process.
  have pinZero (n : ℕ) (p : Fin n) : ∀ k (C : Circuit), C.size = k → IsAO2 n C →
      (∃ x y : Fin n → Bool, C.eval (List.ofFn (Function.update x p false)) ≠
        C.eval (List.ofFn (Function.update y p false))) →
      ∃ D : Circuit, IsAO2 n D ∧ D.size ≤ C.size ∧
        ((∃ x : Fin n → Bool, C.eval (List.ofFn x) ≠
          C.eval (List.ofFn (Function.update x p false))) → D.size < C.size) ∧
        ∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn (Function.update x p false)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro C hk hC hn
      let row := fun (x : Fin n → Bool) => List.ofFn (Function.update x p false)
      have lengths (x : Fin n → Bool) : (row x).length = n := by simp (config := {congrConsts := false}) [row]
      have pinned (x : Fin n → Bool) : val C (row x) p.val = false := by
        rw [val_input (lengths x) p.isLt]
        change (List.ofFn (Function.update x p false)).getD p.val false = false
        rw [List.getD_eq_getElem _ _ (by simp (config := {congrConsts := false})),List.getElem_ofFn]
        simp (config := {congrConsts := false})
      have opGood : ∀ j < C.gates.length,
          (gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or :=
        fun j hj => hC.1 _ (gateAt_mem hj)
      have outNe : C.output ≠ p.val := by
        intro eq
        obtain ⟨x,y,hnxy⟩ := hn
        apply hnxy
        rw [eval_eq_val,eval_eq_val,eq,pinned,pinned]
      by_cases reads : ∃ j < C.gates.length, p.val ∈ (gateAt C j).inputs
      · obtain ⟨j,hj,hr⟩ := reads
        have canErase (u : ℕ) (hu : u < n+j)
            (eq : ∀ x : Fin n → Bool, val C (row x) (n+j) = val C (row x) u) :
            ∃ D : Circuit, IsAO2 n D ∧ D.size ≤ C.size ∧
              ((∃ x : Fin n → Bool, C.eval (List.ofFn x) ≠ C.eval (row x)) → D.size < C.size) ∧
              ∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (row x) := by
          let B := bypass n C j u
          have hlt : B.size < C.size := by
            change (bypass n C j u).gates.length < C.gates.length
            rw [bypass_length]
            omega
          have hB : IsAO2 n B := by
            refine ⟨?_,bypass_readsBack hu hC.2.1,?_⟩
            · intro g hg
              obtain ⟨g',hg',ho,_⟩ := bypass_mem g hg
              simpa (config := {congrConsts := false}) only [ho] using hC.1 g' hg'
            · intro g hg
              obtain ⟨g',hg',_,hl⟩ := bypass_mem g hg
              rw [hl]
              exact hC.2.2 g' hg'
          have same (x : Fin n → Bool) : B.eval (row x) = C.eval (row x) :=
            bypass_eval_eq (lengths x) opGood hj (Or.inl hu) (eq x)
          have hnB : ∃ x y : Fin n → Bool, B.eval (row x) ≠ B.eval (row y) := by
            obtain ⟨x,y,hxy⟩ := hn
            exact ⟨x,y,by rw [same,same]; exact hxy⟩
          obtain ⟨D,hD,hDsize,_,heval⟩ := ih B.size (by omega) B rfl hB hnB
          refine ⟨D,hD,by omega,fun _ => by omega,?_⟩
          intro x
          exact (heval x).trans (same x)
        rcases opGood j hj with hop | hop
        · refine canErase p.val (by have := p.isLt; omega) ?_
          intro x
          rw [pinned]
          apply Bool.eq_false_iff.mpr
          intro h
          have h' := ((val_and (lengths x) hj hop).mp h p.val hr).2
          rw [pinned] at h'
          cases h'
        · obtain ⟨a,b,hab⟩ := List.length_eq_two.mp (hC.2.2 _ (gateAt_mem hj))
          have ha : a < n+j := hC.2.1 j hj a (by simp (config := {congrConsts := false}) [hab])
          have hb : b < n+j := hC.2.1 j hj b (by simp (config := {congrConsts := false}) [hab])
          have hmem : p.val = a ∨ p.val = b := by simpa (config := {congrConsts := false}) [hab] using hr
          rcases hmem with h | h
          · refine canErase b hb ?_
            intro x
            rw [val_gate (lengths x) hj,hop,hab,List.map_cons,List.map_cons,ite_eq_left ha,ite_eq_left hb,← h,pinned]
            cases val C (row x) b <;> rfl
          · refine canErase a ha ?_
            intro x
            rw [val_gate (lengths x) hj,hop,hab,List.map_cons,List.map_cons,ite_eq_left ha,ite_eq_left hb,← h,pinned]
            cases val C (row x) a <;> rfl
      · have absent : ∀ j < C.gates.length, p.val ∉ (gateAt C j).inputs := by
          intro j hj hr
          exact reads ⟨j,hj,hr⟩
        have stable (x : Fin n → Bool) : ∀ w : ℕ, w ≠ p.val →
            val C (List.ofFn x) w = val C (row x) w := by
          intro w
          induction w using Nat.strong_induction_on with
          | ind w ih =>
            intro hw
            by_cases hi : w < n
            · rw [val_input (by simp (config := {congrConsts := false}) : (List.ofFn x).length = n) hi,val_input (lengths x) hi]
              change (List.ofFn x).getD w false =
                (List.ofFn (Function.update x p false)).getD w false
              rw [List.getD_eq_getElem _ _ (by simp (config := {congrConsts := false}) [hi]),List.getD_eq_getElem _ _ (by simp (config := {congrConsts := false}) [hi]),
                List.getElem_ofFn,List.getElem_ofFn]
              exact (Function.update_of_ne (fun h => hw (congrArg Fin.val h)) _ _).symm
            · by_cases hl : w < n+C.gates.length
              · let j := w-n
                have hj : j < C.gates.length := by dsimp [j]; omega
                have eq : w = n+j := by dsimp [j]; omega
                rw [eq,val_gate (by simp (config := {congrConsts := false}) : (List.ofFn x).length = n) hj,val_gate (lengths x) hj]
                apply congrArg (gateAt C j).op.eval
                apply List.map_congr_left
                intro i hii
                have earlier := hC.2.1 j hj i hii
                rw [ite_eq_left earlier,ite_eq_left earlier]
                exact ih i (by omega) (fun h => absent j hj (h ▸ hii))
              · rw [val_ge (by simp (config := {congrConsts := false}) : (List.ofFn x).length = n) (by omega),val_ge (lengths x) (by omega)]
        have same (x : Fin n → Bool) : C.eval (List.ofFn x) = C.eval (row x) := stable x C.output outNe
        refine ⟨C,hC,le_rfl,?_,same⟩
        rintro ⟨x,hx⟩
        exact (hx (same x)).elim
  intro x1 x2 x3 x4 h1 h2 h3
  exact pinZero x1 x2 x3 x4 h1 h2 h3
namespace PEqualNP.Outside.L_meta_17681.Rake
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
abbrev L {n m : ℕ} (i : Fin n) : Fin (n+m) := Fin.castAdd m i
abbrev J {n m : ℕ} (j : Fin m) : Fin (n+m) := Fin.natAdd n j
theorem sep {n m : ℕ} (i : Fin n) (j : Fin m) : (L (m:=m) i) ≠ J j := by
  intro eq
  have h := congrArg Fin.val eq
  simp only [L,J,Fin.val_castAdd,Fin.val_natAdd] at h
  have := i.isLt
  omega
theorem linj {n m : ℕ} : Function.Injective (L (n:=n) (m:=m)) := by
  intro a b h
  have e := congrArg Fin.val h
  exact Fin.ext (by simpa [L] using e)
theorem rinj {n m : ℕ} : Function.Injective (J (n:=n) (m:=m)) := by
  intro a b e
  have h := congrArg Fin.val e
  simp only [J,Fin.val_natAdd] at h
  exact Fin.ext (by omega)
def board {n m} (E : Finset (Fin n × Fin m)) (x : (Fin (n+m) → Bool)) :=
  decide (∃ e∈E, x (L e.1)=true ∧ x (J e.2)=true)
theorem board_on {n m} (E : Finset (Fin n × Fin m)) (x : (Fin (n+m) → Bool)) : board E x=true ↔
    ∃ i j, (i,j)∈E ∧ x (L i)=true ∧ x (J j)=true := by
  rw [board,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,j⟩,mem,hi,hj⟩
    exact ⟨i,j,mem,hi,hj⟩
  · rintro ⟨i,j,mem,hi,hj⟩
    exact ⟨(i,j),mem,hi,hj⟩
end PEqualNP.Outside.L_meta_17681.Rake
namespace PEqualNP.Outside.L_meta_17681.Extension
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
open Rake
abbrev without {n m} (E : Finset (Fin n × Fin m)) (j : Fin m) :=
    E.filter (fun e => e.2 ≠ j)
theorem pinCol {n m} (E : Finset (Fin n × Fin m)) (j : Fin m) (x : Fin (n+m) → Bool) :
    Rake.board E (Function.update x (J j) false) = Rake.board (without E j) x := by
  apply Bool.eq_iff_iff.mpr
  rw [board_on,board_on]
  constructor
  · rintro ⟨i,k,h,hi,hk⟩
    have kj : k≠j := by rintro rfl; simp at hk
    exact ⟨i,k,Finset.mem_filter.mpr ⟨h,kj⟩,by simpa only [Function.update_of_ne (sep i j)] using hi,
      by simpa only [Function.update_of_ne (fun eq => kj (rinj eq))] using hk⟩
  · rintro ⟨i,k,h,hi,hk⟩
    obtain ⟨mem,kj⟩:=Finset.mem_filter.mp h
    exact ⟨i,k,mem,by rwa [Function.update_of_ne (sep i j)],
      by rwa [Function.update_of_ne (fun eq => kj (rinj eq))]⟩

theorem col_removal {n m} (E : Finset (Fin n × Fin m)) (i : Fin n) (j : Fin m) (hit : (i,j)∈E)
    (other : (without E j).Nonempty) (C : Circuit) (ao : IsAO2 (n+m) C)
    (rep : circuitFun (n+m) C = Rake.board E) :
    ∃ D : Circuit, IsAO2 (n+m) D ∧ D.size<C.size ∧ circuitFun (n+m) D = Rake.board (without E j) := by
  let R := without E j
  have erased (x : Fin (n+m) → Bool) : C.eval (List.ofFn (Function.update x (J j) false)) = Rake.board R x :=
    (congrFun rep _).trans (pinCol E j x)
  have allOn : Rake.board R (fun _ => true)=true := by
    obtain ⟨e,he⟩ := other
    exact (board_on _ _).mpr ⟨e.1,e.2,he,rfl,rfl⟩
  have allOff : Rake.board R (fun _ => false)=false := by simp [Rake.board]
  have nc : ∃ x y : Fin (n+m) → Bool, C.eval (List.ofFn (Function.update x (J j) false)) ≠
      C.eval (List.ofFn (Function.update y (J j) false)) := by
    refine ⟨fun _ => true,fun _ => false,?_⟩
    rw [erased,erased,allOn,allOff]
    decide
  let x : Fin (n+m) → Bool := fun z => decide (z=L i ∨ z=J j)
  have lit : Rake.board E x=true := (board_on E _).mpr ⟨i,j,hit,by simp [x],by simp [x]⟩
  have dark : Rake.board R x=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨ii,kk,h,_,hc⟩ := (board_on _ _).mp yes
    have eq : J (n:=n) kk = J j := (of_decide_eq_true hc).resolve_left (sep i kk).symm
    exact (Finset.mem_filter.mp h).2 (rinj eq)
  obtain ⟨D,legal,_,less,sem⟩ := PEqualNP.Outside.L_meta_17681.pinOne (n+m) (J j) C.size C rfl ao nc
  refine ⟨D,legal,less ⟨x,?_⟩,funext fun y => (sem y).trans (erased y)⟩
  change circuitFun (n+m) C x ≠ _
  rw [rep,lit,erased,dark]
  decide

theorem peel_private_columns {n m} (B : Finset (Fin n × Fin m)) (U : Finset (Fin m))
    (parent : Fin m → Fin n) (fresh : ∀ e∈B,e.2∉U) (bn : B.Nonempty)
    (C : Circuit) (ao : IsAO2 (n+m) C) (rep : circuitFun (n+m) C=Rake.board (B ∪ U.image (fun j => (parent j,j)))) :
    ∃ D : Circuit, IsAO2 (n+m) D ∧ circuitFun (n+m) D=Rake.board B ∧ D.size+U.card≤C.size := by
  classical
  have run : ∀ S ⊆ U, ∀ D : Circuit, IsAO2 (n+m) D →
      circuitFun (n+m) D=Rake.board (B ∪ S.image (fun j => (parent j,j))) →
      ∃ D' : Circuit, IsAO2 (n+m) D' ∧ circuitFun (n+m) D'=Rake.board B ∧ D'.size+S.card≤D.size := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ D ok eq
      exact ⟨D,ok,by simpa using eq,by simp⟩
    | @insert j S miss ih =>
      intro sub D ok eq
      let F := B ∪ (insert j S).image (fun t => (parent t,t))
      have inc : (parent j,j) ∈ F := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
      have reduced : without F j = B ∪ S.image (fun t => (parent t,t)) := by
        ext e
        simp only [without,F,Finset.image_insert,Finset.mem_filter,Finset.mem_union,Finset.mem_insert]
        have bj : e∈B → e.2≠j := fun eb h => fresh e eb (h.symm ▸ sub (Finset.mem_insert_self _ _))
        have sj : e ∈ S.image (fun t => (parent t,t)) → e.2≠j := by
          rintro he h
          obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
          exact miss (h ▸ ht)
        constructor
        · rintro ⟨h,out⟩
          rcases h with h|same|y
          · exact Or.inl h
          · exact (out (congrArg Prod.snd same)).elim
          · exact Or.inr y
        · rintro (eb|es)
          · exact ⟨Or.inl eb,bj eb⟩
          · exact ⟨Or.inr (Or.inr es),sj es⟩
      have remains : (without F j).Nonempty := by
        rw [reduced]
        exact bn.mono (Finset.subset_union_left)
      obtain ⟨X,ax,lx,rx⟩ := col_removal F (parent j) j inc remains D ok eq
      rw [reduced] at rx
      obtain ⟨Y,ay,ry,ly⟩ := ih (fun v hv => sub (Finset.mem_insert_of_mem hv)) X ax rx
      refine ⟨Y,ay,ry,?_⟩
      rw [Finset.card_insert_of_notMem miss]
      omega
  exact run U (by intro q h;exact h) C ao rep

end PEqualNP.Outside.L_meta_17681.Extension

namespace PEqualNP.Outside.L_meta_17681.Extension
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm

def priced {n m} (E : Finset (Fin n × Fin m)) : Prop := ∀ C : Circuit,
  IsAO2 (n+m) C → circuitFun (n+m) C=Rake.board E →
  ∃ (P : Finset (Fin n)) (Q : Finset (Fin m)), (∀ e∈E, e.1∈P ∨ e.2∈Q) ∧
    E.card+P.card+Q.card≤C.size+1

def privateCol {n m} (E : Finset (Fin n × Fin m)) (p : Fin n) (j : Fin m) : Prop :=
  (p,j)∈E ∧ ∀ e∈E, e.2=j → e.1=p

def repeated {n m} (E : Finset (Fin n × Fin m)) : Prop :=
  ∃ p j k, j≠k ∧ privateCol E p j ∧ privateCol E p k

def squareFree {n m} (E : Finset (Fin n × Fin m)) : Prop := ∀ a b i j,
  a≠b → i≠j → ¬((a,i)∈E ∧ (a,j)∈E ∧ (b,i)∈E ∧ (b,j)∈E)

theorem duplicate_price {n m} (B : Finset (Fin n × Fin m)) (p : Fin n) (j u : Fin m)
    (old : privateCol B p j) (fresh : ∀ e∈B, e.2≠u) (base : priced B) : priced (insert (p,u) B) := by
  classical
  intro C ao ev
  let E := insert (p,u) B
  have away : without E u = B := by
    ext e
    simp only [without,E,Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨eq|mem,h⟩
      · exact (h (congrArg Prod.snd eq)).elim
      · exact mem
    · exact fun h => ⟨Or.inr h,fresh e h⟩
  have survive : (without E u).Nonempty := by rw [away]; exact ⟨(p,j),old.1⟩
  obtain ⟨D,legal,less,sem⟩ := col_removal E p u (Finset.mem_insert_self _ _) survive C ao ev
  rw [away] at sem
  obtain ⟨P,Q,cover,budget⟩ := base D legal sem
  have count : (insert (p,u) B).card = B.card+1 := Finset.card_insert_of_notMem (fun mem => fresh (p,u) mem rfl)
  by_cases hp : p∈P
  · refine ⟨P,Q,?_,by omega⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl|orig
    · exact Or.inl hp
    · exact cover e orig
  · have hj : j∈Q := (cover _ old.1).resolve_left hp
    have c1 := Finset.card_insert_of_notMem hp
    have c2 := Finset.card_erase_add_one hj
    refine ⟨insert p P,Q.erase j,?_,by omega⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl|orig
    · exact Or.inl (Finset.mem_insert_self _ _)
    · by_cases eq : e.2=j
      · exact Or.inl (Finset.mem_insert.mpr (Or.inl (old.2 e orig eq)))
      · exact (cover e orig).imp (Finset.mem_insert_of_mem) (fun h => Finset.mem_erase.mpr ⟨eq,h⟩)

theorem reduce_repeated {n m} (E : Finset (Fin n × Fin m)) (free : squareFree E)
    (base : ∀ B ⊆ E, squareFree B → ¬ repeated B → priced B) : priced E := by
  classical
  have aux (k : ℕ) : ∀ F ⊆ E, F.card=k → squareFree F → priced F := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro F sub sz sq
      by_cases dup : repeated F
      · obtain ⟨p,j,u,ju,hj,hu⟩ := dup
        let B := F.erase (p,u)
        have bs : B ⊆ F := Finset.erase_subset _ _
        have smaller : B.card < k := by
          have he := Finset.card_erase_add_one hu.1
          change (F.erase (p,u)).card < k
          omega
        have sqB : squareFree B := by
          rintro a b l q ab lq ⟨al,aq,bl,bq⟩
          exact sq a b l q ab lq ⟨bs al,bs aq,bs bl,bs bq⟩
        have pr := ih B.card smaller B (bs.trans sub) rfl sqB
        have oj : privateCol B p j := by
          refine ⟨Finset.mem_erase.mpr ⟨fun h => ju (congrArg Prod.snd h),hj.1⟩,?_⟩
          exact fun e he eq => hj.2 e (bs he) eq
        have fresh (e : Fin n × Fin m) (he : e∈B) : e.2≠u := by
          intro eq
          exact (Finset.mem_erase.mp he).1 (Prod.ext (hu.2 e (bs he) eq) eq)
        have rejoin : insert (p,u) B = F := Finset.insert_erase hu.1
        rw [←rejoin]; exact duplicate_price B p j u oj fresh pr
      · exact base F sub sq dup
  exact aux E.card E (fun _ h => h) rfl free

end PEqualNP.Outside.L_meta_17681.Extension

namespace PEqualNP.Outside.L_meta_17681.Extension

def incidentRows {n m} (E : Finset (Fin n × Fin m)) (j : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (i,j)∈E)

@[simp] theorem mem_incidentRows {n m} (E : Finset (Fin n × Fin m)) (j : Fin m) (i : Fin n) :
    i∈incidentRows E j ↔ (i,j)∈E := by simp [incidentRows]

def activeColumns {n m} (E : Finset (Fin n × Fin m)) : Finset (Fin m) :=
  Finset.univ.filter (fun j => (incidentRows E j).Nonempty)

private noncomputable def sig {n} (N : Finset (Fin n)) : Finset (Fin n) :=
  if h : 2 ≤ N.card then (Finset.exists_subset_card_eq h).choose else N

private theorem sig_sub {n} (N : Finset (Fin n)) : sig N ⊆ N := by
  classical
  by_cases h : 2 ≤ N.card
  · simpa only [sig,dif_pos h] using (Finset.exists_subset_card_eq h).choose_spec.1
  · simp [sig,h]

private theorem sig_large {n} (N : Finset (Fin n)) (h : 2 ≤ N.card) : (sig N).card = 2 := by
  classical
  simpa only [sig,dif_pos h] using (Finset.exists_subset_card_eq h).choose_spec.2

private theorem sig_bound {n} (N : Finset (Fin n)) (h : N.Nonempty) :
    (sig N).card=1 ∨ (sig N).card=2 := by
  classical
  by_cases big : 2 ≤ N.card
  · exact Or.inr (sig_large N big)
  · left
    have pos := Finset.card_pos.mpr h
    simpa only [sig,dif_neg big] using (by omega : N.card=1)

private theorem only_parent {n m} (E : Finset (Fin n × Fin m)) (j : Fin m) (p : Fin n)
    (hp : p∈sig (incidentRows E j)) (one : (sig (incidentRows E j)).card=1) : privateCol E p j := by
  classical
  have sm : ¬2 ≤ (incidentRows E j).card := by
    intro big
    have two := sig_large _ big
    omega
  have sub := sig_sub (incidentRows E j) hp
  refine ⟨(mem_incidentRows ..).mp sub,?_⟩
  rintro ⟨a,b⟩ hab eq
  change b=j at eq
  subst b
  exact Finset.card_le_one.mp (by omega : (incidentRows E j).card ≤ 1) a
    ((mem_incidentRows E j a).mpr hab) p sub

theorem normalized_columns_bound {n m} (E : Finset (Fin n × Fin m))
    (sq : squareFree E) (nd : ¬ repeated E) :
    (activeColumns E).card ≤ n+n.choose 2 := by
  classical
  let f (j : Fin m) := sig (incidentRows E j)
  let A := (Finset.univ : Finset (Fin n)).powersetCard 1
  let B := (Finset.univ : Finset (Fin n)).powersetCard 2
  have bound : (activeColumns E).card ≤ (A ∪ B).card := by
    apply Finset.card_le_card_of_injOn f
    · intro j hj
      have ne := (Finset.mem_filter.mp hj).2
      rcases sig_bound _ ne with one|two
      · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,one⟩)
      · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,two⟩)
    · intro j hj k hk eq
      change sig (incidentRows E j) = sig (incidentRows E k) at eq
      by_contra diff
      have ne := (Finset.mem_filter.mp hj).2
      rcases sig_bound _ ne with one|two
      · obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < (sig (incidentRows E j)).card)
        exact nd ⟨p,j,k,diff,only_parent E j p hp one,
          only_parent E k p (eq ▸ hp) (eq ▸ one)⟩
      · obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by omega : 1<(sig (incidentRows E j)).card)
        have aj := (mem_incidentRows E j a).mp (sig_sub _ ha)
        have bj := (mem_incidentRows E j b).mp (sig_sub _ hb)
        have ak := (mem_incidentRows E k a).mp (sig_sub _ (eq ▸ ha))
        have bk := (mem_incidentRows E k b).mp (sig_sub _ (eq ▸ hb))
        exact sq a b j k ab diff ⟨aj,ak,bj,bk⟩
  have count := Finset.card_union_le A B
  exact bound.trans (by simpa [A,B,Finset.card_powersetCard] using count)

end PEqualNP.Outside.L_meta_17681.Extension

namespace PEqualNP.Outside.L_meta_17681.Extension
theorem finite_column_reduction {n m} (E : Finset (Fin n × Fin m)) (sq : squareFree E)
    (base : ∀ F ⊆ E, squareFree F → ¬ repeated F → (activeColumns F).card ≤ n+n.choose 2 → priced F) : priced E :=
  reduce_repeated E sq (fun F sub sf nr => base F sub sf nr (normalized_columns_bound F sf nr))
end PEqualNP.Outside.L_meta_17681.Extension

namespace PEqualNP.Outside.L_meta_17681.Extension
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm

def heavyCol {n m} (E : Finset (Fin n × Fin m)) (j : Fin m) :=
  ∃ a b, a≠b ∧ (a,j)∈E ∧ (b,j)∈E

private theorem heavy_hits {n m} (E : Finset (Fin n × Fin m)) (P : Finset (Fin n)) (Q : Finset (Fin m))
    (cover : ∀ e∈E,e.1∈P ∨ e.2∈Q) (card : P.card≤2) (j : Fin m) (out : j∉Q) (heavy : heavyCol E j) :
    ∀ a∈P, (a,j)∈E := by
  classical
  obtain ⟨a,b,ab,ha,hb⟩ := heavy
  have ap : a∈P := (cover _ ha).resolve_right out
  have bp : b∈P := (cover _ hb).resolve_right out
  have pair : ({a,b} : Finset (Fin n))=P := Finset.eq_of_subset_of_card_le (by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ap
    · exact (Finset.mem_singleton.mp hx).symm ▸ bp) (by simpa [ab] using card)
  intro x hx
  rw [←pair] at hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact ha
  · exact (Finset.mem_singleton.mp hx).symm ▸ hb

private theorem select_matching {n m} (E : Finset (Fin n × Fin m)) (P : Finset (Fin n)) (Q : Finset (Fin m))
    (sq : squareFree E) (cover : ∀ e∈E,e.1∈P ∨ e.2∈Q) (card : P.card≤2)
    (f : P → Fin m) (fi : Function.Injective f) (outside : ∀ p, f p∉Q) (edge : ∀ p : P, (p.1,f p)∈E) :
    ∃ (g : P → Fin m), Function.Injective g ∧ (∀ p, g p∉Q) ∧ (∀ p : P, (p.1,g p)∈E) ∧
      ∀ j∉Q, heavyCol E j → ∃ p, g p=j := by
  classical
  by_cases some : ∃ j∉Q, heavyCol E j
  · obtain ⟨j,out,hj⟩ := some
    obtain ⟨a,b,ab,ha,hb⟩ := hj
    have ap : a∈P := (cover _ ha).resolve_right out
    have bp : b∈P := (cover _ hb).resolve_right out
    have unique (k : Fin m) (ko : k∉Q) (hk : heavyCol E k) : k=j := by
      by_contra ne
      have hh := heavy_hits E P Q cover card k ko hk
      exact sq a b k j ab ne ⟨hh a ap,ha,hh b bp,hb⟩
    by_cases used : ∃ p, f p=j
    · refine ⟨f,fi,outside,edge,?_⟩
      intro k ko hk
      rw [unique k ko hk];exact used
    · let u : P := ⟨a,ap⟩
      let g := Function.update f u j
      refine ⟨g,?_,?_,?_,?_⟩
      · intro p r eq
        by_cases pu : p=u
        · subst p
          by_contra ur
          have same : j=f r := by simpa [g,Function.update_of_ne (Ne.symm ur)] using eq
          exact used ⟨r,same.symm⟩
        · by_cases ru : r=u
          · subst r
            have same : f p=j := by simpa [g,Function.update_of_ne pu] using eq
            exact (used ⟨p,same⟩).elim
          · exact fi (by simpa [g,Function.update_of_ne pu,Function.update_of_ne ru] using eq)
      · intro p
        by_cases eq : p=u
        · subst p;simpa [g] using out
        · simpa [g,Function.update_of_ne eq] using outside p
      · intro p
        by_cases eq : p=u
        · subst p;simpa [g,u] using ha
        · simpa [g,Function.update_of_ne eq] using edge p
      · intro k ko hk
        exact ⟨u,by rw [unique k ko hk];simp [g]⟩
  · exact ⟨f,fi,outside,edge,fun j jo hj => (some ⟨j,jo,hj⟩).elim⟩

private theorem pin_outside {n m} (E : Finset (Fin n × Fin m)) (S : Finset (Fin m))
    (sparse : ∀ j∉S, ¬heavyCol E j) (bn : (E.filter (fun e => e.2∈S)).Nonempty)
    (C : Circuit) (ao : IsAO2 (n+m) C) (rep : circuitFun (n+m) C=Rake.board E) :
    ∃ D : Circuit, IsAO2 (n+m) D ∧ circuitFun (n+m) D=Rake.board (E.filter (fun e => e.2∈S)) ∧
      D.size+E.card ≤ C.size+(E.filter (fun e => e.2∈S)).card := by
  classical
  let B := E.filter (fun e => e.2∈S)
  let F := E.filter (fun e => e.2∉S)
  let U := F.image Prod.snd
  obtain ⟨z,hz⟩ := bn
  let parent (j : Fin m) := if h : ∃ i, (i,j)∈F then h.choose else z.1
  have parent_ok (j : Fin m) (i : Fin n) (hi : (i,j)∈F) : parent j=i := by
    have h : ∃ i, (i,j)∈F := ⟨i,hi⟩
    have hp : (parent j,j)∈F := by simpa only [parent,dif_pos h] using h.choose_spec
    by_contra ne
    exact sparse j (Finset.mem_filter.mp hi).2
      ⟨parent j,i,ne,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hi).1⟩
  have repr : F=U.image (fun j => (parent j,j)) := by
    ext ⟨i,j⟩
    constructor
    · intro he
      exact Finset.mem_image.mpr ⟨j,Finset.mem_image_of_mem Prod.snd he,Prod.ext (parent_ok j i he) rfl⟩
    · intro he
      obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp he
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hk
      exact eq ▸ (show (parent b,b)∈F by rw [parent_ok b a hab];exact hab)
  have decomposition : B∪F=E := by ext e;simp only [B,F,Finset.mem_union,Finset.mem_filter];tauto
  have fresh (e) (he : e∈B) : e.2∉U := by
    intro h
    obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hk).2 (eq.symm ▸ (Finset.mem_filter.mp he).2)
  have dis : Disjoint B F := by
    rw [Finset.disjoint_left];intro e hb hf;exact (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hb).2
  have card : B.card+U.card=E.card := by
    have sc : U.card=F.card := by
      rw [repr,Finset.card_image_of_injective _ (fun j k h => congrArg Prod.snd h)]
    rw [sc,←Finset.card_union_of_disjoint dis,decomposition]
  have re : E=B∪U.image (fun j => (parent j,j)) := decomposition.symm.trans (congrArg (fun T => B∪T) repr)
  obtain ⟨D,md,vd,less⟩ := peel_private_columns B U parent fresh ⟨z,hz⟩ C ao (rep.trans (congrArg Rake.board re))
  exact ⟨D,md,vd,by change D.size+E.card≤C.size+B.card;omega⟩

theorem cover_five_columns {n m} (E : Finset (Fin n × Fin m)) (P : Finset (Fin n)) (Q : Finset (Fin m))
    (sq : squareFree E) (cover : ∀ e∈E,e.1∈P ∨ e.2∈Q) (small : P.card≤2) (rank : P.card+Q.card=5)
    (f : P → Fin m) (fi : Function.Injective f) (fo : ∀ p, f p∉Q) (fe : ∀ p : P, (p.1,f p)∈E)
    (h : Q → Fin n) (hi : Function.Injective h) (ho : ∀ q, h q∉P) (he : ∀ q : Q, (h q,q.1)∈E)
    (C : Circuit) (ao : IsAO2 (n+m) C) (rep : circuitFun (n+m) C=Rake.board E) :
    ∃ (B : Finset (Fin n × Fin m)) (D : Circuit) (g : P → Fin m), B ⊆ E ∧
      (B.image Prod.snd).card ≤ 5 ∧ Function.Injective g ∧ (∀ p, g p∉Q) ∧
      (∀ p : P, (p.1,g p)∈B) ∧ (∀ q : Q, (h q,q.1)∈B) ∧ IsAO2 (n+m) D ∧
      circuitFun (n+m) D=Rake.board B ∧ D.size+E.card ≤ C.size+B.card := by
  classical
  obtain ⟨g,gi,go,ge,all⟩ := select_matching E P Q sq cover small f fi fo fe
  let T := Finset.univ.image g
  let S := Q∪T
  let B := E.filter (fun e => e.2∈S)
  have hitP (p : P) : (p.1,g p)∈B := Finset.mem_filter.mpr
    ⟨ge p,Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ _))⟩
  have hitQ (q : Q) : (h q,q.1)∈B := Finset.mem_filter.mpr ⟨he q,Finset.mem_union_left _ q.2⟩
  have alive : B.Nonempty := by
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (by omega : 0<Q.card)
    exact ⟨_,hitQ ⟨q,hq⟩⟩
  have sparse (j : Fin m) (out : j∉S) : ¬heavyCol E j := by
    intro heavy
    obtain ⟨p,eq⟩ := all j (fun x => out (Finset.mem_union_left _ x)) heavy
    exact out (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,eq⟩))
  obtain ⟨D,md,vd,less⟩ := pin_outside E S sparse alive C ao rep
  have sub : B.image Prod.snd ⊆ S := by
    rintro j hj
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_filter.mp he).2
  have ts : T.card=P.card := by simp [T,Finset.card_image_of_injective _ gi]
  have boundS : S.card ≤ 5 := by
    have bound := Finset.card_union_le Q T;change (Q∪T).card≤5;omega
  exact ⟨B,D,g,Finset.filter_subset _ _,(Finset.card_le_card sub).trans boundS,gi,go,hitP,hitQ,md,vd,less⟩

end PEqualNP.Outside.L_meta_17681.Extension
