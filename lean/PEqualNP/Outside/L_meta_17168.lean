import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17168.Aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

section GraphTools

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma foldl_step_len (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, step, List.length_append, List.length_cons, List.length_nil]
    omega

lemma getD_append_left_lt (w t : List Bool) (i : ℕ) (hi : i < w.length) :
    (w ++ t).getD i false = w.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_self (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (le_refl w.length)]
  simp

lemma getD_ge_len (w : List Bool) (i : ℕ) (hi : w.length ≤ i) :
    w.getD i false = false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

lemma foldl_step_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons]
    have hlt : i < (step w g).length := by
      simp only [step, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [ih (step w g) hlt]
    exact getD_append_left_lt w _ i hi

lemma foldl_step_getD_ge (gs : List Gate) (w : List Bool) (i : ℕ) (hi : w.length + gs.length ≤ i) :
    (gs.foldl step w).getD i false = false := by
  apply getD_ge_len
  rw [foldl_step_len]
  exact hi

lemma foldl_step_gate (gs : List Gate) (w : List Bool) (j : ℕ) (g : Gate) (hj : gs[j]? = some g) :
    (gs.foldl step w).getD (w.length + j) false =
      g.op.eval (g.inputs.map fun i => if i < w.length + j then (gs.foldl step w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g0 gs ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      rw [Nat.add_zero, List.foldl_cons]
      have hlt : w.length < (step w g0).length := by
        simp only [step, List.length_append, List.length_cons, List.length_nil]
        omega
      rw [foldl_step_getD_lt gs (step w g0) w.length hlt]
      have hself : (step w g0).getD w.length false = g0.op.eval (g0.inputs.map fun i => w.getD i false) :=
        getD_append_self w _
      rw [hself]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · have hilt : i < (step w g0).length := by
          simp only [step, List.length_append, List.length_cons, List.length_nil]
          omega
        simp only [hi, ↓reduceIte, foldl_step_getD_lt gs (step w g0) i hilt]
        exact (getD_append_left_lt w _ i hi).symm
      · simp only [hi, ↓reduceIte]
        exact getD_ge_len w i (Nat.le_of_not_lt hi)
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hj
      have hlen : (step w g0).length + j' = w.length + (j' + 1) := by
        simp only [step, List.length_append, List.length_cons, List.length_nil]
        omega
      rw [List.foldl_cons, ← hlen]
      exact ih (step w g0) j' hj

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl step x := rfl

lemma wires_gate_ofFn {m : ℕ} (C : Circuit) (x : Fin m → Bool) (j : ℕ) (g : Gate)
    (hj : C.gates[j]? = some g) :
    (C.wires (List.ofFn x)).getD (m + j) false =
      g.op.eval (g.inputs.map fun i => if i < m + j then (C.wires (List.ofFn x)).getD i false else false) := by
  have h := foldl_step_gate C.gates (List.ofFn x) j g hj
  simpa only [List.length_ofFn, ← wires_eq_foldl] using h

lemma ofFn_getD_lt {m : ℕ} (x : Fin m → Bool) (w : ℕ) (hw : w < m) :
    (List.ofFn x).getD w false = x ⟨w, hw⟩ := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, ↓reduceDIte, Option.getD_some]

lemma wires_input {m : ℕ} (C : Circuit) (x : Fin m → Bool) (w : ℕ) (hw : w < m) :
    (C.wires (List.ofFn x)).getD w false = x ⟨w, hw⟩ := by
  rw [wires_eq_foldl, foldl_step_getD_lt C.gates (List.ofFn x) w (by simp [hw]), ofFn_getD_lt]

lemma wires_oob {m : ℕ} (C : Circuit) (x : Fin m → Bool) (w : ℕ) (hw : m + C.gates.length ≤ w) :
    (C.wires (List.ofFn x)).getD w false = false := by
  rw [wires_eq_foldl]
  exact foldl_step_getD_ge C.gates (List.ofFn x) w (by simp [hw])

lemma gateOp_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (l : List ℕ) (f1 f2 : ℕ → Bool) (hle : ∀ i ∈ l, f1 i = true → f2 i = true) :
    op.eval (l.map f1) = true → op.eval (l.map f2) = true := by
  rcases hop with rfl | rfl
  · intro h
    change (l.map f1).all id = true at h
    change (l.map f2).all id = true
    rw [List.all_eq_true] at h ⊢
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact hle i hi (h _ (List.mem_map_of_mem hi))
  · intro h
    change (l.map f1).any id = true at h
    change (l.map f2).any id = true
    rw [List.any_eq_true] at h ⊢
    obtain ⟨b, hb, hbt⟩ := h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact ⟨f2 i, List.mem_map_of_mem hi, hle i hi hbt⟩

lemma wires_mono {m : ℕ} (C : Circuit) (hmono : Monotone2 C)
    (x y : Fin m → Bool) (hxy : ∀ u, x u = true → y u = true) :
    ∀ w : ℕ, (C.wires (List.ofFn x)).getD w false = true → (C.wires (List.ofFn y)).getD w false = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hw1 : w < m
    · rw [wires_input C x w hw1, wires_input C y w hw1]
      exact hxy ⟨w, hw1⟩
    · by_cases hw2 : m + C.gates.length ≤ w
      · rw [wires_oob C x w hw2]
        intro h; exact absurd h (by decide)
      · have hjlt : w - m < C.gates.length := by omega
        set j := w - m
        have hwj : w = m + j := by omega
        have hg : C.gates[j]? = some (C.gates[j]'hjlt) := List.getElem?_eq_getElem hjlt
        have hgop : (C.gates[j]'hjlt).op = GateOp.and ∨ (C.gates[j]'hjlt).op = GateOp.or := by
          simpa using (hmono _ (List.mem_of_getElem? hg)).1
        rw [hwj, wires_gate_ofFn C x j _ hg, wires_gate_ofFn C y j _ hg]
        apply gateOp_mono _ hgop
        intro i _ hi
        by_cases hilt : i < m + j
        · simp only [hilt, ↓reduceIte] at hi ⊢
          exact ih i (by omega) hi
        · simp only [hilt, ↓reduceIte] at hi
          exact absurd hi (by decide)

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl b => b
  | Sum.inr k => w.getD k false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr k => k < m

lemma statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hk => lt_of_lt_of_le hk h

def simpMono (op : GateOp) (m : ℕ) (ins : List Stat) : Stat × Option Gate :=
  match op with
  | GateOp.and =>
    match ins with
    | [] => (Sum.inl true, none)
    | [s] => (s, none)
    | [s1, s2] =>
      match s1, s2 with
      | Sum.inl false, _ => (Sum.inl false, none)
      | _, Sum.inl false => (Sum.inl false, none)
      | Sum.inl true, s => (s, none)
      | s, Sum.inl true => (s, none)
      | Sum.inr a, Sum.inr b => (Sum.inr m, some ⟨GateOp.and, [a, b]⟩)
    | _ => (Sum.inl false, none)
  | GateOp.or =>
    match ins with
    | [] => (Sum.inl false, none)
    | [s] => (s, none)
    | [s1, s2] =>
      match s1, s2 with
      | Sum.inl true, _ => (Sum.inl true, none)
      | _, Sum.inl true => (Sum.inl true, none)
      | Sum.inl false, s => (s, none)
      | s, Sum.inl false => (s, none)
      | Sum.inr a, Sum.inr b => (Sum.inr m, some ⟨GateOp.or, [a, b]⟩)
    | _ => (Sum.inl false, none)
  | _ => (Sum.inl false, none)

lemma simpMono_ok (op : GateOp) (m : ℕ) (ins : List Stat)
    (hins : ∀ s ∈ ins, statValid m s) :
    let res := simpMono op m ins
    statValid (m + res.2.toList.length) res.1 ∧
    ∀ g, res.2 = some g → (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  cases op with
  | and =>
    rcases ins with _ | ⟨s1, _ | ⟨s2, _ | _⟩⟩
    · simp [simpMono, statValid]
    · refine ⟨by simpa [simpMono] using hins s1 (by simp), fun _ h => by simp [simpMono] at h⟩
    · cases s1 with
      | inl b1 =>
        cases b1
        · cases s2 with
          | inl b2 => cases b2 <;> simp [simpMono, statValid]
          | inr _ => simp [simpMono, statValid]
        · cases s2 with
          | inl b2 => cases b2 <;> simp [simpMono, statValid]
          | inr b => refine ⟨by simpa [simpMono] using hins (Sum.inr b) (by simp), fun _ h => by simp [simpMono] at h⟩
      | inr a =>
        cases s2 with
        | inl b2 =>
          cases b2
          · simp [simpMono, statValid]
          · refine ⟨by simpa [simpMono] using hins (Sum.inr a) (by simp), fun _ h => by simp [simpMono] at h⟩
        | inr b => simp [simpMono, statValid]
    · simp [simpMono, statValid]
  | or =>
    rcases ins with _ | ⟨s1, _ | ⟨s2, _ | _⟩⟩
    · simp [simpMono, statValid]
    · refine ⟨by simpa [simpMono] using hins s1 (by simp), fun _ h => by simp [simpMono] at h⟩
    · cases s1 with
      | inl b1 =>
        cases b1
        · cases s2 with
          | inl b2 => cases b2 <;> simp [simpMono, statValid]
          | inr b => refine ⟨by simpa [simpMono] using hins (Sum.inr b) (by simp), fun _ h => by simp [simpMono] at h⟩
        · cases s2 with
          | inl b2 => cases b2 <;> simp [simpMono, statValid]
          | inr _ => simp [simpMono, statValid]
      | inr a =>
        cases s2 with
        | inl b2 =>
          cases b2
          · refine ⟨by simpa [simpMono] using hins (Sum.inr a) (by simp), fun _ h => by simp [simpMono] at h⟩
          · simp [simpMono, statValid]
        | inr b => simp [simpMono, statValid]
    · simp [simpMono, statValid]
  | not => simp [simpMono, statValid]
  | mod _ => simp [simpMono, statValid]
  | maj => simp [simpMono, statValid]

lemma simpMono_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2) :
    let res := simpMono op w.length ins
    statVal (res.2.toList.foldl step w) res.1 = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨s1, _ | ⟨s2, _ | _⟩⟩
    · simp [simpMono, statVal, GateOp.eval]
    · simp [simpMono, statVal, GateOp.eval]
    · cases s1 with
      | inl b1 =>
        cases b1 <;> cases s2 with
          | inl b2 => cases b2 <;> simp [simpMono, statVal, GateOp.eval]
          | inr _ => simp [simpMono, statVal, GateOp.eval]
      | inr a =>
        cases s2 with
        | inl b2 => cases b2 <;> simp [simpMono, statVal, GateOp.eval]
        | inr b =>
          simp only [simpMono, Option.toList_some, List.foldl_cons, List.foldl_nil, step, statVal, getD_append_self, GateOp.eval, List.map_cons, List.map_nil]
    · simp at hlen
  · rcases ins with _ | ⟨s1, _ | ⟨s2, _ | _⟩⟩
    · simp [simpMono, statVal, GateOp.eval]
    · simp [simpMono, statVal, GateOp.eval]
    · cases s1 with
      | inl b1 =>
        cases b1 <;> cases s2 with
          | inl b2 => cases b2 <;> simp [simpMono, statVal, GateOp.eval]
          | inr _ => simp [simpMono, statVal, GateOp.eval]
      | inr a =>
        cases s2 with
        | inl b2 => cases b2 <;> simp [simpMono, statVal, GateOp.eval]
        | inr b =>
          simp only [simpMono, Option.toList_some, List.foldl_cons, List.foldl_nil, step, statVal, getD_append_self, GateOp.eval, List.map_cons, List.map_nil]
    · simp at hlen

def elimPass (m j0 : ℕ) (repl : List Stat → Stat) (gs : List Gate) : List Stat × List Gate :=
  (gs.zipIdx).foldl (fun acc p =>
    let tbl := acc.1
    let outG := acc.2
    if p.2 = j0 then
      (tbl ++ [repl tbl], outG)
    else
      let ins := p.1.inputs.map (fun i => if i < m + p.2 then tbl.getD i (Sum.inl false) else Sum.inl false)
      let res := simpMono p.1.op (m + outG.length) ins
      (tbl ++ [res.1], outG ++ res.2.toList))
    (List.ofFn (fun i : Fin m => (Sum.inr i.val : Stat)), [])

lemma elim_step_core (m j0 : ℕ) (repl : List Stat → Stat)
    (C : Circuit) (hmono : Monotone2 C) (hj0 : j0 < C.gates.length)
    (skip : Bool)
    (hrepl_valid : ∀ tbl : List Stat, tbl.length = m + j0 →
      (∀ i < m + j0, statValid (m + (elimPass m j0 repl (C.gates.take j0)).2.length) (tbl.getD i (Sum.inl false))) →
      statValid (m + (elimPass m j0 repl (C.gates.take j0)).2.length) (repl tbl))
    (hrepl_val : skip = false → ∀ (x : Fin m → Bool) (tbl : List Stat) (w' : List Bool),
      tbl.length = m + j0 →
      (∀ i < m + j0, statVal w' (tbl.getD i (Sum.inl false)) = (C.wires (List.ofFn x)).getD i false) →
      statVal w' (repl tbl) = (C.wires (List.ofFn x)).getD (m + j0) false)
    (hunused : skip = true → ∀ (j : ℕ) (g : Gate), C.gates[j]? = some g → j ≠ j0 → m + j0 ∉ g.inputs) :
    let res := elimPass m j0 repl C.gates
    res.1.length = m + C.gates.length ∧
    res.2.length < C.gates.length ∧
    (∀ g ∈ res.2, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
    (∀ i < m + C.gates.length, statValid (m + res.2.length) (res.1.getD i (Sum.inl false))) ∧
    (∀ (x : Fin m → Bool) (i : ℕ), i < m + C.gates.length → (skip = true → i ≠ m + j0) →
      statVal (res.2.foldl step (List.ofFn x)) (res.1.getD i (Sum.inl false)) = (C.wires (List.ofFn x)).getD i false) := by
  have hpref : ∀ k ≤ C.gates.length,
      let res := elimPass m j0 repl (C.gates.take k)
      res.1.length = m + k ∧
      res.2.length ≤ (if j0 < k then k - 1 else k) ∧
      (∀ g ∈ res.2, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      (∀ i < m + k, statValid (m + res.2.length) (res.1.getD i (Sum.inl false))) ∧
      (∀ (x : Fin m → Bool) (i : ℕ), i < m + k → (skip = true → i ≠ m + j0) →
        statVal (res.2.foldl step (List.ofFn x)) (res.1.getD i (Sum.inl false)) = (C.wires (List.ofFn x)).getD i false) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.take_zero, elimPass, List.zipIdx_nil, List.foldl_nil, List.length_ofFn, add_zero, List.length_nil, Nat.not_lt_zero, ↓reduceIte, le_refl, List.not_mem_nil, IsEmpty.forall_iff, imp_true_iff, true_and]
      refine ⟨?_, ?_⟩
      · intro i hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, ↓reduceDIte, Option.getD_some, statValid, hi]
      · intro x i hi _
        have hget : (List.ofFn (fun i : Fin m => (Sum.inr i.val : Stat))).getD i (Sum.inl false) = Sum.inr i := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
        rw [hget]
        simp only [statVal, wires_input C x i hi, ofFn_getD_lt x i hi]
    | succ k ih =>
      obtain ⟨hlen, hsz, hgm, hval, hsnd⟩ := ih (by omega)
      have hklt : k < C.gates.length := by omega
      have htake : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]'hklt] := List.take_succ_eq_append_getElem hklt
      have hzip : (C.gates.take (k + 1)).zipIdx = (C.gates.take k).zipIdx ++ [(C.gates[k]'hklt, k)] := by
        rw [htake, List.zipIdx_append]
        simp [List.length_take, Nat.min_eq_left (by omega : k ≤ C.gates.length)]
      set prev := elimPass m j0 repl (C.gates.take k)
      have hstep : elimPass m j0 repl (C.gates.take (k + 1)) =
          if k = j0 then
            (prev.1 ++ [repl prev.1], prev.2)
          else
            let ins := (C.gates[k]'hklt).inputs.map (fun i => if i < m + k then prev.1.getD i (Sum.inl false) else Sum.inl false)
            let res := simpMono (C.gates[k]'hklt).op (m + prev.2.length) ins
            (prev.1 ++ [res.1], prev.2 ++ res.2.toList) := by
        show ((C.gates.take (k + 1)).zipIdx).foldl _ _ = _
        rw [hzip, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rfl
      rw [hstep]
      by_cases hkj : k = j0
      · subst hkj
        simp only [↓reduceIte, lt_irrefl, Nat.lt_succ_self] at hsz ⊢
        refine ⟨by simp [hlen]; omega, by omega, hgm, ?_, ?_⟩
        · intro i hi
          by_cases hik : i < m + k
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < prev.1.length)]
            exact hval i hik
          · have heq : i = m + k := by omega
            subst heq
            have hget : (prev.1 ++ [repl prev.1]).getD (m + k) (Sum.inl false) = repl prev.1 := by
              rw [← hlen]; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hget]
            exact hrepl_valid prev.1 hlen hval
        · intro x i hi hsk
          by_cases hik : i < m + k
          · have hget : (prev.1 ++ [repl prev.1]).getD i (Sum.inl false) = prev.1.getD i (Sum.inl false) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < prev.1.length)]
            rw [hget]
            exact hsnd x i hik hsk
          · have heq : i = m + k := by omega
            subst heq
            have hskf : skip = false := by
              cases h : skip
              · rfl
              · exact absurd rfl (hsk h)
            have hget : (prev.1 ++ [repl prev.1]).getD (m + k) (Sum.inl false) = repl prev.1 := by
              rw [← hlen]; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hget]
            exact hrepl_val hskf x prev.1 (prev.2.foldl step (List.ofFn x)) hlen (fun i hi => hsnd x i hi (by intro h; rw [hskf] at h; cases h))
      · simp only [hkj, ↓reduceIte]
        set g := C.gates[k]'hklt
        set ins := g.inputs.map (fun i => if i < m + k then prev.1.getD i (Sum.inl false) else Sum.inl false)
        set sm := simpMono g.op (m + prev.2.length) ins
        have hsm_ok := simpMono_ok g.op (m + prev.2.length) ins (fun s hs => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
          by_cases hi : i < m + k
          · simp only [hi, ↓reduceIte]; exact hval i hi
          · simp only [hi, ↓reduceIte, statValid])
        have htolen : sm.2.toList.length ≤ 1 := by cases sm.2 <;> simp
        refine ⟨by simp [hlen]; omega, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_append]
          split_ifs at hsz ⊢ <;> omega
        · intro g' hg'
          rcases List.mem_append.mp hg' with hm | hm
          · exact hgm g' hm
          · cases h2 : sm.2 with
            | none => rw [h2] at hm; simp at hm
            | some g0 =>
              rw [h2] at hm
              simp only [Option.toList_some, List.mem_singleton] at hm
              subst hm
              exact hsm_ok.2 g' h2
        · intro i hi
          simp only [List.length_append]
          by_cases hik : i < m + k
          · have hget : (prev.1 ++ [sm.1]).getD i (Sum.inl false) = prev.1.getD i (Sum.inl false) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < prev.1.length)]
            rw [hget]
            exact statValid_mono (by omega) _ (hval i hik)
          · have heq : i = m + k := by omega
            subst heq
            have hget : (prev.1 ++ [sm.1]).getD (m + k) (Sum.inl false) = sm.1 := by
              rw [← hlen]; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hget]
            rw [← Nat.add_assoc]
            exact hsm_ok.1
        · intro x i hi hsk
          rw [List.foldl_append]
          have hprevlen : (prev.2.foldl step (List.ofFn x)).length = m + prev.2.length := by
            rw [foldl_step_len, List.length_ofFn]
          by_cases hik : i < m + k
          · have hget : (prev.1 ++ [sm.1]).getD i (Sum.inl false) = prev.1.getD i (Sum.inl false) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < prev.1.length)]
            rw [hget]
            have hkeep : statVal (sm.2.toList.foldl step (prev.2.foldl step (List.ofFn x))) (prev.1.getD i (Sum.inl false)) =
                statVal (prev.2.foldl step (List.ofFn x)) (prev.1.getD i (Sum.inl false)) := by
              have hvi := hval i hik
              cases hs : prev.1.getD i (Sum.inl false) with
              | inl b => rfl
              | inr k' =>
                rw [hs] at hvi
                exact foldl_step_getD_lt sm.2.toList _ k' (by rw [hprevlen]; exact hvi)
            rw [hkeep]
            exact hsnd x i hik hsk
          · have heq : i = m + k := by omega
            subst heq
            have hget : (prev.1 ++ [sm.1]).getD (m + k) (Sum.inl false) = sm.1 := by
              rw [← hlen]; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hget]
            have hgmem : g ∈ C.gates := List.getElem_mem hklt
            have hgop : g.op = GateOp.and ∨ g.op = GateOp.or := by simpa using (hmono g hgmem).1
            have hglen : ins.length ≤ 2 := by simp only [ins, List.length_map]; exact (hmono g hgmem).2
            have hsms := simpMono_sound g.op hgop (prev.2.foldl step (List.ofFn x)) ins hglen
            rw [hprevlen] at hsms
            change statVal (sm.2.toList.foldl step (prev.2.foldl step (List.ofFn x))) sm.1 = _
            rw [hsms]
            have hgetk : C.gates[k]? = some g := List.getElem?_eq_getElem hklt
            rw [wires_gate_ofFn C x k g hgetk]
            congr 1
            simp only [ins, List.map_map]
            apply List.map_congr_left
            intro u hu
            simp only [Function.comp_apply]
            by_cases hu_lt : u < m + k
            · simp only [hu_lt, ↓reduceIte]
              apply hsnd x u hu_lt
              intro hskt hequ
              subst hequ
              exact hunused hskt k g hgetk hkj hu
            · simp only [hu_lt, ↓reduceIte, statVal]
  have hfull := hpref C.gates.length (le_refl _)
  rw [List.take_length] at hfull
  simp only [hj0, ↓reduceIte] at hfull
  exact ⟨hfull.1, by omega, hfull.2.2.1, hfull.2.2.2.1, hfull.2.2.2.2⟩

def orEndAux (m s : ℕ) (C : Circuit) (outdeg nextOf : ℕ → ℕ)
    (hnext : ∀ w, w < m + s - 1 → outdeg w = 1 → w < m + nextOf w) (w : ℕ) : ℕ :=
  if _h : w < m + s - 1 ∧ outdeg w = 1 then
    if hlt : nextOf w < C.gates.length then
      match (C.gates[nextOf w]'hlt).op with
      | GateOp.or => orEndAux m s C outdeg nextOf hnext (m + nextOf w)
      | _ => w
    else w
  else w
termination_by m + s - w
decreasing_by
  have := hnext w _h.1 _h.2
  omega

def orChainAux (m s : ℕ) (C : Circuit) (outdeg nextOf : ℕ → ℕ)
    (hnext : ∀ w, w < m + s - 1 → outdeg w = 1 → w < m + nextOf w) (w : ℕ) : Finset ℕ :=
  if _h : w < m + s - 1 ∧ outdeg w = 1 then
    if hlt : nextOf w < C.gates.length then
      match (C.gates[nextOf w]'hlt).op with
      | GateOp.or => insert w (orChainAux m s C outdeg nextOf hnext (m + nextOf w))
      | _ => ∅
    else ∅
  else ∅
termination_by m + s - w
decreasing_by
  have := hnext w _h.1 _h.2
  omega

def Tiny {m : ℕ} (x : Fin m → Bool) : Prop :=
  ∃ a b : Fin m, ∀ i, x i = true → i = a ∨ i = b

def SparseTruth {m : ℕ} (G : SimpleGraph (Fin m)) (C : Circuit) : Prop :=
  (∀ x : Fin m → Bool, Tiny x → C.eval (List.ofFn x) = true →
      ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true) ∧
  (∀ x : Fin m → Bool, (∃ u v, G.Adj u v ∧ x u = true ∧ x v = true) →
      C.eval (List.ofFn x) = true)

lemma tinyOne {m : ℕ} (v : Fin m) : Tiny (fun i => decide (i = v)) :=
  ⟨v, v, fun _ h => Or.inl (of_decide_eq_true h)⟩

lemma tinyTwo {m : ℕ} (v w : Fin m) : Tiny (fun i => decide (i = v ∨ i = w)) :=
  ⟨v, w, fun _ h => of_decide_eq_true h⟩

lemma elimSparse {m : ℕ} (G : SimpleGraph (Fin m))
    (C : Circuit) (hmono : Monotone2 C) (hfun : SparseTruth G C)
    (hedge : ∃ u v : Fin m, G.Adj u v)
    (j0 : ℕ) (hj0 : j0 < C.gates.length)
    (repl : List Stat → Stat) (skip : Bool)
    (hrepl_valid : ∀ tbl : List Stat, tbl.length = m + j0 →
      (∀ i < m + j0, statValid (m + (elimPass m j0 repl (C.gates.take j0)).2.length) (tbl.getD i (Sum.inl false))) →
      statValid (m + (elimPass m j0 repl (C.gates.take j0)).2.length) (repl tbl))
    (hrepl_val : skip = false → ∀ (x : Fin m → Bool) (tbl : List Stat) (w' : List Bool),
      tbl.length = m + j0 →
      (∀ i < m + j0, statVal w' (tbl.getD i (Sum.inl false)) = (C.wires (List.ofFn x)).getD i false) →
      statVal w' (repl tbl) = (C.wires (List.ofFn x)).getD (m + j0) false)
    (hunused : skip = true → (C.output ≠ m + j0 ∧ ∀ (j : ℕ) (g : Gate), C.gates[j]? = some g → j ≠ j0 → m + j0 ∉ g.inputs)) :
    ∃ C' : Circuit, Monotone2 C' ∧ C'.size < C.size ∧
      ∀ x : Fin m → Bool, C'.eval (List.ofFn x) = C.eval (List.ofFn x) := by
  have hcore := elim_step_core m j0 repl C hmono hj0 skip hrepl_valid hrepl_val (fun h => (hunused h).2)
  set res := elimPass m j0 repl C.gates
  obtain ⟨u0, v0, huv0⟩ := hedge
  have hout_lt : C.output < m + C.gates.length := by
    by_contra hge
    have ht : C.eval (List.ofFn (fun t : Fin m => decide (t = u0 ∨ t = v0))) = true :=
      hfun.2 _ ⟨u0, v0, huv0, by simp, by simp⟩
    unfold Circuit.eval at ht
    rw [wires_oob C _ C.output (by omega)] at ht
    exact absurd ht (by decide)
  have hzero : C.eval (List.ofFn (fun _ : Fin m => false)) = false := by
    cases h : C.eval (List.ofFn (fun _ : Fin m => false)) with
    | false => rfl
    | true =>
      obtain ⟨_, _, _, hu, _⟩ := hfun.1 _ ⟨u0, u0, by simp⟩ h
      exact absurd hu (by decide)
  have hout_ne : skip = true → C.output ≠ m + j0 := fun h => (hunused h).1
  cases hout : res.1.getD C.output (Sum.inl false) with
  | inl b =>
    cases b
    · have ht := hcore.2.2.2.2 (fun t : Fin m => decide (t = u0 ∨ t = v0)) C.output hout_lt hout_ne
      rw [hout] at ht
      change false = C.eval (List.ofFn (fun t : Fin m => decide (t = u0 ∨ t = v0))) at ht
      have ht2 : C.eval (List.ofFn (fun t : Fin m => decide (t = u0 ∨ t = v0))) = true :=
        hfun.2 _ ⟨u0, v0, huv0, by simp, by simp⟩
      rw [ht2] at ht; exact absurd ht (by decide)
    · have ht := hcore.2.2.2.2 (fun _ : Fin m => false) C.output hout_lt hout_ne
      rw [hout] at ht
      change true = C.eval (List.ofFn (fun _ : Fin m => false)) at ht
      rw [hzero] at ht; exact absurd ht (by decide)
  | inr wout =>
    refine ⟨⟨res.2, wout⟩, ?_, hcore.2.1, ?_⟩
    · intro g hg
      have := hcore.2.2.1 g hg
      exact ⟨by simpa using this.1, this.2⟩
    · intro x
      have hx := hcore.2.2.2.2 x C.output hout_lt hout_ne
      rw [hout] at hx
      exact hx

def val {m : ℕ} (C : Circuit) (x : Fin m → Bool) (i : ℕ) : Bool :=
  (C.wires (List.ofFn x)).getD i false

def single {m : ℕ} (u : Fin m) : Fin m → Bool := fun t => decide (t = u)
def pairFn {m : ℕ} (u v : Fin m) : Fin m → Bool := fun t => decide (t = u ∨ t = v)

def isFM {m s : ℕ} (C : Circuit) (j : Fin s) (u v : Fin m) : Prop :=
  ∃ hlt : j.val < C.gates.length,
    (C.gates[j.val]'hlt).op = GateOp.and ∧
    ∃ p q : ℕ, (C.gates[j.val]'hlt).inputs = [p, q] ∧
      p < m + j.val ∧ q < m + j.val ∧
      val C (single u) (m + j.val) = false ∧
      val C (single v) (m + j.val) = false ∧
      ((val C (single u) p = true ∧ val C (single u) q = false ∧
        val C (single v) p = false ∧ val C (single v) q = true) ∨
       (val C (single u) p = false ∧ val C (single u) q = true ∧
        val C (single v) p = true ∧ val C (single v) q = false))

lemma firstMeet_isFM {m s : ℕ} (C : Circuit) (hsz : C.gates.length = s) (mono : Monotone2 C)
    (shape : ∀ j : Fin C.gates.length, ∃ a b, C.gates[j.val].inputs = [a, b] ∧ a < m + j.val ∧ b < m + j.val)
    (u v : Fin m) (o : ℕ) (limit : o < m + C.gates.length)
    (hu : val C (single u) o = false) (hv : val C (single v) o = false)
    (huv : val C (fun i => single u i || single v i) o = true) :
    ∃ j : Fin s, isFM C j u v := by
  classical
  let x := single u
  let y := single v
  let z (i : Fin m) := x i || y i
  let fresh (t : ℕ) := val C z t = true ∧ val C x t = false ∧ val C y t = false
  have ex : ∃ t, fresh t := ⟨o, huv, hu, hv⟩
  let k := Nat.find ex
  obtain ⟨kz, kx, ky⟩ := Nat.find_spec ex
  change val C z k = true at kz
  change val C x k = false at kx
  change val C y k = false at ky
  have ko : k ≤ o := Nat.find_min' ex ⟨huv, hu, hv⟩
  have earlier {a : ℕ} (ha : a < k) (on : val C z a = true) : val C x a = true ∨ val C y a = true := by
    by_contra neg
    push Not at neg
    exact Nat.find_min ex ha ⟨on, by simpa using neg.1, by simpa using neg.2⟩
  have raw : m ≤ k := by
    by_contra small
    push Not at small
    simp only [val, wires_input C _ k small] at kz kx ky
    change (x ⟨k, small⟩ || y ⟨k, small⟩) = true at kz
    rw [kx, ky] at kz
    contradiction
  let j : Fin C.gates.length := ⟨k - m, by omega⟩
  have kj : k = m + j.val := by dsimp [j]; omega
  obtain ⟨a, b, hg, ha, hb⟩ := shape j
  have lookup : C.gates[j.val]? = some (C.gates[j.val]) := List.getElem?_eq_getElem j.isLt
  have op := (mono _ (List.getElem_mem j.isLt)).1
  have ka : a < k := by omega
  have kb : b < k := by omega
  rcases op with op | op
  · have E (w : Fin m → Bool) : val C w k = (val C w a && val C w b) := by
      unfold val
      rw [kj, wires_gate_ofFn C w _ _ lookup, op, hg]
      simp [ha, hb, GateOp.eval]
    rw [E] at kz kx ky
    obtain ⟨za, zb⟩ := Bool.and_eq_true_iff.mp kz
    have ea := earlier ka za
    have eb := earlier kb zb
    refine ⟨⟨j.val, by omega⟩, j.isLt, op, a, b, hg, ha, hb, ?_, ?_, ?_⟩
    · rw [← kj, E]; exact kx
    · rw [← kj, E]; exact ky
    · cases hxa : val C x a <;> cases hxb : val C x b <;> cases hya : val C y a <;> cases hyb : val C y b <;>
        simp_all
  · have E (w : Fin m → Bool) : val C w k = (val C w a || val C w b) := by
      unfold val
      rw [kj, wires_gate_ofFn C w _ _ lookup, op, hg]
      simp [ha, hb, GateOp.eval]
    rw [E] at kz kx ky
    obtain ⟨xa, xb⟩ := Bool.or_eq_false_iff.mp kx
    obtain ⟨ya, yb⟩ := Bool.or_eq_false_iff.mp ky
    rcases Bool.or_eq_true_iff.mp kz with aa | bb
    · have diff := earlier ka aa
      simp [xa, ya] at diff
    · have diff := earlier kb bb
      simp [xb, yb] at diff

lemma isFM_symm {m s : ℕ} {C : Circuit} {j : Fin s} {u v : Fin m} :
    isFM C j u v → isFM C j v u := by
  rintro ⟨hlt, hop, p, q, hg, hp, hq, hu, hv, hcases⟩
  refine ⟨hlt, hop, p, q, hg, hp, hq, hv, hu, ?_⟩
  rcases hcases with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inr ⟨h3, h4, h1, h2⟩
  · exact Or.inl ⟨h3, h4, h1, h2⟩

lemma isFM_triangle {m s : ℕ} {C : Circuit} {j : Fin s} {a b c : Fin m}
    (hab : isFM C j a b) (hac : isFM C j a c) (hbc : isFM C j b c) : False := by
  rcases hab with ⟨hlt, _, p, q, hg1, _, _, _, _, h1⟩
  rcases hac with ⟨_, _, p2, q2, hg2, _, _, _, _, h2⟩
  rcases hbc with ⟨_, _, p3, q3, hg3, _, _, _, _, h3⟩
  rw [hg1] at hg2 hg3
  injection hg2 with hp2 htail2; injection htail2 with hq2 _
  injection hg3 with hp3 htail3; injection htail3 with hq3 _
  subst hp2; subst hq2; subst hp3; subst hq3
  rcases h1 with ⟨ha1, ha2, hb1, hb2⟩ | ⟨ha1, ha2, hb1, hb2⟩ <;>
    rcases h2 with ⟨ha1', _, hc1, hc2⟩ | ⟨ha1', _, hc1, hc2⟩ <;>
    rcases h3 with ⟨hb1', hb2', hc1', hc2'⟩ | ⟨hb1', hb2', hc1', hc2'⟩ <;>
    simp_all

lemma isFM_four_path {m s : ℕ} {C : Circuit} {j : Fin s} {u v a b c : Fin m}
    (huv : isFM C j u v) (hva : isFM C j v a) (hub : isFM C j u b)
    (hac : isFM C j a c) (hbc : isFM C j b c) : False := by
  rcases huv with ⟨hlt, _, p, q, hg1, _, _, _, _, h1⟩
  rcases hva with ⟨_, _, p2, q2, hg2, _, _, _, _, h2⟩
  rcases hub with ⟨_, _, p3, q3, hg3, _, _, _, _, h3⟩
  rcases hac with ⟨_, _, p4, q4, hg4, _, _, _, _, h4⟩
  rcases hbc with ⟨_, _, p5, q5, hg5, _, _, _, _, h5⟩
  rw [hg1] at hg2 hg3 hg4 hg5
  injection hg2 with hp2 ht2; injection ht2 with hq2 _
  injection hg3 with hp3 ht3; injection ht3 with hq3 _
  injection hg4 with hp4 ht4; injection ht4 with hq4 _
  injection hg5 with hp5 ht5; injection ht5 with hq5 _
  subst hp2; subst hq2; subst hp3; subst hq3; subst hp4; subst hq4; subst hp5; subst hq5
  rcases h1 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
    rcases h2 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
    rcases h3 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
    rcases h4 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
    rcases h5 with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
    simp_all

lemma isFM_input_opposite {m s : ℕ} {C : Circuit} {j : Fin s} {u v : Fin m}
    (hfm : isFM C j u v) {w : ℕ} (hlt : j.val < C.gates.length)
    (hw : w ∈ (C.gates[j.val]'hlt).inputs) :
    (val C (single u) w = true ∧ val C (single v) w = false) ∨
    (val C (single u) w = false ∧ val C (single v) w = true) := by
  rcases hfm with ⟨_, _, p, q, hg, _, _, _, _, hcases⟩
  rw [hg] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> rcases hcases with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, h3⟩
  · exact Or.inr ⟨h1, h3⟩
  · exact Or.inr ⟨h2, h4⟩
  · exact Or.inl ⟨h2, h4⟩

end GraphTools

section BipartiteGraph

def BAdj (n : ℕ) (u v : Fin n) : Bool :=
  decide (v ≠ u ∧ v.val ≠ (u.val + 1) % n)

def Lvert {n : ℕ} (i : Fin n) : Fin (n + n) := ⟨i.val, by omega⟩
def Rvert {n : ℕ} (j : Fin n) : Fin (n + n) := ⟨n + j.val, by omega⟩

lemma Lvert_inj {n : ℕ} : Function.Injective (@Lvert n) := by
  intro a b h
  have hv : (Lvert a).val = (Lvert b).val := congrArg Fin.val h
  exact Fin.ext hv

lemma Rvert_inj {n : ℕ} : Function.Injective (@Rvert n) := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [Rvert] at this; omega

lemma Lvert_ne_Rvert {n : ℕ} (i j : Fin n) : Lvert i ≠ Rvert j := by
  intro h; have := congrArg Fin.val h; dsimp [Lvert, Rvert] at this; omega

lemma list_ofFn_pair_LR {n : ℕ} (u v : Fin n) :
    List.ofFn (pairFn (Lvert u) (Rvert v)) = oneEach u v := by
  refine List.ext_getElem (by simp [oneEach]) fun k h1 h2 => ?_
  have hk : k < n + n := by simpa using h1
  simp only [List.getElem_ofFn, pairFn, oneEach]
  by_cases hkn : k < n
  · rw [List.getElem_append_left (by simp [hkn])]
    simp only [List.getElem_ofFn, Fin.ext_iff, Lvert, Rvert]
    rw [decide_eq_decide]
    have := v.isLt
    omega
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.getElem_ofFn, List.length_ofFn, Fin.ext_iff, Lvert, Rvert]
    rw [decide_eq_decide]
    have := u.isLt
    omega

def G0 (n : ℕ) (C : Circuit) : SimpleGraph (Fin (n + n)) where
  Adj u v := u ≠ v ∧ C.eval (List.ofFn (pairFn u v)) = true
  symm := ⟨fun a b h => ⟨h.1.symm, by
    have : pairFn b a = pairFn a b := by funext i; simp [pairFn, or_comm]
    rw [this]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (C : Circuit) : DecidableRel (G0 n C).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ C.eval (List.ofFn (pairFn u v)) = true))

lemma G0_cross_iff {n : ℕ} {C : Circuit} (hrep : Represents (BAdj n) C) (u v : Fin n) :
    (G0 n C).Adj (Lvert u) (Rvert v) ↔ v ≠ u ∧ v.val ≠ (u.val + 1) % n := by
  simp only [G0, Lvert_ne_Rvert, ne_eq, not_false_eq_true, true_and]
  rw [list_ofFn_pair_LR, hrep u v]
  simp [BAdj]

lemma G0_single_false {n : ℕ} {C : Circuit} (hmono : Monotone2 C) (hrep : Represents (BAdj n) C)
    (v : Fin (n + n)) : C.eval (List.ofFn (single v)) = false := by
  cases he : C.eval (List.ofFn (single v)) with
  | false => rfl
  | true =>
    by_cases hvn : v.val < n
    · let u : Fin n := ⟨v.val, hvn⟩
      have hv_eq : v = Lvert u := Fin.ext rfl
      have h1 : C.eval (List.ofFn (pairFn (Lvert u) (Rvert u))) = true :=
        wires_mono C hmono (single v) (pairFn (Lvert u) (Rvert u)) (fun i hi => by
          simp only [single, decide_eq_true_eq] at hi
          subst hi; simp [pairFn, hv_eq]) C.output he
      rw [list_ofFn_pair_LR, hrep] at h1
      simp [BAdj] at h1
    · let u : Fin n := ⟨v.val - n, by omega⟩
      have hv_eq : v = Rvert u := by apply Fin.ext; dsimp [Rvert, u]; omega
      have h1 : C.eval (List.ofFn (pairFn (Lvert u) (Rvert u))) = true :=
        wires_mono C hmono (single v) (pairFn (Lvert u) (Rvert u)) (fun i hi => by
          simp only [single, decide_eq_true_eq] at hi
          subst hi; simp [pairFn, hv_eq]) C.output he
      rw [list_ofFn_pair_LR, hrep] at h1
      simp [BAdj] at h1

lemma G0_sparse {n : ℕ} {C : Circuit} (hmono : Monotone2 C) (hrep : Represents (BAdj n) C) :
    SparseTruth (G0 n C) C := by
  constructor
  · rintro x ⟨a, b, hsupp⟩ hyes
    have not_one : ∀ v : Fin (n + n), (∀ i, x i = true → i = v) → False := by
      intro v hv
      have h1 : C.eval (List.ofFn (single v)) = true :=
        wires_mono C hmono x (single v) (fun i hi => by simp [single, hv i hi]) C.output hyes
      rw [G0_single_false hmono hrep v] at h1
      cases h1
    have ha : x a = true := by
      by_contra h
      exact not_one b (fun i hi => (hsupp i hi).resolve_left (fun e => h (e ▸ hi)))
    have hb : x b = true := by
      by_contra h
      exact not_one a (fun i hi => (hsupp i hi).resolve_right (fun e => h (e ▸ hi)))
    have hne : a ≠ b := fun e => not_one a (fun i hi => (hsupp i hi).elim id (fun h => h.trans e.symm))
    have hxeq : x = pairFn a b := by
      funext i; rw [Bool.eq_iff_iff]; simp only [pairFn, decide_eq_true_eq]
      exact ⟨hsupp i, fun h => h.elim (fun e => e ▸ ha) (fun e => e ▸ hb)⟩
    exact ⟨a, b, ⟨hne, hxeq ▸ hyes⟩, ha, hb⟩
  · rintro x ⟨u, v, hadj, hu, hv⟩
    exact wires_mono C hmono (pairFn u v) x (fun i hi => by
      simp only [pairFn, decide_eq_true_eq] at hi
      rcases hi with rfl | rfl <;> assumption) C.output hadj.2

lemma same_side_sep {n : ℕ} (hn : 5 ≤ n) {C : Circuit} (hrep : Represents (BAdj n) C)
    (u v : Fin (n + n)) (hne : u ≠ v) (hside : u.val < n ↔ v.val < n) :
    ∃ z : Fin (n + n), (G0 n C).Adj u z ∧ ¬ (G0 n C).Adj v z := by
  by_cases hu : u.val < n
  · have hv : v.val < n := hside.mp hu
    let a : Fin n := ⟨u.val, hu⟩
    let b : Fin n := ⟨v.val, hv⟩
    have hab : a ≠ b := fun h => hne (Fin.ext (show u.val = v.val from congrArg (Fin.val : Fin n → ℕ) h))
    have hu_eq : u = Lvert a := Fin.ext rfl
    have hv_eq : v = Lvert b := Fin.ext rfl
    rw [hu_eq, hv_eq]
    by_cases hba : b.val ≠ (a.val + 1) % n
    · refine ⟨Rvert b, (G0_cross_iff hrep a b).mpr ⟨hab.symm, hba⟩, ?_⟩
      rw [G0_cross_iff hrep b b]; simp
    · push Not at hba
      let c : Fin n := ⟨(b.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      refine ⟨Rvert c, (G0_cross_iff hrep a c).mpr ⟨?_, ?_⟩, ?_⟩
      · intro hca
        have hcv : c.val = a.val := congrArg Fin.val hca
        dsimp [c] at hcv
        have := a.isLt; have := b.isLt
        rw [hba] at hcv
        by_cases h1 : a.val + 1 < n
        · rw [Nat.mod_eq_of_lt h1] at hcv
          by_cases h2 : a.val + 1 + 1 < n
          · rw [Nat.mod_eq_of_lt h2] at hcv; omega
          · have : a.val + 1 + 1 = n := by omega
            rw [this, Nat.mod_self] at hcv; omega
        · have : a.val + 1 = n := by omega
          rw [this, Nat.mod_self] at hcv
          rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < n)] at hcv; omega
      · dsimp [c]
        have := a.isLt; have := b.isLt
        rw [hba]
        by_cases h1 : a.val + 1 < n
        · rw [Nat.mod_eq_of_lt h1]
          by_cases h2 : a.val + 1 + 1 < n
          · rw [Nat.mod_eq_of_lt h2]; omega
          · have : a.val + 1 + 1 = n := by omega
            rw [this, Nat.mod_self]; omega
        · have : a.val + 1 = n := by omega
          rw [this, Nat.mod_self, Nat.mod_eq_of_lt (by omega : 0 + 1 < n)]; omega
      · rw [G0_cross_iff hrep b c]; intro h; exact h.2 rfl
  · have hv : ¬ v.val < n := fun h => hu (hside.mpr h)
    let a : Fin n := ⟨u.val - n, by omega⟩
    let b : Fin n := ⟨v.val - n, by omega⟩
    have hab : a ≠ b := fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [a, b] at this; omega))
    have hu_eq : u = Rvert a := Fin.ext (by dsimp [Rvert, a]; omega)
    have hv_eq : v = Rvert b := Fin.ext (by dsimp [Rvert, b]; omega)
    rw [hu_eq, hv_eq]
    by_cases hab2 : a.val ≠ (b.val + 1) % n
    · refine ⟨Lvert b, ((G0 n C).adj_comm _ _).mp ((G0_cross_iff hrep b a).mpr ⟨hab, hab2⟩), ?_⟩
      rw [SimpleGraph.adj_comm, G0_cross_iff hrep b b]; simp
    · push Not at hab2
      let c : Fin n := ⟨(b.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
      have hcb : b.val = (c.val + 1) % n := by
        dsimp [c]; have := b.isLt
        by_cases hb0 : b.val = 0
        · rw [hb0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n), show n - 1 + 1 = n by omega, Nat.mod_self]
        · rw [show b.val + n - 1 = n + (b.val - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : b.val - 1 < n),
            show b.val - 1 + 1 = b.val by omega, Nat.mod_eq_of_lt b.isLt]
      refine ⟨Lvert c, ((G0 n C).adj_comm _ _).mp ((G0_cross_iff hrep c a).mpr ⟨?_, ?_⟩), ?_⟩
      · intro hac
        have ha_eq : a.val = c.val := congrArg Fin.val hac
        rw [hab2] at ha_eq
        have hb_lt := b.isLt; have hc_lt := c.isLt
        by_cases h1 : b.val + 1 < n
        · rw [Nat.mod_eq_of_lt h1] at ha_eq
          rw [← ha_eq] at hcb
          by_cases h2 : b.val + 1 + 1 < n
          · rw [Nat.mod_eq_of_lt h2] at hcb; omega
          · have h2e : b.val + 1 + 1 = n := by omega
            rw [h2e, Nat.mod_self] at hcb; omega
        · have h1e : b.val + 1 = n := by omega
          rw [h1e, Nat.mod_self] at ha_eq
          rw [← ha_eq, Nat.mod_eq_of_lt (by omega : 0 + 1 < n)] at hcb; omega
      · rw [← hcb]; exact fun h => hab (Fin.ext h)
      · rw [SimpleGraph.adj_comm, G0_cross_iff hrep c b]; intro h; exact h.2 hcb

lemma G0_deg_ge_three {n : ℕ} (hn : 5 ≤ n) {C : Circuit} (hrep : Represents (BAdj n) C)
    (v : Fin (n + n)) : ∃ u1 u2 u3 : Fin (n + n),
      u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧
      (G0 n C).Adj v u1 ∧ (G0 n C).Adj v u2 ∧ (G0 n C).Adj v u3 ∧
      (u1.val < n ↔ ¬ v.val < n) ∧ (u2.val < n ↔ ¬ v.val < n) ∧ (u3.val < n ↔ ¬ v.val < n) := by
  by_cases hv : v.val < n
  · let i : Fin n := ⟨v.val, hv⟩
    have hve : v = Lvert i := Fin.ext rfl
    let c2 : Fin n := ⟨(i.val + 2) % n, Nat.mod_lt _ (by omega)⟩
    let c3 : Fin n := ⟨(i.val + 3) % n, Nat.mod_lt _ (by omega)⟩
    let c4 : Fin n := ⟨(i.val + 4) % n, Nat.mod_lt _ (by omega)⟩
    have hmod : ∀ a b : ℕ, a < n → b < n → a ≠ b → (i.val + a) % n ≠ (i.val + b) % n := by
      intro a b ha hb hab h
      have := i.isLt
      have h1 : (i.val + a) % n = if i.val + a < n then i.val + a else i.val + a - n := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2 : (i.val + b) % n = if i.val + b < n then i.val + b else i.val + b - n := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at h
      split_ifs at h <;> omega
    have hneq : ∀ k : ℕ, 2 ≤ k → k < n →
        (⟨(i.val + k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ i ∧
        (i.val + k) % n ≠ (i.val + 1) % n := by
      intro k hk1 hk2
      refine ⟨fun e => hmod k 0 (by omega) (by omega) (by omega) (by simpa [Nat.mod_eq_of_lt i.isLt] using congrArg Fin.val e),
        hmod k 1 (by omega) (by omega) (by omega)⟩
    refine ⟨Rvert c2, Rvert c3, Rvert c4,
      fun e => hmod 2 3 (by omega) (by omega) (by omega) (congrArg Fin.val (Rvert_inj e)),
      fun e => hmod 2 4 (by omega) (by omega) (by omega) (congrArg Fin.val (Rvert_inj e)),
      fun e => hmod 3 4 (by omega) (by omega) (by omega) (congrArg Fin.val (Rvert_inj e)),
      hve ▸ (G0_cross_iff hrep i c2).mpr (hneq 2 (by omega) (by omega)),
      hve ▸ (G0_cross_iff hrep i c3).mpr (hneq 3 (by omega) (by omega)),
      hve ▸ (G0_cross_iff hrep i c4).mpr (hneq 4 (by omega) (by omega)),
      by simp [Rvert, hv], by simp [Rvert, hv], by simp [Rvert, hv]⟩
  · let j : Fin n := ⟨v.val - n, by omega⟩
    have hve : v = Rvert j := Fin.ext (by dsimp [Rvert, j]; omega)
    let c1 : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    let c2 : Fin n := ⟨(j.val + 2) % n, Nat.mod_lt _ (by omega)⟩
    let c3 : Fin n := ⟨(j.val + 3) % n, Nat.mod_lt _ (by omega)⟩
    have hmod : ∀ a b : ℕ, a < n → b < n → a ≠ b → (j.val + a) % n ≠ (j.val + b) % n := by
      intro a b ha hb hab h
      have := j.isLt
      have h1 : (j.val + a) % n = if j.val + a < n then j.val + a else j.val + a - n := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2 : (j.val + b) % n = if j.val + b < n then j.val + b else j.val + b - n := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at h
      split_ifs at h <;> omega
    have hneq : ∀ k : ℕ, 1 ≤ k → k + 1 < n →
        j ≠ (⟨(j.val + k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∧
        j.val ≠ ((j.val + k) % n + 1) % n := by
      intro k hk1 hk2
      refine ⟨fun e => hmod 0 k (by omega) (by omega) (by omega) (by simpa [Nat.mod_eq_of_lt j.isLt] using congrArg Fin.val e), ?_⟩
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      exact fun e => hmod 0 (k + 1) (by omega) (by omega) (by omega) (by simpa [Nat.mod_eq_of_lt j.isLt] using e)
    refine ⟨Lvert c1, Lvert c2, Lvert c3,
      fun e => hmod 1 2 (by omega) (by omega) (by omega) (congrArg Fin.val (Lvert_inj e)),
      fun e => hmod 1 3 (by omega) (by omega) (by omega) (congrArg Fin.val (Lvert_inj e)),
      fun e => hmod 2 3 (by omega) (by omega) (by omega) (congrArg Fin.val (Lvert_inj e)),
      hve ▸ ((G0 n C).adj_comm _ _).mp ((G0_cross_iff hrep c1 j).mpr (hneq 1 (by omega) (by omega))),
      hve ▸ ((G0 n C).adj_comm _ _).mp ((G0_cross_iff hrep c2 j).mpr (hneq 2 (by omega) (by omega))),
      hve ▸ ((G0 n C).adj_comm _ _).mp ((G0_cross_iff hrep c3 j).mpr (hneq 3 (by omega) (by omega))),
      by simp [Lvert, hv, c1.isLt], by simp [Lvert, hv, c2.isLt], by simp [Lvert, hv, c3.isLt]⟩

end BipartiteGraph

section SatEngine

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def inRAux (m : ℕ) (C : Circuit) (w0 : ℕ) (S : Finset ℕ) (w : ℕ) : Bool :=
  if w = w0 then true
  else if h : m ≤ w ∧ w - m < C.gates.length ∧ w ∈ S then
    (C.gates[w - m]'h.2.1).inputs.any (fun i => if i < w then inRAux m C w0 S i else false)
  else false
termination_by w

lemma inRAux_self (m : ℕ) (C : Circuit) (w0 : ℕ) (S : Finset ℕ) :
    inRAux m C w0 S w0 = true := by
  rw [inRAux]; simp

lemma inRAux_ge (m : ℕ) (C : Circuit) (w0 : ℕ) (S : Finset ℕ) :
    ∀ w : ℕ, inRAux m C w0 S w = true → w0 ≤ w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro h
    rw [inRAux] at h
    split_ifs at h with h1 h2
    · omega
    · rw [List.any_eq_true] at h
      obtain ⟨i, _, hi⟩ := h
      split_ifs at hi with hilt
      have := ih i hilt hi; omega

lemma inRAux_step (m : ℕ) (C : Circuit) (w0 : ℕ) (S : Finset ℕ) {w i : ℕ}
    (h1 : m ≤ w) (h2 : w - m < C.gates.length) (h3 : w ∈ S)
    (hi : i ∈ (C.gates[w - m]'h2).inputs) (hilt : i < w) (hR : inRAux m C w0 S i = true) :
    inRAux m C w0 S w = true := by
  rw [inRAux]
  split_ifs with hw hcond
  · rfl
  · rw [List.any_eq_true]
    exact ⟨i, hi, by simp [hilt, hR]⟩
  · exact absurd ⟨h1, h2, h3⟩ hcond

lemma inRAux_pred (m : ℕ) (C : Circuit) (w0 : ℕ) (S : Finset ℕ) {w : ℕ}
    (hne : w ≠ w0) (hR : inRAux m C w0 S w = true) :
    ∃ h : m ≤ w ∧ w - m < C.gates.length ∧ w ∈ S,
      ∃ i ∈ (C.gates[w - m]'h.2.1).inputs, i < w ∧ inRAux m C w0 S i = true := by
  rw [inRAux] at hR
  simp only [hne, ↓reduceIte] at hR
  split_ifs at hR with hcond
  rw [List.any_eq_true] at hR
  obtain ⟨i, hi, hit⟩ := hR
  split_ifs at hit with hilt
  exact ⟨hcond, i, hi, hilt, hit⟩

lemma exists_adj_sep_witness {n : ℕ} (hn : 5 ≤ n) {C : Circuit} (hrep : Represents (BAdj n) C)
    (a b : Fin (n + n)) :
    ∃ u : Fin (n + n), (G0 n C).Adj a u ∧
      ((G0 n C).Adj b u ∨ (u ≠ b ∧ (u.val < n ↔ b.val < n))) := by
  obtain ⟨u1, u2, u3, h12, h13, h23, ha1, ha2, ha3, hs1, hs2, hs3⟩ := G0_deg_ge_three hn hrep a
  by_cases hsame : a.val < n ↔ b.val < n
  · have hopp : ∀ u : Fin (n + n), (u.val < n ↔ ¬ a.val < n) → (u.val < n ↔ ¬ b.val < n) :=
      fun u hu => hu.trans (not_congr hsame)
    have hbad : ∃ f1 f2 : Fin (n + n), ∀ u : Fin (n + n), (u.val < n ↔ ¬ b.val < n) →
        ¬ (G0 n C).Adj b u → u = f1 ∨ u = f2 := by
      by_cases hb : b.val < n
      · let j : Fin n := ⟨b.val, hb⟩
        have hbe : b = Lvert j := Fin.ext rfl
        refine ⟨Rvert j, Rvert ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ?_⟩
        intro u hu hna
        have hun : ¬ u.val < n := fun h => (hu.mp h) hb
        let k : Fin n := ⟨u.val - n, by omega⟩
        have hue : u = Rvert k := Fin.ext (by dsimp [Rvert, k]; omega)
        rw [hbe, hue, G0_cross_iff hrep] at hna
        push Not at hna
        by_cases hkj : k = j
        · exact Or.inl (by rw [hue, hkj])
        · exact Or.inr (by rw [hue]; congr 1; exact Fin.ext (hna hkj))
      · let j : Fin n := ⟨b.val - n, by omega⟩
        have hbe : b = Rvert j := Fin.ext (by dsimp [Rvert, j]; omega)
        let prev : Fin n := ⟨(j.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
        refine ⟨Lvert j, Lvert prev, ?_⟩
        intro u hu hna
        have hun : u.val < n := hu.mpr hb
        let k : Fin n := ⟨u.val, hun⟩
        have hue : u = Lvert k := Fin.ext rfl
        rw [hbe, hue, SimpleGraph.adj_comm, G0_cross_iff hrep] at hna
        push Not at hna
        by_cases hjk : j = k
        · exact Or.inl (by rw [hue, hjk])
        · have hmod := hna hjk
          right; rw [hue]; congr 1; apply Fin.ext
          dsimp [prev]; have := k.isLt; have := j.isLt
          by_cases hk : k.val + 1 < n
          · rw [Nat.mod_eq_of_lt hk] at hmod
            rw [hmod, show k.val + 1 + n - 1 = n + k.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · have hk1 : k.val + 1 = n := by omega
            rw [hk1, Nat.mod_self] at hmod
            rw [hmod, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨f1, f2, hf⟩ := hbad
    by_cases h1 : (G0 n C).Adj b u1
    · exact ⟨u1, ha1, Or.inl h1⟩
    · by_cases h2 : (G0 n C).Adj b u2
      · exact ⟨u2, ha2, Or.inl h2⟩
      · by_cases h3 : (G0 n C).Adj b u3
        · exact ⟨u3, ha3, Or.inl h3⟩
        · rcases hf u1 (hopp u1 hs1) h1 with rfl | rfl <;>
          rcases hf u2 (hopp u2 hs2) h2 with e2 | e2 <;>
          rcases hf u3 (hopp u3 hs3) h3 with e3 | e3
          all_goals first | exact absurd e2.symm h12 | exact absurd e3.symm h13 | exact absurd (e2.trans e3.symm) h23
  · have hsame_b : ∀ u : Fin (n + n), (u.val < n ↔ ¬ a.val < n) → (u.val < n ↔ b.val < n) := fun u hu =>
      hu.trans ⟨fun hna => Classical.byContradiction fun hnb => hsame ⟨fun ha => absurd ha hna, fun hb => absurd hb hnb⟩,
        fun hb ha => hsame ⟨fun _ => hb, fun _ => ha⟩⟩
    by_cases h1 : u1 = b
    · exact ⟨u2, ha2, Or.inr ⟨fun e => h12 (h1.trans e.symm), hsame_b u2 hs2⟩⟩
    · exact ⟨u1, ha1, Or.inr ⟨h1, hsame_b u1 hs1⟩⟩

structure SatWitness (n : ℕ) where
  s : ℕ
  hs : s ≤ 3 * n
  G : SimpleGraph (Fin (n + n))
  decG : DecidableRel G.Adj
  hcross : ∀ u v : Fin n, G.Adj (Lvert u) (Rvert v) ↔ v ≠ u ∧ v.val ≠ (u.val + 1) % n
  T : Finset (Fin (n + n))
  orEnd : Fin (n + n) → ℕ
  extra : ℕ
  hsurplus : (T.image orEnd).card + extra + (n + n) = s + 1
  valOn : Fin (n + n) → ℕ → Bool
  bound : Fin (n + n) → Finset (Fin s)
  follow : Fin (n + n) → Fin s
  isFM : Fin s → Fin (n + n) → Fin (n + n) → Prop
  hself_orEnd : ∀ v, valOn v (orEnd v) = true
  horEnd_eq_mem_T : ∀ u v, orEnd u = orEnd v → (u ∈ T ↔ v ∈ T)
  hdom : ∀ v q, valOn q (orEnd v) = true → v = q ∨ (¬ G.Adj v q ∧ ∀ u, G.Adj v u → G.Adj q u)
  hI_indep : ∀ u, u ∉ T → ∀ v, v ∉ T → ¬ G.Adj u v
  hbound_card : ∀ v ∈ T,
    (bound v).card ≤ 1 + ((T.image orEnd).filter (fun w => valOn v w = true)).card + extra
  hfollow_mem : ∀ u, u ∉ T → ∀ v ∈ T, G.Adj v u → follow u ∈ bound v
  hfollow_inj : ∀ u1, u1 ∉ T → ∀ u2, u2 ∉ T → follow u1 = follow u2 → orEnd u1 = orEnd u2
  hFM_exists : ∀ u v, G.Adj u v → ∃ j : Fin s, isFM j u v
  hFM_symm : ∀ j u v, isFM j u v → isFM j v u
  hFM_mem_bound : ∀ j u v, isFM j u v → j ∈ bound u ∧ j ∈ bound v
  hFM_tri : ∀ j a b c, isFM j a b → isFM j a c → isFM j b c → False
  hFM_four : ∀ j u v a b c, isFM j u v → isFM j v a → isFM j u b → isFM j a c → isFM j b c → False
  hFM_ne_follow : ∀ u, u ∉ T → ∀ a b,
    valOn a (orEnd u) = false → valOn b (orEnd u) = false → ¬ isFM (follow u) a b
  htwoSharedExits :
    extra = 1 →
    ∀ A : Finset (Fin (n + n)),
      (∀ v ∈ A, v ∈ T ∧
        ((T.image orEnd).filter (fun w => valOn v w = true)).card = 1 ∧
        3 ≤ (bound v).card) →
      (∃ u ∈ A, ∃ v ∈ A, orEnd u ≠ orEnd v) →
      ∃ e1 e2 : Fin s, e1 ≠ e2 ∧
        (∀ v ∈ A, e1 ∈ bound v ∧ e2 ∈ bound v) ∧
        (∀ u ∈ A, ∀ v ∈ A, ¬ isFM e1 u v ∧ ¬ isFM e2 u v) ∧
        (∀ r, r ∉ T → (∃ u ∈ A, valOn u (orEnd r) = false) →
          (e1 = follow r → ∀ v ∈ A, valOn v (orEnd r) = false) ∧
          (e2 = follow r → ∀ v ∈ A, valOn v (orEnd r) = false))

instance {n : ℕ} (W : SatWitness n) : DecidableRel W.G.Adj := W.decG

set_option maxHeartbeats 2400000 in
lemma buildSatWitness {n s : ℕ} (hn : 5 ≤ n) (hs : s ≤ 3 * n)
    (C : Circuit) (hCsize : C.size = s) (hmono : Monotone2 C) (hrep : Represents (BAdj n) C)
    (hmin : ∀ C' : Circuit, Monotone2 C' → C'.size < s →
      (∀ x : Fin (n + n) → Bool, C'.eval (List.ofFn x) = C.eval (List.ofFn x)) → False) :
    Nonempty (SatWitness n) := by
  classical
  set m := n + n
  set G := G0 n C
  have hfun : SparseTruth G C := G0_sparse hmono hrep
  have hCglen : C.gates.length = s := hCsize
  have hedge : ∃ u v : Fin m, G.Adj u v := by
    obtain ⟨u1, _, _, _, _, _, ha1, _, _, _, _, _⟩ := G0_deg_ge_three hn hrep ⟨0, by omega⟩
    exact ⟨⟨0, by omega⟩, u1, ha1⟩
  have hno_const_or_copy : ∀ (j0 : ℕ), j0 < s →
      (¬ ∀ x : Fin m → Bool, (C.wires (List.ofFn x)).getD (m + j0) false = false) ∧
      (¬ ∀ x : Fin m → Bool, (C.wires (List.ofFn x)).getD (m + j0) false = true) ∧
      (∀ w0 < m + j0, ¬ ∀ x : Fin m → Bool, (C.wires (List.ofFn x)).getD (m + j0) false = (C.wires (List.ofFn x)).getD w0 false) := by
    intro j0 hj0
    have hj0len : j0 < C.gates.length := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro hf
      obtain ⟨C', hm', hsz', heq'⟩ := elimSparse G C hmono hfun hedge j0 hj0len (fun _ => Sum.inl false) false
        (fun _ _ _ => trivial) (fun _ x _ _ _ _ => (hf x).symm) (by intro h; cases h)
      exact hmin C' hm' (by rw [← hCsize]; exact hsz') heq'
    · intro ht
      obtain ⟨C', hm', hsz', heq'⟩ := elimSparse G C hmono hfun hedge j0 hj0len (fun _ => Sum.inl true) false
        (fun _ _ _ => trivial) (fun _ x _ _ _ _ => (ht x).symm) (by intro h; cases h)
      exact hmin C' hm' (by rw [← hCsize]; exact hsz') heq'
    · intro w0 hw0 heqw
      obtain ⟨C', hm', hsz', heq'⟩ := elimSparse G C hmono hfun hedge j0 hj0len (fun tbl => tbl.getD w0 (Sum.inl false)) false
        (fun tbl _ hv => hv w0 hw0)
        (fun _ x tbl w' _ hvals => (hvals w0 hw0).trans (heqw x).symm)
        (by intro h; cases h)
      exact hmin C' hm' (by rw [← hCsize]; exact hsz') heq'
  have hgate_shape : ∀ (j : ℕ) (hj : j < C.gates.length),
      ∃ p q : ℕ, (C.gates[j]'hj).inputs = [p, q] ∧ p < m + j ∧ q < m + j ∧ p ≠ q := by
    intro j hj
    have hj_s : j < s := by omega
    have hg : C.gates[j]? = some (C.gates[j]'hj) := List.getElem?_eq_getElem hj
    have hgop : (C.gates[j]'hj).op = GateOp.and ∨ (C.gates[j]'hj).op = GateOp.or := by
      simpa using (hmono _ (List.getElem_mem hj)).1
    have hglen : (C.gates[j]'hj).inputs.length ≤ 2 := (hmono _ (List.getElem_mem hj)).2
    obtain ⟨hnc0, hnc1, hncw⟩ := hno_const_or_copy j hj_s
    rcases hinp : (C.gates[j]'hj).inputs with _ | ⟨p, _ | ⟨q, _ | _⟩⟩
    · rcases hgop with hand | hor
      · exfalso; apply hnc1; intro x; rw [wires_gate_ofFn C x j _ hg, hand, hinp]; rfl
      · exfalso; apply hnc0; intro x; rw [wires_gate_ofFn C x j _ hg, hor, hinp]; rfl
    · by_cases hp : p < m + j
      · exfalso; apply hncw p hp; intro x
        rw [wires_gate_ofFn C x j _ hg, hinp]
        rcases hgop with h | h <;> simp [h, GateOp.eval, hp]
      · exfalso; apply hnc0; intro x
        rw [wires_gate_ofFn C x j _ hg, hinp]
        rcases hgop with h | h <;> simp [h, GateOp.eval, hp]
    · by_cases hp : p < m + j
      · by_cases hq : q < m + j
        · by_cases hpq : p = q
          · subst hpq
            exfalso; apply hncw p hp; intro x
            rw [wires_gate_ofFn C x j _ hg, hinp]
            rcases hgop with h | h <;> simp [h, GateOp.eval, hp]
          · exact ⟨p, q, rfl, hp, hq, hpq⟩
        · rcases hgop with hand | hor
          · exfalso; apply hnc0; intro x; rw [wires_gate_ofFn C x j _ hg, hand, hinp]; simp [GateOp.eval, hq]
          · exfalso; apply hncw p hp; intro x; rw [wires_gate_ofFn C x j _ hg, hor, hinp]; simp [GateOp.eval, hp, hq]
      · rcases hgop with hand | hor
        · exfalso; apply hnc0; intro x; rw [wires_gate_ofFn C x j _ hg, hand, hinp]; simp [GateOp.eval, hp]
        · by_cases hq : q < m + j
          · exfalso; apply hncw q hq; intro x; rw [wires_gate_ofFn C x j _ hg, hor, hinp]; simp [GateOp.eval, hp, hq]
          · exfalso; apply hnc0; intro x; rw [wires_gate_ofFn C x j _ hg, hor, hinp]; simp [GateOp.eval, hp, hq]
    · rw [hinp] at hglen; simp at hglen
  have hout_bounds : m ≤ C.output ∧ C.output < m + s := by
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hw : C.output < m := by omega
      let v : Fin m := ⟨C.output, hw⟩
      have hfv : C.eval (List.ofFn (single v)) = false := G0_single_false hmono hrep v
      unfold Circuit.eval at hfv
      rw [wires_input C _ C.output hw] at hfv
      simp [v, single] at hfv
    · by_contra hge
      obtain ⟨u0, v0, huv0⟩ := hedge
      have ht : C.eval (List.ofFn (pairFn u0 v0)) = true :=
        hfun.2 _ ⟨u0, v0, huv0, by simp [pairFn], by simp [pairFn]⟩
      unfold Circuit.eval at ht
      rw [wires_oob C _ C.output (by omega)] at ht
      exact absurd ht (by decide)
  have hs_pos : 1 ≤ s := by omega
  have hgate_used : ∀ j < s, m + j ≠ C.output → ∃ j' : Fin C.gates.length, m + j ∈ (C.gates[j'.val]).inputs := by
    intro j hjs hne
    by_contra hnone
    have hjlen : j < C.gates.length := by omega
    obtain ⟨C', hm', hsz', heq'⟩ := elimSparse G C hmono hfun hedge j hjlen (fun _ => Sum.inl false) true
      (fun _ _ _ => trivial) (by intro h; cases h)
      (fun _ => ⟨hne.symm, fun j' g' hg' _ hmem => by
        have hj'lt : j' < C.gates.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hg'; cases hg'
        rw [List.getElem?_eq_getElem hj'lt, Option.some.injEq] at hg'
        subst hg'
        exact hnone ⟨⟨j', hj'lt⟩, hmem⟩⟩)
    exact hmin C' hm' (by rw [← hCsize]; exact hsz') heq'
  have hout_last : C.output = m + s - 1 := by
    by_contra hne
    have hlast_ne : m + (s - 1) ≠ C.output := by omega
    obtain ⟨j', hj'mem⟩ := hgate_used (s - 1) (by omega) hlast_ne
    obtain ⟨p, q, hpq, hp, hq, _⟩ := hgate_shape j'.val j'.isLt
    rw [hpq] at hj'mem
    have hj's : j'.val < s := by have := j'.isLt; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'mem
    rcases hj'mem with h | h <;> omega
  let outdeg : ℕ → ℕ := fun w => ∑ j : Fin C.gates.length, (C.gates[j.val]).inputs.count w
  have hcount_mem : ∀ (j : Fin C.gates.length) (w : ℕ),
      (C.gates[j.val]).inputs.count w = if w ∈ (C.gates[j.val]).inputs then 1 else 0 := by
    intro j w
    obtain ⟨p, q, hpq, _, _, hne⟩ := hgate_shape j.val j.isLt
    rw [hpq]
    by_cases hwp : w = p
    · subst hwp; simp [hne]
    · by_cases hwq : w = q
      · subst hwq; simp [hwp, Ne.symm hwp]
      · simp [hwp, Ne.symm hwp, hwq, Ne.symm hwq]
  have houtdeg_card : ∀ w : ℕ, outdeg w = (Finset.univ.filter (fun j : Fin C.gates.length => w ∈ (C.gates[j.val]).inputs)).card := by
    intro w; simp only [outdeg, hcount_mem, Finset.sum_boole, Nat.cast_id]
  have hinput_used : ∀ v : Fin m, 1 ≤ outdeg v.val := by
    intro v
    by_contra h0
    have hzero : outdeg v.val = 0 := by omega
    rw [houtdeg_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hzero
    have hno_read : ∀ j : Fin C.gates.length, v.val ∉ (C.gates[j.val]).inputs := fun j hj =>
      hzero j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    obtain ⟨u, _, _, _, _, _, hvu, _, _, _, _, _⟩ := G0_deg_ge_three hn hrep v
    have hvu_ne : v ≠ u := G.ne_of_adj hvu
    let x : Fin m → Bool := single u
    let x' : Fin m → Bool := Function.update x v true
    have hind : ∀ w : ℕ, w ≠ v.val → (C.wires (List.ofFn x)).getD w false = (C.wires (List.ofFn x')).getD w false := by
      intro w
      induction w using Nat.strong_induction_on with
      | ind w ihw =>
        intro hwv
        by_cases hw1 : w < m
        · rw [wires_input C x w hw1, wires_input C x' w hw1]
          have hne : (⟨w, hw1⟩ : Fin m) ≠ v := fun h => hwv (congrArg Fin.val h)
          exact (Function.update_of_ne hne true x).symm
        · by_cases hw2 : m + C.gates.length ≤ w
          · rw [wires_oob C x w hw2, wires_oob C x' w hw2]
          · have hjlt : w - m < C.gates.length := by omega
            set j := w - m
            have hwj : w = m + j := by omega
            have hg : C.gates[j]? = some (C.gates[j]'hjlt) := List.getElem?_eq_getElem hjlt
            rw [hwj, wires_gate_ofFn C x j _ hg, wires_gate_ofFn C x' j _ hg]
            congr 1; apply List.map_congr_left; intro k hk
            have hkv : k ≠ v.val := fun h => hno_read ⟨j, hjlt⟩ (h ▸ hk)
            by_cases hklt : k < m + j
            · simp only [hklt, ↓reduceIte]; exact ihw k (by omega) hkv
            · simp only [hklt, ↓reduceIte]
    have heq := hind C.output (by omega)
    change C.eval (List.ofFn x) = C.eval (List.ofFn x') at heq
    have hf1 : C.eval (List.ofFn x) = false := G0_single_false hmono hrep u
    have hf2 : C.eval (List.ofFn x') = true :=
      hfun.2 _ ⟨v, u, hvu, by simp [x'], by simp [x', x, single, hvu_ne.symm]⟩
    rw [hf1, hf2] at heq; exact absurd heq (by decide)
  have houtdeg_ge1 : ∀ w < m + s - 1, 1 ≤ outdeg w := by
    intro w hw
    by_cases hwm : w < m
    · exact hinput_used ⟨w, hwm⟩
    · have hj : w - m < s := by omega
      have hwj : w = m + (w - m) := by omega
      obtain ⟨j', hj'm⟩ := hgate_used (w - m) hj (by omega)
      rw [houtdeg_card]
      exact Finset.card_pos.mpr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ j', hwj ▸ hj'm⟩⟩
  have houtdeg_sum : ∑ w ∈ Finset.range (m + s - 1), outdeg w = 2 * s := by
    have hswap : ∑ w ∈ Finset.range (m + s - 1), outdeg w =
        ∑ j : Fin C.gates.length, ∑ w ∈ Finset.range (m + s - 1), (C.gates[j.val]).inputs.count w :=
      Finset.sum_comm
    rw [hswap]
    have heach : ∀ j : Fin C.gates.length, ∑ w ∈ Finset.range (m + s - 1), (C.gates[j.val]).inputs.count w = 2 := by
      intro j
      obtain ⟨p, q, hpq, hp, hq, hne⟩ := hgate_shape j.val j.isLt
      have hj_s : j.val < s := by have := j.isLt; omega
      have hp_mem : p ∈ Finset.range (m + s - 1) := Finset.mem_range.mpr (by omega)
      have hq_mem : q ∈ Finset.range (m + s - 1) := Finset.mem_range.mpr (by omega)
      have hsub : ({p, q} : Finset ℕ) ⊆ Finset.range (m + s - 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne, hpq]; simp [hne, Ne.symm hne]
      · intro w _ hw; rw [hpq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        simp [Ne.symm hw.1, Ne.symm hw.2]
    simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hsurplus_sum : (∑ w ∈ Finset.range (m + s - 1), (outdeg w - 1)) + m = s + 1 := by
    have hadd : ∑ w ∈ Finset.range (m + s - 1), (outdeg w - 1) + ∑ _w ∈ Finset.range (m + s - 1), 1 =
        ∑ w ∈ Finset.range (m + s - 1), outdeg w := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro w hw
      have := houtdeg_ge1 w (Finset.mem_range.mp hw); omega
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, houtdeg_sum] at hadd
    omega
  have hnext_uniq : ∀ w < m + s - 1, outdeg w = 1 →
      ∃! j : Fin C.gates.length, w ∈ (C.gates[j.val]).inputs := by
    intro w _ h1
    rw [houtdeg_card, Finset.card_eq_one] at h1
    obtain ⟨j, hj⟩ := h1
    have hjmem : j ∈ Finset.univ.filter (fun j : Fin C.gates.length => w ∈ (C.gates[j.val]).inputs) :=
      hj ▸ Finset.mem_singleton_self j
    refine ⟨j, (Finset.mem_filter.mp hjmem).2, ?_⟩
    intro j' hj'
    have hj'mem : j' ∈ ({j} : Finset (Fin C.gates.length)) :=
      hj ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'⟩
    exact Finset.mem_singleton.mp hj'mem
  let nextOf : ℕ → ℕ := fun w =>
    if h : w < m + s - 1 ∧ outdeg w = 1 then (hnext_uniq w h.1 h.2).choose.val else 0
  have hnextOf_spec : ∀ w, w < m + s - 1 → outdeg w = 1 →
      ∃ hlt : nextOf w < C.gates.length, w ∈ (C.gates[nextOf w]'hlt).inputs ∧
        ∀ j : Fin C.gates.length, w ∈ (C.gates[j.val]).inputs → j.val = nextOf w := by
    intro w hw h1
    have hdef : nextOf w = (hnext_uniq w hw h1).choose.val := by simp [nextOf, hw, h1]
    have hsp := (hnext_uniq w hw h1).choose_spec
    refine ⟨by rw [hdef]; exact (hnext_uniq w hw h1).choose.isLt, ?_, ?_⟩
    · simpa [hdef] using hsp.1
    · intro j hj; rw [hdef]; exact congrArg Fin.val (hsp.2 j hj)
  have hnextOf_gt : ∀ w, w < m + s - 1 → outdeg w = 1 → w < m + nextOf w := by
    intro w hw h1
    obtain ⟨hlt, hmem, _⟩ := hnextOf_spec w hw h1
    obtain ⟨p, q, hpq, hp, hq, _⟩ := hgate_shape (nextOf w) hlt
    rw [hpq] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> assumption
  let orEnd : ℕ → ℕ := orEndAux m s C outdeg nextOf hnextOf_gt
  let orChain : ℕ → Finset ℕ := orChainAux m s C outdeg nextOf hnextOf_gt
  have horEnd_ge : ∀ w, w ≤ orEnd w := by
    intro w
    induction hrem : m + s - w using Nat.strong_induction_on generalizing w with
    | ind rem ihr =>
      dsimp only [orEnd]; rw [orEndAux]
      split_ifs with h hlt
      · cases hop : (C.gates[nextOf w]'hlt).op with
        | or =>
          have hgt := hnextOf_gt w h.1 h.2
          have hrec := ihr (m + s - (m + nextOf w)) (by omega) (m + nextOf w) rfl
          change w ≤ orEnd (m + nextOf w); omega
        | and => exact le_refl w
        | not => exact le_refl w
        | mod _ => exact le_refl w
        | maj => exact le_refl w
      · exact le_refl w
      · exact le_refl w
  have horEnd_lt : ∀ w, w < m + s → orEnd w < m + s := by
    intro w hw
    induction hrem : m + s - w using Nat.strong_induction_on generalizing w with
    | ind rem ihr =>
      dsimp only [orEnd]; rw [orEndAux]
      split_ifs with h hlt
      · cases hop : (C.gates[nextOf w]'hlt).op with
        | or =>
          have hgt := hnextOf_gt w h.1 h.2
          have hms : nextOf w < s := by omega
          exact ihr (m + s - (m + nextOf w)) (by omega) (m + nextOf w) (by omega) rfl
        | and => exact hw
        | not => exact hw
        | mod _ => exact hw
        | maj => exact hw
      · exact hw
      · exact hw
  have horEnd_true : ∀ (w : ℕ) (x : Fin m → Bool), w < m + s → (C.wires (List.ofFn x)).getD w false = true →
      (C.wires (List.ofFn x)).getD (orEnd w) false = true := by
    intro w x hw hwt
    induction hrem : m + s - w using Nat.strong_induction_on generalizing w with
    | ind rem ihr =>
      dsimp only [orEnd]; rw [orEndAux]
      split_ifs with h hlt
      · cases hop : (C.gates[nextOf w]'hlt).op with
        | or =>
          have hgt := hnextOf_gt w h.1 h.2
          have hms : nextOf w < s := by omega
          obtain ⟨_, hmem, _⟩ := hnextOf_spec w h.1 h.2
          have hg : C.gates[nextOf w]? = some (C.gates[nextOf w]'hlt) := List.getElem?_eq_getElem hlt
          have hnext_t : (C.wires (List.ofFn x)).getD (m + nextOf w) false = true := by
            rw [wires_gate_ofFn C x (nextOf w) _ hg, hop]
            change ((C.gates[nextOf w]'hlt).inputs.map fun i => if i < m + nextOf w then (C.wires (List.ofFn x)).getD i false else false).any id = true
            rw [List.any_eq_true]
            exact ⟨_, List.mem_map_of_mem hmem, by simp only [id_eq, hgt, ↓reduceIte, hwt]⟩
          exact ihr (m + s - (m + nextOf w)) (by omega) (m + nextOf w) (by omega) hnext_t rfl
        | and => exact hwt
        | not => exact hwt
        | mod _ => exact hwt
        | maj => exact hwt
      · exact hwt
      · exact hwt
  have horEnd_stop : ∀ w, w < m + s - 1 →
      (orEnd w = m + s - 1) ∨
      (orEnd w < m + s - 1 ∧ 2 ≤ outdeg (orEnd w)) ∨
      (orEnd w < m + s - 1 ∧ outdeg (orEnd w) = 1 ∧
        ∃ hlt : nextOf (orEnd w) < C.gates.length, (C.gates[nextOf (orEnd w)]'hlt).op = GateOp.and) := by
    intro w hw
    induction hrem : m + s - w using Nat.strong_induction_on generalizing w with
    | ind rem ihr =>
      dsimp only [orEnd]; rw [orEndAux]
      by_cases h1 : w < m + s - 1 ∧ outdeg w = 1
      · obtain ⟨hlt, _, _⟩ := hnextOf_spec w h1.1 h1.2
        simp only [h1, ↓reduceDIte, hlt]
        have hgop : (C.gates[nextOf w]'hlt).op = GateOp.and ∨ (C.gates[nextOf w]'hlt).op = GateOp.or := by
          simpa using (hmono _ (List.getElem_mem hlt)).1
        rcases hgop with hand | hor
        · simp only [hand]; exact Or.inr (Or.inr ⟨hw, h1.2, hlt, hand⟩)
        · simp only [hor]
          have hgt := hnextOf_gt w h1.1 h1.2
          have hms : nextOf w < s := by omega
          by_cases hlast : m + nextOf w = m + s - 1
          · left; rw [hlast, orEndAux]; simp
          · exact ihr (m + s - (m + nextOf w)) (by omega) (m + nextOf w) (by omega) rfl
      · simp only [h1, ↓reduceDIte]
        have hge1 := houtdeg_ge1 w hw
        have hne1 : outdeg w ≠ 1 := fun h => h1 ⟨hw, h⟩
        exact Or.inr (Or.inl ⟨hw, by omega⟩)
  have horChain_props : ∀ w, w < m + s →
      (w ∉ orChain w → w = orEnd w) ∧
      (∀ u ∈ orChain w, u < orEnd w ∧ u < m + s - 1 ∧ outdeg u = 1 ∧
        (m + nextOf u ∈ orChain w ∨ m + nextOf u = orEnd w)) := by
    intro w hw
    induction hrem : m + s - w using Nat.strong_induction_on generalizing w with
    | ind rem ihr =>
      dsimp only [orChain, orEnd]; rw [orChainAux, orEndAux]
      split_ifs with h hlt
      · cases hop : (C.gates[nextOf w]'hlt).op with
        | or =>
          have hgt := hnextOf_gt w h.1 h.2
          have hms : nextOf w < s := by omega
          obtain ⟨hrec1, hrec2⟩ := ihr (m + s - (m + nextOf w)) (by omega) (m + nextOf w) (by omega) rfl
          refine ⟨fun hnot => absurd (Finset.mem_insert_self w _) hnot, ?_⟩
          intro u hu
          rcases Finset.mem_insert.mp hu with huw | hu'
          · subst huw
            have hge := horEnd_ge (m + nextOf u)
            refine ⟨by change u < orEnd (m + nextOf u); omega, h.1, h.2, ?_⟩
            by_cases hmem : m + nextOf u ∈ orChain (m + nextOf u)
            · exact Or.inl (Finset.mem_insert_of_mem hmem)
            · exact Or.inr (hrec1 hmem)
          · obtain ⟨h1, h2, h3, h4⟩ := hrec2 u hu'
            exact ⟨h1, h2, h3, h4.imp Finset.mem_insert_of_mem id⟩
        | and => simp
        | not => simp
        | mod _ => simp
        | maj => simp
      · simp
      · simp
  have horChain_op : ∀ w0, w0 < m + s → ∀ u ∈ orChain w0,
      ∃ hlt' : nextOf u < C.gates.length, (C.gates[nextOf u]'hlt').op = GateOp.or := by
    intro w0 hw0
    induction hrem : m + s - w0 using Nat.strong_induction_on generalizing w0 with
    | ind rem ihr =>
      intro u hu
      dsimp only [orChain] at hu; rw [orChainAux] at hu
      split_ifs at hu with h' hlt'
      · cases hop' : (C.gates[nextOf w0]'hlt').op with
        | or =>
          rw [hop'] at hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact ⟨hlt', hop'⟩
          · have hgt := hnextOf_gt w0 h'.1 h'.2
            have hms : nextOf w0 < s := by omega
            exact ihr (m + s - (m + nextOf w0)) (by omega) (m + nextOf w0) (by omega) rfl u hu'
        | and => rw [hop'] at hu; simp at hu
        | not => rw [hop'] at hu; simp at hu
        | mod _ => rw [hop'] at hu; simp at hu
        | maj => rw [hop'] at hu; simp at hu
      · simp at hu
      · simp at hu
  have horChain_self_or : ∀ w, w < m + s → w ∈ orChain w ∨ w = orEnd w := fun w hw =>
    if h : w ∈ orChain w then Or.inl h else Or.inr ((horChain_props w hw).1 h)
  have horEnd_sole_exit : ∀ (v : Fin m) (x y : Fin m → Bool),
      (∀ t : Fin m, t ≠ v → x t = y t) →
      (C.wires (List.ofFn x)).getD (orEnd v.val) false = (C.wires (List.ofFn y)).getD (orEnd v.val) false →
      ∀ u : ℕ, u < m + s → u ∉ orChain v.val →
        (C.wires (List.ofFn x)).getD u false = (C.wires (List.ofFn y)).getD u false := by
    intro v x y hxy hseq u hu
    induction u using Nat.strong_induction_on with
    | ind u ihu =>
      intro hunot
      by_cases hueq : u = orEnd v.val
      · rw [hueq]; exact hseq
      · by_cases hu1 : u < m
        · rw [wires_input C x u hu1, wires_input C y u hu1]
          have hne : (⟨u, hu1⟩ : Fin m) ≠ v := by
            intro h; have huv : u = v.val := congrArg Fin.val h; subst huv
            rcases horChain_self_or v.val (by omega) with hm | he
            · exact hunot hm
            · exact hueq he
          exact hxy ⟨u, hu1⟩ hne
        · have hjlt : u - m < C.gates.length := by omega
          set j := u - m
          have huj : u = m + j := by omega
          have hg : C.gates[j]? = some (C.gates[j]'hjlt) := List.getElem?_eq_getElem hjlt
          rw [huj, wires_gate_ofFn C x j _ hg, wires_gate_ofFn C y j _ hg]
          congr 1; apply List.map_congr_left; intro k hk
          by_cases hklt : k < m + j
          · simp only [hklt, ↓reduceIte]
            apply ihu k (by omega) (by omega)
            intro hkch
            obtain ⟨_, hklt1, hk1, hknxt⟩ := (horChain_props v.val (by omega)).2 k hkch
            obtain ⟨_, _, huniq⟩ := hnextOf_spec k hklt1 hk1
            have hjeq : j = nextOf k := huniq ⟨j, hjlt⟩ hk
            rw [hjeq] at huj
            rcases hknxt with h1 | h2
            · exact hunot (huj ▸ h1)
            · exact hueq (huj ▸ h2)
          · simp only [hklt, ↓reduceIte]
  have hs_ne_out : ∀ v : Fin m, orEnd v.val < m + s - 1 := by
    intro v
    have hlt := horEnd_lt v.val (by omega)
    by_contra hge
    have heq : orEnd v.val = C.output := by omega
    have h1 : (C.wires (List.ofFn (single v))).getD (orEnd v.val) false = true := by
      apply horEnd_true v.val _ (by omega)
      rw [wires_input C _ v.val v.isLt]; simp [single]
    rw [heq] at h1
    change C.eval (List.ofFn (single v)) = true at h1
    rw [G0_single_false hmono hrep v] at h1; cases h1
  have hdom : ∀ v q : Fin m, (C.wires (List.ofFn (single q))).getD (orEnd v.val) false = true →
      v = q ∨ (¬ G.Adj v q ∧ ∀ u : Fin m, G.Adj v u → G.Adj q u) := by
    intro v q htrue
    by_cases hvq : v = q
    · exact Or.inl hvq
    · right
      have hout_not_ch : C.output ∉ orChain v.val := fun hm => by
        have := (horChain_props v.val (by omega)).2 C.output hm; omega
      have hna : ¬ G.Adj v q := by
        intro hadj
        let x : Fin m → Bool := single q
        let y : Fin m → Bool := Function.update x v true
        have hy_true : (C.wires (List.ofFn y)).getD (orEnd v.val) false = true := by
          apply horEnd_true v.val y (by omega)
          rw [wires_input C y v.val v.isLt]
          have : (⟨v.val, v.isLt⟩ : Fin m) = v := Fin.ext rfl
          rw [this]; simp [y]
        have heq := horEnd_sole_exit v x y (fun t ht => (Function.update_of_ne ht true x).symm)
          (htrue.trans hy_true.symm) C.output (by omega) hout_not_ch
        change C.eval (List.ofFn x) = C.eval (List.ofFn y) at heq
        have hf0 : C.eval (List.ofFn x) = false := G0_single_false hmono hrep q
        have hf1 : C.eval (List.ofFn y) = true :=
          hfun.2 _ ⟨v, q, hadj, by simp [y], by simp [y, x, single, Ne.symm hvq]⟩
        rw [hf0, hf1] at heq; cases heq
      refine ⟨hna, ?_⟩
      intro u hvu
      by_contra hnq
      have huv : u ≠ v := (G.ne_of_adj hvu).symm
      let x : Fin m → Bool := pairFn q u
      let y : Fin m → Bool := Function.update x v true
      have hx_true : (C.wires (List.ofFn x)).getD (orEnd v.val) false = true :=
        wires_mono C hmono (single q) x (fun t ht => by simp only [single, decide_eq_true_eq] at ht; simp [x, pairFn, ht]) (orEnd v.val) htrue
      have hy_true : (C.wires (List.ofFn y)).getD (orEnd v.val) false = true := by
        apply horEnd_true v.val y (by omega)
        rw [wires_input C y v.val v.isLt]
        have : (⟨v.val, v.isLt⟩ : Fin m) = v := Fin.ext rfl
        rw [this]; simp [y]
      have heq := horEnd_sole_exit v x y (fun t ht => (Function.update_of_ne ht true x).symm)
        (hx_true.trans hy_true.symm) C.output (by omega) hout_not_ch
      change C.eval (List.ofFn x) = C.eval (List.ofFn y) at heq
      have hf0 : C.eval (List.ofFn x) = false := by
        cases h : C.eval (List.ofFn x) with
        | false => rfl
        | true =>
          obtain ⟨a, b, hab, ha, hb⟩ := hfun.1 x (tinyTwo q u) h
          simp only [x, pairFn, decide_eq_true_eq] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd hab (G.loopless.irrefl _)
          · exact absurd hab hnq
          · exact absurd hab.symm hnq
          · exact absurd hab (G.loopless.irrefl _)
      have hf1 : C.eval (List.ofFn y) = true :=
        hfun.2 _ ⟨v, u, hvu, by simp [y], by simp [y, x, pairFn, huv]⟩
      rw [hf0, hf1] at heq; cases heq
  have hval_orEnd_adj : ∀ v q : Fin m, G.Adj v q →
      (C.wires (List.ofFn (single q))).getD (orEnd v.val) false = false := by
    intro v q hadj
    cases h : (C.wires (List.ofFn (single q))).getD (orEnd v.val) false
    · rfl
    · rcases hdom v q h with rfl | ⟨hna, _⟩
      · exact absurd hadj (G.loopless.irrefl _)
      · exact absurd hadj hna
  have hval_orEnd_same_side : ∀ v q : Fin m, v ≠ q → (v.val < n ↔ q.val < n) →
      (C.wires (List.ofFn (single q))).getD (orEnd v.val) false = false := by
    intro v q hne hside
    cases h : (C.wires (List.ofFn (single q))).getD (orEnd v.val) false
    · rfl
    · rcases hdom v q h with rfl | ⟨_, hsub⟩
      · exact absurd rfl hne
      · obtain ⟨z, hvz, hnqz⟩ := same_side_sep hn hrep v q hne hside
        exact absurd (hsub z hvz) hnqz
  set Tbranch : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => 2 ≤ outdeg (orEnd v.val))
  have hand_exit : ∀ v : Fin m, v ∉ Tbranch →
      outdeg (orEnd v.val) = 1 ∧
      ∃ hlt : nextOf (orEnd v.val) < C.gates.length, (C.gates[nextOf (orEnd v.val)]'hlt).op = GateOp.and := by
    intro v hv
    have hnot2 : ¬ 2 ≤ outdeg (orEnd v.val) := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    have hlt := hs_ne_out v
    rcases horEnd_stop v.val (by omega) with h1 | h2 | h3
    · omega
    · omega
    · exact ⟨h3.2.1, h3.2.2⟩
  have hand_sole_exit : ∀ (v : Fin m) (hv : v ∉ Tbranch) (x y : Fin m → Bool),
      (∀ t : Fin m, t ≠ v → x t = y t) →
      (C.wires (List.ofFn x)).getD (m + nextOf (orEnd v.val)) false =
      (C.wires (List.ofFn y)).getD (m + nextOf (orEnd v.val)) false →
      ∀ u : ℕ, u < m + s → u ∉ orChain v.val → u ≠ orEnd v.val →
        (C.wires (List.ofFn x)).getD u false = (C.wires (List.ofFn y)).getD u false := by
    intro v hv x y hxy haeq u hu
    obtain ⟨h1, _, _⟩ := hand_exit v hv
    have hlt_s := hs_ne_out v
    induction u using Nat.strong_induction_on with
    | ind u ihu =>
      intro hunot hune
      by_cases hueq : u = m + nextOf (orEnd v.val)
      · rw [hueq]; exact haeq
      · by_cases hu1 : u < m
        · rw [wires_input C x u hu1, wires_input C y u hu1]
          have hne : (⟨u, hu1⟩ : Fin m) ≠ v := by
            intro h; have huv : u = v.val := congrArg Fin.val h; subst huv
            rcases horChain_self_or v.val (by omega) with hm | he
            · exact hunot hm
            · exact hune he
          exact hxy ⟨u, hu1⟩ hne
        · have hjlt : u - m < C.gates.length := by omega
          set j := u - m
          have huj : u = m + j := by omega
          have hg : C.gates[j]? = some (C.gates[j]'hjlt) := List.getElem?_eq_getElem hjlt
          rw [huj, wires_gate_ofFn C x j _ hg, wires_gate_ofFn C y j _ hg]
          congr 1; apply List.map_congr_left; intro k hk
          by_cases hklt : k < m + j
          · simp only [hklt, ↓reduceIte]
            apply ihu k (by omega) (by omega)
            · intro hkch
              obtain ⟨_, hklt1, hk1, hknxt⟩ := (horChain_props v.val (by omega)).2 k hkch
              obtain ⟨_, _, huniq⟩ := hnextOf_spec k hklt1 hk1
              have hjeq : j = nextOf k := huniq ⟨j, hjlt⟩ hk
              rw [hjeq] at huj
              rcases hknxt with h1' | h2'
              · exact hunot (huj ▸ h1')
              · exact hune (huj ▸ h2')
            · intro hks; subst hks
              obtain ⟨_, _, huniq⟩ := hnextOf_spec (orEnd v.val) hlt_s h1
              have hjeq : j = nextOf (orEnd v.val) := huniq ⟨j, hjlt⟩ hk
              exact hueq (by rw [huj, hjeq])
          · simp only [hklt, ↓reduceIte]
  have hother_input_and : ∀ (v : Fin m) (hv : v ∉ Tbranch),
      let j := nextOf (orEnd v.val)
      ∃ (hlt : j < C.gates.length) (z : ℕ),
        ((C.gates[j]'hlt).inputs = [orEnd v.val, z] ∨ (C.gates[j]'hlt).inputs = [z, orEnd v.val]) ∧
        z < m + j ∧ z ≠ orEnd v.val ∧ z ∉ orChain v.val := by
    intro v hv
    obtain ⟨h1, hlt, hand⟩ := hand_exit v hv
    obtain ⟨_, hmem, _⟩ := hnextOf_spec (orEnd v.val) (hs_ne_out v) h1
    obtain ⟨p, q, hpq, hp, hq, hne⟩ := hgate_shape (nextOf (orEnd v.val)) hlt
    rw [hpq] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hnot_ch : ∀ z, z ∈ (C.gates[nextOf (orEnd v.val)]'hlt).inputs → z ∉ orChain v.val := by
      intro z hz hch
      obtain ⟨_, zlt1, z1, _⟩ := (horChain_props v.val (by omega)).2 z hch
      obtain ⟨_, _, huniq⟩ := hnextOf_spec z zlt1 z1
      have hjeq : nextOf (orEnd v.val) = nextOf z := huniq ⟨nextOf (orEnd v.val), hlt⟩ hz
      obtain ⟨hlt', hor'⟩ := horChain_op v.val (by omega) z hch
      have hbad : (C.gates[nextOf (orEnd v.val)]'hlt).op = GateOp.or := by simpa [hjeq] using hor'
      rw [hand] at hbad; cases hbad
    rcases hmem with rfl | rfl
    · exact ⟨hlt, q, Or.inl hpq, hq, hne.symm, hnot_ch q (by rw [hpq]; simp)⟩
    · exact ⟨hlt, p, Or.inr hpq, hp, hne, hnot_ch p (by rw [hpq]; simp)⟩
  have hand_z_true : ∀ (v : Fin m) (hv : v ∉ Tbranch) (u : Fin m), G.Adj v u →
      ∀ (hlt : nextOf (orEnd v.val) < C.gates.length) (z : ℕ),
        ((C.gates[nextOf (orEnd v.val)]'hlt).inputs = [orEnd v.val, z] ∨
         (C.gates[nextOf (orEnd v.val)]'hlt).inputs = [z, orEnd v.val]) →
        z < m + nextOf (orEnd v.val) → z ≠ orEnd v.val → z ∉ orChain v.val →
        (C.wires (List.ofFn (single u))).getD z false = true := by
    intro v hv u hvu hlt z hord hzlt hzne hzch
    obtain ⟨h1, _, hand⟩ := hand_exit v hv
    have hvu_ne : v ≠ u := G.ne_of_adj hvu
    let x : Fin m → Bool := single u
    let y : Fin m → Bool := Function.update x v true
    have hzeq : (C.wires (List.ofFn x)).getD z false = (C.wires (List.ofFn y)).getD z false := by
      have hrec : ∀ w < m + nextOf (orEnd v.val), w ∉ orChain v.val → w ≠ orEnd v.val →
          (C.wires (List.ofFn x)).getD w false = (C.wires (List.ofFn y)).getD w false := by
        intro w
        induction w using Nat.strong_induction_on with
        | ind w ihw =>
          intro hwlt hwch hwne
          by_cases hw1 : w < m
          · rw [wires_input C x w hw1, wires_input C y w hw1]
            have hne : (⟨w, hw1⟩ : Fin m) ≠ v := by
              intro h; have hwv : w = v.val := congrArg Fin.val h; subst hwv
              rcases horChain_self_or v.val (by omega) with hm | he
              · exact hwch hm
              · exact hwne he
            exact (Function.update_of_ne hne true x).symm
          · have hjlt : w - m < C.gates.length := by omega
            set j := w - m
            have hwj : w = m + j := by omega
            have hg : C.gates[j]? = some (C.gates[j]'hjlt) := List.getElem?_eq_getElem hjlt
            rw [hwj, wires_gate_ofFn C x j _ hg, wires_gate_ofFn C y j _ hg]
            congr 1; apply List.map_congr_left; intro k hk
            by_cases hklt : k < m + j
            · simp only [hklt, ↓reduceIte]
              apply ihw k (by omega) (by omega)
              · intro hkch
                obtain ⟨_, hklt1, hk1, hknxt⟩ := (horChain_props v.val (by omega)).2 k hkch
                obtain ⟨_, _, huniq⟩ := hnextOf_spec k hklt1 hk1
                have hjeq : j = nextOf k := huniq ⟨j, hjlt⟩ hk
                rw [hjeq] at hwj
                rcases hknxt with h1' | h2'
                · exact hwch (hwj ▸ h1')
                · exact hwne (hwj ▸ h2')
              · intro hks; subst hks
                obtain ⟨_, _, huniq⟩ := hnextOf_spec (orEnd v.val) (hs_ne_out v) h1
                have hjeq : j = nextOf (orEnd v.val) := huniq ⟨j, hjlt⟩ hk
                omega
            · simp only [hklt, ↓reduceIte]
      exact hrec z hzlt hzch hzne
    by_contra hzf
    have hz0 : (C.wires (List.ofFn x)).getD z false = false := by
      cases h : (C.wires (List.ofFn x)).getD z false
      · rfl
      · exact absurd h hzf
    have hz0' : (C.wires (List.ofFn y)).getD z false = false := hzeq.symm.trans hz0
    have hg : C.gates[nextOf (orEnd v.val)]? = some (C.gates[nextOf (orEnd v.val)]'hlt) := List.getElem?_eq_getElem hlt
    have ha0 : (C.wires (List.ofFn x)).getD (m + nextOf (orEnd v.val)) false = false := by
      rw [wires_gate_ofFn C x _ _ hg, hand]
      rcases hord with h | h <;> rw [h] <;> simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, hzlt, ↓reduceIte, hz0, Bool.false_and, Bool.and_false]
    have ha0' : (C.wires (List.ofFn y)).getD (m + nextOf (orEnd v.val)) false = false := by
      rw [wires_gate_ofFn C y _ _ hg, hand]
      rcases hord with h | h <;> rw [h] <;> simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, hzlt, ↓reduceIte, hz0', Bool.false_and, Bool.and_false]
    have hout_ch : C.output ∉ orChain v.val := fun hm => by
      have := (horChain_props v.val (by omega)).2 C.output hm; omega
    have hout_ne : C.output ≠ orEnd v.val := by have := hs_ne_out v; omega
    have heval := hand_sole_exit v hv x y (fun t ht => (Function.update_of_ne ht true x).symm)
      (ha0.trans ha0'.symm) C.output (by omega) hout_ch hout_ne
    change C.eval (List.ofFn x) = C.eval (List.ofFn y) at heval
    have hf0 : C.eval (List.ofFn x) = false := G0_single_false hmono hrep u
    have hf1 : C.eval (List.ofFn y) = true :=
      hfun.2 _ ⟨v, u, hvu, by simp [y], by simp [y, x, single, hvu_ne.symm]⟩
    rw [hf0, hf1] at heval; cases heval
  have hI_indep : ∀ v, v ∉ Tbranch → ∀ w, w ∉ Tbranch → ¬ G.Adj v w := by
    intro v hv w hw hvw
    have hstep_le : ∀ (a b : Fin m) (ha : a ∉ Tbranch) (hb : b ∉ Tbranch),
        G.Adj a b → nextOf (orEnd a.val) ≤ nextOf (orEnd b.val) → False := by
      intro a b ha hb hab hle
      obtain ⟨hlta, za, horda, hzalt, hzane, hzach⟩ := hother_input_and a ha
      obtain ⟨h1a, _, handa⟩ := hand_exit a ha
      obtain ⟨h1b, hltb, _⟩ := hand_exit b hb
      by_cases heq_gate : nextOf (orEnd a.val) = nextOf (orEnd b.val)
      · obtain ⟨_, hmemb, _⟩ := hnextOf_spec (orEnd b.val) (hs_ne_out b) h1b
        have hmemb' : orEnd b.val ∈ (C.gates[nextOf (orEnd a.val)]'hlta).inputs := by
          simpa only [heq_gate] using hmemb
        have hor_ne : orEnd a.val ≠ orEnd b.val := by
          intro e
          have ht : (C.wires (List.ofFn (single b))).getD (orEnd b.val) false = true := by
            apply horEnd_true b.val _ (by omega); rw [wires_input C _ b.val b.isLt]; simp [single]
          rw [← e, hval_orEnd_adj a b hab] at ht; cases ht
        have hza_eq : za = orEnd b.val := by
          rcases horda with h | h <;> rw [h] at hmemb' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemb'
          · rcases hmemb' with h' | h'
            · exact absurd h'.symm hor_ne
            · exact h'.symm
          · rcases hmemb' with h' | h'
            · exact h'.symm
            · exact absurd h'.symm hor_ne
        obtain ⟨u, hau, hub⟩ := exists_adj_sep_witness hn hrep a b
        have hzt := hand_z_true a ha u hau hlta za horda hzalt hzane hzach
        rw [hza_eq] at hzt
        have hz0 : (C.wires (List.ofFn (single u))).getD (orEnd b.val) false = false := by
          rcases hub with hbu | ⟨hne, hside⟩
          · exact hval_orEnd_adj b u hbu
          · exact hval_orEnd_same_side b u hne.symm hside.symm
        rw [hz0] at hzt; cases hzt
      · have hlt_ab : nextOf (orEnd a.val) < nextOf (orEnd b.val) := by omega
        have hzt := hand_z_true a ha b hab hlta za horda hzalt hzane hzach
        have hza_not_sb : za ≠ orEnd b.val := by
          intro h; subst h
          obtain ⟨_, _, huniq⟩ := hnextOf_spec (orEnd b.val) (hs_ne_out b) h1b
          have hmemza : orEnd b.val ∈ (C.gates[nextOf (orEnd a.val)]'hlta).inputs := by
            rcases horda with h1 | h1 <;> rw [h1] <;> simp
          exact heq_gate (huniq ⟨nextOf (orEnd a.val), hlta⟩ hmemza)
        have hza_not_chb : za ∉ orChain b.val := by
          intro hch
          obtain ⟨_, zlt1, z1, _⟩ := (horChain_props b.val (by omega)).2 za hch
          obtain ⟨_, _, huniq⟩ := hnextOf_spec za zlt1 z1
          have hmemza : za ∈ (C.gates[nextOf (orEnd a.val)]'hlta).inputs := by
            rcases horda with h1 | h1 <;> rw [h1] <;> simp
          have heq : nextOf (orEnd a.val) = nextOf za := huniq ⟨nextOf (orEnd a.val), hlta⟩ hmemza
          obtain ⟨_, hor'⟩ := horChain_op b.val (by omega) za hch
          have : (C.gates[nextOf (orEnd a.val)]'hlta).op = GateOp.or := by simpa [heq] using hor'
          rw [handa] at this; cases this
        have hza_indep_b : ∀ u < m + nextOf (orEnd b.val), u ∉ orChain b.val → u ≠ orEnd b.val →
            (C.wires (List.ofFn (fun _ : Fin m => false))).getD u false =
            (C.wires (List.ofFn (single b))).getD u false := by
          intro u
          induction u using Nat.strong_induction_on with
          | ind u ihu =>
            intro hult huch hune
            by_cases hu1 : u < m
            · rw [wires_input C _ u hu1, wires_input C _ u hu1]
              have hne : (⟨u, hu1⟩ : Fin m) ≠ b := by
                intro h; have hub : u = b.val := congrArg Fin.val h; subst hub
                rcases horChain_self_or b.val (by omega) with hm | he
                · exact huch hm
                · exact hune he
              simp [single, hne]
            · have hjlt : u - m < C.gates.length := by omega
              set j := u - m
              have huj : u = m + j := by omega
              have hg : C.gates[j]? = some (C.gates[j]'hjlt) := List.getElem?_eq_getElem hjlt
              rw [huj, wires_gate_ofFn C _ j _ hg, wires_gate_ofFn C _ j _ hg]
              congr 1; apply List.map_congr_left; intro k hk
              by_cases hklt : k < m + j
              · simp only [hklt, ↓reduceIte]
                apply ihu k (by omega) (by omega)
                · intro hkch
                  obtain ⟨_, hklt1, hk1, hknxt⟩ := (horChain_props b.val (by omega)).2 k hkch
                  obtain ⟨_, _, huniq⟩ := hnextOf_spec k hklt1 hk1
                  have hjeq : j = nextOf k := huniq ⟨j, hjlt⟩ hk
                  rw [hjeq] at huj
                  rcases hknxt with h1' | h2'
                  · exact huch (huj ▸ h1')
                  · exact hune (huj ▸ h2')
                · intro hks; subst hks
                  obtain ⟨_, _, huniq⟩ := hnextOf_spec (orEnd b.val) (hs_ne_out b) h1b
                  have hjeq : j = nextOf (orEnd b.val) := huniq ⟨j, hjlt⟩ hk
                  omega
              · simp only [hklt, ↓reduceIte]
        have hza0 : (C.wires (List.ofFn (fun _ : Fin m => false))).getD za false = true :=
          (hza_indep_b za (by omega) hza_not_chb hza_not_sb).trans hzt
        have hza_all : ∀ x : Fin m → Bool, (C.wires (List.ofFn x)).getD za false = true := fun x =>
          wires_mono C hmono (fun _ => false) x (fun _ h => absurd h (by decide)) za hza0
        have ha_copy : ∀ x : Fin m → Bool, (C.wires (List.ofFn x)).getD (m + nextOf (orEnd a.val)) false =
            (C.wires (List.ofFn x)).getD (orEnd a.val) false := by
          intro x
          have hg : C.gates[nextOf (orEnd a.val)]? = some (C.gates[nextOf (orEnd a.val)]'hlta) := List.getElem?_eq_getElem hlta
          have hs_lt : orEnd a.val < m + nextOf (orEnd a.val) := hnextOf_gt _ (hs_ne_out a) h1a
          rw [wires_gate_ofFn C x _ _ hg, handa]
          rcases horda with h1 | h1 <;> rw [h1] <;> simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, hs_lt, hzalt, ↓reduceIte, hza_all x, Bool.true_and, Bool.and_true]
        have hja_s : nextOf (orEnd a.val) < s := by omega
        exact (hno_const_or_copy (nextOf (orEnd a.val)) hja_s).2.2 (orEnd a.val) (hnextOf_gt _ (hs_ne_out a) h1a) ha_copy
    rcases le_total (nextOf (orEnd v.val)) (nextOf (orEnd w.val)) with hle | hle
    · exact hstep_le v w hv hw hvw hle
    · exact hstep_le w v hw hv hvw.symm hle
  set Simg : Finset ℕ := Tbranch.image (fun v : Fin m => orEnd v.val)
  have hSimg_sub : Simg ⊆ Finset.range (m + s - 1) := by
    intro w hw; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw; exact Finset.mem_range.mpr (hs_ne_out v)
  have hSimg_ge2 : ∀ w ∈ Simg, 2 ≤ outdeg w := by
    intro w hw; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw; exact (Finset.mem_filter.mp hv).2
  let fee : ℕ → ℕ := fun w => if w ∈ Simg then 1 else 0
  let spare : ℕ → ℕ := fun w => outdeg w - 1 - fee w
  have hparts : ∀ w : ℕ, outdeg w - 1 = fee w + spare w := by
    intro w; unfold spare fee
    by_cases h : w ∈ Simg
    · have := hSimg_ge2 w h; simp only [h, ↓reduceIte]; omega
    · simp [h]
  have hfees : ∑ w ∈ Finset.range (m + s - 1), fee w = Simg.card := by
    rw [← Finset.sum_subset hSimg_sub (fun w _ h => by simp [fee, h])]
    calc ∑ w ∈ Simg, fee w = ∑ _w ∈ Simg, 1 := Finset.sum_congr rfl (fun w h => by simp [fee, h])
      _ = Simg.card := by simp
  let extra := ∑ w ∈ Finset.range (m + s - 1), spare w
  have hsurplus : Simg.card + extra + m = s + 1 := by
    have h := hsurplus_sum
    simp only [hparts, Finset.sum_add_distrib, hfees] at h
    exact h
  let valOn : Fin m → ℕ → Bool := fun v w => val C (single v) w
  let posW : Fin m → Finset ℕ := fun v => (Finset.range (m + s)).filter (fun w => valOn v w = true)
  let bound : Fin m → Finset (Fin s) := fun v => Finset.univ.filter (fun j : Fin s =>
    m + j.val ∉ posW v ∧ ∃ i ∈ (C.gates[j.val]'(by omega)).inputs, i ∈ posW v)
  let follow : Fin m → Fin s := fun u =>
    if h : nextOf (orEnd u.val) < s then ⟨nextOf (orEnd u.val), h⟩ else ⟨0, hs_pos⟩
  have hposW_lt : ∀ v : Fin m, ∀ w ∈ posW v, w < m + s - 1 := by
    intro v w hw
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
    have hne : w ≠ m + s - 1 := by
      intro heq; subst heq
      have ht := (Finset.mem_filter.mp hw).2
      rw [← hout_last] at ht
      change C.eval (List.ofFn (single v)) = true at ht
      rw [G0_single_false hmono hrep v] at ht; cases ht
    omega
  have hposW_sub : ∀ v : Fin m, posW v ⊆ Finset.range (m + s - 1) :=
    fun v w hw => Finset.mem_range.mpr (hposW_lt v w hw)
  have hv_in_posW : ∀ v : Fin m, v.val ∈ posW v := by
    intro v; rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    change (C.wires (List.ofFn (single v))).getD v.val false = true
    rw [wires_input C _ v.val v.isLt]; simp [single]
  have horEnd_in_posW : ∀ v : Fin m, orEnd v.val ∈ posW v := by
    intro v; rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by have := hs_ne_out v; omega, ?_⟩
    apply horEnd_true v.val _ (by omega)
    rw [wires_input C _ v.val v.isLt]; simp [single]
  have hTv_accounting : ∀ v : Fin m,
      let Tv := posW v
      let din (w : ℕ) := (Finset.univ.filter (fun j : Fin s => m + j.val ∈ Tv ∧ w ∈ (C.gates[j.val]'(by omega)).inputs)).card
      let dout (w : ℕ) := (Finset.univ.filter (fun j : Fin s => m + j.val ∉ Tv ∧ w ∈ (C.gates[j.val]'(by omega)).inputs)).card
      (∑ w ∈ Tv, din w) + (∑ w ∈ Tv, dout w) = Tv.card + (Simg.filter (fun w => valOn v w = true)).card + ∑ w ∈ Tv, spare w ∧
      Tv.card - 1 ≤ ∑ w ∈ Tv, din w ∧
      (bound v).card ≤ ∑ w ∈ Tv, dout w ∧
      (∑ w ∈ Tv, din w = Tv.card - 1 → ∀ j : Fin s, m + j.val ∈ Tv →
        (Tv.filter (fun w => w ∈ (C.gates[j.val]'(by omega)).inputs)).card = 1) ∧
      (∑ w ∈ Tv, dout w = (bound v).card → ∀ j ∈ bound v,
        (Tv.filter (fun w => w ∈ (C.gates[j.val]'(by omega)).inputs)).card = 1) := by
    intro v
    set Tv := posW v
    let din (w : ℕ) := (Finset.univ.filter (fun j : Fin s => m + j.val ∈ Tv ∧ w ∈ (C.gates[j.val]'(by omega)).inputs)).card
    let dout (w : ℕ) := (Finset.univ.filter (fun j : Fin s => m + j.val ∉ Tv ∧ w ∈ (C.gates[j.val]'(by omega)).inputs)).card
    have hsplit : ∀ w, din w + dout w = outdeg w := by
      intro w
      rw [houtdeg_card]
      have hcard_eq : (Finset.univ.filter (fun j : Fin C.gates.length => w ∈ (C.gates[j.val]).inputs)).card =
          (Finset.univ.filter (fun j : Fin s => w ∈ (C.gates[j.val]'(by omega)).inputs)).card := by
        refine Finset.card_bij (fun j _ => ⟨j.val, by omega⟩) (fun j hj => ?_) (fun a _ b _ h => Fin.ext (show a.val = b.val from congrArg (Fin.val : Fin s → ℕ) h)) (fun j hj => ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
      rw [hcard_eq]
      have := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter (fun j : Fin s => w ∈ (C.gates[j.val]'(by omega)).inputs))
        (p := fun j : Fin s => m + j.val ∈ Tv)
      simpa only [din, dout, Finset.filter_filter, and_comm] using this
    have hsum_out : ∑ w ∈ Tv, outdeg w = Tv.card + (Simg.filter (fun w => valOn v w = true)).card + ∑ w ∈ Tv, spare w := by
      have h1 : (∑ w ∈ Tv, (outdeg w - 1)) + Tv.card = ∑ w ∈ Tv, outdeg w := by
        calc (∑ w ∈ Tv, (outdeg w - 1)) + Tv.card = (∑ w ∈ Tv, (outdeg w - 1)) + ∑ _w ∈ Tv, 1 := by simp
          _ = ∑ w ∈ Tv, outdeg w := by
            rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro w hw
            have := houtdeg_ge1 w (hposW_lt v w hw); omega
      have hfee_eq : ∑ w ∈ Tv, fee w = (Simg.filter (fun w => valOn v w = true)).card := by
        have : Tv.filter (fun w => w ∈ Simg) = Simg.filter (fun w => valOn v w = true) := by
          ext w; simp only [Tv, posW, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨⟨_, hwt⟩, hws⟩; exact ⟨hws, hwt⟩
          · rintro ⟨hws, hwt⟩; have := Finset.mem_range.mp (hSimg_sub hws); exact ⟨⟨by omega, hwt⟩, hws⟩
        simp only [fee, Finset.sum_boole, Nat.cast_id, this]
      simp only [hparts, Finset.sum_add_distrib, hfee_eq] at h1
      omega
    have hdin_swap : ∑ w ∈ Tv, din w =
        ∑ j ∈ Finset.univ.filter (fun j : Fin s => m + j.val ∈ Tv),
          (Tv.filter (fun w => w ∈ (C.gates[j.val]'(by omega)).inputs)).card := by
      trans ∑ j : Fin s, ∑ w ∈ Tv, if m + j.val ∈ Tv ∧ w ∈ (C.gates[j.val]'(by omega)).inputs then 1 else 0
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w _; simp [din, Finset.sum_boole]
      · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun j : Fin s => m + j.val ∈ Tv)))]
        · apply Finset.sum_congr rfl; intro j hj
          have hjTv : m + j.val ∈ Tv := (Finset.mem_filter.mp hj).2
          simp [hjTv, Finset.sum_boole]
        · intro j _ hjnot
          have hjTv : m + j.val ∉ Tv := fun h => hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          simp [hjTv]
    have hdin_ge1 : ∀ j ∈ Finset.univ.filter (fun j : Fin s => m + j.val ∈ Tv),
        1 ≤ (Tv.filter (fun w => w ∈ (C.gates[j.val]'(by omega)).inputs)).card := by
      intro j hj
      have hjTv : m + j.val ∈ Tv := (Finset.mem_filter.mp hj).2
      have hjt : (C.wires (List.ofFn (single v))).getD (m + j.val) false = true := (Finset.mem_filter.mp hjTv).2
      have hjlen : j.val < C.gates.length := by omega
      have hg : C.gates[j.val]? = some (C.gates[j.val]'hjlen) := List.getElem?_eq_getElem hjlen
      obtain ⟨p, q, hpq, hp, hq, _⟩ := hgate_shape j.val hjlen
      have hgop : (C.gates[j.val]'hjlen).op = GateOp.and ∨ (C.gates[j.val]'hjlen).op = GateOp.or := by
        simpa using (hmono _ (List.getElem_mem hjlen)).1
      rw [wires_gate_ofFn C _ j.val _ hg, hpq] at hjt
      have hex : valOn v p = true ∨ valOn v q = true := by
        rcases hgop with hand | hor
        · rw [hand] at hjt; simp [GateOp.eval, hp, hq] at hjt; exact Or.inl hjt.1
        · rw [hor] at hjt; simp [GateOp.eval, hp, hq] at hjt; exact hjt
      rcases hex with hpt | hqt
      · exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpt⟩, by rw [hpq]; simp⟩⟩
      · exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqt⟩, by rw [hpq]; simp⟩⟩
    have hcard_j : (Finset.univ.filter (fun j : Fin s => m + j.val ∈ Tv)).card = Tv.card - 1 := by
      have hbij : (Tv.erase v.val).card = (Finset.univ.filter (fun j : Fin s => m + j.val ∈ Tv)).card := by
        refine Finset.card_bij (fun w hw => ⟨w - m, by have := hposW_lt v w (Finset.mem_of_mem_erase hw); omega⟩) ?_ ?_ ?_
        · intro w hw
          have hwTv := Finset.mem_of_mem_erase hw
          have hne_v := (Finset.mem_erase.mp hw).1
          have hge_m : m ≤ w := by
            by_contra hlt
            have hwt := (Finset.mem_filter.mp hwTv).2
            change (C.wires (List.ofFn (single v))).getD w false = true at hwt
            rw [wires_input C _ w (by omega)] at hwt
            simp only [single, decide_eq_true_eq] at hwt
            exact hne_v (congrArg Fin.val hwt)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rwa [show m + (w - m) = w by omega]
        · intro w1 hw1 w2 hw2 heq
          have hge1 : m ≤ w1 := by
            by_contra hlt
            have hwt := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw1)).2
            change (C.wires (List.ofFn (single v))).getD w1 false = true at hwt
            rw [wires_input C _ w1 (by omega)] at hwt
            simp only [single, decide_eq_true_eq] at hwt
            exact (Finset.mem_erase.mp hw1).1 (congrArg Fin.val hwt)
          have hge2 : m ≤ w2 := by
            by_contra hlt
            have hwt := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw2)).2
            change (C.wires (List.ofFn (single v))).getD w2 false = true at hwt
            rw [wires_input C _ w2 (by omega)] at hwt
            simp only [single, decide_eq_true_eq] at hwt
            exact (Finset.mem_erase.mp hw2).1 (congrArg Fin.val hwt)
          have := congrArg Fin.val heq; dsimp at this; omega
        · intro j hj
          have hjTv : m + j.val ∈ Tv := (Finset.mem_filter.mp hj).2
          refine ⟨m + j.val, Finset.mem_erase.mpr ⟨by omega, hjTv⟩, Fin.ext (by simp)⟩
      have hcard_er : (Tv.erase v.val).card + 1 = Tv.card := Finset.card_erase_add_one (hv_in_posW v)
      omega
    have hdout_swap : ∑ w ∈ Tv, dout w =
        ∑ j ∈ bound v, (Tv.filter (fun w => w ∈ (C.gates[j.val]'(by omega)).inputs)).card := by
      trans ∑ j : Fin s, ∑ w ∈ Tv, if m + j.val ∉ Tv ∧ w ∈ (C.gates[j.val]'(by omega)).inputs then 1 else 0
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w _; simp [dout, Finset.sum_boole]
      · rw [← Finset.sum_subset (Finset.subset_univ (bound v))]
        · apply Finset.sum_congr rfl; intro j hj
          simp only [bound, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hjnot : m + j.val ∉ Tv := hj.1
          simp [hjnot, Finset.sum_boole]
        · intro j _ hjnot
          simp only [bound, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists] at hjnot
          by_cases hntv : m + j.val ∉ Tv
          · apply Finset.sum_eq_zero; intro w hw
            have : w ∉ (C.gates[j.val]'(by omega)).inputs := fun hm => hjnot hntv w hm hw
            simp [hntv, this]
          · simp [hntv]
    have hdout_ge1 : ∀ j ∈ bound v,
        1 ≤ (Tv.filter (fun w => w ∈ (C.gates[j.val]'(by omega)).inputs)).card := by
      intro j hj
      simp only [bound, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨_, i, hi, hiTv⟩ := hj
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiTv, hi⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun w _ => hsplit w), hsum_out]
    · rw [hdin_swap, ← hcard_j]; simpa using Finset.sum_le_sum hdin_ge1
    · rw [hdout_swap]; simpa using Finset.sum_le_sum hdout_ge1
    · intro heq j hjTv
      rw [hdin_swap, ← hcard_j] at heq
      have hmem : j ∈ Finset.univ.filter (fun j : Fin s => m + j.val ∈ Tv) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjTv⟩
      have hle1 : (Tv.filter (fun w => w ∈ (C.gates[j.val]'(by omega)).inputs)).card ≤ 1 := by
        by_contra hgt
        have hsum_gt : (Finset.univ.filter (fun j : Fin s => m + j.val ∈ Tv)).card <
            ∑ j' ∈ Finset.univ.filter (fun j : Fin s => m + j.val ∈ Tv),
              (Tv.filter (fun w => w ∈ (C.gates[j'.val]'(by omega)).inputs)).card := by
          have h1 := Finset.sum_lt_sum (f := fun _ => 1)
            (g := fun j' : Fin s => (Tv.filter (fun w => w ∈ (C.gates[j'.val]'(by omega)).inputs)).card)
            hdin_ge1 ⟨j, hmem, by omega⟩
          simpa using h1
        omega
      have := hdin_ge1 j hmem; omega
    · intro heq j hj
      rw [hdout_swap] at heq
      have hle1 : (Tv.filter (fun w => w ∈ (C.gates[j.val]'(by omega)).inputs)).card ≤ 1 := by
        by_contra hgt
        have hsum_gt : (bound v).card <
            ∑ j' ∈ bound v, (Tv.filter (fun w => w ∈ (C.gates[j'.val]'(by omega)).inputs)).card := by
          have h1 := Finset.sum_lt_sum (f := fun _ => 1)
            (g := fun j' : Fin s => (Tv.filter (fun w => w ∈ (C.gates[j'.val]'(by omega)).inputs)).card)
            hdout_ge1 ⟨j, hj, by omega⟩
          simpa using h1
        omega
      have := hdout_ge1 j hj; omega
  have hbound_card : ∀ v ∈ Tbranch,
      (bound v).card ≤ 1 + (Simg.filter (fun w => valOn v w = true)).card + extra := by
    intro v _
    obtain ⟨htot, hdin, hdout, _, _⟩ := hTv_accounting v
    have hsp : ∑ w ∈ posW v, spare w ≤ extra := Finset.sum_le_sum_of_subset (hposW_sub v)
    have hpos : 1 ≤ (posW v).card := Finset.card_pos.mpr ⟨v.val, hv_in_posW v⟩
    omega
  have hfollow_spec : ∀ u, u ∉ Tbranch →
      ∃ hlt : nextOf (orEnd u.val) < C.gates.length,
        follow u = ⟨nextOf (orEnd u.val), by omega⟩ ∧
        (C.gates[nextOf (orEnd u.val)]'hlt).op = GateOp.and ∧
        orEnd u.val ∈ (C.gates[nextOf (orEnd u.val)]'hlt).inputs := by
    intro u hu
    obtain ⟨h1, hlt, hand⟩ := hand_exit u hu
    obtain ⟨_, hmem, _⟩ := hnextOf_spec (orEnd u.val) (hs_ne_out u) h1
    refine ⟨hlt, ?_, hand, hmem⟩
    have hlt_s : nextOf (orEnd u.val) < s := by omega
    simp [follow, hlt_s]
  have hfollow_mem : ∀ u, u ∉ Tbranch → ∀ v ∈ Tbranch, G.Adj v u → follow u ∈ bound v := by
    intro u hu v _ hvu
    obtain ⟨hlt, hfeq, handu, _⟩ := hfollow_spec u hu
    obtain ⟨_, z, hord, hzlt, hzne, hzch⟩ := hother_input_and u hu
    have hzt : valOn v z = true := hand_z_true u hu v hvu.symm hlt z hord hzlt hzne hzch
    have hsu0 : (C.wires (List.ofFn (single v))).getD (orEnd u.val) false = false := hval_orEnd_adj u v hvu.symm
    have h1u := (hand_exit u hu).1
    have hsult : orEnd u.val < m + nextOf (orEnd u.val) := hnextOf_gt _ (hs_ne_out u) h1u
    have hg : C.gates[nextOf (orEnd u.val)]? = some (C.gates[nextOf (orEnd u.val)]'hlt) := List.getElem?_eq_getElem hlt
    have ha0 : valOn v (m + nextOf (orEnd u.val)) = false := by
      change (C.wires (List.ofFn (single v))).getD (m + nextOf (orEnd u.val)) false = false
      rw [wires_gate_ofFn C _ _ _ hg, handu]
      rcases hord with h | h
      · rw [h]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, hsult, ↓reduceIte, hsu0, Bool.false_and]
      · rw [h]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, hsult, ↓reduceIte, hsu0, Bool.false_and, Bool.and_false]
    rw [hfeq]
    simp only [bound, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hm => Bool.noConfusion (ha0.symm.trans (Finset.mem_filter.mp hm).2), z, ?_, ?_⟩
    · rcases hord with h | h <;> rw [h] <;> simp
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hzt⟩
  have hfollow_inj : ∀ u1, u1 ∉ Tbranch → ∀ u2, u2 ∉ Tbranch → follow u1 = follow u2 → orEnd u1.val = orEnd u2.val := by
    intro u1 hu1 u2 hu2 heq
    obtain ⟨hlt1, hf1, _, _⟩ := hfollow_spec u1 hu1
    obtain ⟨hlt2, hf2, _, hm2⟩ := hfollow_spec u2 hu2
    rw [hf1, hf2] at heq
    have hneq : nextOf (orEnd u1.val) = nextOf (orEnd u2.val) := congrArg Fin.val heq
    obtain ⟨_, z1, hord1, hz1lt, hz1ne, hz1ch⟩ := hother_input_and u1 hu1
    obtain ⟨v, hu1v, hsep⟩ := exists_adj_sep_witness hn hrep u1 u2
    have hz1t : valOn v z1 = true := hand_z_true u1 hu1 v hu1v hlt1 z1 hord1 hz1lt hz1ne hz1ch
    have hsu20 : valOn v (orEnd u2.val) = false := by
      rcases hsep with hu2v | ⟨hne, hside⟩
      · exact hval_orEnd_adj u2 v hu2v
      · exact hval_orEnd_same_side u2 v hne.symm hside.symm
    have hm2' : orEnd u2.val ∈ (C.gates[nextOf (orEnd u1.val)]'hlt1).inputs := by
      simpa only [hneq] using hm2
    rcases hord1 with h | h <;> rw [h] at hm2' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2'
    · rcases hm2' with h' | h'
      · exact h'.symm
      · rw [h', hz1t] at hsu20; cases hsu20
    · rcases hm2' with h' | h'
      · rw [h', hz1t] at hsu20; cases hsu20
      · exact h'.symm
  have hFM_exists : ∀ u v : Fin m, G.Adj u v → ∃ j : Fin s, isFM C j u v := by
    intro u v huv
    apply firstMeet_isFM C hCglen hmono
      (fun j => by obtain ⟨p, q, hpq, hp, hq, _⟩ := hgate_shape j.val j.isLt; exact ⟨p, q, hpq, hp, hq⟩)
      u v C.output (by omega)
      (G0_single_false hmono hrep u) (G0_single_false hmono hrep v)
    have hpair : (fun i : Fin m => single u i || single v i) = pairFn u v := by
      funext i; simp [single, pairFn]
    rw [hpair]
    exact hfun.2 _ ⟨u, v, huv, by simp [pairFn], by simp [pairFn]⟩
  have hFM_mem_bound : ∀ j u v, isFM C j u v → j ∈ bound u ∧ j ∈ bound v := by
    intro j u v ⟨hlt, _, p, q, hg, hp, hq, hu, hv, hcases⟩
    constructor
    · simp only [bound, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hm => Bool.noConfusion (hu.symm.trans (Finset.mem_filter.mp hm).2), ?_⟩
      rcases hcases with ⟨hup, _, _, _⟩ | ⟨_, huq, _, _⟩
      · exact ⟨p, by rw [hg]; simp, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hup⟩⟩
      · exact ⟨q, by rw [hg]; simp, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), huq⟩⟩
    · simp only [bound, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hm => Bool.noConfusion (hv.symm.trans (Finset.mem_filter.mp hm).2), ?_⟩
      rcases hcases with ⟨_, _, _, hvq⟩ | ⟨_, _, hvp, _⟩
      · exact ⟨q, by rw [hg]; simp, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hvq⟩⟩
      · exact ⟨p, by rw [hg]; simp, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hvp⟩⟩
  have hFM_ne_follow : ∀ u, u ∉ Tbranch → ∀ a b,
      valOn a (orEnd u.val) = false → valOn b (orEnd u.val) = false → ¬ isFM C (follow u) a b := by
    intro u hu a b ha hb hfm
    obtain ⟨hlt, hfeq, _, hmem⟩ := hfollow_spec u hu
    rw [hfeq] at hfm
    rcases isFM_input_opposite hfm hlt hmem with ⟨h1, _⟩ | ⟨_, h2⟩
    · dsimp only [valOn] at ha; rw [ha] at h1; cases h1
    · dsimp only [valOn] at hb; rw [hb] at h2; cases h2
  have htwoSharedExits :
      extra = 1 →
      ∀ A : Finset (Fin m),
        (∀ v ∈ A, v ∈ Tbranch ∧
          (Simg.filter (fun w => valOn v w = true)).card = 1 ∧
          3 ≤ (bound v).card) →
        (∃ u ∈ A, ∃ v ∈ A, orEnd u.val ≠ orEnd v.val) →
        ∃ e1 e2 : Fin s, e1 ≠ e2 ∧
          (∀ v ∈ A, e1 ∈ bound v ∧ e2 ∈ bound v) ∧
          (∀ u ∈ A, ∀ v ∈ A, ¬ isFM C e1 u v ∧ ¬ isFM C e2 u v) ∧
          (∀ r, r ∉ Tbranch → (∃ u ∈ A, valOn u (orEnd r.val) = false) →
            (e1 = follow r → ∀ v ∈ A, valOn v (orEnd r.val) = false) ∧
            (e2 = follow r → ∀ v ∈ A, valOn v (orEnd r.val) = false)) := by
    intro hextra1 A hA ⟨uA, huA, vA, hvA, huv_ne⟩
    have hsp_ex : ∃ wstar ∈ Finset.range (m + s - 1), spare wstar = 1 ∧
        ∀ w ∈ Finset.range (m + s - 1), w ≠ wstar → spare w = 0 := by
      have hpos : 0 < ∑ w ∈ Finset.range (m + s - 1), spare w := by change 0 < extra; omega
      obtain ⟨wstar, hwstar, hgt0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ w ∈ Finset.range (m + s - 1), spare w ≠ 0)
      have hle1 : spare wstar ≤ 1 := by
        have := Finset.single_le_sum (f := spare) (fun _ _ => Nat.zero_le _) hwstar
        change spare wstar ≤ extra at this; omega
      have hsp1 : spare wstar = 1 := by omega
      refine ⟨wstar, hwstar, hsp1, ?_⟩
      intro w hw hne
      have h2 := Finset.add_le_sum (f := spare) (fun _ _ => Nat.zero_le _) hwstar hw hne.symm
      change spare wstar + spare w ≤ extra at h2; omega
    obtain ⟨wstar, hwstar_range, hsp_wstar, hsp_other⟩ := hsp_ex
    have hA_tight : ∀ v ∈ A, wstar ∈ posW v ∧
        (∀ j : Fin s, m + j.val ∈ posW v →
          ((posW v).filter (fun w => w ∈ (C.gates[j.val]'(by omega)).inputs)).card = 1) ∧
        (∀ j ∈ bound v,
          ((posW v).filter (fun w => w ∈ (C.gates[j.val]'(by omega)).inputs)).card = 1) := by
      intro v hv
      obtain ⟨_, hkv1, hb3⟩ := hA v hv
      obtain ⟨htot, hdin, hdout, hdin_eq, hdout_eq⟩ := hTv_accounting v
      have hsp_le : ∑ w ∈ posW v, spare w ≤ 1 := by
        have := Finset.sum_le_sum_of_subset (f := spare) (hposW_sub v)
        change ∑ w ∈ posW v, spare w ≤ extra at this; omega
      have hpos : 1 ≤ (posW v).card := Finset.card_pos.mpr ⟨v.val, hv_in_posW v⟩
      rw [hkv1] at htot
      have hsp_eq1 : ∑ w ∈ posW v, spare w = 1 := by omega
      have hwstar_in : wstar ∈ posW v := by
        by_contra hnot
        have h0 : ∑ w ∈ posW v, spare w = 0 := Finset.sum_eq_zero (fun w hw => hsp_other w (hposW_sub v hw) (fun e => hnot (e ▸ hw)))
        omega
      refine ⟨hwstar_in, hdin_eq (by omega), hdout_eq (by omega)⟩
    let S : Finset ℕ := (Finset.range (m + s - 1)).filter (fun w => ∀ v ∈ A, w ∈ posW v)
    have hwstar_S : wstar ∈ S := Finset.mem_filter.mpr ⟨hwstar_range, fun v hv => (hA_tight v hv).1⟩
    have hS_disj_Simg : ∀ w ∈ S, w ∉ Simg := by
      intro w hw hws
      have hfind : ∀ v ∈ A, w = orEnd v.val := by
        intro v hv
        have hwv : w ∈ posW v := (Finset.mem_filter.mp hw).2 v hv
        have hwt : valOn v w = true := (Finset.mem_filter.mp hwv).2
        have hov : orEnd v.val ∈ Simg := Finset.mem_image.mpr ⟨v, (hA v hv).1, rfl⟩
        have hot : valOn v (orEnd v.val) = true := (Finset.mem_filter.mp (horEnd_in_posW v)).2
        have h1 : (Simg.filter (fun z => valOn v z = true)).card = 1 := (hA v hv).2.1
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
        have hwz : w = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr ⟨hws, hwt⟩)
        have hoz : orEnd v.val = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr ⟨hov, hot⟩)
        exact hwz.trans hoz.symm
      exact huv_ne ((hfind uA huA).symm.trans (hfind vA hvA))
    have hS_outdeg : ∀ w ∈ S, outdeg w = if w = wstar then 2 else 1 := by
      intro w hw
      have hw_r := (Finset.mem_filter.mp hw).1
      have hge1 := houtdeg_ge1 w (Finset.mem_range.mp hw_r)
      have hfee0 : fee w = 0 := by simp [fee, hS_disj_Simg w hw]
      have hp := hparts w
      by_cases heq : w = wstar
      · subst heq; rw [hfee0, hsp_wstar] at hp; simp; omega
      · rw [hfee0, hsp_other w hw_r heq] at hp; simp [heq]; omega
    let R : Finset ℕ := S.filter (fun w => inRAux m C wstar S w = true)
    have hR_sub_S : R ⊆ S := Finset.filter_subset _ _
    have hwstar_R : wstar ∈ R := Finset.mem_filter.mpr ⟨hwstar_S, inRAux_self m C wstar S⟩
    have hR_sub_Tv : ∀ v ∈ A, R ⊆ posW v := fun v hv w hw => (Finset.mem_filter.mp (hR_sub_S hw)).2 v hv
    let dinR (w : ℕ) := (Finset.univ.filter (fun j : Fin s => m + j.val ∈ R ∧ w ∈ (C.gates[j.val]'(by omega)).inputs)).card
    let doutR (w : ℕ) := (Finset.univ.filter (fun j : Fin s => m + j.val ∉ R ∧ w ∈ (C.gates[j.val]'(by omega)).inputs)).card
    have hsplitR : ∀ w, dinR w + doutR w = outdeg w := by
      intro w; rw [houtdeg_card]
      have hcard_eq : (Finset.univ.filter (fun j : Fin C.gates.length => w ∈ (C.gates[j.val]).inputs)).card =
          (Finset.univ.filter (fun j : Fin s => w ∈ (C.gates[j.val]'(by omega)).inputs)).card := by
        refine Finset.card_bij (fun j _ => ⟨j.val, by omega⟩) (fun j hj => by simpa using hj)
          (fun a _ b _ h => Fin.ext (show a.val = b.val from congrArg (Fin.val : Fin s → ℕ) h)) (fun j hj => ⟨⟨j.val, by omega⟩, by simpa using hj, Fin.ext rfl⟩)
      rw [hcard_eq]
      have := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter (fun j : Fin s => w ∈ (C.gates[j.val]'(by omega)).inputs))
        (p := fun j : Fin s => m + j.val ∈ R)
      simpa only [dinR, doutR, Finset.filter_filter, and_comm] using this
    have hR_outsum : ∑ w ∈ R, outdeg w = R.card + 1 := by
      have : ∑ w ∈ R, outdeg w = ∑ w ∈ R, (if w = wstar then 2 else 1) :=
        Finset.sum_congr rfl (fun w hw => hS_outdeg w (hR_sub_S hw))
      rw [this, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
      have h1 : (R.filter (fun w => w = wstar)).card = 1 := by
        rw [Finset.filter_eq']; simp [hwstar_R]
      have h2 := Finset.card_filter_add_card_filter_not (s := R) (p := fun w => w = wstar)
      omega
    let ER : Finset (Fin s) := Finset.univ.filter (fun j : Fin s => m + j.val ∉ R ∧ ∃ i ∈ (C.gates[j.val]'(by omega)).inputs, i ∈ R)
    have hER_props : ∀ j ∈ ER,
        (C.gates[j.val]'(by omega)).op = GateOp.and ∧
        (∀ v ∈ A, j ∈ bound v) ∧
        (R.filter (fun w => w ∈ (C.gates[j.val]'(by omega)).inputs)).card = 1 := by
      intro j hj
      simp only [ER, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨hjnotR, i0, hi0_mem, hi0_R⟩ := hj
      have hjlen : j.val < C.gates.length := by omega
      have hgop : (C.gates[j.val]'hjlen).op = GateOp.and ∨ (C.gates[j.val]'hjlen).op = GateOp.or := by
        simpa using (hmono _ (List.getElem_mem hjlen)).1
      obtain ⟨p, q, hpq, hp, hq, hpq_ne⟩ := hgate_shape j.val hjlen
      have hi0_lt : i0 < m + j.val := by
        rw [hpq] at hi0_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi0_mem
        rcases hi0_mem with rfl | rfl <;> assumption
      have hand : (C.gates[j.val]'hjlen).op = GateOp.and := by
        rcases hgop with h | hor
        · exact h
        · exfalso
          have hinS : m + j.val ∈ S := by
            have hall_tv : ∀ v ∈ A, m + j.val ∈ posW v := by
              intro v hv
              have hi0_tv : valOn v i0 = true := (Finset.mem_filter.mp (hR_sub_Tv v hv hi0_R)).2
              have hg : C.gates[j.val]? = some (C.gates[j.val]'hjlen) := List.getElem?_eq_getElem hjlen
              have hjt : valOn v (m + j.val) = true := by
                change (C.wires (List.ofFn (single v))).getD (m + j.val) false = true
                rw [wires_gate_ofFn C _ j.val _ hg, hor]
                change ((C.gates[j.val]'hjlen).inputs.map fun k => if k < m + j.val then valOn v k else false).any id = true
                rw [List.any_eq_true]
                exact ⟨_, List.mem_map_of_mem hi0_mem, by simp [hi0_lt, hi0_tv]⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjt⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hposW_lt uA _ (hall_tv uA huA)), hall_tv⟩
          have hinR : m + j.val ∈ R := by
            refine Finset.mem_filter.mpr ⟨hinS, ?_⟩
            have hstep := inRAux_step m C wstar S (w := m + j.val) (i := i0) (by omega) (by simp [hjlen]) hinS
              (by simpa using hi0_mem) hi0_lt (Finset.mem_filter.mp hi0_R).2
            exact hstep
          exact hjnotR hinR
      have hjb : ∀ v ∈ A, j ∈ bound v := by
        intro v hv
        have hjnotTv : m + j.val ∉ posW v := by
          intro hjTv
          have hjt : valOn v (m + j.val) = true := (Finset.mem_filter.mp hjTv).2
          have hg : C.gates[j.val]? = some (C.gates[j.val]'hjlen) := List.getElem?_eq_getElem hjlen
          change (C.wires (List.ofFn (single v))).getD (m + j.val) false = true at hjt
          rw [wires_gate_ofFn C _ j.val _ hg, hand, hpq] at hjt
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, hp, hq, ↓reduceIte, Bool.and_true, Bool.and_eq_true] at hjt
          have hpTv : p ∈ (posW v).filter (fun w => w ∈ (C.gates[j.val]'hjlen).inputs) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjt.1⟩, by rw [hpq]; simp⟩
          have hqTv : q ∈ (posW v).filter (fun w => w ∈ (C.gates[j.val]'hjlen).inputs) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjt.2⟩, by rw [hpq]; simp⟩
          have hge2 : 2 ≤ ((posW v).filter (fun w => w ∈ (C.gates[j.val]'hjlen).inputs)).card := by
            have : ({p, q} : Finset ℕ) ⊆ (posW v).filter (fun w => w ∈ (C.gates[j.val]'hjlen).inputs) := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> assumption
            have := Finset.card_le_card this
            rw [Finset.card_pair hpq_ne] at this; exact this
          have h1 := (hA_tight v hv).2.1 j hjTv
          omega
        simp only [bound, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hjnotTv, i0, hi0_mem, hR_sub_Tv v hv hi0_R⟩
      have hcard1 : (R.filter (fun w => w ∈ (C.gates[j.val]'hjlen).inputs)).card = 1 := by
        have hge1 : 1 ≤ (R.filter (fun w => w ∈ (C.gates[j.val]'hjlen).inputs)).card :=
          Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨hi0_R, hi0_mem⟩⟩
        have hle1 : (R.filter (fun w => w ∈ (C.gates[j.val]'hjlen).inputs)).card ≤
            ((posW uA).filter (fun w => w ∈ (C.gates[j.val]'hjlen).inputs)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (hR_sub_Tv uA huA))
        have heq1 := (hA_tight uA huA).2.2 j (hjb uA huA)
        omega
      exact ⟨hand, hjb, hcard1⟩
    have hdinR_eq : ∑ w ∈ R, dinR w = R.card - 1 := by
      have hswap : ∑ w ∈ R, dinR w =
          ∑ j ∈ Finset.univ.filter (fun j : Fin s => m + j.val ∈ R),
            (R.filter (fun w => w ∈ (C.gates[j.val]'(by omega)).inputs)).card := by
        trans ∑ j : Fin s, ∑ w ∈ R, if m + j.val ∈ R ∧ w ∈ (C.gates[j.val]'(by omega)).inputs then 1 else 0
        · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w _; simp [dinR, Finset.sum_boole]
        · rw [← Finset.sum_subset (Finset.subset_univ _)]
          · apply Finset.sum_congr rfl; intro j hj
            have hjR : m + j.val ∈ R := (Finset.mem_filter.mp hj).2
            simp [hjR, Finset.sum_boole]
          · intro j _ hjnot
            have : m + j.val ∉ R := fun h => hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
            simp [this]
      rw [hswap]
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin s => m + j.val ∈ R),
          (R.filter (fun w => w ∈ (C.gates[j.val]'(by omega)).inputs)).card =
          if m + j.val = wstar then 0 else 1 := by
        intro j hj
        have hjR : m + j.val ∈ R := (Finset.mem_filter.mp hj).2
        by_cases heq : m + j.val = wstar
        · simp only [heq, ↓reduceIte]
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          obtain ⟨hwR, hw_in⟩ := Finset.mem_filter.mp hw
          have hw_ge : wstar ≤ w := inRAux_ge m C wstar S w (Finset.mem_filter.mp hwR).2
          obtain ⟨p, q, hpq, hp, hq, _⟩ := hgate_shape j.val (by omega)
          rw [hpq] at hw_in; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw_in
          rcases hw_in with rfl | rfl <;> omega
        · simp only [heq, ↓reduceIte]
          obtain ⟨_, i, hi, hilt, hiR⟩ := inRAux_pred m C wstar S heq (Finset.mem_filter.mp hjR).2
          have hi_in : i ∈ (C.gates[j.val]'(by omega)).inputs := by simpa using hi
          have hi_S : i ∈ S := by
            have hi_all : ∀ v ∈ A, i ∈ posW v := by
              intro v hv
              have hjTv : m + j.val ∈ posW v := hR_sub_Tv v hv hjR
              have h1 := (hA_tight v hv).2.1 j hjTv
              have hi_inR : i ∈ posW v := by
                have := inRAux_ge m C wstar S i hiR
                by_cases hiw : i = wstar
                · exact hiw ▸ (hA_tight v hv).1
                · exact (Finset.mem_filter.mp (inRAux_pred m C wstar S hiw hiR).1.2.2).2 v hv
              exact hi_inR
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hposW_lt uA i (hi_all uA huA)), hi_all⟩
          have hi_memR : i ∈ R := Finset.mem_filter.mpr ⟨hi_S, hiR⟩
          have hge1 : 1 ≤ (R.filter (fun w => w ∈ (C.gates[j.val]'(by omega)).inputs)).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi_memR, hi_in⟩⟩
          have hle1 : (R.filter (fun w => w ∈ (C.gates[j.val]'(by omega)).inputs)).card ≤
              ((posW uA).filter (fun w => w ∈ (C.gates[j.val]'(by omega)).inputs)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (hR_sub_Tv uA huA))
          have h1 := (hA_tight uA huA).2.1 j (hR_sub_Tv uA huA hjR)
          omega
      rw [Finset.sum_congr rfl hterm]
      have hcount_ne : (Finset.univ.filter (fun j : Fin s => m + j.val ∈ R ∧ m + j.val ≠ wstar)).card = R.card - 1 := by
        have hbij : (R.erase wstar).card = (Finset.univ.filter (fun j : Fin s => m + j.val ∈ R ∧ m + j.val ≠ wstar)).card := by
          refine Finset.card_bij (fun w hw => ⟨w - m, by have := Finset.mem_range.mp (Finset.mem_filter.mp (hR_sub_S (Finset.mem_of_mem_erase hw))).1; omega⟩) ?_ ?_ ?_
          · intro w hw
            have hne := (Finset.mem_erase.mp hw).1
            have hwR := Finset.mem_of_mem_erase hw
            have hge := (inRAux_pred m C wstar S hne (Finset.mem_filter.mp hwR).2).1.1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [show m + (w - m) = w by omega]; exact ⟨hwR, hne⟩
          · intro w1 hw1 w2 hw2 heq
            have hge1 := (inRAux_pred m C wstar S (Finset.mem_erase.mp hw1).1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw1)).2).1.1
            have hge2 := (inRAux_pred m C wstar S (Finset.mem_erase.mp hw2).1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw2)).2).1.1
            have := congrArg Fin.val heq; dsimp at this; omega
          · intro j hj
            obtain ⟨hjR, hne⟩ := (Finset.mem_filter.mp hj).2
            refine ⟨m + j.val, Finset.mem_erase.mpr ⟨hne, hjR⟩, Fin.ext (by simp)⟩
        have := Finset.card_erase_add_one hwstar_R
        omega
      have hsum_ne : (∑ j ∈ Finset.univ.filter (fun j : Fin s => m + j.val ∈ R), if m + j.val = wstar then 0 else 1) =
          (Finset.univ.filter (fun j : Fin s => m + j.val ∈ R ∧ m + j.val ≠ wstar)).card := by
        have : ∑ j ∈ Finset.univ.filter (fun j : Fin s => m + j.val ∈ R), (if m + j.val = wstar then 0 else 1) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin s => m + j.val ∈ R), (if m + j.val ≠ wstar then 1 else 0) :=
          Finset.sum_congr rfl (fun j _ => by by_cases h : m + j.val = wstar <;> simp [h])
        rw [this, Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
      rw [hsum_ne, hcount_ne]
    have hdoutR_eq : ∑ w ∈ R, doutR w = ER.card := by
      have hswap : ∑ w ∈ R, doutR w =
          ∑ j ∈ ER, (R.filter (fun w => w ∈ (C.gates[j.val]'(by omega)).inputs)).card := by
        trans ∑ j : Fin s, ∑ w ∈ R, if m + j.val ∉ R ∧ w ∈ (C.gates[j.val]'(by omega)).inputs then 1 else 0
        · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w _; simp [doutR, Finset.sum_boole]
        · rw [← Finset.sum_subset (Finset.subset_univ ER)]
          · apply Finset.sum_congr rfl; intro j hj
            simp only [ER, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hjnot : m + j.val ∉ R := hj.1
            simp [hjnot, Finset.sum_boole]
          · intro j _ hjnot
            simp only [ER, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists] at hjnot
            by_cases hnr : m + j.val ∉ R
            · apply Finset.sum_eq_zero; intro w hw
              have : w ∉ (C.gates[j.val]'(by omega)).inputs := fun hm => hjnot hnr w hm hw
              simp [hnr, this]
            · simp [hnr]
      rw [hswap]
      calc ∑ j ∈ ER, (R.filter (fun w => w ∈ (C.gates[j.val]'(by omega)).inputs)).card
          = ∑ _j ∈ ER, 1 := Finset.sum_congr rfl (fun j hj => (hER_props j hj).2.2)
        _ = ER.card := by simp
    have hER_card : ER.card = 2 := by
      have htotR : (∑ w ∈ R, dinR w) + (∑ w ∈ R, doutR w) = ∑ w ∈ R, outdeg w := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun w _ => hsplitR w)
      rw [hdinR_eq, hdoutR_eq, hR_outsum] at htotR
      have hR_pos : 1 ≤ R.card := Finset.card_pos.mpr ⟨wstar, hwstar_R⟩
      omega
    obtain ⟨e1, e2, he12, hER_eq⟩ := Finset.card_eq_two.mp hER_card
    have he1_ER : e1 ∈ ER := hER_eq ▸ Finset.mem_insert_self e1 {e2}
    have he2_ER : e2 ∈ ER := hER_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e2)
    have hER_notFM : ∀ e ∈ ER, ∀ u ∈ A, ∀ v ∈ A, ¬ isFM C e u v := by
      intro e he u hu v hv hfm
      simp only [ER, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨_, i, hi_mem, hi_R⟩ := he
      have hiu : valOn u i = true := (Finset.mem_filter.mp (hR_sub_Tv u hu hi_R)).2
      have hiv : valOn v i = true := (Finset.mem_filter.mp (hR_sub_Tv v hv hi_R)).2
      dsimp only [valOn] at hiu hiv
      rcases isFM_input_opposite hfm (by omega) hi_mem with ⟨_, hvf⟩ | ⟨huf, _⟩
      · rw [hiv] at hvf; cases hvf
      · rw [hiu] at huf; cases huf
    have hER_follow_false : ∀ e ∈ ER, ∀ r, r ∉ Tbranch → (∃ u ∈ A, valOn u (orEnd r.val) = false) →
        e = follow r → ∀ v ∈ A, valOn v (orEnd r.val) = false := by
      intro e he r hr ⟨u, hu, hur0⟩ hef v hv
      obtain ⟨hand, hjb, _⟩ := hER_props e he
      simp only [ER, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨_, i, hi_mem, hi_R⟩ := he
      obtain ⟨hlt_r, hf_r, _, hmem_r⟩ := hfollow_spec r hr
      have hmem_e : orEnd r.val ∈ (C.gates[e.val]'(by omega)).inputs := by
        have hev : e.val = nextOf (orEnd r.val) := by rw [hef, hf_r]
        simpa only [hev] using hmem_r
      have hi_ne : i ≠ orEnd r.val := by
        intro h; subst h
        have hiu : valOn u (orEnd r.val) = true := (Finset.mem_filter.mp (hR_sub_Tv u hu hi_R)).2
        rw [hur0] at hiu; cases hiu
      obtain ⟨p, q, hpq, hp, hq, _⟩ := hgate_shape e.val (by omega)
      have hiv : valOn v i = true := (Finset.mem_filter.mp (hR_sub_Tv v hv hi_R)).2
      have hev : valOn v (m + e.val) = false := by
        have hnot : m + e.val ∉ posW v := by
          have hb := hjb v hv
          simp only [bound, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact hb.1
        cases h : valOn v (m + e.val)
        · rfl
        · exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
      have hg : C.gates[e.val]? = some (C.gates[e.val]'(by omega)) := List.getElem?_eq_getElem (by omega)
      change (C.wires (List.ofFn (single v))).getD (m + e.val) false = false at hev
      rw [wires_gate_ofFn C _ e.val _ hg, hand, hpq] at hev
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, hp, hq, ↓reduceIte, Bool.and_true] at hev
      rw [hpq] at hi_mem hmem_e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_mem hmem_e
      rcases hi_mem with rfl | rfl <;> rcases hmem_e with rfl | rfl
      · exact absurd rfl hi_ne
      · change (valOn v i && valOn v (orEnd r.val)) = false at hev; rw [hiv, Bool.true_and] at hev; exact hev
      · change (valOn v (orEnd r.val) && valOn v i) = false at hev; rw [hiv, Bool.and_true] at hev; exact hev
      · exact absurd rfl hi_ne
    refine ⟨e1, e2, he12, fun v hv => ⟨(hER_props e1 he1_ER).2.1 v hv, (hER_props e2 he2_ER).2.1 v hv⟩,
      fun u hu v hv => ⟨hER_notFM e1 he1_ER u hu v hv, hER_notFM e2 he2_ER u hu v hv⟩,
      fun r hr hu => ⟨hER_follow_false e1 he1_ER r hr hu, hER_follow_false e2 he2_ER r hr hu⟩⟩
  exact ⟨{
    s := s
    hs := hs
    G := G
    decG := inferInstance
    hcross := G0_cross_iff hrep
    T := Tbranch
    orEnd := fun v => orEnd v.val
    extra := extra
    hsurplus := hsurplus
    valOn := valOn
    bound := bound
    follow := follow
    isFM := isFM C
    hself_orEnd := fun v => (Finset.mem_filter.mp (horEnd_in_posW v)).2
    horEnd_eq_mem_T := fun u v h => by simp [Tbranch, h]
    hdom := hdom
    hI_indep := hI_indep
    hbound_card := hbound_card
    hfollow_mem := hfollow_mem
    hfollow_inj := hfollow_inj
    hFM_exists := hFM_exists
    hFM_symm := fun _ _ _ => isFM_symm
    hFM_mem_bound := hFM_mem_bound
    hFM_tri := fun _ _ _ _ => isFM_triangle
    hFM_four := fun _ _ _ _ _ _ => isFM_four_path
    hFM_ne_follow := hFM_ne_follow
    htwoSharedExits := htwoSharedExits
  }⟩

end SatEngine

section CoreTools

variable {n : ℕ} (W : SatWitness n)

def kv (W : SatWitness n) (v : Fin (n + n)) : ℕ :=
  ((W.T.image W.orEnd).filter (fun w => W.valOn v w = true)).card

lemma val_orEnd_adj (v q : Fin (n + n)) (h : W.G.Adj v q) : W.valOn q (W.orEnd v) = false := by
  cases hv : W.valOn q (W.orEnd v)
  · rfl
  · rcases W.hdom v q hv with rfl | ⟨hna, _⟩
    · exact absurd h (W.G.loopless.irrefl _)
    · exact absurd h hna

lemma val_orEnd_sep (v q z : Fin (n + n)) (h1 : W.G.Adj v z) (h2 : ¬ W.G.Adj q z) :
    W.valOn q (W.orEnd v) = false := by
  cases hv : W.valOn q (W.orEnd v)
  · rfl
  · rcases W.hdom v q hv with rfl | ⟨_, hsub⟩
    · exact absurd h1 h2
    · exact absurd (hsub z h1) h2

lemma saturationCut (v : Fin (n + n)) (hv : v ∈ W.T)
    (S : Finset (Fin (n + n)))
    (hS_I : ∀ u ∈ S, u ∉ W.T)
    (hS_adj : ∀ u ∈ S, W.G.Adj v u)
    (hS_inj : Set.InjOn W.orEnd S)
    (hcap : 1 + kv W v + W.extra ≤ S.card)
    (hw : S.card = 1 + kv W v + W.extra →
      ∃ w ∈ W.T, W.G.Adj v w ∧ ∀ u ∈ S, W.valOn w (W.orEnd u) = false) : False := by
  classical
  have hle : (W.bound v).card ≤ 1 + kv W v + W.extra := W.hbound_card v hv
  have himg_sub : S.image W.follow ⊆ W.bound v := by
    intro j hj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
    exact W.hfollow_mem u (hS_I u hu) v hv (hS_adj u hu)
  have himg_card : (S.image W.follow).card = S.card :=
    Finset.card_image_of_injOn (fun u1 hu1 u2 hu2 heq =>
      hS_inj hu1 hu2 (W.hfollow_inj u1 (hS_I u1 hu1) u2 (hS_I u2 hu2) heq))
  have hle_b : S.card ≤ (W.bound v).card := himg_card ▸ Finset.card_le_card himg_sub
  have hcard_eq : S.card = 1 + kv W v + W.extra := by omega
  obtain ⟨w, _, hvw, hw_false⟩ := hw hcard_eq
  have heq_img : S.image W.follow = W.bound v :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  obtain ⟨j, hfm⟩ := W.hFM_exists v w hvw
  have hj_mem : j ∈ S.image W.follow := heq_img ▸ (W.hFM_mem_bound j v w hfm).1
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj_mem
  exact W.hFM_ne_follow u (hS_I u hu) v w (val_orEnd_adj W u v (hS_adj u hu).symm) (hw_false u hu) hfm

lemma bound_eq_two_of_mem {v : Fin (n + n)} {g1 g2 : Fin W.s}
    (hle : (W.bound v).card ≤ 2) (hne : g1 ≠ g2) (h1 : g1 ∈ W.bound v) (h2 : g2 ∈ W.bound v) :
    W.bound v = {g1, g2} := by
  have hsub : ({g1, g2} : Finset (Fin W.s)) ⊆ W.bound v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact hle)).symm

lemma bound_eq_three_of_mem {v : Fin (n + n)} {g1 g2 g3 : Fin W.s}
    (hle : (W.bound v).card ≤ 3) (h12 : g1 ≠ g2) (h13 : g1 ≠ g3) (h23 : g2 ≠ g3)
    (h1 : g1 ∈ W.bound v) (h2 : g2 ∈ W.bound v) (h3 : g3 ∈ W.bound v) :
    W.bound v = {g1, g2, g3} := by
  have hsub : ({g1, g2, g3} : Finset (Fin W.s)) ⊆ W.bound v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hc : ({g1, g2, g3} : Finset (Fin W.s)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

lemma genTriangle (he0 : W.extra = 0)
    (a b c ra rb : Fin (n + n))
    (haT : a ∈ W.T) (hbT : b ∈ W.T)
    (hka : kv W a = 1) (hkb : kv W b = 1)
    (hraI : ra ∉ W.T) (hrbI : rb ∉ W.T)
    (hab : W.G.Adj a b) (hac : W.G.Adj a c) (hbc : W.G.Adj b c)
    (hara : W.G.Adj a ra) (hbrb : W.G.Adj b rb)
    (hb_ra : W.valOn b (W.orEnd ra) = false) (hc_ra : W.valOn c (W.orEnd ra) = false)
    (ha_rb : W.valOn a (W.orEnd rb) = false) (hc_rb : W.valOn c (W.orEnd rb) = false) : False := by
  have ha2 : (W.bound a).card ≤ 2 := by have := W.hbound_card a haT; change (W.bound a).card ≤ 1 + kv W a + W.extra at this; omega
  have hb2 : (W.bound b).card ≤ 2 := by have := W.hbound_card b hbT; change (W.bound b).card ≤ 1 + kv W b + W.extra at this; omega
  have hga : W.follow ra ∈ W.bound a := W.hfollow_mem ra hraI a haT hara
  have hgb : W.follow rb ∈ W.bound b := W.hfollow_mem rb hrbI b hbT hbrb
  obtain ⟨h, hfm_ab⟩ := W.hFM_exists a b hab
  have hh_ne_ra : h ≠ W.follow ra := fun e => W.hFM_ne_follow ra hraI a b (val_orEnd_adj W ra a hara.symm) hb_ra (e ▸ hfm_ab)
  have hh_ne_rb : h ≠ W.follow rb := fun e => W.hFM_ne_follow rb hrbI a b ha_rb (val_orEnd_adj W rb b hbrb.symm) (e ▸ hfm_ab)
  have hba_eq : W.bound a = {W.follow ra, h} := bound_eq_two_of_mem W ha2 hh_ne_ra.symm hga (W.hFM_mem_bound h a b hfm_ab).1
  have hbb_eq : W.bound b = {W.follow rb, h} := bound_eq_two_of_mem W hb2 hh_ne_rb.symm hgb (W.hFM_mem_bound h a b hfm_ab).2
  obtain ⟨j1, hfm_ac⟩ := W.hFM_exists a c hac
  have hj1_eq : j1 = h := by
    have hm : j1 ∈ W.bound a := (W.hFM_mem_bound j1 a c hfm_ac).1
    rw [hba_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact absurd hfm_ac (W.hFM_ne_follow ra hraI a c (val_orEnd_adj W ra a hara.symm) hc_ra)
    · rfl
  obtain ⟨j2, hfm_bc⟩ := W.hFM_exists b c hbc
  have hj2_eq : j2 = h := by
    have hm : j2 ∈ W.bound b := (W.hFM_mem_bound j2 b c hfm_bc).1
    rw [hbb_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact absurd hfm_bc (W.hFM_ne_follow rb hrbI b c (val_orEnd_adj W rb b hbrb.symm) hc_rb)
    · rfl
  exact W.hFM_tri h a b c hfm_ab (hj1_eq ▸ hfm_ac) (hj2_eq ▸ hfm_bc)

lemma propPair (he1 : W.extra = 1)
    (v0 a b r1 r2 : Fin (n + n))
    (hv0T : v0 ∈ W.T) (haT : a ∈ W.T) (hbT : b ∈ W.T)
    (hkv0 : kv W v0 = 1) (hka : kv W a = 1) (hkb : kv W b = 1)
    (hab_or : W.orEnd a ≠ W.orEnd b)
    (hr1I : r1 ∉ W.T) (hr2I : r2 ∉ W.T) (hr12 : W.orEnd r1 ≠ W.orEnd r2)
    (hv0r1 : W.G.Adj v0 r1) (hv0r2 : W.G.Adj v0 r2)
    (hv0a : W.G.Adj v0 a) (hv0b : W.G.Adj v0 b) (hab : W.G.Adj a b)
    (ha_r1 : W.G.Adj a r1) (hb_r2 : W.G.Adj b r2)
    (ha_f2 : W.valOn a (W.orEnd r2) = false) (hb_f1 : W.valOn b (W.orEnd r1) = false) : False := by
  have hfr12 : W.follow r1 ≠ W.follow r2 := fun e => hr12 (W.hfollow_inj r1 hr1I r2 hr2I e)
  have hv0_le : (W.bound v0).card ≤ 3 := by have := W.hbound_card v0 hv0T; change (W.bound v0).card ≤ 1 + kv W v0 + W.extra at this; omega
  have ha_le : (W.bound a).card ≤ 3 := by have := W.hbound_card a haT; change (W.bound a).card ≤ 1 + kv W a + W.extra at this; omega
  have hb_le : (W.bound b).card ≤ 3 := by have := W.hbound_card b hbT; change (W.bound b).card ≤ 1 + kv W b + W.extra at this; omega
  obtain ⟨h0, hfm_v0a⟩ := W.hFM_exists v0 a hv0a
  have hh0_ne1 : h0 ≠ W.follow r1 := fun e => W.hFM_ne_follow r1 hr1I v0 a (val_orEnd_adj W r1 v0 hv0r1.symm) (val_orEnd_adj W r1 a ha_r1.symm) (e ▸ hfm_v0a)
  have hh0_ne2 : h0 ≠ W.follow r2 := fun e => W.hFM_ne_follow r2 hr2I v0 a (val_orEnd_adj W r2 v0 hv0r2.symm) ha_f2 (e ▸ hfm_v0a)
  have hv0_eq : W.bound v0 = {W.follow r1, W.follow r2, h0} :=
    bound_eq_three_of_mem W hv0_le hfr12 hh0_ne1.symm hh0_ne2.symm
      (W.hfollow_mem r1 hr1I v0 hv0T hv0r1) (W.hfollow_mem r2 hr2I v0 hv0T hv0r2) (W.hFM_mem_bound h0 v0 a hfm_v0a).1
  obtain ⟨h0', hfm_v0b⟩ := W.hFM_exists v0 b hv0b
  have hh0'_eq : h0' = h0 := by
    have hm := (W.hFM_mem_bound h0' v0 b hfm_v0b).1
    rw [hv0_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact absurd hfm_v0b (W.hFM_ne_follow r1 hr1I v0 b (val_orEnd_adj W r1 v0 hv0r1.symm) hb_f1)
    · exact absurd hfm_v0b (W.hFM_ne_follow r2 hr2I v0 b (val_orEnd_adj W r2 v0 hv0r2.symm) (val_orEnd_adj W r2 b hb_r2.symm))
    · rfl
  rw [hh0'_eq] at hfm_v0b
  obtain ⟨k, hfm_ab⟩ := W.hFM_exists a b hab
  have hk_ne_h0 : k ≠ h0 := fun e => W.hFM_tri h0 v0 a b hfm_v0a hfm_v0b (e ▸ hfm_ab)
  have hk_ne1 : k ≠ W.follow r1 := fun e => W.hFM_ne_follow r1 hr1I a b (val_orEnd_adj W r1 a ha_r1.symm) hb_f1 (e ▸ hfm_ab)
  have hk_ne2 : k ≠ W.follow r2 := fun e => W.hFM_ne_follow r2 hr2I a b ha_f2 (val_orEnd_adj W r2 b hb_r2.symm) (e ▸ hfm_ab)
  have ha_eq : W.bound a = {W.follow r1, h0, k} :=
    bound_eq_three_of_mem W ha_le hh0_ne1.symm hk_ne1.symm hk_ne_h0.symm
      (W.hfollow_mem r1 hr1I a haT ha_r1) (W.hFM_mem_bound h0 v0 a hfm_v0a).2 (W.hFM_mem_bound k a b hfm_ab).1
  have hb_eq : W.bound b = {W.follow r2, h0, k} :=
    bound_eq_three_of_mem W hb_le hh0_ne2.symm hk_ne2.symm hk_ne_h0.symm
      (W.hfollow_mem r2 hr2I b hbT hb_r2) (W.hFM_mem_bound h0 v0 b hfm_v0b).2 (W.hFM_mem_bound k a b hfm_ab).2
  have ha3 : 3 ≤ (W.bound a).card := by
    rw [ha_eq, Finset.card_insert_of_notMem (by simp [hh0_ne1.symm, hk_ne1.symm]), Finset.card_pair hk_ne_h0.symm]
  have hb3 : 3 ≤ (W.bound b).card := by
    rw [hb_eq, Finset.card_insert_of_notMem (by simp [hh0_ne2.symm, hk_ne2.symm]), Finset.card_pair hk_ne_h0.symm]
  obtain ⟨e1, e2, he12, hmem, hnotFM, _⟩ := W.htwoSharedExits he1 {a, b}
    (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact ⟨haT, hka, ha3⟩
        · exact ⟨hbT, hkb, hb3⟩)
    ⟨a, by simp, b, by simp, hab_or⟩
  have hmust : ∀ e : Fin W.s, e ∈ W.bound a → e ∈ W.bound b → ¬ W.isFM e a b → e = h0 := by
    intro e hea heb hnf
    rw [ha_eq] at hea; rw [hb_eq] at heb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hea heb
    rcases hea with rfl | rfl | rfl
    · rcases heb with h | h | h
      · exact absurd h hfr12
      · exact absurd h.symm hh0_ne1
      · exact absurd h.symm hk_ne1
    · rfl
    · exact absurd hfm_ab hnf
  exact he12 ((hmust e1 (hmem a (by simp)).1 (hmem b (by simp)).1 (hnotFM a (by simp) b (by simp)).1).trans
    (hmust e2 (hmem a (by simp)).2 (hmem b (by simp)).2 (hnotFM a (by simp) b (by simp)).2).symm)

lemma propTriple (he1 : W.extra = 1)
    (v0 a b r1 r2 : Fin (n + n))
    (hv0T : v0 ∈ W.T) (haT : a ∈ W.T) (hbT : b ∈ W.T)
    (hkv0 : kv W v0 = 1) (hka : kv W a = 1) (hkb : kv W b = 1)
    (hv0a_or : W.orEnd v0 ≠ W.orEnd a)
    (hr1I : r1 ∉ W.T) (hr2I : r2 ∉ W.T) (hr12 : W.orEnd r1 ≠ W.orEnd r2)
    (hv0r1 : W.G.Adj v0 r1) (hv0r2 : W.G.Adj v0 r2)
    (hv0a : W.G.Adj v0 a) (hv0b : W.G.Adj v0 b) (hab : W.G.Adj a b)
    (ha_r1 : W.G.Adj a r1) (hb_r1 : W.G.Adj b r1)
    (ha_f2 : W.valOn a (W.orEnd r2) = false) (hb_f2 : W.valOn b (W.orEnd r2) = false) : False := by
  have hfr12 : W.follow r1 ≠ W.follow r2 := fun e => hr12 (W.hfollow_inj r1 hr1I r2 hr2I e)
  have hv0_le : (W.bound v0).card ≤ 3 := by have := W.hbound_card v0 hv0T; change (W.bound v0).card ≤ 1 + kv W v0 + W.extra at this; omega
  have ha_le : (W.bound a).card ≤ 3 := by have := W.hbound_card a haT; change (W.bound a).card ≤ 1 + kv W a + W.extra at this; omega
  have hb_le : (W.bound b).card ≤ 3 := by have := W.hbound_card b hbT; change (W.bound b).card ≤ 1 + kv W b + W.extra at this; omega
  obtain ⟨h0, hfm_v0a⟩ := W.hFM_exists v0 a hv0a
  have hh0_ne1 : h0 ≠ W.follow r1 := fun e => W.hFM_ne_follow r1 hr1I v0 a (val_orEnd_adj W r1 v0 hv0r1.symm) (val_orEnd_adj W r1 a ha_r1.symm) (e ▸ hfm_v0a)
  have hh0_ne2 : h0 ≠ W.follow r2 := fun e => W.hFM_ne_follow r2 hr2I v0 a (val_orEnd_adj W r2 v0 hv0r2.symm) ha_f2 (e ▸ hfm_v0a)
  have hv0_eq : W.bound v0 = {W.follow r1, W.follow r2, h0} :=
    bound_eq_three_of_mem W hv0_le hfr12 hh0_ne1.symm hh0_ne2.symm
      (W.hfollow_mem r1 hr1I v0 hv0T hv0r1) (W.hfollow_mem r2 hr2I v0 hv0T hv0r2) (W.hFM_mem_bound h0 v0 a hfm_v0a).1
  obtain ⟨h0', hfm_v0b⟩ := W.hFM_exists v0 b hv0b
  have hh0'_eq : h0' = h0 := by
    have hm := (W.hFM_mem_bound h0' v0 b hfm_v0b).1
    rw [hv0_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact absurd hfm_v0b (W.hFM_ne_follow r1 hr1I v0 b (val_orEnd_adj W r1 v0 hv0r1.symm) (val_orEnd_adj W r1 b hb_r1.symm))
    · exact absurd hfm_v0b (W.hFM_ne_follow r2 hr2I v0 b (val_orEnd_adj W r2 v0 hv0r2.symm) hb_f2)
    · rfl
  rw [hh0'_eq] at hfm_v0b
  obtain ⟨k, hfm_ab⟩ := W.hFM_exists a b hab
  have hk_ne_h0 : k ≠ h0 := fun e => W.hFM_tri h0 v0 a b hfm_v0a hfm_v0b (e ▸ hfm_ab)
  have hk_ne1 : k ≠ W.follow r1 := fun e => W.hFM_ne_follow r1 hr1I a b (val_orEnd_adj W r1 a ha_r1.symm) (val_orEnd_adj W r1 b hb_r1.symm) (e ▸ hfm_ab)
  have hk_ne2 : k ≠ W.follow r2 := fun e => W.hFM_ne_follow r2 hr2I a b ha_f2 hb_f2 (e ▸ hfm_ab)
  have ha_eq : W.bound a = {W.follow r1, h0, k} :=
    bound_eq_three_of_mem W ha_le hh0_ne1.symm hk_ne1.symm hk_ne_h0.symm
      (W.hfollow_mem r1 hr1I a haT ha_r1) (W.hFM_mem_bound h0 v0 a hfm_v0a).2 (W.hFM_mem_bound k a b hfm_ab).1
  have hv03 : 3 ≤ (W.bound v0).card := by
    rw [hv0_eq, Finset.card_insert_of_notMem (by simp [hfr12, hh0_ne1.symm]), Finset.card_pair hh0_ne2.symm]
  have ha3 : 3 ≤ (W.bound a).card := by
    rw [ha_eq, Finset.card_insert_of_notMem (by simp [hh0_ne1.symm, hk_ne1.symm]), Finset.card_pair hk_ne_h0.symm]
  obtain ⟨e1, e2, he12, hmem, hnotFM, _⟩ := W.htwoSharedExits he1 {v0, a}
    (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact ⟨hv0T, hkv0, hv03⟩
        · exact ⟨haT, hka, ha3⟩)
    ⟨v0, by simp, a, by simp, hv0a_or⟩
  have hmust : ∀ e : Fin W.s, e ∈ W.bound v0 → e ∈ W.bound a → ¬ W.isFM e v0 a → e = W.follow r1 := by
    intro e he0 hea hnf
    rw [hv0_eq] at he0; rw [ha_eq] at hea
    simp only [Finset.mem_insert, Finset.mem_singleton] at he0 hea
    rcases he0 with rfl | rfl | rfl
    · rfl
    · rcases hea with h | h | h
      · exact absurd h.symm hfr12
      · exact absurd h.symm hh0_ne2
      · exact absurd h.symm hk_ne2
    · exact absurd hfm_v0a hnf
  exact he12 ((hmust e1 (hmem v0 (by simp)).1 (hmem a (by simp)).1 (hnotFM v0 (by simp) a (by simp)).1).trans
    (hmust e2 (hmem v0 (by simp)).2 (hmem a (by simp)).2 (hnotFM v0 (by simp) a (by simp)).2).symm)

lemma q7Dist3 (he1 : W.extra = 1)
    (v2 a b c ra rb : Fin (n + n))
    (hv2T : v2 ∈ W.T) (haT : a ∈ W.T) (hbT : b ∈ W.T) (hcT : c ∈ W.T)
    (hkv2 : kv W v2 = 1) (hka : kv W a = 1) (hkb : kv W b = 1) (hkc : kv W c = 1)
    (hv2a_or : W.orEnd v2 ≠ W.orEnd a) (hbc_or : W.orEnd b ≠ W.orEnd c)
    (hraI : ra ∉ W.T) (hrbI : rb ∉ W.T) (hrab : W.orEnd ra ≠ W.orEnd rb)
    (hv2ra : W.G.Adj v2 ra) (hv2rb : W.G.Adj v2 rb)
    (hv2a : W.G.Adj v2 a) (hab : W.G.Adj a b) (hac : W.G.Adj a c) (hbc : W.G.Adj b c)
    (ha_ra : W.G.Adj a ra) (hb_ra : W.G.Adj b ra) (hc_rb : W.G.Adj c rb)
    (ha_frb : W.valOn a (W.orEnd rb) = false)
    (hb_frb : W.valOn b (W.orEnd rb) = false)
    (hc_fra : W.valOn c (W.orEnd ra) = false) : False := by
  have hfrab : W.follow ra ≠ W.follow rb := fun e => hrab (W.hfollow_inj ra hraI rb hrbI e)
  have hv2_le : (W.bound v2).card ≤ 3 := by have := W.hbound_card v2 hv2T; change (W.bound v2).card ≤ 1 + kv W v2 + W.extra at this; omega
  have ha_le : (W.bound a).card ≤ 3 := by have := W.hbound_card a haT; change (W.bound a).card ≤ 1 + kv W a + W.extra at this; omega
  have hb_le : (W.bound b).card ≤ 3 := by have := W.hbound_card b hbT; change (W.bound b).card ≤ 1 + kv W b + W.extra at this; omega
  have hc_le : (W.bound c).card ≤ 3 := by have := W.hbound_card c hcT; change (W.bound c).card ≤ 1 + kv W c + W.extra at this; omega
  obtain ⟨h2, hfm_v2a⟩ := W.hFM_exists v2 a hv2a
  have hh2_nea : h2 ≠ W.follow ra := fun e => W.hFM_ne_follow ra hraI v2 a (val_orEnd_adj W ra v2 hv2ra.symm) (val_orEnd_adj W ra a ha_ra.symm) (e ▸ hfm_v2a)
  have hh2_neb : h2 ≠ W.follow rb := fun e => W.hFM_ne_follow rb hrbI v2 a (val_orEnd_adj W rb v2 hv2rb.symm) ha_frb (e ▸ hfm_v2a)
  have hv2_eq : W.bound v2 = {W.follow ra, W.follow rb, h2} :=
    bound_eq_three_of_mem W hv2_le hfrab hh2_nea.symm hh2_neb.symm
      (W.hfollow_mem ra hraI v2 hv2T hv2ra) (W.hfollow_mem rb hrbI v2 hv2T hv2rb) (W.hFM_mem_bound h2 v2 a hfm_v2a).1
  have hv23 : 3 ≤ (W.bound v2).card := by
    rw [hv2_eq, Finset.card_insert_of_notMem (by simp [hfrab, hh2_nea.symm]), Finset.card_pair hh2_neb.symm]
  have ha_sub : W.bound a ⊆ {W.follow ra, W.follow rb, h2} := by
    by_cases ha3 : 3 ≤ (W.bound a).card
    · obtain ⟨e1, e2, he12, hmem, hnotFM, _⟩ := W.htwoSharedExits he1 {v2, a}
        (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact ⟨hv2T, hkv2, hv23⟩
            · exact ⟨haT, hka, ha3⟩)
        ⟨v2, by simp, a, by simp, hv2a_or⟩
      have h12 : ∀ e : Fin W.s, e ∈ W.bound v2 → ¬ W.isFM e v2 a → e = W.follow ra ∨ e = W.follow rb := by
        intro e he hnf; rw [hv2_eq] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hfm_v2a hnf
      have hrb_in_a : W.follow rb ∈ W.bound a := by
        rcases h12 e1 (hmem v2 (by simp)).1 (hnotFM v2 (by simp) a (by simp)).1 with rfl | rfl
        · rcases h12 e2 (hmem v2 (by simp)).2 (hnotFM v2 (by simp) a (by simp)).2 with rfl | rfl
          · exact absurd rfl he12
          · exact (hmem a (by simp)).2
        · exact (hmem a (by simp)).1
      rw [bound_eq_three_of_mem W ha_le hfrab hh2_nea.symm hh2_neb.symm
        (W.hfollow_mem ra hraI a haT ha_ra) hrb_in_a (W.hFM_mem_bound h2 v2 a hfm_v2a).2]
    · have ha_eq2 : W.bound a = {W.follow ra, h2} :=
        bound_eq_two_of_mem W (by omega) hh2_nea.symm (W.hfollow_mem ra hraI a haT ha_ra) (W.hFM_mem_bound h2 v2 a hfm_v2a).2
      rw [ha_eq2]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
  obtain ⟨j1, hfm_ab⟩ := W.hFM_exists a b hab
  have hj1_eq : j1 = h2 := by
    have hm := ha_sub (W.hFM_mem_bound j1 a b hfm_ab).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact absurd hfm_ab (W.hFM_ne_follow ra hraI a b (val_orEnd_adj W ra a ha_ra.symm) (val_orEnd_adj W ra b hb_ra.symm))
    · exact absurd hfm_ab (W.hFM_ne_follow rb hrbI a b ha_frb hb_frb)
    · rfl
  rw [hj1_eq] at hfm_ab
  obtain ⟨j2, hfm_ac⟩ := W.hFM_exists a c hac
  have hj2_eq : j2 = h2 := by
    have hm := ha_sub (W.hFM_mem_bound j2 a c hfm_ac).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact absurd hfm_ac (W.hFM_ne_follow ra hraI a c (val_orEnd_adj W ra a ha_ra.symm) hc_fra)
    · exact absurd hfm_ac (W.hFM_ne_follow rb hrbI a c ha_frb (val_orEnd_adj W rb c hc_rb.symm))
    · rfl
  rw [hj2_eq] at hfm_ac
  obtain ⟨k, hfm_bc⟩ := W.hFM_exists b c hbc
  have hk_ne_h2 : k ≠ h2 := fun e => W.hFM_tri h2 a b c hfm_ab hfm_ac (e ▸ hfm_bc)
  have hk_nea : k ≠ W.follow ra := fun e => W.hFM_ne_follow ra hraI b c (val_orEnd_adj W ra b hb_ra.symm) hc_fra (e ▸ hfm_bc)
  have hk_neb : k ≠ W.follow rb := fun e => W.hFM_ne_follow rb hrbI b c hb_frb (val_orEnd_adj W rb c hc_rb.symm) (e ▸ hfm_bc)
  have hb_eq : W.bound b = {W.follow ra, h2, k} :=
    bound_eq_three_of_mem W hb_le hh2_nea.symm hk_nea.symm hk_ne_h2.symm
      (W.hfollow_mem ra hraI b hbT hb_ra) (W.hFM_mem_bound h2 a b hfm_ab).2 (W.hFM_mem_bound k b c hfm_bc).1
  have hc_eq : W.bound c = {W.follow rb, h2, k} :=
    bound_eq_three_of_mem W hc_le hh2_neb.symm hk_neb.symm hk_ne_h2.symm
      (W.hfollow_mem rb hrbI c hcT hc_rb) (W.hFM_mem_bound h2 a c hfm_ac).2 (W.hFM_mem_bound k b c hfm_bc).2
  have hb3 : 3 ≤ (W.bound b).card := by
    rw [hb_eq, Finset.card_insert_of_notMem (by simp [hh2_nea.symm, hk_nea.symm]), Finset.card_pair hk_ne_h2.symm]
  have hc3 : 3 ≤ (W.bound c).card := by
    rw [hc_eq, Finset.card_insert_of_notMem (by simp [hh2_neb.symm, hk_neb.symm]), Finset.card_pair hk_ne_h2.symm]
  obtain ⟨e1, e2, he12, hmem, hnotFM, _⟩ := W.htwoSharedExits he1 {b, c}
    (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact ⟨hbT, hkb, hb3⟩
        · exact ⟨hcT, hkc, hc3⟩)
    ⟨b, by simp, c, by simp, hbc_or⟩
  have hmust : ∀ e : Fin W.s, e ∈ W.bound b → e ∈ W.bound c → ¬ W.isFM e b c → e = h2 := by
    intro e heb hec hnf
    rw [hb_eq] at heb; rw [hc_eq] at hec
    simp only [Finset.mem_insert, Finset.mem_singleton] at heb hec
    rcases heb with rfl | rfl | rfl
    · rcases hec with h | h | h
      · exact absurd h hfrab
      · exact absurd h.symm hh2_nea
      · exact absurd h.symm hk_nea
    · rfl
    · exact absurd hfm_bc hnf
  exact he12 ((hmust e1 (hmem b (by simp)).1 (hmem c (by simp)).1 (hnotFM b (by simp) c (by simp)).1).trans
    (hmust e2 (hmem b (by simp)).2 (hmem c (by simp)).2 (hnotFM b (by simp) c (by simp)).2).symm)

lemma q7Dist1a (he1 : W.extra = 1)
    (u v a b c ra rb : Fin (n + n))
    (huT : u ∈ W.T) (hvT : v ∈ W.T) (haT : a ∈ W.T) (hbT : b ∈ W.T)
    (hku : kv W u = 1) (hkv : kv W v = 1) (hka : kv W a = 1) (hkb : kv W b = 1)
    (huv_or : W.orEnd u ≠ W.orEnd v)
    (hraI : ra ∉ W.T) (hrbI : rb ∉ W.T) (hrab : W.orEnd ra ≠ W.orEnd rb)
    (hura : W.G.Adj u ra) (hurb : W.G.Adj u rb) (hvra : W.G.Adj v ra) (hvrb : W.G.Adj v rb)
    (huv : W.G.Adj u v) (hva : W.G.Adj v a) (hub : W.G.Adj u b) (hac : W.G.Adj a c) (hbc : W.G.Adj b c)
    (ha_ra : W.G.Adj a ra) (hb_rb : W.G.Adj b rb)
    (ha_frb : W.valOn a (W.orEnd rb) = false) (hb_fra : W.valOn b (W.orEnd ra) = false)
    (hc_fra : W.valOn c (W.orEnd ra) = false) (hc_frb : W.valOn c (W.orEnd rb) = false) : False := by
  have hfrab : W.follow ra ≠ W.follow rb := fun e => hrab (W.hfollow_inj ra hraI rb hrbI e)
  have hu_le : (W.bound u).card ≤ 3 := by have := W.hbound_card u huT; change (W.bound u).card ≤ 1 + kv W u + W.extra at this; omega
  have hv_le : (W.bound v).card ≤ 3 := by have := W.hbound_card v hvT; change (W.bound v).card ≤ 1 + kv W v + W.extra at this; omega
  have ha_le : (W.bound a).card ≤ 3 := by have := W.hbound_card a haT; change (W.bound a).card ≤ 1 + kv W a + W.extra at this; omega
  have hb_le : (W.bound b).card ≤ 3 := by have := W.hbound_card b hbT; change (W.bound b).card ≤ 1 + kv W b + W.extra at this; omega
  obtain ⟨h, hfm_uv⟩ := W.hFM_exists u v huv
  have hh_nea : h ≠ W.follow ra := fun e => W.hFM_ne_follow ra hraI u v (val_orEnd_adj W ra u hura.symm) (val_orEnd_adj W ra v hvra.symm) (e ▸ hfm_uv)
  have hh_neb : h ≠ W.follow rb := fun e => W.hFM_ne_follow rb hrbI u v (val_orEnd_adj W rb u hurb.symm) (val_orEnd_adj W rb v hvrb.symm) (e ▸ hfm_uv)
  have hu_eq : W.bound u = {W.follow ra, W.follow rb, h} :=
    bound_eq_three_of_mem W hu_le hfrab hh_nea.symm hh_neb.symm
      (W.hfollow_mem ra hraI u huT hura) (W.hfollow_mem rb hrbI u huT hurb) (W.hFM_mem_bound h u v hfm_uv).1
  have hv_eq : W.bound v = {W.follow ra, W.follow rb, h} :=
    bound_eq_three_of_mem W hv_le hfrab hh_nea.symm hh_neb.symm
      (W.hfollow_mem ra hraI v hvT hvra) (W.hfollow_mem rb hrbI v hvT hvrb) (W.hFM_mem_bound h u v hfm_uv).2
  have hu3 : 3 ≤ (W.bound u).card := by
    rw [hu_eq, Finset.card_insert_of_notMem (by simp [hfrab, hh_nea.symm]), Finset.card_pair hh_neb.symm]
  have hv3 : 3 ≤ (W.bound v).card := by
    rw [hv_eq, Finset.card_insert_of_notMem (by simp [hfrab, hh_nea.symm]), Finset.card_pair hh_neb.symm]
  obtain ⟨j1, hfm_va⟩ := W.hFM_exists v a hva
  have hj1_eq : j1 = h := by
    have hm := (W.hFM_mem_bound j1 v a hfm_va).1
    rw [hv_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact absurd hfm_va (W.hFM_ne_follow ra hraI v a (val_orEnd_adj W ra v hvra.symm) (val_orEnd_adj W ra a ha_ra.symm))
    · exact absurd hfm_va (W.hFM_ne_follow rb hrbI v a (val_orEnd_adj W rb v hvrb.symm) ha_frb)
    · rfl
  rw [hj1_eq] at hfm_va
  obtain ⟨j2, hfm_ub⟩ := W.hFM_exists u b hub
  have hj2_eq : j2 = h := by
    have hm := (W.hFM_mem_bound j2 u b hfm_ub).1
    rw [hu_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact absurd hfm_ub (W.hFM_ne_follow ra hraI u b (val_orEnd_adj W ra u hura.symm) hb_fra)
    · exact absurd hfm_ub (W.hFM_ne_follow rb hrbI u b (val_orEnd_adj W rb u hurb.symm) (val_orEnd_adj W rb b hb_rb.symm))
    · rfl
  rw [hj2_eq] at hfm_ub
  have hsub_of_uv : ∀ x : Fin (n + n), x ∈ W.T → kv W x = 1 → (W.bound x).card ≤ 3 →
      W.follow ra ∈ W.bound x ∨ W.follow rb ∈ W.bound x → h ∈ W.bound x →
      W.bound x ⊆ {W.follow ra, W.follow rb, h} := by
    intro x hxT hkx hx_le hrx hhx
    by_cases hx3 : 3 ≤ (W.bound x).card
    · obtain ⟨e1, e2, he12, hmem, hnotFM, _⟩ := W.htwoSharedExits he1 {u, v, x}
        (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact ⟨huT, hku, hu3⟩
            · exact ⟨hvT, hkv, hv3⟩
            · exact ⟨hxT, hkx, hx3⟩)
        ⟨u, by simp, v, by simp, huv_or⟩
      have h12 : ∀ e : Fin W.s, e ∈ W.bound u → ¬ W.isFM e u v → e = W.follow ra ∨ e = W.follow rb := by
        intro e he hnf; rw [hu_eq] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hfm_uv hnf
      have hboth : W.follow ra ∈ W.bound x ∧ W.follow rb ∈ W.bound x := by
        rcases h12 e1 (hmem u (by simp)).1 (hnotFM u (by simp) v (by simp)).1 with rfl | rfl <;>
        rcases h12 e2 (hmem u (by simp)).2 (hnotFM u (by simp) v (by simp)).2 with h2 | h2
        · exact absurd h2.symm he12
        · exact ⟨(hmem x (by simp)).1, h2 ▸ (hmem x (by simp)).2⟩
        · exact ⟨h2 ▸ (hmem x (by simp)).2, (hmem x (by simp)).1⟩
        · exact absurd h2.symm he12
      rw [bound_eq_three_of_mem W hx_le hfrab hh_nea.symm hh_neb.symm hboth.1 hboth.2 hhx]
    · rcases hrx with hrx | hrx
      · rw [bound_eq_two_of_mem W (by omega) hh_nea.symm hrx hhx]
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> simp
      · rw [bound_eq_two_of_mem W (by omega) hh_neb.symm hrx hhx]
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> simp
  have ha_sub := hsub_of_uv a haT hka ha_le (Or.inl (W.hfollow_mem ra hraI a haT ha_ra)) (W.hFM_mem_bound h v a hfm_va).2
  have hb_sub := hsub_of_uv b hbT hkb hb_le (Or.inr (W.hfollow_mem rb hrbI b hbT hb_rb)) (W.hFM_mem_bound h u b hfm_ub).2
  obtain ⟨k1, hfm_ac⟩ := W.hFM_exists a c hac
  have hk1_eq : k1 = h := by
    have hm := ha_sub (W.hFM_mem_bound k1 a c hfm_ac).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact absurd hfm_ac (W.hFM_ne_follow ra hraI a c (val_orEnd_adj W ra a ha_ra.symm) hc_fra)
    · exact absurd hfm_ac (W.hFM_ne_follow rb hrbI a c ha_frb hc_frb)
    · rfl
  obtain ⟨k2, hfm_bc⟩ := W.hFM_exists b c hbc
  have hk2_eq : k2 = h := by
    have hm := hb_sub (W.hFM_mem_bound k2 b c hfm_bc).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact absurd hfm_bc (W.hFM_ne_follow ra hraI b c hb_fra hc_fra)
    · exact absurd hfm_bc (W.hFM_ne_follow rb hrbI b c (val_orEnd_adj W rb b hb_rb.symm) hc_frb)
    · rfl
  exact W.hFM_four h u v a b c hfm_uv hfm_va hfm_ub (hk1_eq ▸ hfm_ac) (hk2_eq ▸ hfm_bc)

lemma q7Dist1b (he1 : W.extra = 1)
    (u v a b c ra rb : Fin (n + n))
    (huT : u ∈ W.T) (hvT : v ∈ W.T) (haT : a ∈ W.T) (hbT : b ∈ W.T)
    (hku : kv W u = 1) (hkv : kv W v = 1) (hka : kv W a = 1) (hkb : kv W b = 1)
    (huv_or : W.orEnd u ≠ W.orEnd v)
    (hraI : ra ∉ W.T) (hrbI : rb ∉ W.T) (hrab : W.orEnd ra ≠ W.orEnd rb)
    (hura : W.G.Adj u ra) (hurb : W.G.Adj u rb) (hvra : W.G.Adj v ra) (hvrb : W.G.Adj v rb)
    (huv : W.G.Adj u v) (hua : W.G.Adj u a) (hab : W.G.Adj a b) (hac : W.G.Adj a c) (hbc : W.G.Adj b c)
    (ha_ra : W.G.Adj a ra) (hb_rb : W.G.Adj b rb)
    (ha_frb : W.valOn a (W.orEnd rb) = false) (hb_fra : W.valOn b (W.orEnd ra) = false)
    (hc_fra : W.valOn c (W.orEnd ra) = false) (hc_frb : W.valOn c (W.orEnd rb) = false) : False := by
  have hfrab : W.follow ra ≠ W.follow rb := fun e => hrab (W.hfollow_inj ra hraI rb hrbI e)
  have hu_le : (W.bound u).card ≤ 3 := by have := W.hbound_card u huT; change (W.bound u).card ≤ 1 + kv W u + W.extra at this; omega
  have hv_le : (W.bound v).card ≤ 3 := by have := W.hbound_card v hvT; change (W.bound v).card ≤ 1 + kv W v + W.extra at this; omega
  have ha_le : (W.bound a).card ≤ 3 := by have := W.hbound_card a haT; change (W.bound a).card ≤ 1 + kv W a + W.extra at this; omega
  have hb_le : (W.bound b).card ≤ 3 := by have := W.hbound_card b hbT; change (W.bound b).card ≤ 1 + kv W b + W.extra at this; omega
  obtain ⟨h, hfm_uv⟩ := W.hFM_exists u v huv
  have hh_nea : h ≠ W.follow ra := fun e => W.hFM_ne_follow ra hraI u v (val_orEnd_adj W ra u hura.symm) (val_orEnd_adj W ra v hvra.symm) (e ▸ hfm_uv)
  have hh_neb : h ≠ W.follow rb := fun e => W.hFM_ne_follow rb hrbI u v (val_orEnd_adj W rb u hurb.symm) (val_orEnd_adj W rb v hvrb.symm) (e ▸ hfm_uv)
  have hu_eq : W.bound u = {W.follow ra, W.follow rb, h} :=
    bound_eq_three_of_mem W hu_le hfrab hh_nea.symm hh_neb.symm
      (W.hfollow_mem ra hraI u huT hura) (W.hfollow_mem rb hrbI u huT hurb) (W.hFM_mem_bound h u v hfm_uv).1
  have hv_eq : W.bound v = {W.follow ra, W.follow rb, h} :=
    bound_eq_three_of_mem W hv_le hfrab hh_nea.symm hh_neb.symm
      (W.hfollow_mem ra hraI v hvT hvra) (W.hfollow_mem rb hrbI v hvT hvrb) (W.hFM_mem_bound h u v hfm_uv).2
  have hu3 : 3 ≤ (W.bound u).card := by
    rw [hu_eq, Finset.card_insert_of_notMem (by simp [hfrab, hh_nea.symm]), Finset.card_pair hh_neb.symm]
  have hv3 : 3 ≤ (W.bound v).card := by
    rw [hv_eq, Finset.card_insert_of_notMem (by simp [hfrab, hh_nea.symm]), Finset.card_pair hh_neb.symm]
  obtain ⟨j0, hfm_ua⟩ := W.hFM_exists u a hua
  have hj0_eq : j0 = h := by
    have hm := (W.hFM_mem_bound j0 u a hfm_ua).1
    rw [hu_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact absurd hfm_ua (W.hFM_ne_follow ra hraI u a (val_orEnd_adj W ra u hura.symm) (val_orEnd_adj W ra a ha_ra.symm))
    · exact absurd hfm_ua (W.hFM_ne_follow rb hrbI u a (val_orEnd_adj W rb u hurb.symm) ha_frb)
    · rfl
  rw [hj0_eq] at hfm_ua
  have ha_sub : W.bound a ⊆ {W.follow ra, W.follow rb, h} := by
    by_cases ha3 : 3 ≤ (W.bound a).card
    · obtain ⟨e1, e2, he12, hmem, hnotFM, _⟩ := W.htwoSharedExits he1 {u, v, a}
        (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact ⟨huT, hku, hu3⟩
            · exact ⟨hvT, hkv, hv3⟩
            · exact ⟨haT, hka, ha3⟩)
        ⟨u, by simp, v, by simp, huv_or⟩
      have h12 : ∀ e : Fin W.s, e ∈ W.bound u → ¬ W.isFM e u v → e = W.follow ra ∨ e = W.follow rb := by
        intro e he hnf; rw [hu_eq] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hfm_uv hnf
      have hboth : W.follow ra ∈ W.bound a ∧ W.follow rb ∈ W.bound a := by
        rcases h12 e1 (hmem u (by simp)).1 (hnotFM u (by simp) v (by simp)).1 with rfl | rfl <;>
        rcases h12 e2 (hmem u (by simp)).2 (hnotFM u (by simp) v (by simp)).2 with h2 | h2
        · exact absurd h2.symm he12
        · exact ⟨(hmem a (by simp)).1, h2 ▸ (hmem a (by simp)).2⟩
        · exact ⟨h2 ▸ (hmem a (by simp)).2, (hmem a (by simp)).1⟩
        · exact absurd h2.symm he12
      rw [bound_eq_three_of_mem W ha_le hfrab hh_nea.symm hh_neb.symm hboth.1 hboth.2 (W.hFM_mem_bound h u a hfm_ua).2]
    · rw [bound_eq_two_of_mem W (by omega) hh_nea.symm (W.hfollow_mem ra hraI a haT ha_ra) (W.hFM_mem_bound h u a hfm_ua).2]
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl <;> simp
  obtain ⟨j1, hfm_ab⟩ := W.hFM_exists a b hab
  have hj1_eq : j1 = h := by
    have hm := ha_sub (W.hFM_mem_bound j1 a b hfm_ab).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact absurd hfm_ab (W.hFM_ne_follow ra hraI a b (val_orEnd_adj W ra a ha_ra.symm) hb_fra)
    · exact absurd hfm_ab (W.hFM_ne_follow rb hrbI a b ha_frb (val_orEnd_adj W rb b hb_rb.symm))
    · rfl
  rw [hj1_eq] at hfm_ab
  obtain ⟨j2, hfm_ac⟩ := W.hFM_exists a c hac
  have hj2_eq : j2 = h := by
    have hm := ha_sub (W.hFM_mem_bound j2 a c hfm_ac).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact absurd hfm_ac (W.hFM_ne_follow ra hraI a c (val_orEnd_adj W ra a ha_ra.symm) hc_fra)
    · exact absurd hfm_ac (W.hFM_ne_follow rb hrbI a c ha_frb hc_frb)
    · rfl
  rw [hj2_eq] at hfm_ac
  obtain ⟨k, hfm_bc⟩ := W.hFM_exists b c hbc
  have hk_ne_h : k ≠ h := fun e => W.hFM_tri h a b c hfm_ab hfm_ac (e ▸ hfm_bc)
  have hk_nea : k ≠ W.follow ra := fun e => W.hFM_ne_follow ra hraI b c hb_fra hc_fra (e ▸ hfm_bc)
  have hk_neb : k ≠ W.follow rb := fun e => W.hFM_ne_follow rb hrbI b c (val_orEnd_adj W rb b hb_rb.symm) hc_frb (e ▸ hfm_bc)
  have hb_eq : W.bound b = {W.follow rb, h, k} :=
    bound_eq_three_of_mem W hb_le hh_neb.symm hk_neb.symm hk_ne_h.symm
      (W.hfollow_mem rb hrbI b hbT hb_rb) (W.hFM_mem_bound h a b hfm_ab).2 (W.hFM_mem_bound k b c hfm_bc).1
  have hb3 : 3 ≤ (W.bound b).card := by
    rw [hb_eq, Finset.card_insert_of_notMem (by simp [hh_neb.symm, hk_neb.symm]), Finset.card_pair hk_ne_h.symm]
  obtain ⟨e1, e2, he12, hmem, hnotFM, _⟩ := W.htwoSharedExits he1 {u, v, b}
    (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨huT, hku, hu3⟩
        · exact ⟨hvT, hkv, hv3⟩
        · exact ⟨hbT, hkb, hb3⟩)
    ⟨u, by simp, v, by simp, huv_or⟩
  have hmust : ∀ e : Fin W.s, e ∈ W.bound u → e ∈ W.bound b → ¬ W.isFM e u v → e = W.follow rb := by
    intro e heu heb hnf
    rw [hu_eq] at heu; rw [hb_eq] at heb
    simp only [Finset.mem_insert, Finset.mem_singleton] at heu heb
    rcases heu with rfl | rfl | rfl
    · rcases heb with h' | h' | h'
      · exact absurd h' hfrab
      · exact absurd h'.symm hh_nea
      · exact absurd h'.symm hk_nea
    · rfl
    · exact absurd hfm_uv hnf
  exact he12 ((hmust e1 (hmem u (by simp)).1 (hmem b (by simp)).1 (hnotFM u (by simp) v (by simp)).1).trans
    (hmust e2 (hmem u (by simp)).2 (hmem b (by simp)).2 (hnotFM u (by simp) v (by simp)).2).symm)

end CoreTools

section CtxAndMatching

lemma zmod_cast_ne {n : ℕ} [NeZero n] {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    ((a : ℕ) : ZMod n) ≠ ((b : ℕ) : ZMod n) := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact hab hv

lemma zmod_add_one_ne {n : ℕ} [NeZero n] (hn : 5 ≤ n) (i : ZMod n) : i + 1 ≠ i := by
  intro h
  have h1 : ((1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
    have : (1 : ZMod n) = 0 := by
      have := add_left_cancel (show i + 1 = i + 0 by simpa using h)
      exact this
    simpa using this
  exact zmod_cast_ne (by omega) (by omega) (by omega) h1

lemma zmod_sub_one_ne {n : ℕ} [NeZero n] (hn : 5 ≤ n) (i : ZMod n) : i - 1 ≠ i := by
  intro h
  exact zmod_add_one_ne hn (i - 1) (by simpa [sub_add_cancel] using h.symm)

lemma zmod_sub_one_ne_add_one {n : ℕ} [NeZero n] (hn : 5 ≤ n) (i : ZMod n) : i - 1 ≠ i + 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
    have h0 : (i + 1) - (i - 1) = 0 := sub_eq_zero.mpr h.symm
    have h1 : (i + 1) - (i - 1) = (2 : ZMod n) := by ring
    rw [h1] at h0
    simpa using h0
  exact zmod_cast_ne (by omega) (by omega) (by omega) h2

lemma zmod_add_two_ne {n : ℕ} [NeZero n] (hn : 5 ≤ n) (i : ZMod n) : i + 2 ≠ i := by
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
    have : (2 : ZMod n) = 0 := add_left_cancel (show i + 2 = i + 0 by simpa using h)
    simpa using this
  exact zmod_cast_ne (by omega) (by omega) (by omega) h2

lemma zmod_add_two_ne_add_one {n : ℕ} [NeZero n] (hn : 5 ≤ n) (i : ZMod n) : i + 2 ≠ i + 1 := by
  intro h
  have h1 : (i + 1) + 1 = i + 1 := by
    have : i + 2 = (i + 1) + 1 := by ring
    rwa [← this]
  exact zmod_add_one_ne hn (i + 1) h1

lemma zmod_neg_one_ne_one {n : ℕ} [NeZero n] (hn : 5 ≤ n) : (-1 : ZMod n) ≠ 1 := by
  simpa using zmod_sub_one_ne_add_one hn (0 : ZMod n)

lemma zmod_neg_one_ne_zero {n : ℕ} [NeZero n] (hn : 5 ≤ n) : (-1 : ZMod n) ≠ 0 := by
  simpa using zmod_sub_one_ne hn (0 : ZMod n)

lemma zmod_one_ne_zero {n : ℕ} [NeZero n] (hn : 5 ≤ n) : (1 : ZMod n) ≠ 0 := by
  simpa using zmod_add_one_ne hn (0 : ZMod n)

structure Ctx (n : ℕ) [NeZero n] (W : SatWitness n) where
  Lx : ZMod n → Fin (n + n)
  Ry : ZMod n → Fin (n + n)
  hLx_inj : Function.Injective Lx
  hRy_inj : Function.Injective Ry
  hdisj : ∀ i j : ZMod n, Lx i ≠ Ry j
  hcover : ∀ v : Fin (n + n), (∃ i, v = Lx i) ∨ (∃ j, v = Ry j)
  hcross : ∀ i j : ZMod n, W.G.Adj (Lx i) (Ry j) ↔ j ≠ i ∧ j ≠ i + 1

def Ctx.std {n : ℕ} [NeZero n] (hn : 5 ≤ n) (W : SatWitness n) : Ctx n W where
  Lx i := Lvert ⟨i.val, i.val_lt⟩
  Ry j := Rvert ⟨j.val, j.val_lt⟩
  hLx_inj a b h := by
    have hv : a.val = b.val := congrArg Fin.val (Lvert_inj h)
    exact ZMod.val_injective n hv
  hRy_inj a b h := by
    have hv : a.val = b.val := congrArg Fin.val (Rvert_inj h)
    exact ZMod.val_injective n hv
  hdisj i j := Lvert_ne_Rvert _ _
  hcover v := by
    by_cases hv : v.val < n
    · left; refine ⟨(v.val : ZMod n), Fin.ext ?_⟩
      simp [Lvert, ZMod.val_natCast_of_lt hv]
    · right; refine ⟨((v.val - n : ℕ) : ZMod n), Fin.ext ?_⟩
      simp only [Rvert, ZMod.val_natCast_of_lt (by omega : v.val - n < n)]
      omega
  hcross i j := by
    rw [W.hcross]
    have h1 : (⟨j.val, j.val_lt⟩ : Fin n) ≠ ⟨i.val, i.val_lt⟩ ↔ j ≠ i := by
      constructor
      · intro h e; subst e; exact h rfl
      · intro h e; exact h (ZMod.val_injective n (congrArg Fin.val e))
    have h2 : j.val ≠ (i.val + 1) % n ↔ j ≠ i + 1 := by
      have h1val : (1 : ZMod n).val = 1 := by
        simpa using ZMod.val_natCast_of_lt (n := n) (by omega : 1 < n)
      have hi1 : (i + 1).val = (i.val + 1) % n := by
        rw [ZMod.val_add, h1val]
      rw [← hi1]
      exact ⟨fun h e => h (congrArg ZMod.val e), fun h e => h (ZMod.val_injective n e)⟩
    exact and_congr h1 h2

def Ctx.rot {n : ℕ} [NeZero n] {W : SatWitness n} (c : Ctx n W) (k : ZMod n) : Ctx n W where
  Lx i := c.Lx (i + k)
  Ry j := c.Ry (j + k)
  hLx_inj a b h := add_right_cancel (c.hLx_inj h)
  hRy_inj a b h := add_right_cancel (c.hRy_inj h)
  hdisj i j := c.hdisj (i + k) (j + k)
  hcover v := by
    rcases c.hcover v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · left; exact ⟨i - k, by simp⟩
    · right; exact ⟨j - k, by simp⟩
  hcross i j := by
    rw [c.hcross]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun e => h1 (by rw [e]), fun e => h2 (by rw [e]; abel)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun e => h1 (add_right_cancel e), fun e => h2 (add_right_cancel (show j + k = (i + 1) + k by simpa [add_assoc, add_comm] using e))⟩

def Ctx.swap {n : ℕ} [NeZero n] {W : SatWitness n} (c : Ctx n W) : Ctx n W where
  Lx i := c.Ry (-i)
  Ry j := c.Lx (-j)
  hLx_inj a b h := neg_inj.mp (c.hRy_inj h)
  hRy_inj a b h := neg_inj.mp (c.hLx_inj h)
  hdisj i j := (c.hdisj (-j) (-i)).symm
  hcover v := by
    rcases c.hcover v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · right; exact ⟨-i, by simp⟩
    · left; exact ⟨-j, by simp⟩
  hcross i j := by
    rw [W.G.adj_comm, c.hcross]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun e => h1 (by rw [e]), fun e => h2 ?_⟩
      rw [e]; abel
    · rintro ⟨h1, h2⟩
      refine ⟨fun e => h1 (neg_inj.mp e).symm, fun e => h2 ?_⟩
      have h0 : j - (i + 1) = (-i) - (-j + 1) := by abel
      exact sub_eq_zero.mp (h0.trans (sub_eq_zero.mpr e))

def Ctx.reflect {n : ℕ} [NeZero n] {W : SatWitness n} (c : Ctx n W) : Ctx n W where
  Lx i := c.Lx (-i)
  Ry j := c.Ry (1 - j)
  hLx_inj a b h := neg_inj.mp (c.hLx_inj h)
  hRy_inj a b h := by
    have h1 := c.hRy_inj h
    have h2 : a - b = (1 - b) - (1 - a) := by abel
    exact sub_eq_zero.mp (h2.trans (sub_eq_zero.mpr h1.symm))
  hdisj i j := c.hdisj (-i) (1 - j)
  hcover v := by
    rcases c.hcover v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · left; exact ⟨-i, by simp⟩
    · right; exact ⟨1 - j, by simp⟩
  hcross i j := by
    rw [c.hcross]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun e => h2 (by rw [e]; abel), fun e => h1 (by rw [e]; abel)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun e => h2 ?_, fun e => h1 ?_⟩
      · have h0 : j - (i + 1) = (-i) - (1 - j) := by abel
        exact sub_eq_zero.mp (h0.trans (sub_eq_zero.mpr e.symm))
      · have h0 : j - i = (-i + 1) - (1 - j) := by abel
        exact sub_eq_zero.mp (h0.trans (sub_eq_zero.mpr e.symm))

section CtxProps

variable {n : ℕ} [NeZero n] {W : SatWitness n} (c : Ctx n W)

lemma Lx_sep (hn : 5 ≤ n) (a b : ZMod n) (hab : a ≠ b) :
    ∃ z : ZMod n, W.G.Adj (c.Lx a) (c.Ry z) ∧ ¬ W.G.Adj (c.Lx b) (c.Ry z) := by
  by_cases hba : b ≠ a + 1
  · refine ⟨b, (c.hcross a b).mpr ⟨hab.symm, hba⟩, ?_⟩
    rw [c.hcross]; simp
  · push Not at hba
    refine ⟨a + 2, (c.hcross a (a + 2)).mpr ⟨zmod_add_two_ne hn a, zmod_add_two_ne_add_one hn a⟩, ?_⟩
    rw [c.hcross, hba]
    intro h; exact h.2 (by ring)

lemma Ry_sep (hn : 5 ≤ n) (a b : ZMod n) (hab : a ≠ b) :
    ∃ z : ZMod n, W.G.Adj (c.Ry a) (c.Lx z) ∧ ¬ W.G.Adj (c.Ry b) (c.Lx z) := by
  obtain ⟨z, h1, h2⟩ := Lx_sep c.swap hn (-a) (-b) (fun e => hab (neg_inj.mp e))
  refine ⟨-z, ?_, ?_⟩
  · simpa [Ctx.swap] using h1
  · simpa [Ctx.swap] using h2

lemma val_orEnd_Lx_ne (hn : 5 ≤ n) {a b : ZMod n} (hab : a ≠ b) :
    W.valOn (c.Lx b) (W.orEnd (c.Lx a)) = false := by
  obtain ⟨z, h1, h2⟩ := Lx_sep c hn a b hab
  exact val_orEnd_sep W (c.Lx a) (c.Lx b) (c.Ry z) h1 h2

lemma val_orEnd_Ry_ne (hn : 5 ≤ n) {a b : ZMod n} (hab : a ≠ b) :
    W.valOn (c.Ry b) (W.orEnd (c.Ry a)) = false := by
  obtain ⟨z, h1, h2⟩ := Ry_sep c hn a b hab
  exact val_orEnd_sep W (c.Ry a) (c.Ry b) (c.Lx z) h1 h2

lemma orEnd_Lx_inj (hn : 5 ≤ n) {a b : ZMod n} (h : W.orEnd (c.Lx a) = W.orEnd (c.Lx b)) : a = b := by
  by_contra hne
  have hf := val_orEnd_Lx_ne c hn hne
  rw [h, W.hself_orEnd] at hf
  cases hf

lemma orEnd_Ry_inj (hn : 5 ≤ n) {a b : ZMod n} (h : W.orEnd (c.Ry a) = W.orEnd (c.Ry b)) : a = b := by
  by_contra hne
  have hf := val_orEnd_Ry_ne c hn hne
  rw [h, W.hself_orEnd] at hf
  cases hf

lemma val_orEnd_Lx_Ry_idx {i j : ZMod n} (h : W.valOn (c.Ry j) (W.orEnd (c.Lx i)) = true) :
    j = i ∨ j = i + 1 := by
  by_contra hnot
  push Not at hnot
  have hadj : W.G.Adj (c.Lx i) (c.Ry j) := (c.hcross i j).mpr hnot
  rw [val_orEnd_adj W (c.Lx i) (c.Ry j) hadj] at h
  cases h

lemma val_orEnd_Ry_Lx_idx {i j : ZMod n} (h : W.valOn (c.Lx i) (W.orEnd (c.Ry j)) = true) :
    j = i ∨ j = i + 1 := by
  by_contra hnot
  push Not at hnot
  have hadj : W.G.Adj (c.Ry j) (c.Lx i) := ((c.hcross i j).mpr hnot).symm
  rw [val_orEnd_adj W (c.Ry j) (c.Lx i) hadj] at h
  cases h

lemma matched_idx {i j : ZMod n} (h : W.orEnd (c.Lx i) = W.orEnd (c.Ry j)) :
    j = i ∨ j = i + 1 := by
  apply val_orEnd_Lx_Ry_idx c
  rw [h]; exact W.hself_orEnd (c.Ry j)

lemma dom_Lx_by_Ry {i j : ZMod n} (h : W.valOn (c.Ry j) (W.orEnd (c.Lx i)) = true) :
    ∀ u, W.G.Adj (c.Lx i) u → W.G.Adj (c.Ry j) u := by
  rcases W.hdom (c.Lx i) (c.Ry j) h with heq | ⟨_, hsub⟩
  · exact absurd heq (c.hdisj i j)
  · exact hsub

lemma dom_Ry_by_Lx {i j : ZMod n} (h : W.valOn (c.Lx i) (W.orEnd (c.Ry j)) = true) :
    ∀ u, W.G.Adj (c.Ry j) u → W.G.Adj (c.Lx i) u := by
  rcases W.hdom (c.Ry j) (c.Lx i) h with heq | ⟨_, hsub⟩
  · exact absurd heq.symm (c.hdisj i j)
  · exact hsub

lemma matched_type0_Ry_adj {i k : ZMod n} (hm : W.orEnd (c.Lx i) = W.orEnd (c.Ry i))
    (hk1 : k ≠ i) (hk2 : k ≠ i + 1) : W.G.Adj (c.Ry i) (c.Ry k) := by
  have hdom := dom_Lx_by_Ry c (by rw [hm]; exact W.hself_orEnd _)
  exact hdom (c.Ry k) ((c.hcross i k).mpr ⟨hk1, hk2⟩)

lemma matched_type0_Ry_not_adj {i : ZMod n} (hm : W.orEnd (c.Lx i) = W.orEnd (c.Ry i)) :
    ¬ W.G.Adj (c.Ry i) (c.Ry (i + 1)) := by
  intro hadj
  have hdom := dom_Ry_by_Lx c (by rw [← hm]; exact W.hself_orEnd _)
  have h1 := hdom (c.Ry (i + 1)) hadj
  exact ((c.hcross i (i + 1)).mp h1).2 rfl

lemma matched_type0_Lx_adj {i k : ZMod n} (hm : W.orEnd (c.Lx i) = W.orEnd (c.Ry i))
    (hk1 : k ≠ i) (hk2 : k ≠ i - 1) : W.G.Adj (c.Lx i) (c.Lx k) := by
  have hdom := dom_Ry_by_Lx c (by rw [← hm]; exact W.hself_orEnd _)
  refine hdom (c.Lx k) (((c.hcross k i).mpr ⟨hk1.symm, ?_⟩).symm)
  intro e; apply hk2; exact eq_sub_of_add_eq e.symm

lemma matched_type0_Lx_not_adj {i : ZMod n} (hm : W.orEnd (c.Lx i) = W.orEnd (c.Ry i)) :
    ¬ W.G.Adj (c.Lx i) (c.Lx (i - 1)) := by
  intro hadj
  have hdom := dom_Lx_by_Ry c (by rw [hm]; exact W.hself_orEnd _)
  have h1 := (hdom (c.Lx (i - 1)) hadj).symm
  exact ((c.hcross (i - 1) i).mp h1).2 (by abel)

lemma matched_type1_Ry_adj {i k : ZMod n} (hm : W.orEnd (c.Lx i) = W.orEnd (c.Ry (i + 1)))
    (hk1 : k ≠ i) (hk2 : k ≠ i + 1) : W.G.Adj (c.Ry (i + 1)) (c.Ry k) := by
  have hdom := dom_Lx_by_Ry c (by rw [hm]; exact W.hself_orEnd _)
  exact hdom (c.Ry k) ((c.hcross i k).mpr ⟨hk1, hk2⟩)

lemma matched_type1_Ry_not_adj {i : ZMod n} (hm : W.orEnd (c.Lx i) = W.orEnd (c.Ry (i + 1))) :
    ¬ W.G.Adj (c.Ry (i + 1)) (c.Ry i) := by
  intro hadj
  have hdom := dom_Ry_by_Lx c (by rw [← hm]; exact W.hself_orEnd _)
  have h1 := hdom (c.Ry i) hadj
  exact ((c.hcross i i).mp h1).1 rfl

lemma matched_type1_Lx_adj {i k : ZMod n} (hm : W.orEnd (c.Lx i) = W.orEnd (c.Ry (i + 1)))
    (hk1 : k ≠ i) (hk2 : k ≠ i + 1) : W.G.Adj (c.Lx i) (c.Lx k) := by
  have hdom := dom_Ry_by_Lx c (by rw [← hm]; exact W.hself_orEnd _)
  refine hdom (c.Lx k) (((c.hcross k (i + 1)).mpr ⟨hk2.symm, ?_⟩).symm)
  intro e; apply hk1; exact add_right_cancel e.symm

lemma matched_type1_Lx_not_adj {i : ZMod n} (hm : W.orEnd (c.Lx i) = W.orEnd (c.Ry (i + 1))) :
    ¬ W.G.Adj (c.Lx i) (c.Lx (i + 1)) := by
  intro hadj
  have hdom := dom_Lx_by_Ry c (by rw [hm]; exact W.hself_orEnd _)
  have h1 := (hdom (c.Lx (i + 1)) hadj).symm
  exact ((c.hcross (i + 1) (i + 1)).mp h1).1 rfl

lemma matched_type0_forbids_nextR (hn : 5 ≤ n) {i : ZMod n}
    (hm : W.orEnd (c.Lx i) = W.orEnd (c.Ry i)) :
    ∀ i' : ZMod n, W.orEnd (c.Lx i') ≠ W.orEnd (c.Ry (i + 1)) := by
  intro i' hm'
  rcases matched_idx c hm' with h1 | h1
  · have hm1 : W.orEnd (c.Lx (i + 1)) = W.orEnd (c.Ry (i + 1)) := h1 ▸ hm'
    have h2 : i ≠ (i + 1) + 1 := by rw [show (i + 1) + 1 = i + 2 by ring]; exact (zmod_add_two_ne hn i).symm
    have hadj := matched_type0_Ry_adj c hm1 (zmod_add_one_ne hn i).symm h2
    exact matched_type0_Ry_not_adj c hm hadj.symm
  · have hi' : i' = i := add_right_cancel h1.symm
    rw [hi'] at hm'
    exact zmod_add_one_ne hn i (orEnd_Ry_inj c hn (hm'.symm.trans hm))

lemma matched_type1_forbids_nextL (hn : 5 ≤ n) {i : ZMod n}
    (hm : W.orEnd (c.Lx i) = W.orEnd (c.Ry (i + 1))) :
    ∀ j' : ZMod n, W.orEnd (c.Lx (i + 1)) ≠ W.orEnd (c.Ry j') := by
  intro j' hm'
  rcases matched_idx c hm' with h1 | h1
  · subst h1
    exact zmod_add_one_ne hn i (orEnd_Lx_inj c hn (hm'.trans hm.symm))
  · have hm1 : W.orEnd (c.Lx (i + 1)) = W.orEnd (c.Ry ((i + 1) + 1)) := h1 ▸ hm'
    have h2 : i ≠ (i + 1) + 1 := by rw [show (i + 1) + 1 = i + 2 by ring]; exact (zmod_add_two_ne hn i).symm
    have hadj := matched_type1_Lx_adj c hm1 (zmod_add_one_ne hn i).symm h2
    exact matched_type1_Lx_not_adj c hm hadj.symm

def IL : Finset (ZMod n) := Finset.univ.filter (fun i => c.Lx i ∉ W.T)
def IR : Finset (ZMod n) := Finset.univ.filter (fun j => c.Ry j ∉ W.T)
def TL : Finset (ZMod n) := Finset.univ.filter (fun i => c.Lx i ∈ W.T)
def TR : Finset (ZMod n) := Finset.univ.filter (fun j => c.Ry j ∈ W.T)

def matchAllL : Finset (ZMod n) :=
  Finset.univ.filter (fun i => ∃ j : ZMod n, W.orEnd (c.Lx i) = W.orEnd (c.Ry j))
def matchAllR : Finset (ZMod n) :=
  Finset.univ.filter (fun j => ∃ i : ZMod n, W.orEnd (c.Lx i) = W.orEnd (c.Ry j))

def ML : Finset (ZMod n) :=
  (TL c).filter (fun i => ∃ j : ZMod n, W.orEnd (c.Lx i) = W.orEnd (c.Ry j))
def MR : Finset (ZMod n) :=
  (TR c).filter (fun j => ∃ i : ZMod n, W.orEnd (c.Lx i) = W.orEnd (c.Ry j))
def UR : Finset (ZMod n) :=
  (TR c).filter (fun j => ¬ ∃ i : ZMod n, W.orEnd (c.Lx i) = W.orEnd (c.Ry j))

lemma mem_IL {i : ZMod n} : i ∈ IL c ↔ c.Lx i ∉ W.T := by simp [IL]
lemma mem_IR {j : ZMod n} : j ∈ IR c ↔ c.Ry j ∉ W.T := by simp [IR]
lemma mem_TL {i : ZMod n} : i ∈ TL c ↔ c.Lx i ∈ W.T := by simp [TL]
lemma mem_TR {j : ZMod n} : j ∈ TR c ↔ c.Ry j ∈ W.T := by simp [TR]
lemma mem_ML {i : ZMod n} : i ∈ ML c ↔ c.Lx i ∈ W.T ∧ ∃ j : ZMod n, W.orEnd (c.Lx i) = W.orEnd (c.Ry j) := by
  simp [ML, TL]
lemma mem_MR {j : ZMod n} : j ∈ MR c ↔ c.Ry j ∈ W.T ∧ ∃ i : ZMod n, W.orEnd (c.Lx i) = W.orEnd (c.Ry j) := by
  simp [MR, TR]
lemma mem_UR {j : ZMod n} : j ∈ UR c ↔ c.Ry j ∈ W.T ∧ ¬ ∃ i : ZMod n, W.orEnd (c.Lx i) = W.orEnd (c.Ry j) := by
  simp [UR, TR]

def gapV (i : ZMod n) : Fin (n + n) :=
  if W.orEnd (c.Lx i) = W.orEnd (c.Ry i) then c.Ry (i + 1) else c.Lx (i + 1)

lemma TL_add_IL : (TL c).card + (IL c).card = n := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod n))) (p := fun i => c.Lx i ∈ W.T)
  simpa [TL, IL, ZMod.card] using h

lemma TR_add_IR : (TR c).card + (IR c).card = n := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod n))) (p := fun j => c.Ry j ∈ W.T)
  simpa [TR, IR, ZMod.card] using h

lemma MR_add_UR_eq_TR : (MR c).card + (UR c).card = (TR c).card := by
  simpa [MR, UR] using Finset.card_filter_add_card_filter_not (s := TR c)
    (p := fun j => ∃ i : ZMod n, W.orEnd (c.Lx i) = W.orEnd (c.Ry j))

lemma matchAllL_card_eq_R (hn : 5 ≤ n) : (matchAllL c).card = (matchAllR c).card := by
  have hL : ((matchAllL c).image (fun i => W.orEnd (c.Lx i))).card = (matchAllL c).card :=
    Finset.card_image_of_injective _ (fun a b h => orEnd_Lx_inj c hn h)
  have hR : ((matchAllR c).image (fun j => W.orEnd (c.Ry j))).card = (matchAllR c).card :=
    Finset.card_image_of_injective _ (fun a b h => orEnd_Ry_inj c hn h)
  have heq : (matchAllL c).image (fun i => W.orEnd (c.Lx i)) = (matchAllR c).image (fun j => W.orEnd (c.Ry j)) := by
    ext w
    simp only [Finset.mem_image, matchAllL, matchAllR, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨j, hij⟩, rfl⟩; exact ⟨j, ⟨i, hij⟩, hij.symm⟩
    · rintro ⟨j, ⟨i, hij⟩, rfl⟩; exact ⟨i, ⟨j, hij⟩, hij⟩
  rw [← hL, ← hR, heq]

lemma ML_card_eq_MR (hn : 5 ≤ n) : (ML c).card = (MR c).card := by
  have hL : ((ML c).image (fun i => W.orEnd (c.Lx i))).card = (ML c).card :=
    Finset.card_image_of_injective _ (fun a b h => orEnd_Lx_inj c hn h)
  have hR : ((MR c).image (fun j => W.orEnd (c.Ry j))).card = (MR c).card :=
    Finset.card_image_of_injective _ (fun a b h => orEnd_Ry_inj c hn h)
  have heq : (ML c).image (fun i => W.orEnd (c.Lx i)) = (MR c).image (fun j => W.orEnd (c.Ry j)) := by
    ext w
    simp only [Finset.mem_image, ML, MR, TL, TR, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨hiT, j, hij⟩, rfl⟩
      exact ⟨j, ⟨(W.horEnd_eq_mem_T _ _ hij).mp hiT, i, hij⟩, hij.symm⟩
    · rintro ⟨j, ⟨hjT, i, hij⟩, rfl⟩
      exact ⟨i, ⟨(W.horEnd_eq_mem_T _ _ hij).mpr hjT, j, hij⟩, hij⟩
  rw [← hL, ← hR, heq]

lemma Simg_card_add_ML (hn : 5 ≤ n) :
    (W.T.image W.orEnd).card + (ML c).card = (TL c).card + (TR c).card := by
  set SL := (TL c).image (fun i => W.orEnd (c.Lx i))
  set SR := (TR c).image (fun j => W.orEnd (c.Ry j))
  have hunion : W.T.image W.orEnd = SL ∪ SR := by
    ext w
    simp only [Finset.mem_image, Finset.mem_union, SL, SR, TL, TR, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hvT, rfl⟩
      rcases c.hcover v with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨i, hvT, rfl⟩
      · exact Or.inr ⟨j, hvT, rfl⟩
    · rintro (⟨i, hiT, rfl⟩ | ⟨j, hjT, rfl⟩)
      · exact ⟨c.Lx i, hiT, rfl⟩
      · exact ⟨c.Ry j, hjT, rfl⟩
  have hinter : SL ∩ SR = (ML c).image (fun i => W.orEnd (c.Lx i)) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_image, SL, SR, ML, TL, TR, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hiT, rfl⟩, ⟨j, _, hjw⟩⟩
      exact ⟨i, ⟨hiT, j, hjw.symm⟩, rfl⟩
    · rintro ⟨i, ⟨hiT, j, hij⟩, rfl⟩
      exact ⟨⟨i, hiT, rfl⟩, ⟨j, (W.horEnd_eq_mem_T _ _ hij).mp hiT, hij.symm⟩⟩
  have h1 := Finset.card_union_add_card_inter SL SR
  rw [← hunion, hinter] at h1
  rw [Finset.card_image_of_injective _ (fun a b h => orEnd_Lx_inj c hn h)] at h1
  rw [Finset.card_image_of_injective _ (fun a b h => orEnd_Lx_inj c hn h)] at h1
  rw [Finset.card_image_of_injective _ (fun a b h => orEnd_Ry_inj c hn h)] at h1
  exact h1

lemma surplus_ineq (hn : 5 ≤ n) :
    n + W.extra ≤ (IL c).card + (IR c).card + (ML c).card + 1 := by
  have h1 := W.hsurplus
  have h2 := W.hs
  have h3 := Simg_card_add_ML c hn
  have h4 := TL_add_IL c
  have h5 := TR_add_IR c
  omega

lemma one_sided_UR_extra (hn : 5 ≤ n) (hIL : IL c = ∅) :
    (UR c).card + W.extra ≤ 1 := by
  have h1 := W.hsurplus
  have h2 := W.hs
  have h3 := Simg_card_add_ML c hn
  have h4 := TL_add_IL c
  have h5 := MR_add_UR_eq_TR c
  have h6 := ML_card_eq_MR c hn
  rw [hIL, Finset.card_empty] at h4
  omega

lemma three_mul_matchAll_add_outside (hn : 5 ≤ n) (E : Finset (Fin (n + n)))
    (hE1 : ∀ v ∈ E, v ∉ (matchAllL c).image c.Lx)
    (hE2 : ∀ v ∈ E, v ∉ (matchAllR c).image c.Ry)
    (hE3 : ∀ v ∈ E, v ∉ (matchAllL c).image (gapV c)) :
    3 * (matchAllL c).card + E.card ≤ 2 * n := by
  set A1 := (matchAllL c).image c.Lx
  set A2 := (matchAllR c).image c.Ry
  set A3 := (matchAllL c).image (gapV c)
  have hA1 : A1.card = (matchAllL c).card := Finset.card_image_of_injective _ c.hLx_inj
  have hA2 : A2.card = (matchAllL c).card := by
    rw [Finset.card_image_of_injective _ c.hRy_inj, matchAllL_card_eq_R c hn]
  have hA3 : A3.card = (matchAllL c).card := by
    apply Finset.card_image_of_injOn
    intro a _ b _ hab
    dsimp [gapV] at hab
    split_ifs at hab with ha hb
    · exact add_right_cancel (c.hRy_inj hab)
    · exact absurd hab (c.hdisj (b + 1) (a + 1)).symm
    · exact absurd hab (c.hdisj (a + 1) (b + 1))
    · exact add_right_cancel (c.hLx_inj hab)
  have hd12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv2
    exact c.hdisj i j hj.symm
  have hd13 : Disjoint A1 A3 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv3
    obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨i3, hi3, h3⟩ := Finset.mem_image.mp hv3
    obtain ⟨j1, hm1⟩ := (Finset.mem_filter.mp hi1).2
    obtain ⟨j3, hm3⟩ := (Finset.mem_filter.mp hi3).2
    dsimp [gapV] at h3
    split_ifs at h3 with htype0
    · exact c.hdisj i1 (i3 + 1) h3.symm
    · have hi1_eq : i1 = i3 + 1 := c.hLx_inj h3.symm
      rcases matched_idx c hm3 with rfl | rfl
      · exact htype0 hm3
      · subst hi1_eq
        exact matched_type1_forbids_nextL c hn hm3 j1 hm1
  have hd23 : Disjoint A2 A3 := by
    rw [Finset.disjoint_left]
    intro v hv2 hv3
    obtain ⟨j2, hj2, rfl⟩ := Finset.mem_image.mp hv2
    obtain ⟨i3, hi3, h3⟩ := Finset.mem_image.mp hv3
    obtain ⟨i2, hm2⟩ := (Finset.mem_filter.mp hj2).2
    obtain ⟨j3, hm3⟩ := (Finset.mem_filter.mp hi3).2
    dsimp [gapV] at h3
    split_ifs at h3 with htype0
    · have hj2_eq : j2 = i3 + 1 := c.hRy_inj h3.symm
      subst hj2_eq
      exact matched_type0_forbids_nextR c hn htype0 i2 hm2
    · exact c.hdisj (i3 + 1) j2 h3
  have hdE : Disjoint ((A1 ∪ A2) ∪ A3) E := by
    rw [Finset.disjoint_right]
    intro v hvE hvU
    simp only [Finset.mem_union] at hvU
    rcases hvU with (h | h) | h
    · exact hE1 v hvE h
    · exact hE2 v hvE h
    · exact hE3 v hvE h
  have hcard : (((A1 ∪ A2) ∪ A3) ∪ E).card ≤ (Finset.univ : Finset (Fin (n + n))).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdE,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12, hA1, hA2, hA3, Finset.card_univ, Fintype.card_fin] at hcard
  omega

lemma ML_sub_matchAllL : ML c ⊆ matchAllL c := by
  intro i hi
  simp only [ML, TL, matchAllL, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.2

lemma three_mul_ML_le (hn : 5 ≤ n) : 3 * (ML c).card ≤ 2 * n := by
  have h1 := three_mul_matchAll_add_outside c hn ∅ (by simp) (by simp) (by simp)
  have h2 := Finset.card_le_card (ML_sub_matchAllL c)
  simp at h1; omega

lemma two_sided2_unmerged_bound (hn : 5 ≤ n)
    (hIL : IL c = {0}) (hIR : IR c = {0})
    (hunm : W.orEnd (c.Lx 0) ≠ W.orEnd (c.Ry 0)) :
    3 * (ML c).card + 1 ≤ 2 * n := by
  have hL0 : c.Lx 0 ∉ W.T := (Finset.mem_filter.mp (by rw [hIL]; simp : (0 : ZMod n) ∈ IL c)).2
  have hR0 : c.Ry 0 ∉ W.T := (Finset.mem_filter.mp (by rw [hIR]; simp : (0 : ZMod n) ∈ IR c)).2
  have hR_other : ∀ j : ZMod n, j ≠ 0 → c.Ry j ∈ W.T := by
    intro j hj; by_contra hnot
    have : j ∈ IR c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    rw [hIR, Finset.mem_singleton] at this; exact hj this
  have hL_other : ∀ i : ZMod n, i ≠ 0 → c.Lx i ∈ W.T := by
    intro i hi; by_contra hnot
    have : i ∈ IL c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    rw [hIL, Finset.mem_singleton] at this; exact hi this
  have h1 := three_mul_matchAll_add_outside c hn {c.Lx 0}
    (by intro v hv hmem; simp only [Finset.mem_singleton] at hv; subst hv
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
        have hi0 : i = 0 := c.hLx_inj heq; subst hi0
        obtain ⟨j, hm⟩ := (Finset.mem_filter.mp hi).2
        by_cases hj0 : j = 0
        · subst hj0; exact hunm hm
        · exact hL0 ((W.horEnd_eq_mem_T _ _ hm).mpr (hR_other j hj0)))
    (by intro v hv hmem; simp only [Finset.mem_singleton] at hv; subst hv
        obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hmem
        exact c.hdisj 0 j heq.symm)
    (by intro v hv hmem; simp only [Finset.mem_singleton] at hv; subst hv
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
        obtain ⟨j, hm⟩ := (Finset.mem_filter.mp hi).2
        dsimp [gapV] at heq
        split_ifs at heq with h0
        · exact c.hdisj 0 (i + 1) heq.symm
        · have hi1 : i + 1 = 0 := c.hLx_inj heq
          rcases matched_idx c hm with rfl | rfl
          · exact h0 hm
          · rw [hi1] at hm
            have hi_ne : i ≠ 0 := by intro e; rw [e, zero_add] at hi1; exact zmod_one_ne_zero hn hi1
            exact hR0 ((W.horEnd_eq_mem_T _ _ hm).mp (hL_other i hi_ne)))
  have h2 := Finset.card_le_card (ML_sub_matchAllL c)
  simp at h1; omega

lemma two_sided_merged00_bound (hn : 5 ≤ n)
    (hL0 : c.Lx 0 ∉ W.T)
    (hm0 : W.orEnd (c.Lx 0) = W.orEnd (c.Ry 0)) :
    3 * ((ML c).card + 1) ≤ 2 * n := by
  have h1 := three_mul_matchAll_add_outside c hn ∅ (by simp) (by simp) (by simp)
  have h0_in : (0 : ZMod n) ∈ matchAllL c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hm0⟩
  have h0_not : (0 : ZMod n) ∉ ML c := by
    intro h; exact hL0 (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  have hsub : insert (0 : ZMod n) (ML c) ⊆ matchAllL c := by
    intro i hi; simp only [Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · exact h0_in
    · exact ML_sub_matchAllL c hi
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem h0_not] at hcard
  simp at h1; omega

lemma two_sided3_unmerged_bound (hn : 5 ≤ n)
    (hIL : IL c = {0}) (hIR : IR c = {0, 1})
    (hunm0 : W.orEnd (c.Lx 0) ≠ W.orEnd (c.Ry 0))
    (hunm1 : W.orEnd (c.Lx 0) ≠ W.orEnd (c.Ry 1)) :
    3 * (ML c).card + 2 ≤ 2 * n := by
  have hL0 : c.Lx 0 ∉ W.T := (Finset.mem_filter.mp (by rw [hIL]; simp : (0 : ZMod n) ∈ IL c)).2
  have hR0 : c.Ry 0 ∉ W.T := (Finset.mem_filter.mp (by rw [hIR]; simp : (0 : ZMod n) ∈ IR c)).2
  have hR1 : c.Ry 1 ∉ W.T := (Finset.mem_filter.mp (by rw [hIR]; simp : (1 : ZMod n) ∈ IR c)).2
  have hR_other : ∀ j : ZMod n, j ≠ 0 → j ≠ 1 → c.Ry j ∈ W.T := by
    intro j hj0 hj1; by_contra hnot
    have : j ∈ IR c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    rw [hIR] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> contradiction
  have hL_other : ∀ i : ZMod n, i ≠ 0 → c.Lx i ∈ W.T := by
    intro i hi; by_contra hnot
    have : i ∈ IL c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    rw [hIL, Finset.mem_singleton] at this; exact hi this
  have h1 := three_mul_matchAll_add_outside c hn {c.Lx 0, c.Ry 1}
    (by intro v hv hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
        rcases hv with rfl | rfl
        · have hi0 : i = 0 := c.hLx_inj heq; subst hi0
          obtain ⟨j, hm⟩ := (Finset.mem_filter.mp hi).2
          rcases matched_idx c hm with rfl | hj1
          · exact hunm0 hm
          · rw [zero_add] at hj1; subst hj1; exact hunm1 hm
        · exact c.hdisj i 1 heq)
    (by intro v hv hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
        rcases hv with rfl | rfl
        · exact c.hdisj 0 j heq.symm
        · have hj1 : j = 1 := c.hRy_inj heq; subst hj1
          obtain ⟨i, hm⟩ := (Finset.mem_filter.mp hj).2
          by_cases hi0 : i = 0
          · subst hi0; exact hunm1 hm
          · exact hR1 ((W.horEnd_eq_mem_T _ _ hm).mp (hL_other i hi0)))
    (by intro v hv hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
        obtain ⟨j, hm⟩ := (Finset.mem_filter.mp hi).2
        dsimp [gapV] at heq
        rcases hv with rfl | rfl
        · split_ifs at heq with h0
          · exact c.hdisj 0 (i + 1) heq.symm
          · have hi1 : i + 1 = 0 := c.hLx_inj heq
            rcases matched_idx c hm with rfl | rfl
            · exact h0 hm
            · rw [hi1] at hm
              have hi_ne : i ≠ 0 := by intro e; rw [e, zero_add] at hi1; exact zmod_one_ne_zero hn hi1
              exact hR0 ((W.horEnd_eq_mem_T _ _ hm).mp (hL_other i hi_ne))
        · split_ifs at heq with h0
          · have hi1 : i + 1 = 1 := c.hRy_inj heq
            have hi0 : i = 0 := add_right_cancel (show i + 1 = 0 + 1 by simpa using hi1)
            subst hi0; exact hunm0 h0
          · exact c.hdisj (i + 1) 1 heq)
  rw [Finset.card_pair (c.hdisj 0 1)] at h1
  have h2 := Finset.card_le_card (ML_sub_matchAllL c)
  omega

lemma kv_eq_one_of_ML (hn : 5 ≤ n) {i : ZMod n} (hi : i ∈ ML c) :
    kv W (c.Lx i) = 1 := by
  simp only [ML, TL, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨hiT, j, hij⟩ := hi
  unfold kv
  rw [Finset.card_eq_one]
  refine ⟨W.orEnd (c.Lx i), ?_⟩
  ext w
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨u, huT, rfl⟩, hval⟩
    rcases c.hcover u with ⟨i', rfl⟩ | ⟨j', rfl⟩
    · by_cases heq : i' = i
      · subst heq; rfl
      · rw [val_orEnd_Lx_ne c hn heq] at hval; cases hval
    · rcases val_orEnd_Ry_Lx_idx c hval with hj' | hj'
      · rw [hj'] at hval ⊢
        rcases matched_idx c hij with hj | hj
        · rw [hj] at hij; exact hij.symm
        · exfalso
          rw [hj] at hij
          have hdom := dom_Ry_by_Lx c hval
          have h2 : i ≠ (i + 1) + 1 := by rw [show (i + 1) + 1 = i + 2 by ring]; exact (zmod_add_two_ne hn i).symm
          have hadj : W.G.Adj (c.Ry i) (c.Lx (i + 1)) :=
            ((c.hcross (i + 1) i).mpr ⟨(zmod_add_one_ne hn i).symm, h2⟩).symm
          exact matched_type1_Lx_not_adj c hij (hdom (c.Lx (i + 1)) hadj)
      · rw [hj'] at hval ⊢
        rcases matched_idx c hij with hj | hj
        · exfalso
          rw [hj] at hij
          have hdom := dom_Ry_by_Lx c hval
          have hadj : W.G.Adj (c.Ry (i + 1)) (c.Lx (i - 1)) :=
            ((c.hcross (i - 1) (i + 1)).mpr ⟨(zmod_sub_one_ne_add_one hn i).symm,
              fun e => zmod_add_one_ne hn i (by simpa [sub_add_cancel] using e)⟩).symm
          exact matched_type0_Lx_not_adj c hij (hdom (c.Lx (i - 1)) hadj)
        · rw [hj] at hij; exact hij.symm
  · rintro rfl
    exact ⟨⟨c.Lx i, hiT, rfl⟩, W.hself_orEnd _⟩

lemma kv_eq_one_of_MR (hn : 5 ≤ n) {j : ZMod n} (hj : j ∈ MR c) :
    kv W (c.Ry j) = 1 := by
  rw [mem_MR] at hj
  obtain ⟨hjT, i, hij⟩ := hj
  have hj' : (-j) ∈ ML c.swap := by
    rw [mem_ML]
    exact ⟨by simpa [Ctx.swap] using hjT, -i, by simpa [Ctx.swap] using hij.symm⟩
  simpa [Ctx.swap] using kv_eq_one_of_ML c.swap hn hj'

lemma kv_eq_one_of_no_UR (hn : 5 ≤ n) {i : ZMod n}
    (hiT : c.Lx i ∈ W.T) (h1 : i ∉ UR c) (h2 : i + 1 ∉ UR c) :
    kv W (c.Lx i) = 1 := by
  unfold kv
  rw [Finset.card_eq_one]
  refine ⟨W.orEnd (c.Lx i), ?_⟩
  ext w
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨u, huT, rfl⟩, hval⟩
    rcases c.hcover u with ⟨i', rfl⟩ | ⟨j', rfl⟩
    · by_cases heq : i' = i
      · subst heq; rfl
      · rw [val_orEnd_Lx_ne c hn heq] at hval; cases hval
    · rcases val_orEnd_Ry_Lx_idx c hval with hj' | hj'
      · rw [hj'] at hval huT ⊢
        have hmat : ∃ i0 : ZMod n, W.orEnd (c.Lx i0) = W.orEnd (c.Ry i) := by
          by_contra hnot
          exact h1 ((mem_UR c).mpr ⟨huT, hnot⟩)
        obtain ⟨i0, hi0⟩ := hmat
        rw [← hi0] at hval ⊢
        by_cases heq : i0 = i
        · subst heq; rfl
        · rw [val_orEnd_Lx_ne c hn heq] at hval; cases hval
      · rw [hj'] at hval huT ⊢
        have hmat : ∃ i0 : ZMod n, W.orEnd (c.Lx i0) = W.orEnd (c.Ry (i + 1)) := by
          by_contra hnot
          exact h2 ((mem_UR c).mpr ⟨huT, hnot⟩)
        obtain ⟨i0, hi0⟩ := hmat
        rw [← hi0] at hval ⊢
        by_cases heq : i0 = i
        · subst heq; rfl
        · rw [val_orEnd_Lx_ne c hn heq] at hval; cases hval
  · rintro rfl
    exact ⟨⟨c.Lx i, hiT, rfl⟩, W.hself_orEnd _⟩

lemma val_orEnd_Ry_Lx_of_prev_MR (hn : 5 ≤ n) {j : ZMod n} (hprev : j - 1 ∈ MR c) :
    W.valOn (c.Lx (j - 1)) (W.orEnd (c.Ry j)) = false := by
  obtain ⟨_, i0, hm⟩ := (mem_MR c).mp hprev
  have hna : ¬ W.G.Adj (c.Lx (j - 1)) (c.Lx (j - 2)) := by
    rcases matched_idx c hm with h | h
    · rw [← h] at hm
      have h1 := matched_type0_Lx_not_adj c hm
      rwa [show j - 1 - 1 = j - 2 by ring] at h1
    · have hi0 : i0 = j - 2 := by
        have h0 : i0 + 1 = j - 1 := h.symm
        have h1 : i0 = (i0 + 1) - 1 := by ring
        rw [h1, h0]; ring
      rw [hi0] at hm
      have hm' : W.orEnd (c.Lx (j - 2)) = W.orEnd (c.Ry ((j - 2) + 1)) := by
        rwa [show j - 2 + 1 = j - 1 by ring]
      have h1 := matched_type1_Lx_not_adj c hm'
      rw [show j - 2 + 1 = j - 1 by ring] at h1
      exact fun ha => h1 ha.symm
  have hadj : W.G.Adj (c.Ry j) (c.Lx (j - 2)) := by
    refine ((c.hcross (j - 2) j).mpr ⟨?_, ?_⟩).symm
    · intro e
      exact zmod_add_two_ne hn (j - 2) (by rw [show j - 2 + 2 = j by ring]; exact e)
    · intro e
      exact zmod_add_one_ne hn (j - 1) (by rw [show j - 1 + 1 = j by ring]; rwa [show j - 2 + 1 = j - 1 by ring] at e)
  exact val_orEnd_sep W (c.Ry j) (c.Lx (j - 1)) (c.Lx (j - 2)) hadj hna

lemma val_orEnd_Ry_Lx_of_next_MR (hn : 5 ≤ n) {j : ZMod n} (hnext : j + 1 ∈ MR c) :
    W.valOn (c.Lx j) (W.orEnd (c.Ry j)) = false := by
  obtain ⟨_, i0, hm⟩ := (mem_MR c).mp hnext
  have hna : ¬ W.G.Adj (c.Lx j) (c.Lx (j + 1)) := by
    rcases matched_idx c hm with h | h
    · rw [← h] at hm
      have h1 := matched_type0_Lx_not_adj c hm
      rw [show j + 1 - 1 = j by ring] at h1
      exact fun ha => h1 ha.symm
    · have hi0 : i0 = j := add_right_cancel h.symm
      rw [hi0] at hm
      exact matched_type1_Lx_not_adj c hm
  have hadj : W.G.Adj (c.Ry j) (c.Lx (j + 1)) := by
    refine ((c.hcross (j + 1) j).mpr ⟨(zmod_add_one_ne hn j).symm, ?_⟩).symm
    rw [show (j + 1) + 1 = j + 2 by ring]
    exact (zmod_add_two_ne hn j).symm
  exact val_orEnd_sep W (c.Ry j) (c.Lx j) (c.Lx (j + 1)) hadj hna

lemma kv_eq_one_of_no_IR_adj (hn : 5 ≤ n) (hUR : (UR c).card ≤ 1) {i : ZMod n}
    (hiT : c.Lx i ∈ W.T) (h1 : i ∉ IR c) (h2 : i + 1 ∉ IR c) :
    kv W (c.Lx i) = 1 := by
  unfold kv
  rw [Finset.card_eq_one]
  refine ⟨W.orEnd (c.Lx i), ?_⟩
  ext w
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨u, huT, rfl⟩, hval⟩
    rcases c.hcover u with ⟨i', rfl⟩ | ⟨j', rfl⟩
    · by_cases heq : i' = i
      · subst heq; rfl
      · rw [val_orEnd_Lx_ne c hn heq] at hval; cases hval
    · rcases val_orEnd_Ry_Lx_idx c hval with hj' | hj'
      · rw [hj'] at hval huT ⊢
        by_cases hmat : ∃ i0 : ZMod n, W.orEnd (c.Lx i0) = W.orEnd (c.Ry i)
        · obtain ⟨i0, hi0⟩ := hmat
          rw [← hi0] at hval ⊢
          by_cases heq : i0 = i
          · subst heq; rfl
          · rw [val_orEnd_Lx_ne c hn heq] at hval; cases hval
        · exfalso
          have hiUR : i ∈ UR c := (mem_UR c).mpr ⟨huT, hmat⟩
          have hi1T : c.Ry (i + 1) ∈ W.T := by
            by_contra hnot; exact h2 ((mem_IR c).mpr hnot)
          have hi1MR : i + 1 ∈ MR c := by
            by_contra hnot
            have hi1UR : i + 1 ∈ UR c := (mem_UR c).mpr ⟨hi1T, fun hm => hnot ((mem_MR c).mpr ⟨hi1T, hm⟩)⟩
            have h2c : ({i, i + 1} : Finset (ZMod n)) ⊆ UR c := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hc := Finset.card_le_card h2c
            rw [Finset.card_pair (zmod_add_one_ne hn i).symm] at hc
            omega
          rw [val_orEnd_Ry_Lx_of_next_MR c hn hi1MR] at hval; cases hval
      · rw [hj'] at hval huT ⊢
        by_cases hmat : ∃ i0 : ZMod n, W.orEnd (c.Lx i0) = W.orEnd (c.Ry (i + 1))
        · obtain ⟨i0, hi0⟩ := hmat
          rw [← hi0] at hval ⊢
          by_cases heq : i0 = i
          · subst heq; rfl
          · rw [val_orEnd_Lx_ne c hn heq] at hval; cases hval
        · exfalso
          have hi1UR : i + 1 ∈ UR c := (mem_UR c).mpr ⟨huT, hmat⟩
          have hiRT : c.Ry i ∈ W.T := by
            by_contra hnot; exact h1 ((mem_IR c).mpr hnot)
          have hiMR : i ∈ MR c := by
            by_contra hnot
            have hiUR : i ∈ UR c := (mem_UR c).mpr ⟨hiRT, fun hm => hnot ((mem_MR c).mpr ⟨hiRT, hm⟩)⟩
            have h2c : ({i, i + 1} : Finset (ZMod n)) ⊆ UR c := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hc := Finset.card_le_card h2c
            rw [Finset.card_pair (zmod_add_one_ne hn i).symm] at hc
            omega
          have hprev : (i + 1) - 1 ∈ MR c := by simpa [add_sub_cancel_right] using hiMR
          have hf := val_orEnd_Ry_Lx_of_prev_MR c hn hprev
          rw [add_sub_cancel_right] at hf
          rw [hf] at hval; cases hval
  · rintro rfl
    exact ⟨⟨c.Lx i, hiT, rfl⟩, W.hself_orEnd _⟩

lemma contra_I_empty (hn : 5 ≤ n) (hIL : IL c = ∅) (hIR : IR c = ∅) : False := by
  have h1 := surplus_ineq c hn
  have h2 := three_mul_ML_le c hn
  rw [hIL, hIR, Finset.card_empty] at h1
  omega

lemma classify_I (hn : 5 ≤ n) (W : SatWitness n) :
    ∃ c : Ctx n W,
      (IL c = ∅ ∧ (0 : ZMod n) ∈ IR c) ∨
      (IL c = {0} ∧ IR c = {0}) ∨
      (IL c = {0} ∧ IR c = {0, 1}) := by
  let c0 := Ctx.std hn W
  by_cases hIL0 : IL c0 = ∅
  · by_cases hIR0 : IR c0 = ∅
    · exact absurd hIR0 (fun h => contra_I_empty c0 hn hIL0 h)
    · obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hIR0
      refine ⟨c0.rot j0, Or.inl ⟨?_, ?_⟩⟩
      · rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [mem_IL] at hi
        have : i + j0 ∈ IL c0 := (mem_IL c0).mpr hi
        rw [hIL0] at this; exact Finset.notMem_empty _ this
      · rw [mem_IR]; simpa [Ctx.rot] using (mem_IR c0).mp hj0
  · by_cases hIR0 : IR c0 = ∅
    · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hIL0
      let c1 := c0.swap
      have hIL1 : IL c1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [mem_IL] at hi
        have : -i ∈ IR c0 := (mem_IR c0).mpr hi
        rw [hIR0] at this; exact Finset.notMem_empty _ this
      have hj1 : -i0 ∈ IR c1 := by rw [mem_IR]; simpa [c1, Ctx.swap] using (mem_IL c0).mp hi0
      refine ⟨c1.rot (-i0), Or.inl ⟨?_, ?_⟩⟩
      · rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [mem_IL] at hi
        have : i + (-i0) ∈ IL c1 := (mem_IL c1).mpr hi
        rw [hIL1] at this; exact Finset.notMem_empty _ this
      · rw [mem_IR]; simpa [Ctx.rot] using (mem_IR c1).mp hj1
    · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hIL0
      let c1 := c0.rot i0
      have h0L : (0 : ZMod n) ∈ IL c1 := by rw [mem_IL]; simpa [c1, Ctx.rot] using (mem_IL c0).mp hi0
      have h0L_notT : c1.Lx 0 ∉ W.T := (mem_IL c1).mp h0L
      have hIR1_ne : (IR c1).Nonempty := by
        obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hIR0
        exact ⟨j0 - i0, by rw [mem_IR]; simpa [c1, Ctx.rot] using (mem_IR c0).mp hj0⟩
      have hIR1_sub : IR c1 ⊆ {0, 1} := by
        intro j hj
        have hj_notT : c1.Ry j ∉ W.T := (Finset.mem_filter.mp hj).2
        have hna := W.hI_indep (c1.Lx 0) h0L_notT (c1.Ry j) hj_notT
        rw [c1.hcross, zero_add] at hna
        push Not at hna
        by_cases hj0 : j = 0
        · simp [hj0]
        · simp [hna hj0]
      have handle_0_in_IR : ∀ c : Ctx n W, (0 : ZMod n) ∈ IL c → (0 : ZMod n) ∈ IR c → IR c ⊆ {0, 1} →
          ∃ c' : Ctx n W, (IL c' = {0} ∧ IR c' = {0}) ∨ (IL c' = {0} ∧ IR c' = {0, 1}) := by
        intro c hL0 hR0 hRsub
        have hL0' : c.Lx 0 ∉ W.T := (Finset.mem_filter.mp hL0).2
        have hR0' : c.Ry 0 ∉ W.T := (Finset.mem_filter.mp hR0).2
        have hLsub : IL c ⊆ {0, -1} := by
          intro i hi
          have hi' : c.Lx i ∉ W.T := (Finset.mem_filter.mp hi).2
          have hna := W.hI_indep (c.Lx i) hi' (c.Ry 0) hR0'
          rw [c.hcross] at hna; push Not at hna
          by_cases hi0 : i = 0
          · simp [hi0]
          · have h1 := hna (Ne.symm hi0)
            have hi_m1 : i = -1 := eq_neg_of_add_eq_zero_left h1.symm
            simp [hi_m1]
        by_cases h1R : (1 : ZMod n) ∈ IR c
        · have hR1' : c.Ry 1 ∉ W.T := (Finset.mem_filter.mp h1R).2
          have hIL_eq : IL c = {0} := by
            ext i; simp only [Finset.mem_singleton]
            constructor
            · intro hi
              have hmem := hLsub hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl
              · rfl
              · exfalso
                have hm1' : c.Lx (-1) ∉ W.T := (Finset.mem_filter.mp hi).2
                have hadj : W.G.Adj (c.Lx (-1)) (c.Ry 1) :=
                  (c.hcross (-1) 1).mpr ⟨(zmod_neg_one_ne_one hn).symm, by simpa using zmod_one_ne_zero hn⟩
                exact W.hI_indep _ hm1' _ hR1' hadj
            · rintro rfl; exact hL0
          have hIR_eq : IR c = {0, 1} := by
            ext j; constructor
            · exact fun hj => hRsub hj
            · intro hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl <;> assumption
          exact ⟨c, Or.inr ⟨hIL_eq, hIR_eq⟩⟩
        · have hIR_eq : IR c = {0} := by
            ext j; simp only [Finset.mem_singleton]
            constructor
            · intro hj
              have hmem := hRsub hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl
              · rfl
              · exact absurd hj h1R
            · rintro rfl; exact hR0
          by_cases hm1L : (-1 : ZMod n) ∈ IL c
          · refine ⟨c.swap, Or.inr ⟨?_, ?_⟩⟩
            · ext i; rw [mem_IL, Finset.mem_singleton]
              have : c.swap.Lx i ∉ W.T ↔ -i ∈ IR c := by simp [Ctx.swap, mem_IR]
              rw [this, hIR_eq, Finset.mem_singleton]
              exact neg_eq_zero
            · ext j; rw [mem_IR, Finset.mem_insert, Finset.mem_singleton]
              have : c.swap.Ry j ∉ W.T ↔ -j ∈ IL c := by simp [Ctx.swap, mem_IL]
              rw [this]
              constructor
              · intro hj
                have hm := hLsub hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h | h
                · exact Or.inl (neg_eq_zero.mp h)
                · exact Or.inr (neg_inj.mp h)
              · rintro (rfl | rfl)
                · simpa using hL0
                · simpa using hm1L
          · refine ⟨c, Or.inl ⟨?_, hIR_eq⟩⟩
            ext i; simp only [Finset.mem_singleton]
            constructor
            · intro hi
              have hm := hLsub hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl
              · rfl
              · exact absurd hi hm1L
            · rintro rfl; exact hL0
      by_cases h0R : (0 : ZMod n) ∈ IR c1
      · obtain ⟨c', hc'⟩ := handle_0_in_IR c1 h0L h0R hIR1_sub
        exact ⟨c', Or.inr hc'⟩
      · have h1R : (1 : ZMod n) ∈ IR c1 := by
          obtain ⟨j, hj⟩ := hIR1_ne
          have hm := hIR1_sub hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact absurd hj h0R
          · exact hj
        let c2 := c1.reflect
        have h0L2 : (0 : ZMod n) ∈ IL c2 := by rw [mem_IL]; simpa [c2, Ctx.reflect] using (mem_IL c1).mp h0L
        have h0R2 : (0 : ZMod n) ∈ IR c2 := by rw [mem_IR]; simpa [c2, Ctx.reflect] using (mem_IR c1).mp h1R
        have hRsub2 : IR c2 ⊆ {0, 1} := by
          intro j hj
          have : 1 - j ∈ IR c1 := (mem_IR c1).mpr ((mem_IR c2).mp hj)
          have hm := hIR1_sub this; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · simp [sub_eq_zero.mp h]
          · have : j = 0 := by
              have h0 : j = 1 - (1 - j) := by abel
              rw [h0, h, sub_self]
            simp [this]
        obtain ⟨c', hc'⟩ := handle_0_in_IR c2 h0L2 h0R2 hRsub2
        exact ⟨c', Or.inr hc'⟩

end CtxProps

end CtxAndMatching

section ContraGe7

variable {n : ℕ} [NeZero n] {W : SatWitness n}

lemma kill_one_sided_at (c : Ctx n W) (hn : 5 ≤ n) (hIL : IL c = ∅)
    (i : ZMod n) (hkv : kv W (c.Lx i) = 1)
    (hcap : 2 + W.extra ≤ ((IR c).filter (fun j => j ≠ i ∧ j ≠ i + 1)).card)
    (hw : ((IR c).filter (fun j => j ≠ i ∧ j ≠ i + 1)).card = 2 + W.extra →
      ∃ w ∈ TR c, w ≠ i ∧ w ≠ i + 1) : False := by
  have hiT : c.Lx i ∈ W.T := by
    by_contra hnot
    have : i ∈ IL c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    rw [hIL] at this; exact Finset.notMem_empty _ this
  let S0 := (IR c).filter (fun j => j ≠ i ∧ j ≠ i + 1)
  let S := S0.image c.Ry
  have hScard : S.card = S0.card := Finset.card_image_of_injective _ c.hRy_inj
  apply saturationCut W (c.Lx i) hiT S
  · intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
  · intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    exact (c.hcross i j).mpr (Finset.mem_filter.mp hj).2
  · intro u1 hu1 u2 hu2 heq
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp hu2
    rw [orEnd_Ry_inj c hn heq]
  · rw [hkv, hScard]; omega
  · intro heq
    rw [hkv, hScard] at heq
    obtain ⟨w, hwTR, hwi1, hwi2⟩ := hw (by omega)
    have hwT : c.Ry w ∈ W.T := (Finset.mem_filter.mp hwTR).2
    refine ⟨c.Ry w, hwT, (c.hcross i w).mpr ⟨hwi1, hwi2⟩, ?_⟩
    intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    have hj_notT : c.Ry j ∉ W.T := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hne : j ≠ w := fun e => hj_notT (e ▸ hwT)
    exact val_orEnd_Ry_ne c hn hne

lemma card_filter_ne_pair {α : Type*} [DecidableEq α] (s : Finset α) (a b : α) :
    s.card - 2 ≤ (s.filter (fun x => x ≠ a ∧ x ≠ b)).card := by
  have hsub : s ⊆ (s.filter (fun x => x ≠ a ∧ x ≠ b)) ∪ {a, b} := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    by_cases ha : x = a
    · exact Or.inr (Or.inl ha)
    · by_cases hb : x = b
      · exact Or.inr (Or.inr hb)
      · exact Or.inl ⟨hx, ha, hb⟩
  have hc := Finset.card_le_card hsub
  have hc2 : ({a, b} : Finset α).card ≤ 2 := Finset.card_le_two
  have hc3 := Finset.card_union_le (s.filter (fun x => x ≠ a ∧ x ≠ b)) {a, b}
  omega

lemma card_filter_ne_pair_of_notMem {α : Type*} [DecidableEq α] (s : Finset α) {a : α} (ha : a ∉ s) (b : α) :
    s.card - 1 ≤ (s.filter (fun x => x ≠ a ∧ x ≠ b)).card := by
  have hsub : s ⊆ (s.filter (fun x => x ≠ a ∧ x ≠ b)) ∪ {b} := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    by_cases hb : x = b
    · exact Or.inr hb
    · exact Or.inl ⟨hx, fun e => ha (e ▸ hx), hb⟩
  have hc := Finset.card_le_card hsub
  have hc3 := Finset.card_union_le (s.filter (fun x => x ≠ a ∧ x ≠ b)) {b}
  rw [Finset.card_singleton] at hc3; omega

lemma card_filter_ne_pair_of_both_notMem {α : Type*} [DecidableEq α] (s : Finset α) {a b : α}
    (ha : a ∉ s) (hb : b ∉ s) :
    (s.filter (fun x => x ≠ a ∧ x ≠ b)).card = s.card := by
  congr 1
  rw [Finset.filter_eq_self]
  intro x hx
  exact ⟨fun e => ha (e ▸ hx), fun e => hb (e ▸ hx)⟩

lemma exists_notMem_of_card_lt {n : ℕ} [NeZero n] (F : Finset (ZMod n)) (h : F.card < n) :
    ∃ x : ZMod n, x ∉ F := by
  have hne : (Finset.univ \ F).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (ZMod n)) ⊆ F := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ, ZMod.card] at hc
    omega
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, (Finset.mem_sdiff.mp hx).2⟩

lemma exists_TR_avoid (c : Ctx n W) (i : ZMod n) (hTR : 3 ≤ (TR c).card) :
    ∃ w ∈ TR c, w ≠ i ∧ w ≠ i + 1 := by
  have h := card_filter_ne_pair (TR c) i (i + 1)
  have hpos : 0 < ((TR c).filter (fun w => w ≠ i ∧ w ≠ i + 1)).card := by omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  exact ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.1, (Finset.mem_filter.mp hw).2.2⟩

lemma contra_one_sided_ge7 (c : Ctx n W) (hn : 7 ≤ n) (hIL : IL c = ∅) : False := by
  have hn5 : 5 ≤ n := by omega
  have hUR_ex := one_sided_UR_extra c hn5 hIL
  have hTR_IR := TR_add_IR c
  have hMR_UR := MR_add_UR_eq_TR c
  have hML_MR := ML_card_eq_MR c hn5
  have h3ML := three_mul_ML_le c hn5
  have hIR_UR : 3 ≤ (IR c).card + (UR c).card := by omega
  by_cases hUR1 : (UR c).card = 1
  · have hex0 : W.extra = 0 := by omega
    obtain ⟨y0, hy0⟩ := Finset.card_eq_one.mp hUR1
    have hkv_avoid : ∀ i : ZMod n, i ≠ y0 → i ≠ y0 - 1 → kv W (c.Lx i) = 1 := by
      intro i hi1 hi2
      have hiT : c.Lx i ∈ W.T := by
        by_contra hnot
        have : i ∈ IL c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        rw [hIL] at this; exact Finset.notMem_empty _ this
      apply kv_eq_one_of_no_UR c hn5 hiT
      · rw [hy0, Finset.mem_singleton]; exact hi1
      · rw [hy0, Finset.mem_singleton]; intro e; exact hi2 (eq_sub_of_add_eq e)
    by_cases hIR4 : 4 ≤ (IR c).card
    · let i := y0 + 1
      have hi1 : i ≠ y0 := zmod_add_one_ne hn5 y0
      have hi2 : i ≠ y0 - 1 := (zmod_sub_one_ne_add_one hn5 y0).symm
      apply kill_one_sided_at c hn5 hIL i (hkv_avoid i hi1 hi2)
      · have := card_filter_ne_pair (IR c) i (i + 1); omega
      · intro heq
        have hy0_TR : y0 ∈ TR c := (Finset.mem_filter.mp (by rw [hy0]; simp : y0 ∈ UR c)).1
        refine ⟨y0, hy0_TR, hi1.symm, ?_⟩
        intro e
        have : y0 + 2 = y0 := by
          have : i + 1 = y0 + 2 := by dsimp [i]; ring
          rw [← this, e.symm]
        exact zmod_add_two_ne hn5 y0 this
    · by_cases hIR3 : (IR c).card = 3
      · set F : Finset (ZMod n) := IR c ∪ {y0, y0 - 1}
        have hF : F.card < n := by
          have h1 : F.card ≤ (IR c).card + ({y0, y0 - 1} : Finset (ZMod n)).card := Finset.card_union_le _ _
          have h2 : ({y0, y0 - 1} : Finset (ZMod n)).card ≤ 2 := Finset.card_le_two
          omega
        obtain ⟨i, hiF⟩ := exists_notMem_of_card_lt F hF
        simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hiF
        apply kill_one_sided_at c hn5 hIL i (hkv_avoid i hiF.2.1 hiF.2.2)
        · have := card_filter_ne_pair_of_notMem (IR c) hiF.1 (i + 1); omega
        · intro _; exact exists_TR_avoid c i (by omega)
      · have hIR2 : (IR c).card = 2 := by omega
        set F : Finset (ZMod n) := (IR c ∪ (IR c).image (fun j => j - 1)) ∪ {y0, y0 - 1}
        have hF : F.card < n := by
          have h1 : F.card ≤ (IR c ∪ (IR c).image (fun j => j - 1)).card + ({y0, y0 - 1} : Finset (ZMod n)).card :=
            Finset.card_union_le _ _
          have h2 := Finset.card_union_le (IR c) ((IR c).image (fun j => j - 1))
          have h3 := Finset.card_image_le (s := IR c) (f := fun j => j - 1)
          have h4 : ({y0, y0 - 1} : Finset (ZMod n)).card ≤ 2 := Finset.card_le_two
          omega
        obtain ⟨i, hiF⟩ := exists_notMem_of_card_lt F hF
        simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, not_or] at hiF
        have hi_notIR : i ∉ IR c := hiF.1.1
        have hi1_notIR : i + 1 ∉ IR c := fun h => hiF.1.2 ⟨i + 1, h, by abel⟩
        apply kill_one_sided_at c hn5 hIL i (hkv_avoid i hiF.2.1 hiF.2.2)
        · rw [card_filter_ne_pair_of_both_notMem (IR c) hi_notIR hi1_notIR]; omega
        · intro _; exact exists_TR_avoid c i (by omega)
  · have hUR0 : UR c = ∅ := Finset.card_eq_zero.mp (by omega)
    have hkv_all : ∀ i : ZMod n, kv W (c.Lx i) = 1 := by
      intro i
      have hiT : c.Lx i ∈ W.T := by
        by_contra hnot
        have : i ∈ IL c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        rw [hIL] at this; exact Finset.notMem_empty _ this
      exact kv_eq_one_of_no_UR c hn5 hiT (by rw [hUR0]; simp) (by rw [hUR0]; simp)
    have hIR_ge3 : 3 ≤ (IR c).card := by rw [hUR0, Finset.card_empty] at hIR_UR; omega
    by_cases hIR5 : 5 ≤ (IR c).card
    · apply kill_one_sided_at c hn5 hIL 0 (hkv_all 0)
      · have := card_filter_ne_pair (IR c) 0 (0 + 1); omega
      · intro heq
        have hTR_pos : 0 < (TR c).card := by
          have := card_filter_ne_pair (IR c) 0 (0 + 1)
          by_cases hIR6 : 6 ≤ (IR c).card
          · omega
          · omega
        by_cases h01 : (0 : ZMod n) ∉ TR c ∧ (0 + 1 : ZMod n) ∉ TR c
        · obtain ⟨w, hw⟩ := Finset.card_pos.mp hTR_pos
          exact ⟨w, hw, fun e => h01.1 (e ▸ hw), fun e => h01.2 (e ▸ hw)⟩
        · have hne : ∃ x ∈ ({0, 0 + 1} : Finset (ZMod n)), x ∉ IR c := by
            by_cases h0 : (0 : ZMod n) ∈ TR c
            · exact ⟨0, by simp, fun h => (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h0).2⟩
            · have h1 : (0 + 1 : ZMod n) ∈ TR c := by tauto
              exact ⟨0 + 1, by simp, fun h => (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h1).2⟩
          obtain ⟨x, hx01, hxnot⟩ := hne
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx01
          rcases hx01 with rfl | rfl
          · have := card_filter_ne_pair_of_notMem (IR c) hxnot (0 + 1); omega
          · have : ((IR c).filter (fun j => j ≠ 0 ∧ j ≠ 0 + 1)).card = ((IR c).filter (fun j => j ≠ 0 + 1 ∧ j ≠ 0)).card := by
              congr 1; ext j; simp [and_comm]
            rw [this] at heq
            have := card_filter_ne_pair_of_notMem (IR c) hxnot 0; omega
    · by_cases hIR4 : (IR c).card = 4
      · obtain ⟨i, hi⟩ := exists_notMem_of_card_lt (IR c) (by omega)
        apply kill_one_sided_at c hn5 hIL i (hkv_all i)
        · have := card_filter_ne_pair_of_notMem (IR c) hi (i + 1); omega
        · intro _; exact exists_TR_avoid c i (by omega)
      · have hIR3 : (IR c).card = 3 := by omega
        set F : Finset (ZMod n) := IR c ∪ (IR c).image (fun j => j - 1)
        have hF : F.card < n := by
          have h1 : F.card ≤ (IR c).card + ((IR c).image (fun j => j - 1)).card := Finset.card_union_le _ _
          have h2 := Finset.card_image_le (s := IR c) (f := fun j => j - 1)
          omega
        obtain ⟨i, hiF⟩ := exists_notMem_of_card_lt F hF
        simp only [F, Finset.mem_union, Finset.mem_image, not_or] at hiF
        have hi_notIR : i ∉ IR c := hiF.1
        have hi1_notIR : i + 1 ∉ IR c := fun h => hiF.2 ⟨i + 1, h, by abel⟩
        apply kill_one_sided_at c hn5 hIL i (hkv_all i)
        · rw [card_filter_ne_pair_of_both_notMem (IR c) hi_notIR hi1_notIR]; omega
        · intro _; exact exists_TR_avoid c i (by omega)

lemma exists_ML_away (c : Ctx n W) (h0 : (0 : ZMod n) ∉ ML c) (hcard : 3 ≤ (ML c).card) :
    ∃ a ∈ ML c, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 := by
  have hsub : ¬ ML c ⊆ {1, -1} := by
    intro h
    have hc := Finset.card_le_card h
    have hc2 : ({1, -1} : Finset (ZMod n)).card ≤ 2 := Finset.card_le_two
    omega
  rw [Finset.not_subset] at hsub
  obtain ⟨a, ha, hnot⟩ := hsub
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  exact ⟨a, ha, fun e => h0 (e ▸ ha), hnot.1, hnot.2⟩

lemma ML_away_adj_Lx0 (c : Ctx n W) {a : ZMod n} (ha : a ∈ ML c)
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham1 : a ≠ -1) :
    W.G.Adj (c.Lx a) (c.Lx 0) := by
  obtain ⟨j, hm⟩ := (Finset.mem_filter.mp ha).2
  rcases matched_idx c hm with hj | hj
  · rw [hj] at hm
    apply matched_type0_Lx_adj c hm ha0.symm
    intro e; apply ha1
    have : a = 0 + 1 := eq_add_of_sub_eq e.symm
    simpa using this
  · rw [hj] at hm
    apply matched_type1_Lx_adj c hm ha0.symm
    intro e; apply ham1
    exact eq_neg_of_add_eq_zero_left e.symm

lemma exists_Ry_avoid4 (hn : 5 ≤ n) (a : ZMod n) :
    ∃ c0 : ZMod n, c0 ≠ 0 ∧ c0 ≠ 1 ∧ c0 ≠ a ∧ c0 ≠ a + 1 := by
  let F : Finset (ZMod n) := {0, 1, a, a + 1}
  have hF : F.card < n := by
    have h1 : F.card ≤ 4 := by
      calc F.card ≤ ({1, a, a + 1} : Finset (ZMod n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({a, a + 1} : Finset (ZMod n)).card + 1 + 1 := by have := Finset.card_insert_le (1 : ZMod n) {a, a + 1}; omega
        _ ≤ 2 + 1 + 1 := by have : ({a, a + 1} : Finset (ZMod n)).card ≤ 2 := Finset.card_le_two; omega
        _ = 4 := rfl
    omega
  obtain ⟨c0, hc0⟩ := exists_notMem_of_card_lt F hF
  simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or] at hc0
  exact ⟨c0, hc0.1, hc0.2.1, hc0.2.2.1, hc0.2.2.2⟩

lemma kill_two_sided2_via_ML (c : Ctx n W) (hn : 5 ≤ n)
    (hIL : IL c = {0}) (hIR : IR c = {0})
    (hunm : W.orEnd (c.Lx 0) ≠ W.orEnd (c.Ry 0))
    (hex0 : W.extra = 0)
    {a : ZMod n} (ha : a ∈ ML c) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham1 : a ≠ -1) : False := by
  have haT : c.Lx a ∈ W.T := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hL0 : c.Lx 0 ∉ W.T := (Finset.mem_filter.mp (by rw [hIL]; simp : (0 : ZMod n) ∈ IL c)).2
  have hR0 : c.Ry 0 ∉ W.T := (Finset.mem_filter.mp (by rw [hIR]; simp : (0 : ZMod n) ∈ IR c)).2
  have hkv := kv_eq_one_of_ML c hn ha
  have hadjL0 := ML_away_adj_Lx0 c ha ha0 ha1 ham1
  have hadjR0 : W.G.Adj (c.Lx a) (c.Ry 0) :=
    (c.hcross a 0).mpr ⟨ha0.symm, fun e => ham1 (eq_neg_of_add_eq_zero_left e.symm)⟩
  apply saturationCut W (c.Lx a) haT {c.Lx 0, c.Ry 0}
  · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  · intro u1 hu1 u2 hu2 heq
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
    rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
    · rfl
    · exact absurd heq hunm
    · exact absurd heq.symm hunm
    · rfl
  · rw [Finset.card_pair (c.hdisj 0 0), hkv, hex0]
  · intro _
    obtain ⟨c0, hc0, hc1, hca, hca1⟩ := exists_Ry_avoid4 hn a
    have hc0T : c.Ry c0 ∈ W.T := by
      by_contra hnot
      have : c0 ∈ IR c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      rw [hIR, Finset.mem_singleton] at this; exact hc0 this
    refine ⟨c.Ry c0, hc0T, (c.hcross a c0).mpr ⟨hca, hca1⟩, ?_⟩
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact val_orEnd_adj W (c.Lx 0) (c.Ry c0) ((c.hcross 0 c0).mpr ⟨hc0, by simpa using hc1⟩)
    · exact val_orEnd_Ry_ne c hn hc0.symm

lemma kill_two_sided3_unmerged_via_ML (c : Ctx n W) (hn : 5 ≤ n)
    (hIL : IL c = {0}) (hIR : IR c = {0, 1})
    (hunm0 : W.orEnd (c.Lx 0) ≠ W.orEnd (c.Ry 0))
    (hunm1 : W.orEnd (c.Lx 0) ≠ W.orEnd (c.Ry 1))
    (hex1 : W.extra ≤ 1)
    {a : ZMod n} (ha : a ∈ ML c) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham1 : a ≠ -1) : False := by
  have haT : c.Lx a ∈ W.T := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hL0 : c.Lx 0 ∉ W.T := (Finset.mem_filter.mp (by rw [hIL]; simp : (0 : ZMod n) ∈ IL c)).2
  have hR0 : c.Ry 0 ∉ W.T := (Finset.mem_filter.mp (by rw [hIR]; simp : (0 : ZMod n) ∈ IR c)).2
  have hR1 : c.Ry 1 ∉ W.T := (Finset.mem_filter.mp (by rw [hIR]; simp : (1 : ZMod n) ∈ IR c)).2
  have hkv := kv_eq_one_of_ML c hn ha
  have hadjL0 := ML_away_adj_Lx0 c ha ha0 ha1 ham1
  have hadjR0 : W.G.Adj (c.Lx a) (c.Ry 0) :=
    (c.hcross a 0).mpr ⟨ha0.symm, fun e => ham1 (eq_neg_of_add_eq_zero_left e.symm)⟩
  have hadjR1 : W.G.Adj (c.Lx a) (c.Ry 1) :=
    (c.hcross a 1).mpr ⟨ha1.symm, fun e => ha0 (add_right_cancel (show a + 1 = 0 + 1 by simpa using e.symm))⟩
  have hR01 : W.orEnd (c.Ry 0) ≠ W.orEnd (c.Ry 1) :=
    fun e => (zmod_one_ne_zero hn).symm (orEnd_Ry_inj c hn e)
  have hcard3 : ({c.Lx 0, c.Ry 0, c.Ry 1} : Finset (Fin (n + n))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [c.hdisj]), Finset.card_pair (fun e => (zmod_one_ne_zero hn).symm (c.hRy_inj e))]
  apply saturationCut W (c.Lx a) haT {c.Lx 0, c.Ry 0, c.Ry 1}
  · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  · intro u1 hu1 u2 hu2 heq
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
    rcases hu1 with rfl | rfl | rfl <;> rcases hu2 with rfl | rfl | rfl
    all_goals first | rfl | exact absurd heq hunm0 | exact absurd heq hunm1 | exact absurd heq hR01
                    | exact absurd heq.symm hunm0 | exact absurd heq.symm hunm1 | exact absurd heq.symm hR01
  · rw [hcard3, hkv]; omega
  · intro _
    obtain ⟨c0, hc0, hc1, hca, hca1⟩ := exists_Ry_avoid4 hn a
    have hc0T : c.Ry c0 ∈ W.T := by
      by_contra hnot
      have : c0 ∈ IR c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      rw [hIR] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
    refine ⟨c.Ry c0, hc0T, (c.hcross a c0).mpr ⟨hca, hca1⟩, ?_⟩
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact val_orEnd_adj W (c.Lx 0) (c.Ry c0) ((c.hcross 0 c0).mpr ⟨hc0, by simpa using hc1⟩)
    · exact val_orEnd_Ry_ne c hn hc0.symm
    · exact val_orEnd_Ry_ne c hn hc1.symm

lemma kill_two_sided3_merged00_via_ML (c : Ctx n W) (hn : 5 ≤ n)
    (hIR : IR c = {0, 1}) (hex0 : W.extra = 0)
    {a : ZMod n} (ha : a ∈ ML c) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham1 : a ≠ -1) : False := by
  have haT : c.Lx a ∈ W.T := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hR0 : c.Ry 0 ∉ W.T := (Finset.mem_filter.mp (by rw [hIR]; simp : (0 : ZMod n) ∈ IR c)).2
  have hR1 : c.Ry 1 ∉ W.T := (Finset.mem_filter.mp (by rw [hIR]; simp : (1 : ZMod n) ∈ IR c)).2
  have hkv := kv_eq_one_of_ML c hn ha
  have hadjR0 : W.G.Adj (c.Lx a) (c.Ry 0) :=
    (c.hcross a 0).mpr ⟨ha0.symm, fun e => ham1 (eq_neg_of_add_eq_zero_left e.symm)⟩
  have hadjR1 : W.G.Adj (c.Lx a) (c.Ry 1) :=
    (c.hcross a 1).mpr ⟨ha1.symm, fun e => ha0 (add_right_cancel (show a + 1 = 0 + 1 by simpa using e.symm))⟩
  have hR01 : W.orEnd (c.Ry 0) ≠ W.orEnd (c.Ry 1) :=
    fun e => (zmod_one_ne_zero hn).symm (orEnd_Ry_inj c hn e)
  apply saturationCut W (c.Lx a) haT {c.Ry 0, c.Ry 1}
  · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  · intro u1 hu1 u2 hu2 heq
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
    rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
    · rfl
    · exact absurd heq hR01
    · exact absurd heq.symm hR01
    · rfl
  · rw [Finset.card_pair (fun e => (zmod_one_ne_zero hn).symm (c.hRy_inj e)), hkv, hex0]
  · intro _
    obtain ⟨c0, hc0, hc1, hca, hca1⟩ := exists_Ry_avoid4 hn a
    have hc0T : c.Ry c0 ∈ W.T := by
      by_contra hnot
      have : c0 ∈ IR c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      rw [hIR] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
    refine ⟨c.Ry c0, hc0T, (c.hcross a c0).mpr ⟨hca, hca1⟩, ?_⟩
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact val_orEnd_Ry_ne c hn hc0.symm
    · exact val_orEnd_Ry_ne c hn hc1.symm

lemma contra_two_sided2_ge7 (c : Ctx n W) (hn : 7 ≤ n)
    (hIL : IL c = {0}) (hIR : IR c = {0}) : False := by
  have hn5 : 5 ≤ n := by omega
  have hsurp := surplus_ineq c hn5
  rw [hIL, hIR, Finset.card_singleton] at hsurp
  have hL0 : c.Lx 0 ∉ W.T := (Finset.mem_filter.mp (by rw [hIL]; simp : (0 : ZMod n) ∈ IL c)).2
  have h0notML : (0 : ZMod n) ∉ ML c := fun h => hL0 (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  by_cases hm : W.orEnd (c.Lx 0) = W.orEnd (c.Ry 0)
  · have hb := two_sided_merged00_bound c hn5 hL0 hm
    omega
  · have hb := two_sided2_unmerged_bound c hn5 hIL hIR hm
    have hex0 : W.extra = 0 := by omega
    obtain ⟨a, ha, ha0, ha1, ham1⟩ := exists_ML_away c h0notML (by omega)
    exact kill_two_sided2_via_ML c hn5 hIL hIR hm hex0 ha ha0 ha1 ham1

lemma contra_two_sided3_ge7 (c : Ctx n W) (hn : 7 ≤ n)
    (hIL : IL c = {0}) (hIR : IR c = {0, 1}) : False := by
  have hn5 : 5 ≤ n := by omega
  have hsurp := surplus_ineq c hn5
  rw [hIL, hIR, Finset.card_singleton, Finset.card_pair (zmod_one_ne_zero hn5).symm] at hsurp
  have hL0 : c.Lx 0 ∉ W.T := (Finset.mem_filter.mp (by rw [hIL]; simp : (0 : ZMod n) ∈ IL c)).2
  have h0notML : (0 : ZMod n) ∉ ML c := fun h => hL0 (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  by_cases hm0 : W.orEnd (c.Lx 0) = W.orEnd (c.Ry 0)
  · have hb := two_sided_merged00_bound c hn5 hL0 hm0
    have hex0 : W.extra = 0 := by omega
    obtain ⟨a, ha, ha0, ha1, ham1⟩ := exists_ML_away c h0notML (by omega)
    exact kill_two_sided3_merged00_via_ML c hn5 hIR hex0 ha ha0 ha1 ham1
  · by_cases hm1 : W.orEnd (c.Lx 0) = W.orEnd (c.Ry 1)
    · let c' := c.reflect
      have hIL' : IL c' = {0} := by
        ext i; rw [mem_IL, Finset.mem_singleton]
        have : c'.Lx i ∉ W.T ↔ -i ∈ IL c := by simp [c', Ctx.reflect, mem_IL]
        rw [this, hIL, Finset.mem_singleton]; exact neg_eq_zero
      have hIR' : IR c' = {0, 1} := by
        ext j; rw [mem_IR, Finset.mem_insert, Finset.mem_singleton]
        have : c'.Ry j ∉ W.T ↔ 1 - j ∈ IR c := by simp [c', Ctx.reflect, mem_IR]
        rw [this, hIR]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h)
          · exact Or.inr (sub_eq_zero.mp h).symm
          · exact Or.inl (by have h0 : j = 1 - (1 - j) := (by ring); rw [h0, h, sub_self])
        · rintro (rfl | rfl) <;> simp
      have hsurp' := surplus_ineq c' hn5
      rw [hIL', hIR', Finset.card_singleton, Finset.card_pair (zmod_one_ne_zero hn5).symm] at hsurp'
      have hL0' : c'.Lx 0 ∉ W.T := by simpa [c', Ctx.reflect] using hL0
      have hm0' : W.orEnd (c'.Lx 0) = W.orEnd (c'.Ry 0) := by simpa [c', Ctx.reflect] using hm1
      have hb' := two_sided_merged00_bound c' hn5 hL0' hm0'
      have hex0 : W.extra = 0 := by omega
      have h0notML' : (0 : ZMod n) ∉ ML c' := fun h => hL0' (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      obtain ⟨a, ha, ha0, ha1, ham1⟩ := exists_ML_away c' h0notML' (by omega)
      exact kill_two_sided3_merged00_via_ML c' hn5 hIR' hex0 ha ha0 ha1 ham1
    · have hb := two_sided3_unmerged_bound c hn5 hIL hIR hm0 hm1
      have hex1 : W.extra ≤ 1 := by omega
      obtain ⟨a, ha, ha0, ha1, ham1⟩ := exists_ML_away c h0notML (by omega)
      exact kill_two_sided3_unmerged_via_ML c hn5 hIL hIR hm0 hm1 hex1 ha ha0 ha1 ham1

lemma contra_ge7 (hn : 7 ≤ n) (W : SatWitness n) : False := by
  obtain ⟨c, hc⟩ := classify_I (by omega) W
  rcases hc with ⟨hIL, _⟩ | ⟨hIL, hIR⟩ | ⟨hIL, hIR⟩
  · exact contra_one_sided_ge7 c hn hIL
  · exact contra_two_sided2_ge7 c hn hIL hIR
  · exact contra_two_sided3_ge7 c hn hIL hIR

end ContraGe7

section SmallCasesHelpers

variable {n : ℕ} [NeZero n] {W : SatWitness n}

lemma MR_consec_pair (c : Ctx n W) (hn : 5 ≤ n) {j : ZMod n}
    (h1 : j ∈ MR c) (h2 : j + 1 ∈ MR c) :
    W.orEnd (c.Lx (j - 1)) = W.orEnd (c.Ry j) ∧
    W.orEnd (c.Lx (j + 1)) = W.orEnd (c.Ry (j + 1)) ∧
    j - 1 ∉ MR c ∧ j + 2 ∉ MR c := by
  obtain ⟨_, i1, hm1⟩ := (mem_MR c).mp h1
  obtain ⟨_, i2, hm2⟩ := (mem_MR c).mp h2
  have hi1 : W.orEnd (c.Lx (j - 1)) = W.orEnd (c.Ry j) := by
    rcases matched_idx c hm1 with h | h
    · exfalso
      rw [← h] at hm1
      exact matched_type0_forbids_nextR c hn hm1 i2 hm2
    · have : i1 = j - 1 := eq_sub_of_add_eq h.symm
      rwa [this] at hm1
  have hi2 : W.orEnd (c.Lx (j + 1)) = W.orEnd (c.Ry (j + 1)) := by
    rcases matched_idx c hm2 with h | h
    · rwa [← h] at hm2
    · exfalso
      have hi2e : i2 = j := add_right_cancel h.symm
      rw [hi2e] at hm2
      have hi1' : W.orEnd (c.Lx (j - 1)) = W.orEnd (c.Ry ((j - 1) + 1)) := by
        rwa [sub_add_cancel]
      have hfb := matched_type1_forbids_nextL c hn hi1' (j + 1)
      rw [sub_add_cancel] at hfb
      exact hfb hm2
  have hnot_next : j + 2 ∉ MR c := by
    intro h3
    obtain ⟨_, i3, hm3⟩ := (mem_MR c).mp h3
    have hfb := matched_type0_forbids_nextR c hn hi2 i3
    rw [show j + 1 + 1 = j + 2 by ring] at hfb
    exact hfb hm3
  have hnot_prev : j - 1 ∉ MR c := by
    intro h0
    obtain ⟨_, i0, hm0⟩ := (mem_MR c).mp h0
    have htype0_j : W.orEnd (c.Lx j) = W.orEnd (c.Ry j) := by
      rcases matched_idx c hm0 with h | h
      · exfalso
        rw [← h] at hm0
        have hfb := matched_type0_forbids_nextR c hn hm0 (j - 1)
        rw [sub_add_cancel] at hfb
        exact hfb hi1
      · have hi0 : i0 = j - 2 := by
          have : i0 + 1 = j - 1 := h.symm
          have h' : i0 = (i0 + 1) - 1 := by ring
          rw [h', this]; ring
        rw [hi0] at hm0
        have hm0' : W.orEnd (c.Lx (j - 2)) = W.orEnd (c.Ry ((j - 2) + 1)) := by
          rwa [show j - 2 + 1 = j - 1 by ring]
        have hfb := matched_type1_forbids_nextL c hn hm0' j
        rw [show j - 2 + 1 = j - 1 by ring] at hfb
        exact absurd hi1 hfb
    exact zmod_sub_one_ne hn j (orEnd_Lx_inj c hn (hi1.trans htype0_j.symm))
  exact ⟨hi1, hi2, hnot_prev, hnot_next⟩

lemma contra_one_sided_UR1_IR_ge2 (c : Ctx n W) (hn : 5 ≤ n) (hIL : IL c = ∅)
    (hUR1 : (UR c).card = 1) (hIR2 : 2 ≤ (IR c).card) : False := by
  have hUR_ex := one_sided_UR_extra c hn hIL
  have hex0 : W.extra = 0 := by omega
  have hTR_IR := TR_add_IR c
  obtain ⟨y0, hy0⟩ := Finset.card_eq_one.mp hUR1
  have hy0_TR : y0 ∈ TR c := (Finset.mem_filter.mp (by rw [hy0]; simp : y0 ∈ UR c)).1
  have hy0_notIR : y0 ∉ IR c := fun h => (mem_IR c).mp h ((mem_TR c).mp hy0_TR)
  have hLx_T : ∀ i : ZMod n, c.Lx i ∈ W.T := by
    intro i; by_contra hnot
    have : i ∈ IL c := (mem_IL c).mpr hnot
    rw [hIL] at this; exact Finset.notMem_empty _ this
  have hkv_avoid : ∀ i : ZMod n, i ≠ y0 → i ≠ y0 - 1 → kv W (c.Lx i) = 1 := by
    intro i hi1 hi2
    apply kv_eq_one_of_no_UR c hn (hLx_T i)
    · rw [hy0, Finset.mem_singleton]; exact hi1
    · rw [hy0, Finset.mem_singleton]; intro e; exact hi2 (eq_sub_of_add_eq e)
  by_cases hIR4 : 4 ≤ (IR c).card
  · let i := y0 + 1
    have hi1 : i ≠ y0 := zmod_add_one_ne hn y0
    have hi2 : i ≠ y0 - 1 := (zmod_sub_one_ne_add_one hn y0).symm
    apply kill_one_sided_at c hn hIL i (hkv_avoid i hi1 hi2)
    · have := card_filter_ne_pair (IR c) i (i + 1); omega
    · intro _
      refine ⟨y0, hy0_TR, hi1.symm, ?_⟩
      intro e
      exact zmod_add_two_ne hn y0 (by rw [show y0 + 2 = i + 1 by dsimp [i]; ring]; exact e.symm)
  · by_cases hIR3 : (IR c).card = 3
    · by_cases hm1 : y0 - 1 ∈ IR c
      · set F : Finset (ZMod n) := IR c ∪ {y0}
        have hF : F.card < n := by
          have h1 : F.card ≤ (IR c).card + ({y0} : Finset (ZMod n)).card := Finset.card_union_le _ _
          rw [Finset.card_singleton] at h1; omega
        obtain ⟨i, hiF⟩ := exists_notMem_of_card_lt F hF
        simp only [F, Finset.mem_union, Finset.mem_singleton, not_or] at hiF
        have hi_ne_m1 : i ≠ y0 - 1 := fun e => hiF.1 (e ▸ hm1)
        apply kill_one_sided_at c hn hIL i (hkv_avoid i hiF.2 hi_ne_m1)
        · have := card_filter_ne_pair_of_notMem (IR c) hiF.1 (i + 1); omega
        · intro _
          exact ⟨y0, hy0_TR, Ne.symm hiF.2, fun e => hi_ne_m1 (eq_sub_of_add_eq e.symm)⟩
      · have hkv := kv_eq_one_of_no_IR_adj c hn (by omega) (hLx_T (y0 - 1)) hm1 (by simpa [sub_add_cancel] using hy0_notIR)
        apply kill_one_sided_at c hn hIL (y0 - 1) hkv
        · rw [card_filter_ne_pair_of_both_notMem (IR c) hm1 (by simpa [sub_add_cancel] using hy0_notIR)]; omega
        · intro heq
          rw [card_filter_ne_pair_of_both_notMem (IR c) hm1 (by simpa [sub_add_cancel] using hy0_notIR)] at heq
          omega
    · have hIR2eq : (IR c).card = 2 := by omega
      set F : Finset (ZMod n) := IR c ∪ (IR c).image (fun j => j - 1)
      have hF : F.card < n := by
        have h1 : F.card ≤ (IR c).card + ((IR c).image (fun j => j - 1)).card := Finset.card_union_le _ _
        have h2 := Finset.card_image_le (s := IR c) (f := fun j => j - 1)
        omega
      obtain ⟨i, hiF⟩ := exists_notMem_of_card_lt F hF
      simp only [F, Finset.mem_union, Finset.mem_image, not_or] at hiF
      have hi1_not : i + 1 ∉ IR c := fun h => hiF.2 ⟨i + 1, h, by abel⟩
      have hkv := kv_eq_one_of_no_IR_adj c hn (by omega) (hLx_T i) hiF.1 hi1_not
      apply kill_one_sided_at c hn hIL i hkv
      · rw [card_filter_ne_pair_of_both_notMem (IR c) hiF.1 hi1_not]; omega
      · intro _; exact exists_TR_avoid c i (by omega)

lemma contra_one_sided_UR0_IR_ge4_ge6 (c : Ctx n W) (hn : 6 ≤ n) (hIL : IL c = ∅)
    (hUR0 : UR c = ∅) (hIR4 : 4 ≤ (IR c).card) : False := by
  have hn5 : 5 ≤ n := by omega
  have hUR_ex := one_sided_UR_extra c hn5 hIL
  have hTR_IR := TR_add_IR c
  have hLx_T : ∀ i : ZMod n, c.Lx i ∈ W.T := by
    intro i; by_contra hnot
    have : i ∈ IL c := (mem_IL c).mpr hnot
    rw [hIL] at this; exact Finset.notMem_empty _ this
  have hkv_all : ∀ i : ZMod n, kv W (c.Lx i) = 1 := fun i =>
    kv_eq_one_of_no_UR c hn5 (hLx_T i) (by rw [hUR0]; simp) (by rw [hUR0]; simp)
  by_cases hIR5 : 5 ≤ (IR c).card
  · apply kill_one_sided_at c hn5 hIL 0 (hkv_all 0)
    · have := card_filter_ne_pair (IR c) 0 (0 + 1); omega
    · intro heq
      have hTR_pos : 0 < (TR c).card := by
        have := card_filter_ne_pair (IR c) 0 (0 + 1)
        omega
      by_cases h01 : (0 : ZMod n) ∉ TR c ∧ (0 + 1 : ZMod n) ∉ TR c
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp hTR_pos
        exact ⟨w, hw, fun e => h01.1 (e ▸ hw), fun e => h01.2 (e ▸ hw)⟩
      · have hne : ∃ x ∈ ({0, 0 + 1} : Finset (ZMod n)), x ∉ IR c := by
          by_cases h0 : (0 : ZMod n) ∈ TR c
          · exact ⟨0, by simp, fun h => (mem_IR c).mp h ((mem_TR c).mp h0)⟩
          · have h1 : (0 + 1 : ZMod n) ∈ TR c := by tauto
            exact ⟨0 + 1, by simp, fun h => (mem_IR c).mp h ((mem_TR c).mp h1)⟩
        obtain ⟨x, hx01, hxnot⟩ := hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx01
        rcases hx01 with rfl | rfl
        · have := card_filter_ne_pair_of_notMem (IR c) hxnot (0 + 1); omega
        · have : ((IR c).filter (fun j => j ≠ 0 ∧ j ≠ 0 + 1)).card = ((IR c).filter (fun j => j ≠ 0 + 1 ∧ j ≠ 0)).card := by
            congr 1; ext j; simp [and_comm]
          rw [this] at heq
          have := card_filter_ne_pair_of_notMem (IR c) hxnot 0; omega
  · have hIR4eq : (IR c).card = 4 := by omega
    have hTR2 : 2 ≤ (TR c).card := by omega
    obtain ⟨a, haTR, b, hbTR, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (TR c).card)
    have ha_notIR : a ∉ IR c := fun h => (mem_IR c).mp h ((mem_TR c).mp haTR)
    have hb_notIR : b ∉ IR c := fun h => (mem_IR c).mp h ((mem_TR c).mp hbTR)
    by_cases hba : b = a + 1
    · apply kill_one_sided_at c hn5 hIL a (hkv_all a)
      · rw [card_filter_ne_pair_of_both_notMem (IR c) ha_notIR (hba ▸ hb_notIR)]; omega
      · intro heq
        rw [card_filter_ne_pair_of_both_notMem (IR c) ha_notIR (hba ▸ hb_notIR)] at heq
        omega
    · apply kill_one_sided_at c hn5 hIL a (hkv_all a)
      · have := card_filter_ne_pair_of_notMem (IR c) ha_notIR (a + 1); omega
      · intro _; exact ⟨b, hbTR, hab.symm, hba⟩

omit [NeZero n] in
lemma twoSharedExits_three_2I (W : SatWitness n) (he1 : W.extra = 1)
    {v1 v2 v3 w1 w2 w3 r1 r2 r3 : Fin (n + n)}
    (hv1T : v1 ∈ W.T) (hv2T : v2 ∈ W.T) (hv3T : v3 ∈ W.T)
    (hkv1 : kv W v1 = 1) (hkv2 : kv W v2 = 1) (hkv3 : kv W v3 = 1)
    (hv12_or : W.orEnd v1 ≠ W.orEnd v2)
    (hr1I : r1 ∉ W.T) (hr2I : r2 ∉ W.T) (hr3I : r3 ∉ W.T)
    (hr12 : W.orEnd r1 ≠ W.orEnd r2) (hr13 : W.orEnd r1 ≠ W.orEnd r3) (hr23 : W.orEnd r2 ≠ W.orEnd r3)
    (hv1_r2 : W.G.Adj v1 r2) (hv1_r3 : W.G.Adj v1 r3) (hv1_w1 : W.G.Adj v1 w1)
    (hv2_r1 : W.G.Adj v2 r1) (hv2_r3 : W.G.Adj v2 r3) (hv2_w2 : W.G.Adj v2 w2)
    (hv3_r1 : W.G.Adj v3 r1) (hv3_r2 : W.G.Adj v3 r2) (hv3_w3 : W.G.Adj v3 w3)
    (hw1_f2 : W.valOn w1 (W.orEnd r2) = false) (hw1_f3 : W.valOn w1 (W.orEnd r3) = false)
    (hw2_f1 : W.valOn w2 (W.orEnd r1) = false) (hw2_f2 : W.valOn w2 (W.orEnd r2) = false) (hw2_f3 : W.valOn w2 (W.orEnd r3) = false)
    (hw3_f1 : W.valOn w3 (W.orEnd r1) = false) (hw3_f2 : W.valOn w3 (W.orEnd r2) = false) (hw3_f3 : W.valOn w3 (W.orEnd r3) = false) :
    False := by
  have hf12 : W.follow r1 ≠ W.follow r2 := fun e => hr12 (W.hfollow_inj r1 hr1I r2 hr2I e)
  have hf13 : W.follow r1 ≠ W.follow r3 := fun e => hr13 (W.hfollow_inj r1 hr1I r3 hr3I e)
  have hf23 : W.follow r2 ≠ W.follow r3 := fun e => hr23 (W.hfollow_inj r2 hr2I r3 hr3I e)
  have hv1_le : (W.bound v1).card ≤ 3 := by have := W.hbound_card v1 hv1T; change (W.bound v1).card ≤ 1 + kv W v1 + W.extra at this; omega
  have hv2_le : (W.bound v2).card ≤ 3 := by have := W.hbound_card v2 hv2T; change (W.bound v2).card ≤ 1 + kv W v2 + W.extra at this; omega
  have hv3_le : (W.bound v3).card ≤ 3 := by have := W.hbound_card v3 hv3T; change (W.bound v3).card ≤ 1 + kv W v3 + W.extra at this; omega
  obtain ⟨h1, hfm1⟩ := W.hFM_exists v1 w1 hv1_w1
  obtain ⟨h2, hfm2⟩ := W.hFM_exists v2 w2 hv2_w2
  obtain ⟨h3, hfm3⟩ := W.hFM_exists v3 w3 hv3_w3
  have hh1_2 : h1 ≠ W.follow r2 := fun e => W.hFM_ne_follow r2 hr2I v1 w1 (val_orEnd_adj W r2 v1 hv1_r2.symm) hw1_f2 (e ▸ hfm1)
  have hh1_3 : h1 ≠ W.follow r3 := fun e => W.hFM_ne_follow r3 hr3I v1 w1 (val_orEnd_adj W r3 v1 hv1_r3.symm) hw1_f3 (e ▸ hfm1)
  have hh2_1 : h2 ≠ W.follow r1 := fun e => W.hFM_ne_follow r1 hr1I v2 w2 (val_orEnd_adj W r1 v2 hv2_r1.symm) hw2_f1 (e ▸ hfm2)
  have hh2_3 : h2 ≠ W.follow r3 := fun e => W.hFM_ne_follow r3 hr3I v2 w2 (val_orEnd_adj W r3 v2 hv2_r3.symm) hw2_f3 (e ▸ hfm2)
  have hh3_1 : h3 ≠ W.follow r1 := fun e => W.hFM_ne_follow r1 hr1I v3 w3 (val_orEnd_adj W r1 v3 hv3_r1.symm) hw3_f1 (e ▸ hfm3)
  have hh3_2 : h3 ≠ W.follow r2 := fun e => W.hFM_ne_follow r2 hr2I v3 w3 (val_orEnd_adj W r2 v3 hv3_r2.symm) hw3_f2 (e ▸ hfm3)
  have hb1 : W.bound v1 = {W.follow r2, W.follow r3, h1} :=
    bound_eq_three_of_mem W hv1_le hf23 hh1_2.symm hh1_3.symm
      (W.hfollow_mem r2 hr2I v1 hv1T hv1_r2) (W.hfollow_mem r3 hr3I v1 hv1T hv1_r3) (W.hFM_mem_bound h1 v1 w1 hfm1).1
  have hb2 : W.bound v2 = {W.follow r1, W.follow r3, h2} :=
    bound_eq_three_of_mem W hv2_le hf13 hh2_1.symm hh2_3.symm
      (W.hfollow_mem r1 hr1I v2 hv2T hv2_r1) (W.hfollow_mem r3 hr3I v2 hv2T hv2_r3) (W.hFM_mem_bound h2 v2 w2 hfm2).1
  have hb3 : W.bound v3 = {W.follow r1, W.follow r2, h3} :=
    bound_eq_three_of_mem W hv3_le hf12 hh3_1.symm hh3_2.symm
      (W.hfollow_mem r1 hr1I v3 hv3T hv3_r1) (W.hfollow_mem r2 hr2I v3 hv3T hv3_r2) (W.hFM_mem_bound h3 v3 w3 hfm3).1
  have hv1_3 : 3 ≤ (W.bound v1).card := by
    rw [hb1, Finset.card_insert_of_notMem (by simp [hf23, hh1_2.symm]), Finset.card_pair hh1_3.symm]
  have hv2_3 : 3 ≤ (W.bound v2).card := by
    rw [hb2, Finset.card_insert_of_notMem (by simp [hf13, hh2_1.symm]), Finset.card_pair hh2_3.symm]
  have hv3_3 : 3 ≤ (W.bound v3).card := by
    rw [hb3, Finset.card_insert_of_notMem (by simp [hf12, hh3_1.symm]), Finset.card_pair hh3_2.symm]
  obtain ⟨e1, e2, he12, hmem, _, hfol⟩ := W.htwoSharedExits he1 {v1, v2, v3}
    (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨hv1T, hkv1, hv1_3⟩
        · exact ⟨hv2T, hkv2, hv2_3⟩
        · exact ⟨hv3T, hkv3, hv3_3⟩)
    ⟨v1, by simp, v2, by simp, hv12_or⟩
  have hmust : ∀ e : Fin W.s,
      (∀ z ∈ ({v1, v2, v3} : Finset (Fin (n + n))), e ∈ W.bound z) →
      (∀ r, r ∉ W.T → (∃ u ∈ ({v1, v2, v3} : Finset (Fin (n + n))), W.valOn u (W.orEnd r) = false) →
        e = W.follow r → ∀ v ∈ ({v1, v2, v3} : Finset (Fin (n + n))), W.valOn v (W.orEnd r) = false) →
      e = h1 := by
    intro e hme hfe
    have he1m := hme v1 (by simp); rw [hb1] at he1m
    simp only [Finset.mem_insert, Finset.mem_singleton] at he1m
    rcases he1m with rfl | rfl | rfl
    · exfalso
      have hv2_f2 := hfe r2 hr2I ⟨v1, by simp, val_orEnd_adj W r2 v1 hv1_r2.symm⟩ rfl v2 (by simp)
      have he2m := hme v2 (by simp); rw [hb2] at he2m
      simp only [Finset.mem_insert, Finset.mem_singleton] at he2m
      rcases he2m with h | h | h
      · exact hf12 h.symm
      · exact hf23 h
      · exact W.hFM_ne_follow r2 hr2I v2 w2 hv2_f2 hw2_f2 (h ▸ hfm2)
    · exfalso
      have hv3_f3 := hfe r3 hr3I ⟨v1, by simp, val_orEnd_adj W r3 v1 hv1_r3.symm⟩ rfl v3 (by simp)
      have he3m := hme v3 (by simp); rw [hb3] at he3m
      simp only [Finset.mem_insert, Finset.mem_singleton] at he3m
      rcases he3m with h | h | h
      · exact hf13 h.symm
      · exact hf23 h.symm
      · exact W.hFM_ne_follow r3 hr3I v3 w3 hv3_f3 hw3_f3 (h ▸ hfm3)
    · rfl
  have he1_eq : e1 = h1 := hmust e1 (fun z hz => (hmem z hz).1) (fun r hr hu => (hfol r hr hu).1)
  have he2_eq : e2 = h1 := hmust e2 (fun z hz => (hmem z hz).2) (fun r hr hu => (hfol r hr hu).2)
  exact he12 (he1_eq.trans he2_eq.symm)

omit [NeZero n] in
lemma twoSharedExits_one3I_two2I (W : SatWitness n) (he1 : W.extra = 1)
    {v0 v1 v2 w1 w2 r1 r2 r3 : Fin (n + n)}
    (hv0T : v0 ∈ W.T) (hv1T : v1 ∈ W.T) (hv2T : v2 ∈ W.T)
    (hkv0 : kv W v0 = 1) (hkv1 : kv W v1 = 1) (hkv2 : kv W v2 = 1)
    (hv01_or : W.orEnd v0 ≠ W.orEnd v1)
    (hr1I : r1 ∉ W.T) (hr2I : r2 ∉ W.T) (hr3I : r3 ∉ W.T)
    (hr12 : W.orEnd r1 ≠ W.orEnd r2) (hr13 : W.orEnd r1 ≠ W.orEnd r3) (hr23 : W.orEnd r2 ≠ W.orEnd r3)
    (hv0_r1 : W.G.Adj v0 r1) (hv0_r2 : W.G.Adj v0 r2) (hv0_r3 : W.G.Adj v0 r3)
    (hv1_r2 : W.G.Adj v1 r2) (hv1_r3 : W.G.Adj v1 r3) (hv1_w1 : W.G.Adj v1 w1)
    (hv2_r1 : W.G.Adj v2 r1) (hv2_r3 : W.G.Adj v2 r3) (hv2_w2 : W.G.Adj v2 w2)
    (hw1_f1 : W.valOn w1 (W.orEnd r1) = false) (hw1_f2 : W.valOn w1 (W.orEnd r2) = false) (hw1_f3 : W.valOn w1 (W.orEnd r3) = false)
    (hw2_f1 : W.valOn w2 (W.orEnd r1) = false) (hw2_f2 : W.valOn w2 (W.orEnd r2) = false) (hw2_f3 : W.valOn w2 (W.orEnd r3) = false) :
    False := by
  have hf12 : W.follow r1 ≠ W.follow r2 := fun e => hr12 (W.hfollow_inj r1 hr1I r2 hr2I e)
  have hf13 : W.follow r1 ≠ W.follow r3 := fun e => hr13 (W.hfollow_inj r1 hr1I r3 hr3I e)
  have hf23 : W.follow r2 ≠ W.follow r3 := fun e => hr23 (W.hfollow_inj r2 hr2I r3 hr3I e)
  have hv0_le : (W.bound v0).card ≤ 3 := by have := W.hbound_card v0 hv0T; change (W.bound v0).card ≤ 1 + kv W v0 + W.extra at this; omega
  have hv1_le : (W.bound v1).card ≤ 3 := by have := W.hbound_card v1 hv1T; change (W.bound v1).card ≤ 1 + kv W v1 + W.extra at this; omega
  have hv2_le : (W.bound v2).card ≤ 3 := by have := W.hbound_card v2 hv2T; change (W.bound v2).card ≤ 1 + kv W v2 + W.extra at this; omega
  obtain ⟨h1, hfm1⟩ := W.hFM_exists v1 w1 hv1_w1
  obtain ⟨h2, hfm2⟩ := W.hFM_exists v2 w2 hv2_w2
  have hh1_2 : h1 ≠ W.follow r2 := fun e => W.hFM_ne_follow r2 hr2I v1 w1 (val_orEnd_adj W r2 v1 hv1_r2.symm) hw1_f2 (e ▸ hfm1)
  have hh1_3 : h1 ≠ W.follow r3 := fun e => W.hFM_ne_follow r3 hr3I v1 w1 (val_orEnd_adj W r3 v1 hv1_r3.symm) hw1_f3 (e ▸ hfm1)
  have hh2_1 : h2 ≠ W.follow r1 := fun e => W.hFM_ne_follow r1 hr1I v2 w2 (val_orEnd_adj W r1 v2 hv2_r1.symm) hw2_f1 (e ▸ hfm2)
  have hh2_3 : h2 ≠ W.follow r3 := fun e => W.hFM_ne_follow r3 hr3I v2 w2 (val_orEnd_adj W r3 v2 hv2_r3.symm) hw2_f3 (e ▸ hfm2)
  have hb0 : W.bound v0 = {W.follow r1, W.follow r2, W.follow r3} :=
    bound_eq_three_of_mem W hv0_le hf12 hf13 hf23
      (W.hfollow_mem r1 hr1I v0 hv0T hv0_r1) (W.hfollow_mem r2 hr2I v0 hv0T hv0_r2) (W.hfollow_mem r3 hr3I v0 hv0T hv0_r3)
  have hb1 : W.bound v1 = {W.follow r2, W.follow r3, h1} :=
    bound_eq_three_of_mem W hv1_le hf23 hh1_2.symm hh1_3.symm
      (W.hfollow_mem r2 hr2I v1 hv1T hv1_r2) (W.hfollow_mem r3 hr3I v1 hv1T hv1_r3) (W.hFM_mem_bound h1 v1 w1 hfm1).1
  have hb2 : W.bound v2 = {W.follow r1, W.follow r3, h2} :=
    bound_eq_three_of_mem W hv2_le hf13 hh2_1.symm hh2_3.symm
      (W.hfollow_mem r1 hr1I v2 hv2T hv2_r1) (W.hfollow_mem r3 hr3I v2 hv2T hv2_r3) (W.hFM_mem_bound h2 v2 w2 hfm2).1
  have hv0_3 : 3 ≤ (W.bound v0).card := by
    rw [hb0, Finset.card_insert_of_notMem (by simp [hf12, hf13]), Finset.card_pair hf23]
  have hv1_3 : 3 ≤ (W.bound v1).card := by
    rw [hb1, Finset.card_insert_of_notMem (by simp [hf23, hh1_2.symm]), Finset.card_pair hh1_3.symm]
  have hv2_3 : 3 ≤ (W.bound v2).card := by
    rw [hb2, Finset.card_insert_of_notMem (by simp [hf13, hh2_1.symm]), Finset.card_pair hh2_3.symm]
  obtain ⟨e1, e2, he12, hmem, _, hfol⟩ := W.htwoSharedExits he1 {v0, v1, v2}
    (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨hv0T, hkv0, hv0_3⟩
        · exact ⟨hv1T, hkv1, hv1_3⟩
        · exact ⟨hv2T, hkv2, hv2_3⟩)
    ⟨v0, by simp, v1, by simp, hv01_or⟩
  have hmust : ∀ e : Fin W.s,
      (∀ z ∈ ({v0, v1, v2} : Finset (Fin (n + n))), e ∈ W.bound z) →
      (∀ r, r ∉ W.T → (∃ u ∈ ({v0, v1, v2} : Finset (Fin (n + n))), W.valOn u (W.orEnd r) = false) →
        e = W.follow r → ∀ v ∈ ({v0, v1, v2} : Finset (Fin (n + n))), W.valOn v (W.orEnd r) = false) →
      e = W.follow r3 := by
    intro e hme hfe
    have he0m := hme v0 (by simp); rw [hb0] at he0m
    simp only [Finset.mem_insert, Finset.mem_singleton] at he0m
    rcases he0m with rfl | rfl | rfl
    · exfalso
      have hv1_f1 := hfe r1 hr1I ⟨v0, by simp, val_orEnd_adj W r1 v0 hv0_r1.symm⟩ rfl v1 (by simp)
      have he1m := hme v1 (by simp); rw [hb1] at he1m
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1m
      rcases he1m with h | h | h
      · exact hf12 h
      · exact hf13 h
      · exact W.hFM_ne_follow r1 hr1I v1 w1 hv1_f1 hw1_f1 (h ▸ hfm1)
    · exfalso
      have hv2_f2 := hfe r2 hr2I ⟨v0, by simp, val_orEnd_adj W r2 v0 hv0_r2.symm⟩ rfl v2 (by simp)
      have he2m := hme v2 (by simp); rw [hb2] at he2m
      simp only [Finset.mem_insert, Finset.mem_singleton] at he2m
      rcases he2m with h | h | h
      · exact hf12 h.symm
      · exact hf23 h
      · exact W.hFM_ne_follow r2 hr2I v2 w2 hv2_f2 hw2_f2 (h ▸ hfm2)
    · rfl
  have he1_eq : e1 = W.follow r3 := hmust e1 (fun z hz => (hmem z hz).1) (fun r hr hu => (hfol r hr hu).1)
  have he2_eq : e2 = W.follow r3 := hmust e2 (fun z hz => (hmem z hz).2) (fun r hr hu => (hfol r hr hu).2)
  exact he12 (he1_eq.trans he2_eq.symm)

lemma reflect_two_sided3 (c : Ctx n W) (hIL : IL c = {0}) (hIR : IR c = {0, 1}) :
    IL c.reflect = {0} ∧ IR c.reflect = {0, 1} := by
  refine ⟨?_, ?_⟩
  · ext i; rw [mem_IL, Finset.mem_singleton]
    have : c.reflect.Lx i ∉ W.T ↔ -i ∈ IL c := by simp [Ctx.reflect, mem_IL]
    rw [this, hIL, Finset.mem_singleton]; exact neg_eq_zero
  · ext j; rw [mem_IR, Finset.mem_insert, Finset.mem_singleton]
    have : c.reflect.Ry j ∉ W.T ↔ 1 - j ∈ IR c := by simp [Ctx.reflect, mem_IR]
    rw [this, hIR]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inr (sub_eq_zero.mp h).symm
      · exact Or.inl (by have h0 : j = 1 - (1 - j) := (by ring); rw [h0, h, sub_self])
    · rintro (rfl | rfl) <;> simp

end SmallCasesHelpers

section ContraEq6

lemma zmod6_cases (x : ZMod 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  revert x; decide

lemma contra_6_one_sided (W : SatWitness 6) (c : Ctx 6 W) (hIL : IL c = ∅) (h0IR : (0 : ZMod 6) ∈ IR c) : False := by
  have hn5 : (5 : ℕ) ≤ 6 := by omega
  have hUR_ex := one_sided_UR_extra c hn5 hIL
  have hTR_IR := TR_add_IR c
  have hMR_UR := MR_add_UR_eq_TR c
  have hML_MR := ML_card_eq_MR c hn5
  have h3ML := three_mul_ML_le c hn5
  have hLx_T : ∀ i : ZMod 6, c.Lx i ∈ W.T := by
    intro i; by_contra hnot
    have : i ∈ IL c := (mem_IL c).mpr hnot
    rw [hIL] at this; exact Finset.notMem_empty _ this
  have hR0_notT : c.Ry 0 ∉ W.T := (mem_IR c).mp h0IR
  have h0notMR : (0 : ZMod 6) ∉ MR c := fun h => hR0_notT ((mem_MR c).mp h).1
  have hMR4_forced : (MR c).card = 4 → MR c = {1, 2, 4, 5} := by
    intro hMR4
    have hMR_sub : MR c ⊆ {1, 2, 3, 4, 5} := by
      intro j hj; rcases zmod6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hj h0notMR
      all_goals simp
    have h3notMR : (3 : ZMod 6) ∉ MR c := by
      intro h3
      have hMR_eq : ∀ x ∈ ({1, 2, 4, 5} : Finset (ZMod 6)), x ∉ MR c →
          ∀ y ∈ ({1, 2, 4, 5} : Finset (ZMod 6)), y ≠ x → y ∈ MR c := by
        intro x hx_in hx y hy_in hyx
        by_contra hy_not
        have hsub : MR c ⊆ (({1, 2, 3, 4, 5} : Finset (ZMod 6)).erase x).erase y := by
          intro z hz
          rw [Finset.mem_erase, Finset.mem_erase]
          exact ⟨fun e => hy_not (e ▸ hz), fun e => hx (e ▸ hz), hMR_sub hz⟩
        have hc := Finset.card_le_card hsub
        have hx5 : x ∈ ({1, 2, 3, 4, 5} : Finset (ZMod 6)) :=
          (by decide : ({1, 2, 4, 5} : Finset (ZMod 6)) ⊆ {1, 2, 3, 4, 5}) hx_in
        have hy5 : y ∈ ({1, 2, 3, 4, 5} : Finset (ZMod 6)) :=
          (by decide : ({1, 2, 4, 5} : Finset (ZMod 6)) ⊆ {1, 2, 3, 4, 5}) hy_in
        have h5 : ({1, 2, 3, 4, 5} : Finset (ZMod 6)).card = 5 := by decide
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyx, hy5⟩), Finset.card_erase_of_mem hx5, h5] at hc
        omega
      by_cases h1 : (1 : ZMod 6) ∈ MR c
      · by_cases h2 : (2 : ZMod 6) ∈ MR c
        · exact (MR_consec_pair c hn5 h1 h2).2.2.2 h3
        · have h4 := hMR_eq 2 (by decide) h2 4 (by decide) (by decide)
          have h5 := hMR_eq 2 (by decide) h2 5 (by decide) (by decide)
          exact (MR_consec_pair c hn5 h3 h4).2.2.2 h5
      · have h2 := hMR_eq 1 (by decide) h1 2 (by decide) (by decide)
        have h4 := hMR_eq 1 (by decide) h1 4 (by decide) (by decide)
        exact (MR_consec_pair c hn5 h2 h3).2.2.2 h4
    apply Finset.eq_of_subset_of_card_le
    · intro j hj; have := hMR_sub hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd hj h3notMR
      · simp
      · simp
    · rw [hMR4]; decide
  by_cases hUR1 : (UR c).card = 1
  · by_cases hIR2 : 2 ≤ (IR c).card
    · exact contra_one_sided_UR1_IR_ge2 c hn5 hIL hUR1 hIR2
    · have hIR1 : (IR c).card = 1 := by
        have := Finset.card_pos.mpr ⟨0, h0IR⟩; omega
      have hMR4 : (MR c).card = 4 := by omega
      have hex0 : W.extra = 0 := by omega
      have hMR_eq := hMR4_forced hMR4
      have h1MR : (1 : ZMod 6) ∈ MR c := by rw [hMR_eq]; decide
      have h2MR : (2 : ZMod 6) ∈ MR c := by rw [hMR_eq]; decide
      have h4MR : (4 : ZMod 6) ∈ MR c := by rw [hMR_eq]; decide
      have h5MR : (5 : ZMod 6) ∈ MR c := by rw [hMR_eq]; decide
      obtain ⟨hm34, hm55, _, _⟩ := MR_consec_pair c hn5 h4MR (by rwa [show (4 : ZMod 6) + 1 = 5 by decide])
      rw [show (4 : ZMod 6) - 1 = 3 by decide] at hm34
      rw [show (4 : ZMod 6) + 1 = 5 by decide] at hm55
      have hm34' : W.orEnd (c.Lx 3) = W.orEnd (c.Ry (3 + 1)) := by rwa [show (3 : ZMod 6) + 1 = 4 by decide]
      have h3ML : (3 : ZMod 6) ∈ ML c := (mem_ML c).mpr ⟨hLx_T 3, 4, hm34⟩
      have h1_kv : kv W (c.Lx 1) = 1 := by
        apply kv_eq_one_of_no_UR c hn5 (hLx_T 1)
        · intro h; exact ((mem_UR c).mp h).2 ((mem_MR c).mp h1MR).2
        · intro h; rw [show (1 : ZMod 6) + 1 = 2 by decide] at h; exact ((mem_UR c).mp h).2 ((mem_MR c).mp h2MR).2
      have h3_kv : kv W (c.Lx 3) = 1 := kv_eq_one_of_ML c hn5 h3ML
      have h13 : W.G.Adj (c.Lx 1) (c.Lx 3) := (matched_type1_Lx_adj c hm34' (by decide) (by decide)).symm
      have h15 : W.G.Adj (c.Lx 1) (c.Lx 5) := (matched_type0_Lx_adj c hm55 (by decide) (by decide)).symm
      have h35 : W.G.Adj (c.Lx 3) (c.Lx 5) := matched_type1_Lx_adj c hm34' (by decide) (by decide)
      have h1_r0 : W.G.Adj (c.Lx 1) (c.Ry 0) := (c.hcross 1 0).mpr (by decide)
      have h3_r0 : W.G.Adj (c.Lx 3) (c.Ry 0) := (c.hcross 3 0).mpr (by decide)
      have h5_f0 : W.valOn (c.Lx 5) (W.orEnd (c.Ry 0)) = false := by
        have hprev : (0 : ZMod 6) - 1 ∈ MR c := by rwa [show (0 : ZMod 6) - 1 = 5 by decide]
        have hf := val_orEnd_Ry_Lx_of_prev_MR c hn5 hprev
        rwa [show (0 : ZMod 6) - 1 = 5 by decide] at hf
      exact genTriangle W hex0 (c.Lx 1) (c.Lx 3) (c.Lx 5) (c.Ry 0) (c.Ry 0)
        (hLx_T 1) (hLx_T 3) h1_kv h3_kv hR0_notT hR0_notT
        h13 h15 h35 h1_r0 h3_r0
        (val_orEnd_adj W (c.Ry 0) (c.Lx 3) h3_r0.symm) h5_f0
        (val_orEnd_adj W (c.Ry 0) (c.Lx 1) h1_r0.symm) h5_f0
  · have hUR0 : UR c = ∅ := Finset.card_eq_zero.mp (by omega)
    have hkv_all : ∀ i : ZMod 6, kv W (c.Lx i) = 1 := fun i =>
      kv_eq_one_of_no_UR c hn5 (hLx_T i) (by rw [hUR0]; simp) (by rw [hUR0]; simp)
    by_cases hIR4 : 4 ≤ (IR c).card
    · exact contra_one_sided_UR0_IR_ge4_ge6 c (by omega) hIL hUR0 hIR4
    · by_cases hIR3 : (IR c).card = 3
      · by_cases hpair : ∃ i : ZMod 6, i ∉ IR c ∧ i + 1 ∉ IR c
        · obtain ⟨i, hi1, hi2⟩ := hpair
          apply kill_one_sided_at c hn5 hIL i (hkv_all i)
          · rw [card_filter_ne_pair_of_both_notMem (IR c) hi1 hi2]; omega
          · intro _; exact exists_TR_avoid c i (by omega)
        · push Not at hpair
          have hIR_eq : IR c = {0, 2, 4} := by
            have h1_not : (1 : ZMod 6) ∉ IR c := by
              intro h1
              by_cases h2 : (2 : ZMod 6) ∈ IR c
              · have h3 : (3 : ZMod 6) ∉ IR c := by
                  intro h3; have hsub : ({0, 1, 2, 3} : Finset (ZMod 6)) ⊆ IR c := by
                    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl | rfl <;> assumption
                  have hc := Finset.card_le_card hsub; rw [show ({0, 1, 2, 3} : Finset (ZMod 6)).card = 4 by decide] at hc; omega
                have h4 := hpair 3 h3
                rw [show (3 : ZMod 6) + 1 = 4 by decide] at h4
                have hsub : ({0, 1, 2, 4} : Finset (ZMod 6)) ⊆ IR c := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl | rfl <;> assumption
                have hc := Finset.card_le_card hsub; rw [show ({0, 1, 2, 4} : Finset (ZMod 6)).card = 4 by decide] at hc; omega
              · have h3 := hpair 2 h2
                rw [show (2 : ZMod 6) + 1 = 3 by decide] at h3
                have h4 : (4 : ZMod 6) ∉ IR c := by
                  intro h4; have hsub : ({0, 1, 3, 4} : Finset (ZMod 6)) ⊆ IR c := by
                    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl | rfl <;> assumption
                  have hc := Finset.card_le_card hsub; rw [show ({0, 1, 3, 4} : Finset (ZMod 6)).card = 4 by decide] at hc; omega
                have h5 := hpair 4 h4
                rw [show (4 : ZMod 6) + 1 = 5 by decide] at h5
                have hsub : ({0, 1, 3, 5} : Finset (ZMod 6)) ⊆ IR c := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl | rfl <;> assumption
                have hc := Finset.card_le_card hsub; rw [show ({0, 1, 3, 5} : Finset (ZMod 6)).card = 4 by decide] at hc; omega
            have h2 := hpair 1 h1_not
            rw [show (1 : ZMod 6) + 1 = 2 by decide] at h2
            have h3_not : (3 : ZMod 6) ∉ IR c := by
              intro h3
              have h4 : (4 : ZMod 6) ∉ IR c := by
                intro h4; have hsub : ({0, 2, 3, 4} : Finset (ZMod 6)) ⊆ IR c := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl | rfl <;> assumption
                have hc := Finset.card_le_card hsub; rw [show ({0, 2, 3, 4} : Finset (ZMod 6)).card = 4 by decide] at hc; omega
              have h5 := hpair 4 h4
              rw [show (4 : ZMod 6) + 1 = 5 by decide] at h5
              have hsub : ({0, 2, 3, 5} : Finset (ZMod 6)) ⊆ IR c := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl <;> assumption
              have hc := Finset.card_le_card hsub; rw [show ({0, 2, 3, 5} : Finset (ZMod 6)).card = 4 by decide] at hc; omega
            have h4 := hpair 3 h3_not
            rw [show (3 : ZMod 6) + 1 = 4 by decide] at h4
            exact (Finset.eq_of_subset_of_card_le
              (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
              (by rw [hIR3]; decide)).symm
          by_cases hex0 : W.extra = 0
          · apply kill_one_sided_at c hn5 hIL 0 (hkv_all 0)
            · rw [hIR_eq, hex0]; decide
            · intro _; exact exists_TR_avoid c 0 (by omega)
          · have hex1 : W.extra = 1 := by omega
            have h2IR : (2 : ZMod 6) ∈ IR c := by rw [hIR_eq]; decide
            have h4IR : (4 : ZMod 6) ∈ IR c := by rw [hIR_eq]; decide
            exact twoSharedExits_three_2I W hex1
              (hLx_T 0) (hLx_T 2) (hLx_T 4) (hkv_all 0) (hkv_all 2) (hkv_all 4)
              (fun e => (by decide : (0 : ZMod 6) ≠ 2) (orEnd_Lx_inj c hn5 e))
              hR0_notT ((mem_IR c).mp h2IR) ((mem_IR c).mp h4IR)
              (fun e => (by decide : (0 : ZMod 6) ≠ 2) (orEnd_Ry_inj c hn5 e))
              (fun e => (by decide : (0 : ZMod 6) ≠ 4) (orEnd_Ry_inj c hn5 e))
              (fun e => (by decide : (2 : ZMod 6) ≠ 4) (orEnd_Ry_inj c hn5 e))
              ((c.hcross 0 2).mpr (by decide)) ((c.hcross 0 4).mpr (by decide)) ((c.hcross 0 3).mpr (by decide))
              ((c.hcross 2 0).mpr (by decide)) ((c.hcross 2 4).mpr (by decide)) ((c.hcross 2 5).mpr (by decide))
              ((c.hcross 4 0).mpr (by decide)) ((c.hcross 4 2).mpr (by decide)) ((c.hcross 4 1).mpr (by decide))
              (val_orEnd_Ry_ne c hn5 (by decide)) (val_orEnd_Ry_ne c hn5 (by decide))
              (val_orEnd_Ry_ne c hn5 (by decide)) (val_orEnd_Ry_ne c hn5 (by decide)) (val_orEnd_Ry_ne c hn5 (by decide))
              (val_orEnd_Ry_ne c hn5 (by decide)) (val_orEnd_Ry_ne c hn5 (by decide)) (val_orEnd_Ry_ne c hn5 (by decide))
      · have hIR2 : (IR c).card = 2 := by omega
        have hMR4 : (MR c).card = 4 := by omega
        have hMR_eq := hMR4_forced hMR4
        have h3notMR : (3 : ZMod 6) ∉ MR c := by rw [hMR_eq]; decide
        have h3IR : (3 : ZMod 6) ∈ IR c := by
          rw [mem_IR]; intro h3T
          have h3UR : (3 : ZMod 6) ∈ UR c := (mem_UR c).mpr ⟨h3T, fun hm => h3notMR ((mem_MR c).mpr ⟨h3T, hm⟩)⟩
          rw [hUR0] at h3UR; exact Finset.notMem_empty _ h3UR
        have hIR_eq : IR c = {0, 3} :=
          (Finset.eq_of_subset_of_card_le
            (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by rw [hIR2]; decide)).symm
        by_cases hex0 : W.extra = 0
        · apply kill_one_sided_at c hn5 hIL 1 (hkv_all 1)
          · rw [hIR_eq, hex0]; decide
          · intro _; exact exists_TR_avoid c 1 (by omega)
        · have hex1 : W.extra = 1 := by omega
          have h4MR : (4 : ZMod 6) ∈ MR c := by rw [hMR_eq]; decide
          have h5MR : (5 : ZMod 6) ∈ MR c := by rw [hMR_eq]; decide
          obtain ⟨hm34, hm55, _, _⟩ := MR_consec_pair c hn5 h4MR (by rwa [show (4 : ZMod 6) + 1 = 5 by decide])
          rw [show (4 : ZMod 6) - 1 = 3 by decide] at hm34
          rw [show (4 : ZMod 6) + 1 = 5 by decide] at hm55
          have hm34' : W.orEnd (c.Lx 3) = W.orEnd (c.Ry (3 + 1)) := by rwa [show (3 : ZMod 6) + 1 = 4 by decide]
          have h13 : W.G.Adj (c.Lx 1) (c.Lx 3) := (matched_type1_Lx_adj c hm34' (by decide) (by decide)).symm
          have h15 : W.G.Adj (c.Lx 1) (c.Lx 5) := (matched_type0_Lx_adj c hm55 (by decide) (by decide)).symm
          have h35 : W.G.Adj (c.Lx 3) (c.Lx 5) := matched_type1_Lx_adj c hm34' (by decide) (by decide)
          have h3_f3 : W.valOn (c.Lx 3) (W.orEnd (c.Ry 3)) = false := by
            have hnext : (3 : ZMod 6) + 1 ∈ MR c := by rwa [show (3 : ZMod 6) + 1 = 4 by decide]
            exact val_orEnd_Ry_Lx_of_next_MR c hn5 hnext
          have h5_f0 : W.valOn (c.Lx 5) (W.orEnd (c.Ry 0)) = false := by
            have hprev : (0 : ZMod 6) - 1 ∈ MR c := by rwa [show (0 : ZMod 6) - 1 = 5 by decide]
            have hf := val_orEnd_Ry_Lx_of_prev_MR c hn5 hprev
            rwa [show (0 : ZMod 6) - 1 = 5 by decide] at hf
          exact propPair W hex1 (c.Lx 1) (c.Lx 3) (c.Lx 5) (c.Ry 0) (c.Ry 3)
            (hLx_T 1) (hLx_T 3) (hLx_T 5)
            (hkv_all 1) (hkv_all 3) (hkv_all 5)
            (fun e => (by decide : (3 : ZMod 6) ≠ 5) (orEnd_Lx_inj c hn5 e))
            hR0_notT ((mem_IR c).mp h3IR)
            (fun e => (by decide : (0 : ZMod 6) ≠ 3) (orEnd_Ry_inj c hn5 e))
            ((c.hcross 1 0).mpr (by decide)) ((c.hcross 1 3).mpr (by decide))
            h13 h15 h35
            ((c.hcross 3 0).mpr (by decide)) ((c.hcross 5 3).mpr (by decide))
            h3_f3 h5_f0

lemma forced_M6_merged00 (W : SatWitness 6) (c : Ctx 6 W)
    (hR0 : c.Ry 0 ∉ W.T)
    (hm0 : W.orEnd (c.Lx 0) = W.orEnd (c.Ry 0))
    (hMR3 : (MR c).card = 3) :
    W.orEnd (c.Lx 1) = W.orEnd (c.Ry 2) ∧
    W.orEnd (c.Lx 3) = W.orEnd (c.Ry 3) ∧
    W.orEnd (c.Lx 4) = W.orEnd (c.Ry 5) ∧
    (1 : ZMod 6) ∈ ML c ∧ (3 : ZMod 6) ∈ ML c ∧ (4 : ZMod 6) ∈ ML c := by
  have hn5 : (5 : ℕ) ≤ 6 := by omega
  have h0notMR : (0 : ZMod 6) ∉ MR c := fun h => hR0 ((mem_MR c).mp h).1
  have h1notMR : (1 : ZMod 6) ∉ MR c := by
    intro h1; obtain ⟨_, i, hi⟩ := (mem_MR c).mp h1
    exact matched_type0_forbids_nextR c hn5 hm0 i (by simpa using hi)
  have h5notML : (5 : ZMod 6) ∉ ML c := by
    intro h5; obtain ⟨_, j, hj⟩ := (mem_ML c).mp h5
    rcases matched_idx c hj with h | h
    · rw [h] at hj
      have hfb := matched_type0_forbids_nextR c hn5 hj 0
      rw [show (5 : ZMod 6) + 1 = 0 by decide] at hfb
      exact hfb hm0
    · rw [show (5 : ZMod 6) + 1 = 0 by decide] at h; rw [h] at hj
      exact (by decide : (5 : ZMod 6) ≠ 0) (orEnd_Lx_inj c hn5 (hj.trans hm0.symm))
  have hMR_sub : MR c ⊆ {2, 3, 4, 5} := by
    intro j hj; rcases zmod6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hj h0notMR
    · exact absurd hj h1notMR
    all_goals simp
  have h4notMR : (4 : ZMod 6) ∉ MR c := by
    intro h4
    have hMR_eq : ∀ x ∈ ({2, 3, 5} : Finset (ZMod 6)), x ∉ MR c →
        ∀ y ∈ ({2, 3, 5} : Finset (ZMod 6)), y ≠ x → y ∈ MR c := by
      intro x hx_in hx y hy_in hyx
      by_contra hy_not
      have hsub : MR c ⊆ (({2, 3, 4, 5} : Finset (ZMod 6)).erase x).erase y := by
        intro z hz; rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨fun e => hy_not (e ▸ hz), fun e => hx (e ▸ hz), hMR_sub hz⟩
      have hc := Finset.card_le_card hsub
      have hx4 : x ∈ ({2, 3, 4, 5} : Finset (ZMod 6)) :=
        (by decide : ({2, 3, 5} : Finset (ZMod 6)) ⊆ {2, 3, 4, 5}) hx_in
      have hy4 : y ∈ ({2, 3, 4, 5} : Finset (ZMod 6)) :=
        (by decide : ({2, 3, 5} : Finset (ZMod 6)) ⊆ {2, 3, 4, 5}) hy_in
      have h4c : ({2, 3, 4, 5} : Finset (ZMod 6)).card = 4 := by decide
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyx, hy4⟩), Finset.card_erase_of_mem hx4, h4c] at hc
      omega
    by_cases h5 : (5 : ZMod 6) ∈ MR c
    · obtain ⟨_, hm55, _, _⟩ := MR_consec_pair c hn5 h4 (by rwa [show (4 : ZMod 6) + 1 = 5 by decide])
      rw [show (4 : ZMod 6) + 1 = 5 by decide] at hm55
      have h5T : c.Lx 5 ∈ W.T := (W.horEnd_eq_mem_T _ _ hm55).mpr ((mem_MR c).mp h5).1
      exact h5notML ((mem_ML c).mpr ⟨h5T, 5, hm55⟩)
    · have h2 := hMR_eq 5 (by decide) h5 2 (by decide) (by decide)
      have h3 := hMR_eq 5 (by decide) h5 3 (by decide) (by decide)
      exact (MR_consec_pair c hn5 h2 (by rwa [show (2 : ZMod 6) + 1 = 3 by decide])).2.2.2 (by rwa [show (2 : ZMod 6) + 2 = 4 by decide])
  have hMR_eq : MR c = {2, 3, 5} := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj; have := hMR_sub hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd hj h4notMR
      · simp
    · rw [hMR3]; decide
  have h2MR : (2 : ZMod 6) ∈ MR c := by rw [hMR_eq]; decide
  have h3MR : (3 : ZMod 6) ∈ MR c := by rw [hMR_eq]; decide
  have h5MR : (5 : ZMod 6) ∈ MR c := by rw [hMR_eq]; decide
  obtain ⟨hm12, hm33, _, _⟩ := MR_consec_pair c hn5 h2MR (by rwa [show (2 : ZMod 6) + 1 = 3 by decide])
  rw [show (2 : ZMod 6) - 1 = 1 by decide] at hm12
  rw [show (2 : ZMod 6) + 1 = 3 by decide] at hm33
  obtain ⟨h5RT, i5, hi5⟩ := (mem_MR c).mp h5MR
  have hm45 : W.orEnd (c.Lx 4) = W.orEnd (c.Ry 5) := by
    rcases matched_idx c hi5 with h | h
    · exfalso
      rw [← h] at hi5
      have h5LT : c.Lx 5 ∈ W.T := (W.horEnd_eq_mem_T _ _ hi5).mpr h5RT
      exact h5notML ((mem_ML c).mpr ⟨h5LT, 5, hi5⟩)
    · have : i5 = 4 := by
        have h' : i5 = (i5 + 1) - 1 := by ring
        rw [h', ← h]; decide
      rwa [this] at hi5
  have h1ML : (1 : ZMod 6) ∈ ML c := (mem_ML c).mpr ⟨(W.horEnd_eq_mem_T _ _ hm12).mpr ((mem_MR c).mp h2MR).1, 2, hm12⟩
  have h3ML : (3 : ZMod 6) ∈ ML c := (mem_ML c).mpr ⟨(W.horEnd_eq_mem_T _ _ hm33).mpr ((mem_MR c).mp h3MR).1, 3, hm33⟩
  have h4ML : (4 : ZMod 6) ∈ ML c := (mem_ML c).mpr ⟨(W.horEnd_eq_mem_T _ _ hm45).mpr h5RT, 5, hm45⟩
  exact ⟨hm12, hm33, hm45, h1ML, h3ML, h4ML⟩

lemma contra_6_two_sided2 (W : SatWitness 6) (c : Ctx 6 W)
    (hIL : IL c = {0}) (hIR : IR c = {0}) : False := by
  have hn5 : (5 : ℕ) ≤ 6 := by omega
  have hsurp := surplus_ineq c hn5
  rw [hIL, hIR, Finset.card_singleton] at hsurp
  have hL0 : c.Lx 0 ∉ W.T := (mem_IL c).mp (by rw [hIL]; simp)
  have hR0 : c.Ry 0 ∉ W.T := (mem_IR c).mp (by rw [hIR]; simp)
  have h0notML : (0 : ZMod 6) ∉ ML c := fun h => hL0 ((mem_ML c).mp h).1
  by_cases hm : W.orEnd (c.Lx 0) = W.orEnd (c.Ry 0)
  · have hb := two_sided_merged00_bound c hn5 hL0 hm
    have hex0 : W.extra = 0 := by omega
    have hML3 : (ML c).card = 3 := by omega
    have hMR3 : (MR c).card = 3 := by rw [← ML_card_eq_MR c hn5]; exact hML3
    obtain ⟨hm12, hm33, hm45, h1ML, h3ML, _⟩ := forced_M6_merged00 W c hR0 hm hMR3
    have hm12' : W.orEnd (c.Lx 1) = W.orEnd (c.Ry (1 + 1)) := by rwa [show (1 : ZMod 6) + 1 = 2 by decide]
    have hm45' : W.orEnd (c.Lx 4) = W.orEnd (c.Ry (4 + 1)) := by rwa [show (4 : ZMod 6) + 1 = 5 by decide]
    have h13 : W.G.Adj (c.Lx 1) (c.Lx 3) := matched_type1_Lx_adj c hm12' (by decide) (by decide)
    have h14 : W.G.Adj (c.Lx 1) (c.Lx 4) := matched_type1_Lx_adj c hm12' (by decide) (by decide)
    have h34 : W.G.Adj (c.Lx 3) (c.Lx 4) := matched_type0_Lx_adj c hm33 (by decide) (by decide)
    have h1_r0 : W.G.Adj (c.Lx 1) (c.Ry 0) := (c.hcross 1 0).mpr (by decide)
    have h3_r0 : W.G.Adj (c.Lx 3) (c.Ry 0) := (c.hcross 3 0).mpr (by decide)
    have h4_f0 : W.valOn (c.Lx 4) (W.orEnd (c.Ry 0)) = false := by
      rw [← hm]
      exact val_orEnd_adj W (c.Lx 0) (c.Lx 4) (matched_type1_Lx_adj c hm45' (by decide) (by decide)).symm
    exact genTriangle W hex0 (c.Lx 1) (c.Lx 3) (c.Lx 4) (c.Ry 0) (c.Ry 0)
      ((mem_ML c).mp h1ML).1 ((mem_ML c).mp h3ML).1
      (kv_eq_one_of_ML c hn5 h1ML) (kv_eq_one_of_ML c hn5 h3ML) hR0 hR0
      h13 h14 h34 h1_r0 h3_r0
      (val_orEnd_adj W (c.Ry 0) (c.Lx 3) h3_r0.symm) h4_f0
      (val_orEnd_adj W (c.Ry 0) (c.Lx 1) h1_r0.symm) h4_f0
  · have hb := two_sided2_unmerged_bound c hn5 hIL hIR hm
    have hex0 : W.extra = 0 := by omega
    obtain ⟨a, ha, ha0, ha1, ham1⟩ := exists_ML_away c h0notML (by omega)
    exact kill_two_sided2_via_ML c hn5 hIL hIR hm hex0 ha ha0 ha1 ham1

lemma contra_6_two_sided3_merged00 (W : SatWitness 6) (c : Ctx 6 W)
    (hIL : IL c = {0}) (hIR : IR c = {0, 1})
    (hm0 : W.orEnd (c.Lx 0) = W.orEnd (c.Ry 0)) : False := by
  have hn5 : (5 : ℕ) ≤ 6 := by omega
  have hsurp := surplus_ineq c hn5
  rw [hIL, hIR, Finset.card_singleton, Finset.card_pair (by decide : (0 : ZMod 6) ≠ 1)] at hsurp
  have hL0 : c.Lx 0 ∉ W.T := (mem_IL c).mp (by rw [hIL]; simp)
  have hR0 : c.Ry 0 ∉ W.T := (mem_IR c).mp (by rw [hIR]; simp)
  have hR1 : c.Ry 1 ∉ W.T := (mem_IR c).mp (by rw [hIR]; simp)
  have hb := two_sided_merged00_bound c hn5 hL0 hm0
  by_cases hex0 : W.extra = 0
  · have h0notML : (0 : ZMod 6) ∉ ML c := fun h => hL0 ((mem_ML c).mp h).1
    have h5notML : (5 : ZMod 6) ∉ ML c := by
      intro h5; obtain ⟨_, j, hj⟩ := (mem_ML c).mp h5
      rcases matched_idx c hj with h | h
      · rw [h] at hj
        have hfb := matched_type0_forbids_nextR c hn5 hj 0
        rw [show (5 : ZMod 6) + 1 = 0 by decide] at hfb
        exact hfb hm0
      · rw [show (5 : ZMod 6) + 1 = 0 by decide] at h; rw [h] at hj
        exact (by decide : (5 : ZMod 6) ≠ 0) (orEnd_Lx_inj c hn5 (hj.trans hm0.symm))
    have hsub : ¬ ML c ⊆ {1} := by
      intro h; have hc := Finset.card_le_card h; rw [Finset.card_singleton] at hc; omega
    rw [Finset.not_subset] at hsub
    obtain ⟨a, ha, ha1⟩ := hsub
    rw [Finset.mem_singleton] at ha1
    have ha0 : a ≠ 0 := fun e => h0notML (e ▸ ha)
    have ham1 : a ≠ -1 := fun e => h5notML (by rw [show (-1 : ZMod 6) = 5 by decide] at e; exact e ▸ ha)
    exact kill_two_sided3_merged00_via_ML c hn5 hIR hex0 ha ha0 ha1 ham1
  · have hex1 : W.extra = 1 := by omega
    have hML3 : (ML c).card = 3 := by omega
    have hMR3 : (MR c).card = 3 := by rw [← ML_card_eq_MR c hn5]; exact hML3
    obtain ⟨hm12, hm33, hm45, h1ML, h3ML, h4ML⟩ := forced_M6_merged00 W c hR0 hm0 hMR3
    have hm12' : W.orEnd (c.Lx 1) = W.orEnd (c.Ry (1 + 1)) := by rwa [show (1 : ZMod 6) + 1 = 2 by decide]
    have hm45' : W.orEnd (c.Lx 4) = W.orEnd (c.Ry (4 + 1)) := by rwa [show (4 : ZMod 6) + 1 = 5 by decide]
    have h2MR : (2 : ZMod 6) ∈ MR c := (mem_MR c).mpr ⟨(W.horEnd_eq_mem_T _ _ hm12).mp ((mem_ML c).mp h1ML).1, 1, hm12⟩
    have h31 : W.G.Adj (c.Lx 3) (c.Lx 1) := (matched_type1_Lx_adj c hm12' (by decide) (by decide)).symm
    have h34 : W.G.Adj (c.Lx 3) (c.Lx 4) := matched_type0_Lx_adj c hm33 (by decide) (by decide)
    have h14 : W.G.Adj (c.Lx 1) (c.Lx 4) := matched_type1_Lx_adj c hm12' (by decide) (by decide)
    have h1_f1 : W.valOn (c.Lx 1) (W.orEnd (c.Ry 1)) = false := by
      have hnext : (1 : ZMod 6) + 1 ∈ MR c := by rwa [show (1 : ZMod 6) + 1 = 2 by decide]
      exact val_orEnd_Ry_Lx_of_next_MR c hn5 hnext
    have h4_f0 : W.valOn (c.Lx 4) (W.orEnd (c.Ry 0)) = false := by
      rw [← hm0]
      exact val_orEnd_adj W (c.Lx 0) (c.Lx 4) (matched_type1_Lx_adj c hm45' (by decide) (by decide)).symm
    exact propPair W hex1 (c.Lx 3) (c.Lx 1) (c.Lx 4) (c.Ry 0) (c.Ry 1)
      ((mem_ML c).mp h3ML).1 ((mem_ML c).mp h1ML).1 ((mem_ML c).mp h4ML).1
      (kv_eq_one_of_ML c hn5 h3ML) (kv_eq_one_of_ML c hn5 h1ML) (kv_eq_one_of_ML c hn5 h4ML)
      (fun e => (by decide : (1 : ZMod 6) ≠ 4) (orEnd_Lx_inj c hn5 e))
      hR0 hR1 (fun e => (by decide : (0 : ZMod 6) ≠ 1) (orEnd_Ry_inj c hn5 e))
      ((c.hcross 3 0).mpr (by decide)) ((c.hcross 3 1).mpr (by decide))
      h31 h34 h14
      ((c.hcross 1 0).mpr (by decide)) ((c.hcross 4 1).mpr (by decide))
      h1_f1 h4_f0

lemma contra_6_two_sided3 (W : SatWitness 6) (c : Ctx 6 W)
    (hIL : IL c = {0}) (hIR : IR c = {0, 1}) : False := by
  have hn5 : (5 : ℕ) ≤ 6 := by omega
  by_cases hm0 : W.orEnd (c.Lx 0) = W.orEnd (c.Ry 0)
  · exact contra_6_two_sided3_merged00 W c hIL hIR hm0
  · by_cases hm1 : W.orEnd (c.Lx 0) = W.orEnd (c.Ry 1)
    · obtain ⟨hIL', hIR'⟩ := reflect_two_sided3 c hIL hIR
      exact contra_6_two_sided3_merged00 W c.reflect hIL' hIR' (by simpa [Ctx.reflect] using hm1)
    · have hsurp := surplus_ineq c hn5
      rw [hIL, hIR, Finset.card_singleton, Finset.card_pair (by decide : (0 : ZMod 6) ≠ 1)] at hsurp
      have hb := two_sided3_unmerged_bound c hn5 hIL hIR hm0 hm1
      have hL0 : c.Lx 0 ∉ W.T := (mem_IL c).mp (by rw [hIL]; simp)
      have hR0 : c.Ry 0 ∉ W.T := (mem_IR c).mp (by rw [hIR]; simp)
      have hR1 : c.Ry 1 ∉ W.T := (mem_IR c).mp (by rw [hIR]; simp)
      have h0notML : (0 : ZMod 6) ∉ ML c := fun h => hL0 ((mem_ML c).mp h).1
      by_cases hML3 : 3 ≤ (ML c).card
      · obtain ⟨a, ha, ha0, ha1, ham1⟩ := exists_ML_away c h0notML hML3
        exact kill_two_sided3_unmerged_via_ML c hn5 hIL hIR hm0 hm1 (by omega) ha ha0 ha1 ham1
      · have hex0 : W.extra = 0 := by omega
        have hML2 : (ML c).card = 2 := by omega
        by_cases hsub : ML c ⊆ {1, -1}
        · have h1ML : (1 : ZMod 6) ∈ ML c := by
            by_contra h1
            have hsub1 : ML c ⊆ {-1} := by
              intro x hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl
              · exact absurd hx h1
              · rfl
            have hc := Finset.card_le_card hsub1; rw [Finset.card_singleton] at hc; omega
          obtain ⟨h1T, j1, hj1⟩ := (mem_ML c).mp h1ML
          have hm12 : W.orEnd (c.Lx 1) = W.orEnd (c.Ry (1 + 1)) := by
            rcases matched_idx c hj1 with h | h
            · exfalso; rw [h] at hj1
              exact hR1 ((W.horEnd_eq_mem_T _ _ hj1).mp h1T)
            · rwa [h] at hj1
          have h1L0 : W.G.Adj (c.Lx 1) (c.Lx 0) := matched_type1_Lx_adj c hm12 (by decide) (by decide)
          have h1R0 : W.G.Adj (c.Lx 1) (c.Ry 0) := (c.hcross 1 0).mpr (by decide)
          have hR4T : c.Ry 4 ∈ W.T := by
            by_contra hnot; have : (4 : ZMod 6) ∈ IR c := (mem_IR c).mpr hnot
            rw [hIR] at this; revert this; decide
          apply saturationCut W (c.Lx 1) h1T {c.Lx 0, c.Ry 0}
          · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
          · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
          · intro u1 hu1 u2 hu2 heq
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
            rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
            · rfl
            · exact absurd heq hm0
            · exact absurd heq.symm hm0
            · rfl
          · rw [Finset.card_pair (c.hdisj 0 0), kv_eq_one_of_ML c hn5 h1ML, hex0]
          · intro _
            refine ⟨c.Ry 4, hR4T, (c.hcross 1 4).mpr (by decide), ?_⟩
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact val_orEnd_adj W (c.Lx 0) (c.Ry 4) ((c.hcross 0 4).mpr (by decide))
            · exact val_orEnd_Ry_ne c hn5 (by decide)
        · rw [Finset.not_subset] at hsub
          obtain ⟨a, ha, hnot⟩ := hsub
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact kill_two_sided3_unmerged_via_ML c hn5 hIL hIR hm0 hm1 (by omega) ha (fun e => h0notML (e ▸ ha)) hnot.1 hnot.2

lemma contra_eq6 (W : SatWitness 6) : False := by
  obtain ⟨c, hc⟩ := classify_I (by omega) W
  rcases hc with ⟨hIL, h0IR⟩ | ⟨hIL, hIR⟩ | ⟨hIL, hIR⟩
  · exact contra_6_one_sided W c hIL h0IR
  · exact contra_6_two_sided2 W c hIL hIR
  · exact contra_6_two_sided3 W c hIL hIR

end ContraEq6

section ContraEq5

lemma zmod5_cases (x : ZMod 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  revert x; decide

lemma contra_5_IR0123 (W : SatWitness 5) (c : Ctx 5 W) (he1 : W.extra = 1)
    (hLx_T : ∀ i : ZMod 5, c.Lx i ∈ W.T)
    (hkv : ∀ i : ZMod 5, kv W (c.Lx i) = 1)
    (h0IR : (0 : ZMod 5) ∈ IR c) (h1IR : (1 : ZMod 5) ∈ IR c)
    (h2IR : (2 : ZMod 5) ∈ IR c) (h3IR : (3 : ZMod 5) ∈ IR c) : False := by
  have hn5 : (5 : ℕ) ≤ 5 := le_rfl
  have hr0 : c.Ry 0 ∉ W.T := (mem_IR c).mp h0IR
  have hr1 : c.Ry 1 ∉ W.T := (mem_IR c).mp h1IR
  have hr2 : c.Ry 2 ∉ W.T := (mem_IR c).mp h2IR
  have hr3 : c.Ry 3 ∉ W.T := (mem_IR c).mp h3IR
  have hf01 : W.follow (c.Ry 0) ≠ W.follow (c.Ry 1) := fun e => (by decide : (0 : ZMod 5) ≠ 1) (orEnd_Ry_inj c hn5 (W.hfollow_inj _ hr0 _ hr1 e))
  have hf02 : W.follow (c.Ry 0) ≠ W.follow (c.Ry 2) := fun e => (by decide : (0 : ZMod 5) ≠ 2) (orEnd_Ry_inj c hn5 (W.hfollow_inj _ hr0 _ hr2 e))
  have hf03 : W.follow (c.Ry 0) ≠ W.follow (c.Ry 3) := fun e => (by decide : (0 : ZMod 5) ≠ 3) (orEnd_Ry_inj c hn5 (W.hfollow_inj _ hr0 _ hr3 e))
  have hf12 : W.follow (c.Ry 1) ≠ W.follow (c.Ry 2) := fun e => (by decide : (1 : ZMod 5) ≠ 2) (orEnd_Ry_inj c hn5 (W.hfollow_inj _ hr1 _ hr2 e))
  have hf13 : W.follow (c.Ry 1) ≠ W.follow (c.Ry 3) := fun e => (by decide : (1 : ZMod 5) ≠ 3) (orEnd_Ry_inj c hn5 (W.hfollow_inj _ hr1 _ hr3 e))
  have hf23 : W.follow (c.Ry 2) ≠ W.follow (c.Ry 3) := fun e => (by decide : (2 : ZMod 5) ≠ 3) (orEnd_Ry_inj c hn5 (W.hfollow_inj _ hr2 _ hr3 e))
  have hle : ∀ i : ZMod 5, (W.bound (c.Lx i)).card ≤ 3 := by
    intro i; have := W.hbound_card (c.Lx i) (hLx_T i); change (W.bound (c.Lx i)).card ≤ 1 + kv W (c.Lx i) + W.extra at this; rw [hkv i, he1] at this; omega
  obtain ⟨h0, hfm0⟩ := W.hFM_exists (c.Lx 0) (c.Ry 4) ((c.hcross 0 4).mpr (by decide))
  obtain ⟨h1, hfm1⟩ := W.hFM_exists (c.Lx 1) (c.Ry 4) ((c.hcross 1 4).mpr (by decide))
  have hh0_2 : h0 ≠ W.follow (c.Ry 2) := fun e => W.hFM_ne_follow (c.Ry 2) hr2 (c.Lx 0) (c.Ry 4)
    (val_orEnd_adj W _ _ ((c.hcross 0 2).mpr (by decide)).symm) (val_orEnd_Ry_ne c hn5 (by decide)) (e ▸ hfm0)
  have hh0_3 : h0 ≠ W.follow (c.Ry 3) := fun e => W.hFM_ne_follow (c.Ry 3) hr3 (c.Lx 0) (c.Ry 4)
    (val_orEnd_adj W _ _ ((c.hcross 0 3).mpr (by decide)).symm) (val_orEnd_Ry_ne c hn5 (by decide)) (e ▸ hfm0)
  have hh1_0 : h1 ≠ W.follow (c.Ry 0) := fun e => W.hFM_ne_follow (c.Ry 0) hr0 (c.Lx 1) (c.Ry 4)
    (val_orEnd_adj W _ _ ((c.hcross 1 0).mpr (by decide)).symm) (val_orEnd_Ry_ne c hn5 (by decide)) (e ▸ hfm1)
  have hh1_3 : h1 ≠ W.follow (c.Ry 3) := fun e => W.hFM_ne_follow (c.Ry 3) hr3 (c.Lx 1) (c.Ry 4)
    (val_orEnd_adj W _ _ ((c.hcross 1 3).mpr (by decide)).symm) (val_orEnd_Ry_ne c hn5 (by decide)) (e ▸ hfm1)
  have hb3 : W.bound (c.Lx 3) = {W.follow (c.Ry 0), W.follow (c.Ry 1), W.follow (c.Ry 2)} :=
    bound_eq_three_of_mem W (hle 3) hf01 hf02 hf12
      (W.hfollow_mem _ hr0 _ (hLx_T 3) ((c.hcross 3 0).mpr (by decide)))
      (W.hfollow_mem _ hr1 _ (hLx_T 3) ((c.hcross 3 1).mpr (by decide)))
      (W.hfollow_mem _ hr2 _ (hLx_T 3) ((c.hcross 3 2).mpr (by decide)))
  have hb4 : W.bound (c.Lx 4) = {W.follow (c.Ry 1), W.follow (c.Ry 2), W.follow (c.Ry 3)} :=
    bound_eq_three_of_mem W (hle 4) hf12 hf13 hf23
      (W.hfollow_mem _ hr1 _ (hLx_T 4) ((c.hcross 4 1).mpr (by decide)))
      (W.hfollow_mem _ hr2 _ (hLx_T 4) ((c.hcross 4 2).mpr (by decide)))
      (W.hfollow_mem _ hr3 _ (hLx_T 4) ((c.hcross 4 3).mpr (by decide)))
  have hb0 : W.bound (c.Lx 0) = {W.follow (c.Ry 2), W.follow (c.Ry 3), h0} :=
    bound_eq_three_of_mem W (hle 0) hf23 hh0_2.symm hh0_3.symm
      (W.hfollow_mem _ hr2 _ (hLx_T 0) ((c.hcross 0 2).mpr (by decide)))
      (W.hfollow_mem _ hr3 _ (hLx_T 0) ((c.hcross 0 3).mpr (by decide)))
      (W.hFM_mem_bound h0 (c.Lx 0) (c.Ry 4) hfm0).1
  have hb1 : W.bound (c.Lx 1) = {W.follow (c.Ry 0), W.follow (c.Ry 3), h1} :=
    bound_eq_three_of_mem W (hle 1) hf03 hh1_0.symm hh1_3.symm
      (W.hfollow_mem _ hr0 _ (hLx_T 1) ((c.hcross 1 0).mpr (by decide)))
      (W.hfollow_mem _ hr3 _ (hLx_T 1) ((c.hcross 1 3).mpr (by decide)))
      (W.hFM_mem_bound h1 (c.Lx 1) (c.Ry 4) hfm1).1
  have h3c : 3 ≤ (W.bound (c.Lx 3)).card := by rw [hb3, Finset.card_insert_of_notMem (by simp [hf01, hf02]), Finset.card_pair hf12]
  have h4c : 3 ≤ (W.bound (c.Lx 4)).card := by rw [hb4, Finset.card_insert_of_notMem (by simp [hf12, hf13]), Finset.card_pair hf23]
  have h0c : 3 ≤ (W.bound (c.Lx 0)).card := by rw [hb0, Finset.card_insert_of_notMem (by simp [hf23, hh0_2.symm]), Finset.card_pair hh0_3.symm]
  have h1c : 3 ≤ (W.bound (c.Lx 1)).card := by rw [hb1, Finset.card_insert_of_notMem (by simp [hf03, hh1_0.symm]), Finset.card_pair hh1_3.symm]
  obtain ⟨e1, _, _, hmem, _, hfol⟩ := W.htwoSharedExits he1 {c.Lx 3, c.Lx 4, c.Lx 0, c.Lx 1}
    (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨hLx_T 3, hkv 3, h3c⟩
        · exact ⟨hLx_T 4, hkv 4, h4c⟩
        · exact ⟨hLx_T 0, hkv 0, h0c⟩
        · exact ⟨hLx_T 1, hkv 1, h1c⟩)
    ⟨c.Lx 3, by simp, c.Lx 4, by simp, fun e => (by decide : (3 : ZMod 5) ≠ 4) (orEnd_Lx_inj c hn5 e)⟩
  have hm3 := (hmem (c.Lx 3) (by simp)).1; rw [hb3] at hm3
  have hm4 := (hmem (c.Lx 4) (by simp)).1; rw [hb4] at hm4
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm3 hm4
  rcases hm3 with heq | heq | heq
  · rcases hm4 with h | h | h
    · exact hf01 (heq.symm.trans h)
    · exact hf02 (heq.symm.trans h)
    · exact hf03 (heq.symm.trans h)
  · have hf1_0 := (hfol (c.Ry 1) hr1 ⟨c.Lx 3, by simp, val_orEnd_adj W _ _ ((c.hcross 3 1).mpr (by decide)).symm⟩).1 heq (c.Lx 0) (by simp)
    have hm0 := (hmem (c.Lx 0) (by simp)).1; rw [hb0, heq] at hm0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
    rcases hm0 with h | h | h
    · exact hf12 h
    · exact hf13 h
    · exact W.hFM_ne_follow (c.Ry 1) hr1 (c.Lx 0) (c.Ry 4) hf1_0 (val_orEnd_Ry_ne c hn5 (by decide)) (h ▸ hfm0)
  · have hf2_1 := (hfol (c.Ry 2) hr2 ⟨c.Lx 3, by simp, val_orEnd_adj W _ _ ((c.hcross 3 2).mpr (by decide)).symm⟩).1 heq (c.Lx 1) (by simp)
    have hm1 := (hmem (c.Lx 1) (by simp)).1; rw [hb1, heq] at hm1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
    rcases hm1 with h | h | h
    · exact hf02 h.symm
    · exact hf23 h
    · exact W.hFM_ne_follow (c.Ry 2) hr2 (c.Lx 1) (c.Ry 4) hf2_1 (val_orEnd_Ry_ne c hn5 (by decide)) (h ▸ hfm1)

lemma contra_5_one_sided_UR1_MR124 (W : SatWitness 5) (c : Ctx 5 W)
    (hIL : IL c = ∅) (hUR1 : (UR c).card = 1) (hex0 : W.extra = 0)
    (hIR0 : IR c = {0}) (hMR : MR c = {1, 2, 4}) : False := by
  have hn5 : (5 : ℕ) ≤ 5 := le_rfl
  have hLx_T : ∀ i : ZMod 5, c.Lx i ∈ W.T := by
    intro i; by_contra hnot; have : i ∈ IL c := (mem_IL c).mpr hnot; rw [hIL] at this; exact Finset.notMem_empty _ this
  have hR0 : c.Ry 0 ∉ W.T := (mem_IR c).mp (by rw [hIR0]; simp)
  have h1MR : (1 : ZMod 5) ∈ MR c := by rw [hMR]; decide
  have h2MR : (2 : ZMod 5) ∈ MR c := by rw [hMR]; decide
  obtain ⟨hm01, hm22, _, _⟩ := MR_consec_pair c hn5 h1MR (by rwa [show (1 : ZMod 5) + 1 = 2 by decide])
  rw [show (1 : ZMod 5) - 1 = 0 by decide] at hm01
  rw [show (1 : ZMod 5) + 1 = 2 by decide] at hm22
  have hm01' : W.orEnd (c.Lx 0) = W.orEnd (c.Ry (0 + 1)) := by rwa [show (0 : ZMod 5) + 1 = 1 by decide]
  have h2ML : (2 : ZMod 5) ∈ ML c := (mem_ML c).mpr ⟨hLx_T 2, 2, hm22⟩
  have h3_kv : kv W (c.Lx 3) = 1 :=
    kv_eq_one_of_no_IR_adj c hn5 (by omega) (hLx_T 3) (by rw [hIR0]; decide) (by rw [hIR0]; decide)
  have h23 : W.G.Adj (c.Lx 2) (c.Lx 3) := matched_type0_Lx_adj c hm22 (by decide) (by decide)
  have h20 : W.G.Adj (c.Lx 2) (c.Lx 0) := matched_type0_Lx_adj c hm22 (by decide) (by decide)
  have h30 : W.G.Adj (c.Lx 3) (c.Lx 0) := (matched_type1_Lx_adj c hm01' (by decide) (by decide)).symm
  have h2_r0 : W.G.Adj (c.Lx 2) (c.Ry 0) := (c.hcross 2 0).mpr (by decide)
  have h3_r0 : W.G.Adj (c.Lx 3) (c.Ry 0) := (c.hcross 3 0).mpr (by decide)
  have h0_f0 : W.valOn (c.Lx 0) (W.orEnd (c.Ry 0)) = false :=
    val_orEnd_Ry_Lx_of_next_MR c hn5 (by rwa [show (0 : ZMod 5) + 1 = 1 by decide])
  exact genTriangle W hex0 (c.Lx 2) (c.Lx 3) (c.Lx 0) (c.Ry 0) (c.Ry 0)
    (hLx_T 2) (hLx_T 3) (kv_eq_one_of_ML c hn5 h2ML) h3_kv hR0 hR0
    h23 h20 h30 h2_r0 h3_r0
    (val_orEnd_adj W (c.Ry 0) (c.Lx 3) h3_r0.symm) h0_f0
    (val_orEnd_adj W (c.Ry 0) (c.Lx 2) h2_r0.symm) h0_f0

lemma contra_5_one_sided_IR02 (W : SatWitness 5) (c : Ctx 5 W)
    (hIL : IL c = ∅) (hUR0 : UR c = ∅) (hIR : IR c = {0, 2}) : False := by
  have hn5 : (5 : ℕ) ≤ 5 := le_rfl
  have hUR_ex := one_sided_UR_extra c hn5 hIL
  have hLx_T : ∀ i : ZMod 5, c.Lx i ∈ W.T := by
    intro i; by_contra hnot; have : i ∈ IL c := (mem_IL c).mpr hnot; rw [hIL] at this; exact Finset.notMem_empty _ this
  have hkv : ∀ i : ZMod 5, kv W (c.Lx i) = 1 := fun i =>
    kv_eq_one_of_no_UR c hn5 (hLx_T i) (by rw [hUR0]; simp) (by rw [hUR0]; simp)
  have hTR_mem : ∀ j : ZMod 5, j ∉ ({0, 2} : Finset (ZMod 5)) → j ∈ MR c := by
    intro j hj
    have hjT : c.Ry j ∈ W.T := by
      by_contra hnot; exact hj (hIR ▸ (mem_IR c).mpr hnot)
    by_contra hnotMR
    have hjUR : j ∈ UR c := (mem_UR c).mpr ⟨hjT, fun hm => hnotMR ((mem_MR c).mpr ⟨hjT, hm⟩)⟩
    rw [hUR0] at hjUR; exact Finset.notMem_empty _ hjUR
  have h1MR : (1 : ZMod 5) ∈ MR c := hTR_mem 1 (by decide)
  have h3MR : (3 : ZMod 5) ∈ MR c := hTR_mem 3 (by decide)
  have h4MR : (4 : ZMod 5) ∈ MR c := hTR_mem 4 (by decide)
  by_cases hex0 : W.extra = 0
  · apply kill_one_sided_at c hn5 hIL 3 (hkv 3)
    · rw [hIR, hex0]; decide
    · intro _; exact ⟨1, (mem_TR c).mpr ((mem_MR c).mp h1MR).1, by decide, by decide⟩
  · have hex1 : W.extra = 1 := by omega
    have hR0 : c.Ry 0 ∉ W.T := (mem_IR c).mp (by rw [hIR]; simp)
    have hR2 : c.Ry 2 ∉ W.T := (mem_IR c).mp (by rw [hIR]; simp)
    obtain ⟨hm23, hm44, _, _⟩ := MR_consec_pair c hn5 h3MR (by rwa [show (3 : ZMod 5) + 1 = 4 by decide])
    rw [show (3 : ZMod 5) - 1 = 2 by decide] at hm23
    rw [show (3 : ZMod 5) + 1 = 4 by decide] at hm44
    have h4_f0 : W.valOn (c.Lx 4) (W.orEnd (c.Ry 0)) = false := by
      have hf := val_orEnd_Ry_Lx_of_prev_MR c hn5 (by rwa [show (0 : ZMod 5) - 1 = 4 by decide] : (0 : ZMod 5) - 1 ∈ MR c)
      rwa [show (0 : ZMod 5) - 1 = 4 by decide] at hf
    have h2_f2 : W.valOn (c.Lx 2) (W.orEnd (c.Ry 2)) = false :=
      val_orEnd_Ry_Lx_of_next_MR c hn5 (by rwa [show (2 : ZMod 5) + 1 = 3 by decide])
    have h42 : W.G.Adj (c.Lx 4) (c.Lx 2) := matched_type0_Lx_adj c hm44 (by decide) (by decide)
    obtain ⟨_, i1, hm1⟩ := (mem_MR c).mp h1MR
    rcases matched_idx c hm1 with h | h
    · rw [← h] at hm1
      have h1_f2 : W.valOn (c.Lx 1) (W.orEnd (c.Ry 2)) = false := by
        have hf := val_orEnd_Ry_Lx_of_prev_MR c hn5 (by rwa [show (2 : ZMod 5) - 1 = 1 by decide] : (2 : ZMod 5) - 1 ∈ MR c)
        rwa [show (2 : ZMod 5) - 1 = 1 by decide] at hf
      exact q7Dist3 W hex1 (c.Lx 3) (c.Lx 1) (c.Lx 2) (c.Lx 4) (c.Ry 0) (c.Ry 2)
        (hLx_T 3) (hLx_T 1) (hLx_T 2) (hLx_T 4) (hkv 3) (hkv 1) (hkv 2) (hkv 4)
        (fun e => (by decide : (3 : ZMod 5) ≠ 1) (orEnd_Lx_inj c hn5 e))
        (fun e => (by decide : (2 : ZMod 5) ≠ 4) (orEnd_Lx_inj c hn5 e))
        hR0 hR2 (fun e => (by decide : (0 : ZMod 5) ≠ 2) (orEnd_Ry_inj c hn5 e))
        ((c.hcross 3 0).mpr (by decide)) ((c.hcross 3 2).mpr (by decide))
        (matched_type0_Lx_adj c hm1 (by decide) (by decide)).symm
        (matched_type0_Lx_adj c hm1 (by decide) (by decide))
        (matched_type0_Lx_adj c hm1 (by decide) (by decide))
        h42.symm
        ((c.hcross 1 0).mpr (by decide)) ((c.hcross 2 0).mpr (by decide)) ((c.hcross 4 2).mpr (by decide))
        h1_f2 h2_f2 h4_f0
    · have hi1 : i1 = 0 := by have h' : i1 = (i1 + 1) - 1 := (by ring); rw [h', ← h]; decide
      rw [hi1] at hm1
      have hm01' : W.orEnd (c.Lx 0) = W.orEnd (c.Ry (0 + 1)) := by rwa [show (0 : ZMod 5) + 1 = 1 by decide]
      have h0_f0 : W.valOn (c.Lx 0) (W.orEnd (c.Ry 0)) = false :=
        val_orEnd_Ry_Lx_of_next_MR c hn5 (by rwa [show (0 : ZMod 5) + 1 = 1 by decide])
      exact q7Dist3 W hex1 (c.Lx 3) (c.Lx 0) (c.Lx 4) (c.Lx 2) (c.Ry 2) (c.Ry 0)
        (hLx_T 3) (hLx_T 0) (hLx_T 4) (hLx_T 2) (hkv 3) (hkv 0) (hkv 4) (hkv 2)
        (fun e => (by decide : (3 : ZMod 5) ≠ 0) (orEnd_Lx_inj c hn5 e))
        (fun e => (by decide : (4 : ZMod 5) ≠ 2) (orEnd_Lx_inj c hn5 e))
        hR2 hR0 (fun e => (by decide : (2 : ZMod 5) ≠ 0) (orEnd_Ry_inj c hn5 e))
        ((c.hcross 3 2).mpr (by decide)) ((c.hcross 3 0).mpr (by decide))
        (matched_type1_Lx_adj c hm01' (by decide) (by decide)).symm
        (matched_type1_Lx_adj c hm01' (by decide) (by decide))
        (matched_type1_Lx_adj c hm01' (by decide) (by decide))
        h42
        ((c.hcross 0 2).mpr (by decide)) ((c.hcross 4 2).mpr (by decide)) ((c.hcross 2 0).mpr (by decide))
        h0_f0 h4_f0 h2_f2

lemma contra_5_one_sided (W : SatWitness 5) (c : Ctx 5 W) (hIL : IL c = ∅) (h0IR : (0 : ZMod 5) ∈ IR c) : False := by
  have hn5 : (5 : ℕ) ≤ 5 := le_rfl
  have hUR_ex := one_sided_UR_extra c hn5 hIL
  have hTR_IR := TR_add_IR c
  have hMR_UR := MR_add_UR_eq_TR c
  have hML_MR := ML_card_eq_MR c hn5
  have h3ML := three_mul_ML_le c hn5
  have hLx_T : ∀ i : ZMod 5, c.Lx i ∈ W.T := by
    intro i; by_contra hnot; have : i ∈ IL c := (mem_IL c).mpr hnot; rw [hIL] at this; exact Finset.notMem_empty _ this
  have hR0 : c.Ry 0 ∉ W.T := (mem_IR c).mp h0IR
  have h0notMR : (0 : ZMod 5) ∉ MR c := fun h => hR0 ((mem_MR c).mp h).1
  by_cases hUR1 : (UR c).card = 1
  · by_cases hIR2 : 2 ≤ (IR c).card
    · exact contra_one_sided_UR1_IR_ge2 c hn5 hIL hUR1 hIR2
    · have hIR1 : (IR c).card = 1 := by have := Finset.card_pos.mpr ⟨0, h0IR⟩; omega
      have hIR_eq : IR c = {0} :=
        (Finset.eq_of_subset_of_card_le
          (fun x hx => by rw [Finset.mem_singleton] at hx; exact hx ▸ h0IR)
          (by rw [hIR1]; simp)).symm
      have hMR3 : (MR c).card = 3 := by omega
      have hex0 : W.extra = 0 := by omega
      have hMR_sub : MR c ⊆ {1, 2, 3, 4} := by
        intro j hj; rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl
        · exact absurd hj h0notMR
        all_goals simp
      have h14_mem : (1 : ZMod 5) ∈ MR c ∧ (4 : ZMod 5) ∈ MR c := by
        refine ⟨?_, ?_⟩
        · by_contra h1
          have hsub : MR c ⊆ {2, 3, 4} := by
            intro j hj; have := hMR_sub hj; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · exact absurd hj h1
            all_goals simp
          have hEq : MR c = {2, 3, 4} := Finset.eq_of_subset_of_card_le hsub (by rw [hMR3]; decide)
          have h2 : (2 : ZMod 5) ∈ MR c := by rw [hEq]; decide
          have h3 : (3 : ZMod 5) ∈ MR c := by rw [hEq]; decide
          have h4 : (4 : ZMod 5) ∈ MR c := by rw [hEq]; decide
          exact (MR_consec_pair c hn5 h2 (by rwa [show (2 : ZMod 5) + 1 = 3 by decide])).2.2.2 (by rwa [show (2 : ZMod 5) + 2 = 4 by decide])
        · by_contra h4
          have hsub : MR c ⊆ {1, 2, 3} := by
            intro j hj; have := hMR_sub hj; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · exact absurd hj h4
          have hEq : MR c = {1, 2, 3} := Finset.eq_of_subset_of_card_le hsub (by rw [hMR3]; decide)
          have h1 : (1 : ZMod 5) ∈ MR c := by rw [hEq]; decide
          have h2 : (2 : ZMod 5) ∈ MR c := by rw [hEq]; decide
          have h3 : (3 : ZMod 5) ∈ MR c := by rw [hEq]; decide
          exact (MR_consec_pair c hn5 h1 (by rwa [show (1 : ZMod 5) + 1 = 2 by decide])).2.2.2 (by rwa [show (1 : ZMod 5) + 2 = 3 by decide])
      by_cases h2 : (2 : ZMod 5) ∈ MR c
      · have hMR_eq : MR c = {1, 2, 4} :=
          (Finset.eq_of_subset_of_card_le
            (fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact h14_mem.1
              · exact h2
              · exact h14_mem.2)
            (by rw [hMR3]; decide)).symm
        exact contra_5_one_sided_UR1_MR124 W c hIL hUR1 hex0 hIR_eq hMR_eq
      · have hMR_eq : MR c = {1, 3, 4} := by
          apply Finset.eq_of_subset_of_card_le
          · intro j hj; have := hMR_sub hj; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · simp
            · exact absurd hj h2
            · simp
            · simp
          · rw [hMR3]; decide
        let c' := c.reflect.rot 1
        have hIL' : IL c' = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
          have : -(i + 1) ∈ IL c := (mem_IL c).mpr ((mem_IL c').mp hi)
          rw [hIL] at this; exact Finset.notMem_empty _ this
        have hIR' : IR c' = {0} := by
          ext j; rw [mem_IR, Finset.mem_singleton]
          have : c'.Ry j ∉ W.T ↔ -j ∈ IR c := by
            simp [c', Ctx.rot, Ctx.reflect, mem_IR]
          rw [this, hIR_eq, Finset.mem_singleton]; exact neg_eq_zero
        have hMR' : MR c' = {1, 2, 4} := by
          ext j; rw [mem_MR]
          have h1 : c'.Ry j = c.Ry (-j) := by simp [c', Ctx.rot, Ctx.reflect]
          have hiff : (c'.Ry j ∈ W.T ∧ ∃ i : ZMod 5, W.orEnd (c'.Lx i) = W.orEnd (c'.Ry j)) ↔ (-j) ∈ MR c := by
            rw [h1, mem_MR]; constructor
            · rintro ⟨hT, i, hi⟩; exact ⟨hT, -(i + 1), hi⟩
            · rintro ⟨hT, i, hi⟩; exact ⟨hT, -i - 1, by simpa [c', Ctx.rot, Ctx.reflect, show -(-i - 1 + 1) = i by ring] using hi⟩
          rw [hiff, hMR_eq]
          exact (by decide : ∀ x : ZMod 5, (-x ∈ ({1, 3, 4} : Finset (ZMod 5)) ↔ x ∈ ({1, 2, 4} : Finset (ZMod 5)))) j
        have hUR1' : (UR c').card = 1 := by
          have := TR_add_IR c'; have := MR_add_UR_eq_TR c'
          rw [hIR', hMR'] at *
          have c1 : ({0} : Finset (ZMod 5)).card = 1 := by decide
          have c3 : ({1, 2, 4} : Finset (ZMod 5)).card = 3 := by decide
          omega
        exact contra_5_one_sided_UR1_MR124 W c' hIL' hUR1' hex0 hIR' hMR'
  · have hUR0 : UR c = ∅ := Finset.card_eq_zero.mp (by omega)
    have hkv_all : ∀ i : ZMod 5, kv W (c.Lx i) = 1 := fun i =>
      kv_eq_one_of_no_UR c hn5 (hLx_T i) (by rw [hUR0]; simp) (by rw [hUR0]; simp)
    by_cases hIR4 : 4 ≤ (IR c).card
    · by_cases hex0 : W.extra = 0
      · apply kill_one_sided_at c hn5 hIL 0 (hkv_all 0)
        · have := card_filter_ne_pair (IR c) 0 (0 + 1); omega
        · intro heq
          have hTR_pos : 0 < (TR c).card := by have := card_filter_ne_pair (IR c) 0 (0 + 1); omega
          by_cases h01 : (0 : ZMod 5) ∉ TR c ∧ (0 + 1 : ZMod 5) ∉ TR c
          · obtain ⟨w, hw⟩ := Finset.card_pos.mp hTR_pos
            exact ⟨w, hw, fun e => h01.1 (e ▸ hw), fun e => h01.2 (e ▸ hw)⟩
          · have hne : ∃ x ∈ ({0, 0 + 1} : Finset (ZMod 5)), x ∉ IR c := by
              by_cases h0 : (0 : ZMod 5) ∈ TR c
              · exact ⟨0, by simp, fun h => (mem_IR c).mp h ((mem_TR c).mp h0)⟩
              · have h1 : (0 + 1 : ZMod 5) ∈ TR c := by tauto
                exact ⟨0 + 1, by simp, fun h => (mem_IR c).mp h ((mem_TR c).mp h1)⟩
            obtain ⟨x, hx01, hxnot⟩ := hne
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx01
            rcases hx01 with rfl | rfl
            · have := card_filter_ne_pair_of_notMem (IR c) hxnot (0 + 1); omega
            · have : ((IR c).filter (fun j => j ≠ 0 ∧ j ≠ 0 + 1)).card = ((IR c).filter (fun j => j ≠ 0 + 1 ∧ j ≠ 0)).card := by
                congr 1; ext j; simp [and_comm]
              rw [this] at heq; have := card_filter_ne_pair_of_notMem (IR c) hxnot 0; omega
      · have hex1 : W.extra = 1 := by omega
        by_cases h5 : (IR c).card = 5
        · have hall : ∀ j : ZMod 5, j ∈ IR c := by
            have hEq : IR c = Finset.univ := Finset.eq_univ_of_card _ (by rw [ZMod.card]; exact h5)
            intro j; rw [hEq]; simp
          exact contra_5_IR0123 W c hex1 hLx_T hkv_all (hall 0) (hall 1) (hall 2) (hall 3)
        · have hTR1 : (TR c).card = 1 := by omega
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hTR1
          let c' := c.rot (y + 1)
          have hLx_T' : ∀ i : ZMod 5, c'.Lx i ∈ W.T := fun i => hLx_T (i + (y + 1))
          have hUR0' : UR c' = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
            rw [mem_UR] at hj
            have : j + (y + 1) ∈ UR c := (mem_UR c).mpr ⟨hj.1, fun ⟨i, hi⟩ => hj.2 ⟨i - (y + 1), by simpa [c', Ctx.rot] using hi⟩⟩
            rw [hUR0] at this; exact Finset.notMem_empty _ this
          have hkv' : ∀ i : ZMod 5, kv W (c'.Lx i) = 1 := fun i =>
            kv_eq_one_of_no_UR c' hn5 (hLx_T' i) (by rw [hUR0']; simp) (by rw [hUR0']; simp)
          have hIR_of_ne4 : ∀ j : ZMod 5, j ≠ 4 → j ∈ IR c' := by
            intro j hj4; rw [mem_IR]; intro hT
            have hm : j + (y + 1) ∈ TR c := (mem_TR c).mpr hT
            rw [hy, Finset.mem_singleton] at hm
            apply hj4
            have : j + 1 = 0 := by
              have h0 : j + 1 + y = 0 + y := by calc j + 1 + y = j + (y + 1) := by ring
                _ = y := hm
                _ = 0 + y := by ring
              exact add_right_cancel h0
            have h4 : j = -1 := eq_neg_of_add_eq_zero_left this
            rw [h4]; decide
          exact contra_5_IR0123 W c' hex1 hLx_T' hkv'
            (hIR_of_ne4 0 (by decide)) (hIR_of_ne4 1 (by decide)) (hIR_of_ne4 2 (by decide)) (hIR_of_ne4 3 (by decide))
    · by_cases hIR3 : (IR c).card = 3
      · by_cases hex0 : W.extra = 0
        · obtain ⟨i, hi⟩ := exists_notMem_of_card_lt (IR c) (by omega)
          have hTR2 : (TR c).card = 2 := by omega
          apply kill_one_sided_at c hn5 hIL i (hkv_all i)
          · have := card_filter_ne_pair_of_notMem (IR c) hi (i + 1); omega
          · intro heq
            have hi1_IR : i + 1 ∈ IR c := by
              by_contra hnot; rw [card_filter_ne_pair_of_both_notMem (IR c) hi hnot] at heq; omega
            have hi_TR : i ∈ TR c := (mem_TR c).mpr (by by_contra hnot; exact hi ((mem_IR c).mpr hnot))
            obtain ⟨w, hwTR, hwi⟩ := Finset.exists_mem_ne (by omega : 1 < (TR c).card) i
            exact ⟨w, hwTR, hwi, fun e => (mem_IR c).mp hi1_IR (e ▸ (mem_TR c).mp hwTR)⟩
        · have hex1 : W.extra = 1 := by omega
          have hTR2 : (TR c).card = 2 := by omega
          obtain ⟨a, haTR, b, hbTR, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (TR c).card)
          have hTR_eq : TR c = {a, b} :=
            (Finset.eq_of_subset_of_card_le
              (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
              (by rw [hTR2, Finset.card_pair hab])).symm
          have hrot_kill : ∀ (k : ZMod 5), (∀ j : ZMod 5, j ≠ 3 → j ≠ 4 → j ∈ IR (c.rot k)) ∨
              (∀ j : ZMod 5, j ≠ 2 → j ≠ 4 → j ∈ IR (c.rot k)) → False := by
            intro k hcase
            let c' := c.rot k
            have hLx_T' : ∀ i : ZMod 5, c'.Lx i ∈ W.T := fun i => hLx_T (i + k)
            have hUR0' : UR c' = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro j hj; rw [mem_UR] at hj
              have : j + k ∈ UR c := (mem_UR c).mpr ⟨hj.1, fun ⟨i, hi⟩ => hj.2 ⟨i - k, by simpa [c', Ctx.rot] using hi⟩⟩
              rw [hUR0] at this; exact Finset.notMem_empty _ this
            have hkv' : ∀ i : ZMod 5, kv W (c'.Lx i) = 1 := fun i =>
              kv_eq_one_of_no_UR c' hn5 (hLx_T' i) (by rw [hUR0']; simp) (by rw [hUR0']; simp)
            rcases hcase with hconsec | hnonconsec
            · exact twoSharedExits_one3I_two2I W hex1
                (hLx_T' 3) (hLx_T' 4) (hLx_T' 2) (hkv' 3) (hkv' 4) (hkv' 2)
                (fun e => (by decide : (3 : ZMod 5) ≠ 4) (orEnd_Lx_inj c' hn5 e))
                ((mem_IR c').mp (hconsec 0 (by decide) (by decide)))
                ((mem_IR c').mp (hconsec 2 (by decide) (by decide)))
                ((mem_IR c').mp (hconsec 1 (by decide) (by decide)))
                (fun e => (by decide : (0 : ZMod 5) ≠ 2) (orEnd_Ry_inj c' hn5 e))
                (fun e => (by decide : (0 : ZMod 5) ≠ 1) (orEnd_Ry_inj c' hn5 e))
                (fun e => (by decide : (2 : ZMod 5) ≠ 1) (orEnd_Ry_inj c' hn5 e))
                ((c'.hcross 3 0).mpr (by decide)) ((c'.hcross 3 2).mpr (by decide)) ((c'.hcross 3 1).mpr (by decide))
                ((c'.hcross 4 2).mpr (by decide)) ((c'.hcross 4 1).mpr (by decide)) ((c'.hcross 4 3).mpr (by decide))
                ((c'.hcross 2 0).mpr (by decide)) ((c'.hcross 2 1).mpr (by decide)) ((c'.hcross 2 4).mpr (by decide))
                (val_orEnd_Ry_ne c' hn5 (by decide)) (val_orEnd_Ry_ne c' hn5 (by decide)) (val_orEnd_Ry_ne c' hn5 (by decide))
                (val_orEnd_Ry_ne c' hn5 (by decide)) (val_orEnd_Ry_ne c' hn5 (by decide)) (val_orEnd_Ry_ne c' hn5 (by decide))
            · exact twoSharedExits_three_2I W hex1
                (hLx_T' 1) (hLx_T' 2) (hLx_T' 4) (hkv' 1) (hkv' 2) (hkv' 4)
                (fun e => (by decide : (1 : ZMod 5) ≠ 2) (orEnd_Lx_inj c' hn5 e))
                ((mem_IR c').mp (hnonconsec 1 (by decide) (by decide)))
                ((mem_IR c').mp (hnonconsec 3 (by decide) (by decide)))
                ((mem_IR c').mp (hnonconsec 0 (by decide) (by decide)))
                (fun e => (by decide : (1 : ZMod 5) ≠ 3) (orEnd_Ry_inj c' hn5 e))
                (fun e => (by decide : (1 : ZMod 5) ≠ 0) (orEnd_Ry_inj c' hn5 e))
                (fun e => (by decide : (3 : ZMod 5) ≠ 0) (orEnd_Ry_inj c' hn5 e))
                ((c'.hcross 1 3).mpr (by decide)) ((c'.hcross 1 0).mpr (by decide)) ((c'.hcross 1 4).mpr (by decide))
                ((c'.hcross 2 1).mpr (by decide)) ((c'.hcross 2 0).mpr (by decide)) ((c'.hcross 2 4).mpr (by decide))
                ((c'.hcross 4 1).mpr (by decide)) ((c'.hcross 4 3).mpr (by decide)) ((c'.hcross 4 2).mpr (by decide))
                (val_orEnd_Ry_ne c' hn5 (by decide)) (val_orEnd_Ry_ne c' hn5 (by decide))
                (val_orEnd_Ry_ne c' hn5 (by decide)) (val_orEnd_Ry_ne c' hn5 (by decide)) (val_orEnd_Ry_ne c' hn5 (by decide))
                (val_orEnd_Ry_ne c' hn5 (by decide)) (val_orEnd_Ry_ne c' hn5 (by decide)) (val_orEnd_Ry_ne c' hn5 (by decide))
          have hd : b - a = 1 ∨ b - a = 2 ∨ b - a = 3 ∨ b - a = 4 := by
            rcases zmod5_cases (b - a) with h | h | h | h | h
            · exact absurd (sub_eq_zero.mp h).symm hab
            all_goals simp [h]
          rcases hd with h | h | h | h
          · apply hrot_kill (a + 2); left
            intro j hj3 hj4; rw [mem_IR]; intro hT
            have hm : j + (a + 2) ∈ TR c := (mem_TR c).mpr hT
            rw [hTR_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with hm | hm
            · apply hj3; have h0 : j + 2 = 0 := add_right_cancel (by calc j + 2 + a = j + (a + 2) := by ring
                _ = a := hm
                _ = 0 + a := by ring)
              have : j = -2 := eq_neg_of_add_eq_zero_left h0; rw [this]; decide
            · apply hj4; have hb : b = a + 1 := eq_add_of_sub_eq' h
              have h0 : j + 2 = 1 := add_right_cancel (by calc j + 2 + a = j + (a + 2) := by ring
                _ = b := hm
                _ = 1 + a := by rw [hb]; ring)
              have : j = 1 - 2 := eq_sub_of_add_eq h0; rw [this]; decide
          · apply hrot_kill (a + 3); right
            intro j hj2 hj4; rw [mem_IR]; intro hT
            have hm : j + (a + 3) ∈ TR c := (mem_TR c).mpr hT
            rw [hTR_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with hm | hm
            · apply hj2; have h0 : j + 3 = 0 := add_right_cancel (by calc j + 3 + a = j + (a + 3) := by ring
                _ = a := hm
                _ = 0 + a := by ring)
              have : j = -3 := eq_neg_of_add_eq_zero_left h0; rw [this]; decide
            · apply hj4; have hb : b = a + 2 := eq_add_of_sub_eq' h
              have h0 : j + 3 = 2 := add_right_cancel (by calc j + 3 + a = j + (a + 3) := by ring
                _ = b := hm
                _ = 2 + a := by rw [hb]; ring)
              have : j = 2 - 3 := eq_sub_of_add_eq h0; rw [this]; decide
          · apply hrot_kill (b + 3); right
            intro j hj2 hj4; rw [mem_IR]; intro hT
            have hm : j + (b + 3) ∈ TR c := (mem_TR c).mpr hT
            rw [hTR_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with hm | hm
            · apply hj4; have ha_eq : a = b + 2 := by
                have hb : b = a + 3 := eq_add_of_sub_eq' h
                rw [hb]; rw [show a + 3 + 2 = a + (3 + 2) by ring, show (3 : ZMod 5) + 2 = 0 by decide, add_zero]
              have h0 : j + 3 = 2 := add_right_cancel (by calc j + 3 + b = j + (b + 3) := by ring
                _ = a := hm
                _ = 2 + b := by rw [ha_eq]; ring)
              have : j = 2 - 3 := eq_sub_of_add_eq h0; rw [this]; decide
            · apply hj2; have h0 : j + 3 = 0 := add_right_cancel (by calc j + 3 + b = j + (b + 3) := by ring
                _ = b := hm
                _ = 0 + b := by ring)
              have : j = -3 := eq_neg_of_add_eq_zero_left h0; rw [this]; decide
          · apply hrot_kill (b + 2); left
            intro j hj3 hj4; rw [mem_IR]; intro hT
            have hm : j + (b + 2) ∈ TR c := (mem_TR c).mpr hT
            rw [hTR_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with hm | hm
            · apply hj4; have ha_eq : a = b + 1 := by
                have hb : b = a + 4 := eq_add_of_sub_eq' h
                rw [hb]; rw [show a + 4 + 1 = a + (4 + 1) by ring, show (4 : ZMod 5) + 1 = 0 by decide, add_zero]
              have h0 : j + 2 = 1 := add_right_cancel (by calc j + 2 + b = j + (b + 2) := by ring
                _ = a := hm
                _ = 1 + b := by rw [ha_eq]; ring)
              have : j = 1 - 2 := eq_sub_of_add_eq h0; rw [this]; decide
            · apply hj3; have h0 : j + 2 = 0 := add_right_cancel (by calc j + 2 + b = j + (b + 2) := by ring
                _ = b := hm
                _ = 0 + b := by ring)
              have : j = -2 := eq_neg_of_add_eq_zero_left h0; rw [this]; decide
      · have hIR2 : (IR c).card = 2 := by omega
        have hMR3 : (MR c).card = 3 := by omega
        have h1_notIR : (1 : ZMod 5) ∉ IR c := by
          intro h1
          have hIR_eq : IR c = {0, 1} := (Finset.eq_of_subset_of_card_le
            (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by rw [hIR2]; decide)).symm
          have hMR_mem : ∀ j ∈ ({2, 3, 4} : Finset (ZMod 5)), j ∈ MR c := by
            intro j hj
            have hjT : c.Ry j ∈ W.T := by
              by_contra hn
              have hmem : j ∈ ({0, 1} : Finset (ZMod 5)) := hIR_eq ▸ (mem_IR c).mpr hn
              exact (by decide : ∀ x ∈ ({2, 3, 4} : Finset (ZMod 5)), x ∉ ({0, 1} : Finset (ZMod 5))) j hj hmem
            by_contra hnot; have : j ∈ UR c := (mem_UR c).mpr ⟨hjT, fun hm => hnot ((mem_MR c).mpr ⟨hjT, hm⟩)⟩; rw [hUR0] at this; exact Finset.notMem_empty _ this
          have h2 : (2 : ZMod 5) ∈ MR c := hMR_mem 2 (by decide)
          have h3 : (2 : ZMod 5) + 1 ∈ MR c := by rw [show (2 : ZMod 5) + 1 = 3 by decide]; exact hMR_mem 3 (by decide)
          have h4 : (2 : ZMod 5) + 2 ∈ MR c := by rw [show (2 : ZMod 5) + 2 = 4 by decide]; exact hMR_mem 4 (by decide)
          exact (MR_consec_pair c hn5 h2 h3).2.2.2 h4
        have h4_notIR : (4 : ZMod 5) ∉ IR c := by
          intro h4
          have hIR_eq : IR c = {0, 4} := (Finset.eq_of_subset_of_card_le
            (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by rw [hIR2]; decide)).symm
          have hMR_mem : ∀ j ∈ ({1, 2, 3} : Finset (ZMod 5)), j ∈ MR c := by
            intro j hj
            have hjT : c.Ry j ∈ W.T := by
              by_contra hn
              have hmem : j ∈ ({0, 4} : Finset (ZMod 5)) := hIR_eq ▸ (mem_IR c).mpr hn
              exact (by decide : ∀ x ∈ ({1, 2, 3} : Finset (ZMod 5)), x ∉ ({0, 4} : Finset (ZMod 5))) j hj hmem
            by_contra hnot; have : j ∈ UR c := (mem_UR c).mpr ⟨hjT, fun hm => hnot ((mem_MR c).mpr ⟨hjT, hm⟩)⟩; rw [hUR0] at this; exact Finset.notMem_empty _ this
          have h1 : (1 : ZMod 5) ∈ MR c := hMR_mem 1 (by decide)
          have h2 : (1 : ZMod 5) + 1 ∈ MR c := by rw [show (1 : ZMod 5) + 1 = 2 by decide]; exact hMR_mem 2 (by decide)
          have h3 : (1 : ZMod 5) + 2 ∈ MR c := by rw [show (1 : ZMod 5) + 2 = 3 by decide]; exact hMR_mem 3 (by decide)
          exact (MR_consec_pair c hn5 h1 h2).2.2.2 h3
        by_cases h2IR : (2 : ZMod 5) ∈ IR c
        · have hIR_eq : IR c = {0, 2} := (Finset.eq_of_subset_of_card_le
            (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by rw [hIR2]; decide)).symm
          exact contra_5_one_sided_IR02 W c hIL hUR0 hIR_eq
        · have h3IR : (3 : ZMod 5) ∈ IR c := by
            by_contra h3
            have hsub : IR c ⊆ {0} := by
              intro j hj; rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl
              · simp
              · exact absurd hj h1_notIR
              · exact absurd hj h2IR
              · exact absurd hj h3
              · exact absurd hj h4_notIR
            have hc := Finset.card_le_card hsub; rw [Finset.card_singleton] at hc; omega
          have hIR_eq : IR c = {0, 3} := (Finset.eq_of_subset_of_card_le
            (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by rw [hIR2]; decide)).symm
          let c' := c.rot 3
          have hIL' : IL c' = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
            have : i + 3 ∈ IL c := (mem_IL c).mpr ((mem_IL c').mp hi)
            rw [hIL] at this; exact Finset.notMem_empty _ this
          have hUR0' : UR c' = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro j hj; rw [mem_UR] at hj
            have : j + 3 ∈ UR c := (mem_UR c).mpr ⟨hj.1, fun ⟨i, hi⟩ => hj.2 ⟨i - 3, by simpa [c', Ctx.rot] using hi⟩⟩
            rw [hUR0] at this; exact Finset.notMem_empty _ this
          have hIR' : IR c' = {0, 2} := by
            ext j; rw [mem_IR]
            have : c'.Ry j ∉ W.T ↔ j + 3 ∈ IR c := by simp [c', Ctx.rot, mem_IR]
            rw [this, hIR_eq]
            exact (by decide : ∀ x : ZMod 5, (x + 3 ∈ ({0, 3} : Finset (ZMod 5)) ↔ x ∈ ({0, 2} : Finset (ZMod 5)))) j
          exact contra_5_one_sided_IR02 W c' hIL' hUR0' hIR'

lemma contra_5_two_sided2 (W : SatWitness 5) (c : Ctx 5 W)
    (hIL : IL c = {0}) (hIR : IR c = {0}) : False := by
  have hn5 : (5 : ℕ) ≤ 5 := le_rfl
  have hsurp := surplus_ineq c hn5
  rw [hIL, hIR, Finset.card_singleton] at hsurp
  have hL0 : c.Lx 0 ∉ W.T := (mem_IL c).mp (by rw [hIL]; simp)
  have hR0 : c.Ry 0 ∉ W.T := (mem_IR c).mp (by rw [hIR]; simp)
  have h0notML : (0 : ZMod 5) ∉ ML c := fun h => hL0 ((mem_ML c).mp h).1
  have h0notMR : (0 : ZMod 5) ∉ MR c := fun h => hR0 ((mem_MR c).mp h).1
  have hLx_other : ∀ i : ZMod 5, i ≠ 0 → c.Lx i ∈ W.T := by
    intro i hi; by_contra hn; have : i ∈ IL c := (mem_IL c).mpr hn; rw [hIL, Finset.mem_singleton] at this; exact hi this
  have hRy_other : ∀ j : ZMod 5, j ≠ 0 → c.Ry j ∈ W.T := by
    intro j hj; by_contra hn; have : j ∈ IR c := (mem_IR c).mpr hn; rw [hIR, Finset.mem_singleton] at this; exact hj this
  by_cases hm : W.orEnd (c.Lx 0) = W.orEnd (c.Ry 0)
  · have hb := two_sided_merged00_bound c hn5 hL0 hm
    have hex0 : W.extra = 0 := by omega
    have hML2 : (ML c).card = 2 := by omega
    have hMR2 : (MR c).card = 2 := by rw [← ML_card_eq_MR c hn5]; exact hML2
    have h1notMR : (1 : ZMod 5) ∉ MR c := by
      intro h1; obtain ⟨_, i, hi⟩ := (mem_MR c).mp h1
      exact matched_type0_forbids_nextR c hn5 hm i (by simpa using hi)
    have h4notML : (4 : ZMod 5) ∉ ML c := by
      intro h4; obtain ⟨_, j, hj⟩ := (mem_ML c).mp h4
      rcases matched_idx c hj with h | h
      · rw [h] at hj
        have hfb := matched_type0_forbids_nextR c hn5 hj 0
        rw [show (4 : ZMod 5) + 1 = 0 by decide] at hfb; exact hfb hm
      · rw [show (4 : ZMod 5) + 1 = 0 by decide] at h; rw [h] at hj
        exact (by decide : (4 : ZMod 5) ≠ 0) (orEnd_Lx_inj c hn5 (hj.trans hm.symm))
    have hMR_sub : MR c ⊆ {2, 3, 4} := by
      intro j hj; rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl
      · exact absurd hj h0notMR
      · exact absurd hj h1notMR
      all_goals simp
    have h2MR : (2 : ZMod 5) ∈ MR c := by
      by_contra h2
      have hsub : MR c ⊆ {3, 4} := by
        intro j hj; have := hMR_sub hj; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · exact absurd hj h2
        all_goals simp
      have hEq : MR c = {3, 4} := Finset.eq_of_subset_of_card_le hsub (by rw [hMR2]; decide)
      have h3 : (3 : ZMod 5) ∈ MR c := by rw [hEq]; decide
      have h4 : (4 : ZMod 5) ∈ MR c := by rw [hEq]; decide
      obtain ⟨_, hm44, _, _⟩ := MR_consec_pair c hn5 h3 (by rwa [show (3 : ZMod 5) + 1 = 4 by decide])
      rw [show (3 : ZMod 5) + 1 = 4 by decide] at hm44
      exact h4notML ((mem_ML c).mpr ⟨hLx_other 4 (by decide), 4, hm44⟩)
    by_cases h3MR : (3 : ZMod 5) ∈ MR c
    · obtain ⟨hm12, hm33, _, _⟩ := MR_consec_pair c hn5 h2MR (by rwa [show (2 : ZMod 5) + 1 = 3 by decide])
      rw [show (2 : ZMod 5) - 1 = 1 by decide] at hm12
      rw [show (2 : ZMod 5) + 1 = 3 by decide] at hm33
      have hm12' : W.orEnd (c.Lx 1) = W.orEnd (c.Ry (1 + 1)) := by rwa [show (1 : ZMod 5) + 1 = 2 by decide]
      have h1ML : (1 : ZMod 5) ∈ ML c := (mem_ML c).mpr ⟨hLx_other 1 (by decide), 2, hm12⟩
      have h3ML : (3 : ZMod 5) ∈ ML c := (mem_ML c).mpr ⟨hLx_other 3 (by decide), 3, hm33⟩
      have h1_r0 : W.G.Adj (c.Lx 1) (c.Ry 0) := (c.hcross 1 0).mpr (by decide)
      have h3_r0 : W.G.Adj (c.Lx 3) (c.Ry 0) := (c.hcross 3 0).mpr (by decide)
      have h4_f0 : W.valOn (c.Lx 4) (W.orEnd (c.Ry 0)) = false := by
        rw [← hm]; exact val_orEnd_Lx_ne c hn5 (by decide)
      exact genTriangle W hex0 (c.Lx 1) (c.Lx 3) (c.Lx 4) (c.Ry 0) (c.Ry 0)
        (hLx_other 1 (by decide)) (hLx_other 3 (by decide))
        (kv_eq_one_of_ML c hn5 h1ML) (kv_eq_one_of_ML c hn5 h3ML) hR0 hR0
        (matched_type1_Lx_adj c hm12' (by decide) (by decide))
        (matched_type1_Lx_adj c hm12' (by decide) (by decide))
        (matched_type0_Lx_adj c hm33 (by decide) (by decide))
        h1_r0 h3_r0
        (val_orEnd_adj W (c.Ry 0) (c.Lx 3) h3_r0.symm) h4_f0
        (val_orEnd_adj W (c.Ry 0) (c.Lx 1) h1_r0.symm) h4_f0
    · have h4MR : (4 : ZMod 5) ∈ MR c := by
        by_contra h4
        have hsub : MR c ⊆ {2} := by
          intro j hj; have := hMR_sub hj; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · simp
          · exact absurd hj h3MR
          · exact absurd hj h4
        have hc := Finset.card_le_card hsub; rw [Finset.card_singleton] at hc; omega
      obtain ⟨_, i4, hm4⟩ := (mem_MR c).mp h4MR
      have hm34 : W.orEnd (c.Lx 3) = W.orEnd (c.Ry 4) := by
        rcases matched_idx c hm4 with h | h
        · exfalso; rw [← h] at hm4; exact h4notML ((mem_ML c).mpr ⟨hLx_other 4 (by decide), 4, hm4⟩)
        · have : i4 = 3 := by have h' : i4 = (i4 + 1) - 1 := (by ring); rw [h', ← h]; decide
          rwa [this] at hm4
      have hm34' : W.orEnd (c.Lx 3) = W.orEnd (c.Ry (3 + 1)) := by rwa [show (3 : ZMod 5) + 1 = 4 by decide]
      have h3ML : (3 : ZMod 5) ∈ ML c := (mem_ML c).mpr ⟨hLx_other 3 (by decide), 4, hm34⟩
      obtain ⟨_, i2, hm2⟩ := (mem_MR c).mp h2MR
      rcases matched_idx c hm2 with h | h
      · rw [← h] at hm2
        have h2ML : (2 : ZMod 5) ∈ ML c := (mem_ML c).mpr ⟨hLx_other 2 (by decide), 2, hm2⟩
        have h2_r0 : W.G.Adj (c.Lx 2) (c.Ry 0) := (c.hcross 2 0).mpr (by decide)
        have h3_r0 : W.G.Adj (c.Lx 3) (c.Ry 0) := (c.hcross 3 0).mpr (by decide)
        exact genTriangle W hex0 (c.Lx 2) (c.Lx 3) (c.Ry 1) (c.Ry 0) (c.Ry 0)
          (hLx_other 2 (by decide)) (hLx_other 3 (by decide))
          (kv_eq_one_of_ML c hn5 h2ML) (kv_eq_one_of_ML c hn5 h3ML) hR0 hR0
          (matched_type0_Lx_adj c hm2 (by decide) (by decide))
          ((c.hcross 2 1).mpr (by decide)) ((c.hcross 3 1).mpr (by decide))
          h2_r0 h3_r0
          (val_orEnd_adj W (c.Ry 0) (c.Lx 3) h3_r0.symm) (val_orEnd_Ry_ne c hn5 (by decide))
          (val_orEnd_adj W (c.Ry 0) (c.Lx 2) h2_r0.symm) (val_orEnd_Ry_ne c hn5 (by decide))
      · have hi2 : i2 = 1 := by have h' : i2 = (i2 + 1) - 1 := (by ring); rw [h', ← h]; decide
        rw [hi2] at hm2
        have hm12' : W.orEnd (c.Lx 1) = W.orEnd (c.Ry (1 + 1)) := by rwa [show (1 : ZMod 5) + 1 = 2 by decide]
        have h1ML : (1 : ZMod 5) ∈ ML c := (mem_ML c).mpr ⟨hLx_other 1 (by decide), 2, hm2⟩
        have hkv_R3 : kv W (c.Ry 3) = 1 := by
          unfold kv; rw [Finset.card_eq_one]; refine ⟨W.orEnd (c.Ry 3), ?_⟩
          ext w; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨u, _, rfl⟩, hval⟩
            rcases c.hcover u with ⟨i', rfl⟩ | ⟨j', rfl⟩
            · rcases val_orEnd_Lx_Ry_idx c hval with h' | h'
              · have hi' : i' = 3 := h'.symm; rw [hi', hm34] at hval
                rw [val_orEnd_Ry_ne c hn5 (by decide)] at hval; cases hval
              · have hi' : i' = 2 := by have h0 : i' = (i' + 1) - 1 := (by ring); rw [h0, ← h']; decide
                rw [hi'] at hval
                have hna : ¬ W.G.Adj (c.Ry 3) (c.Ry 4) := fun ha => matched_type1_Ry_not_adj c hm34' ha.symm
                have hadj : W.G.Adj (c.Lx 2) (c.Ry 4) := (c.hcross 2 4).mpr (by decide)
                rw [val_orEnd_sep W (c.Lx 2) (c.Ry 3) (c.Ry 4) hadj hna] at hval; cases hval
            · by_cases heq : j' = 3
              · subst heq; rfl
              · rw [val_orEnd_Ry_ne c hn5 heq] at hval; cases hval
          · rintro rfl; exact ⟨⟨c.Ry 3, hRy_other 3 (by decide), rfl⟩, W.hself_orEnd _⟩
        have h1_r0 : W.G.Adj (c.Lx 1) (c.Ry 0) := (c.hcross 1 0).mpr (by decide)
        have hR3_r0 : W.G.Adj (c.Ry 3) (c.Ry 0) := (matched_type0_Ry_adj c hm (by decide) (by decide)).symm
        have h4_f0 : W.valOn (c.Lx 4) (W.orEnd (c.Ry 0)) = false := by
          rw [← hm]; exact val_orEnd_Lx_ne c hn5 (by decide)
        exact genTriangle W hex0 (c.Lx 1) (c.Ry 3) (c.Lx 4) (c.Ry 0) (c.Ry 0)
          (hLx_other 1 (by decide)) (hRy_other 3 (by decide))
          (kv_eq_one_of_ML c hn5 h1ML) hkv_R3 hR0 hR0
          ((c.hcross 1 3).mpr (by decide))
          (matched_type1_Lx_adj c hm12' (by decide) (by decide))
          ((c.hcross 4 3).mpr (by decide)).symm
          h1_r0 hR3_r0
          (val_orEnd_adj W (c.Ry 0) (c.Ry 3) hR3_r0.symm) h4_f0
          (val_orEnd_adj W (c.Ry 0) (c.Lx 1) h1_r0.symm) h4_f0
  · have hb := two_sided2_unmerged_bound c hn5 hIL hIR hm
    by_cases hex0 : W.extra = 0
    · by_cases hsub : ML c ⊆ {1, -1}
      · have hML_eq : ML c = {1, 4} := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl
            · simp
            · right; decide
          · rw [show ({1, 4} : Finset (ZMod 5)).card = 2 by decide]; omega
        have h1ML : (1 : ZMod 5) ∈ ML c := by rw [hML_eq]; decide
        have h4ML : (4 : ZMod 5) ∈ ML c := by rw [hML_eq]; decide
        obtain ⟨_, j4, hj4⟩ := (mem_ML c).mp h4ML
        have hm44 : W.orEnd (c.Lx 4) = W.orEnd (c.Ry 4) := by
          rcases matched_idx c hj4 with h | h
          · rwa [h] at hj4
          · exfalso; rw [show (4 : ZMod 5) + 1 = 0 by decide] at h; rw [h] at hj4
            exact hR0 ((W.horEnd_eq_mem_T _ _ hj4).mp (hLx_other 4 (by decide)))
        have h4MR : (4 : ZMod 5) ∈ MR c := (mem_MR c).mpr ⟨hRy_other 4 (by decide), 4, hm44⟩
        obtain ⟨_, j1, hj1⟩ := (mem_ML c).mp h1ML
        rcases matched_idx c hj1 with h | h
        · rw [h] at hj1
          have h4_fR0 : W.valOn (c.Lx 4) (W.orEnd (c.Ry 0)) = false := by
            have hf := val_orEnd_Ry_Lx_of_prev_MR c hn5 (by rwa [show (0 : ZMod 5) - 1 = 4 by decide] : (0 : ZMod 5) - 1 ∈ MR c)
            rwa [show (0 : ZMod 5) - 1 = 4 by decide] at hf
          exact genTriangle W hex0 (c.Lx 1) (c.Lx 4) (c.Lx 2) (c.Ry 0) (c.Lx 0)
            (hLx_other 1 (by decide)) (hLx_other 4 (by decide))
            (kv_eq_one_of_ML c hn5 h1ML) (kv_eq_one_of_ML c hn5 h4ML) hR0 hL0
            (matched_type0_Lx_adj c hj1 (by decide) (by decide))
            (matched_type0_Lx_adj c hj1 (by decide) (by decide))
            (matched_type0_Lx_adj c hm44 (by decide) (by decide))
            ((c.hcross 1 0).mpr (by decide)) (matched_type0_Lx_adj c hm44 (by decide) (by decide))
            h4_fR0 (val_orEnd_adj W (c.Ry 0) (c.Lx 2) ((c.hcross 2 0).mpr (by decide)).symm)
            (val_orEnd_Lx_ne c hn5 (by decide)) (val_orEnd_Lx_ne c hn5 (by decide))
        · rw [h] at hj1
          apply saturationCut W (c.Lx 1) (hLx_other 1 (by decide)) {c.Lx 0, c.Ry 0}
          · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
          · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact matched_type1_Lx_adj c hj1 (by decide) (by decide)
            · exact (c.hcross 1 0).mpr (by decide)
          · intro u1 hu1 u2 hu2 heq; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
            rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
            · rfl
            · exact absurd heq hm
            · exact absurd heq.symm hm
            · rfl
          · rw [Finset.card_pair (c.hdisj 0 0), kv_eq_one_of_ML c hn5 h1ML, hex0]
          · intro _
            refine ⟨c.Ry 3, hRy_other 3 (by decide), (c.hcross 1 3).mpr (by decide), ?_⟩
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact val_orEnd_adj W (c.Lx 0) (c.Ry 3) ((c.hcross 0 3).mpr (by decide))
            · exact val_orEnd_Ry_ne c hn5 (by decide)
      · rw [Finset.not_subset] at hsub
        obtain ⟨a, ha, hnot⟩ := hsub
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact kill_two_sided2_via_ML c hn5 hIL hIR hm hex0 ha (fun e => h0notML (e ▸ ha)) hnot.1 hnot.2
    · have hex1 : W.extra = 1 := by omega
      have hML3 : (ML c).card = 3 := by omega
      have hMR3 : (MR c).card = 3 := by rw [← ML_card_eq_MR c hn5]; exact hML3
      have hMR_sub : MR c ⊆ {1, 2, 3, 4} := by
        intro j hj; rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl
        · exact absurd hj h0notMR
        all_goals simp
      have h14 : (1 : ZMod 5) ∈ MR c ∧ (4 : ZMod 5) ∈ MR c := by
        refine ⟨?_, ?_⟩
        · by_contra h1
          have hEq : MR c = {2, 3, 4} := Finset.eq_of_subset_of_card_le
            (fun j hj => by have := hMR_sub hj; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl; exact absurd hj h1; all_goals simp)
            (by rw [hMR3]; decide)
          have h2 : (2 : ZMod 5) ∈ MR c := by rw [hEq]; decide
          have h3 : (3 : ZMod 5) ∈ MR c := by rw [hEq]; decide
          have h4 : (4 : ZMod 5) ∈ MR c := by rw [hEq]; decide
          exact (MR_consec_pair c hn5 h2 (by rwa [show (2 : ZMod 5) + 1 = 3 by decide])).2.2.2 (by rwa [show (2 : ZMod 5) + 2 = 4 by decide])
        · by_contra h4
          have hEq : MR c = {1, 2, 3} := Finset.eq_of_subset_of_card_le
            (fun j hj => by have := hMR_sub hj; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl; simp; simp; simp; exact absurd hj h4)
            (by rw [hMR3]; decide)
          have h1 : (1 : ZMod 5) ∈ MR c := by rw [hEq]; decide
          have h2 : (2 : ZMod 5) ∈ MR c := by rw [hEq]; decide
          have h3 : (3 : ZMod 5) ∈ MR c := by rw [hEq]; decide
          exact (MR_consec_pair c hn5 h1 (by rwa [show (1 : ZMod 5) + 1 = 2 by decide])).2.2.2 (by rwa [show (1 : ZMod 5) + 2 = 3 by decide])
      have h2notMR : (2 : ZMod 5) ∉ MR c := by
        intro h2
        obtain ⟨hm01, _, _, _⟩ := MR_consec_pair c hn5 h14.1 (by rwa [show (1 : ZMod 5) + 1 = 2 by decide])
        rw [show (1 : ZMod 5) - 1 = 0 by decide] at hm01
        exact hL0 ((W.horEnd_eq_mem_T _ _ hm01).mpr (hRy_other 1 (by decide)))
      have hMR_eq : MR c = {1, 3, 4} := Finset.eq_of_subset_of_card_le
        (fun j hj => by have := hMR_sub hj; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl; simp; exact absurd hj h2notMR; simp; simp)
        (by rw [hMR3]; decide)
      have h3MR : (3 : ZMod 5) ∈ MR c := by rw [hMR_eq]; decide
      obtain ⟨hm23, hm44, _, _⟩ := MR_consec_pair c hn5 h3MR (by rw [show (3 : ZMod 5) + 1 = 4 by decide]; exact h14.2)
      rw [show (3 : ZMod 5) - 1 = 2 by decide] at hm23
      rw [show (3 : ZMod 5) + 1 = 4 by decide] at hm44
      have hm23' : W.orEnd (c.Lx 2) = W.orEnd (c.Ry (2 + 1)) := by rwa [show (2 : ZMod 5) + 1 = 3 by decide]
      obtain ⟨_, i1, hm1⟩ := (mem_MR c).mp h14.1
      have hm11 : W.orEnd (c.Lx 1) = W.orEnd (c.Ry 1) := by
        rcases matched_idx c hm1 with h | h
        · rwa [← h] at hm1
        · exfalso; have : i1 = 0 := by have h' : i1 = (i1 + 1) - 1 := (by ring); rw [h', ← h]; decide
          rw [this] at hm1; exact hL0 ((W.horEnd_eq_mem_T _ _ hm1).mpr (hRy_other 1 (by decide)))
      have h1ML : (1 : ZMod 5) ∈ ML c := (mem_ML c).mpr ⟨hLx_other 1 (by decide), 1, hm11⟩
      have h2ML : (2 : ZMod 5) ∈ ML c := (mem_ML c).mpr ⟨hLx_other 2 (by decide), 3, hm23⟩
      have h4ML : (4 : ZMod 5) ∈ ML c := (mem_ML c).mpr ⟨hLx_other 4 (by decide), 4, hm44⟩
      have h4_fR0 : W.valOn (c.Lx 4) (W.orEnd (c.Ry 0)) = false := by
        have hf := val_orEnd_Ry_Lx_of_prev_MR c hn5 (by rw [show (0 : ZMod 5) - 1 = 4 by decide]; exact h14.2)
        rwa [show (0 : ZMod 5) - 1 = 4 by decide] at hf
      exact propPair W hex1 (c.Lx 2) (c.Lx 1) (c.Lx 4) (c.Ry 0) (c.Lx 0)
        (hLx_other 2 (by decide)) (hLx_other 1 (by decide)) (hLx_other 4 (by decide))
        (kv_eq_one_of_ML c hn5 h2ML) (kv_eq_one_of_ML c hn5 h1ML) (kv_eq_one_of_ML c hn5 h4ML)
        (fun e => (by decide : (1 : ZMod 5) ≠ 4) (orEnd_Lx_inj c hn5 e))
        hR0 hL0 (Ne.symm hm)
        ((c.hcross 2 0).mpr (by decide)) (matched_type1_Lx_adj c hm23' (by decide) (by decide))
        (matched_type1_Lx_adj c hm23' (by decide) (by decide))
        (matched_type1_Lx_adj c hm23' (by decide) (by decide))
        (matched_type0_Lx_adj c hm11 (by decide) (by decide))
        ((c.hcross 1 0).mpr (by decide)) (matched_type0_Lx_adj c hm44 (by decide) (by decide))
        (val_orEnd_Lx_ne c hn5 (by decide)) h4_fR0

lemma contra_5_two_sided3_merged00 (W : SatWitness 5) (c : Ctx 5 W)
    (hIL : IL c = {0}) (hIR : IR c = {0, 1})
    (hm0 : W.orEnd (c.Lx 0) = W.orEnd (c.Ry 0)) : False := by
  have hn5 : (5 : ℕ) ≤ 5 := le_rfl
  have hsurp := surplus_ineq c hn5
  rw [hIL, hIR, Finset.card_singleton, Finset.card_pair (by decide : (0 : ZMod 5) ≠ 1)] at hsurp
  have hL0 : c.Lx 0 ∉ W.T := (mem_IL c).mp (by rw [hIL]; simp)
  have hR0 : c.Ry 0 ∉ W.T := (mem_IR c).mp (by rw [hIR]; simp)
  have hR1 : c.Ry 1 ∉ W.T := (mem_IR c).mp (by rw [hIR]; simp)
  have hLx_other : ∀ i : ZMod 5, i ≠ 0 → c.Lx i ∈ W.T := by
    intro i hi; by_contra hn; have : i ∈ IL c := (mem_IL c).mpr hn; rw [hIL, Finset.mem_singleton] at this; exact hi this
  have hRy_other : ∀ j : ZMod 5, j ≠ 0 → j ≠ 1 → c.Ry j ∈ W.T := by
    intro j hj0 hj1; by_contra hn; have : j ∈ IR c := (mem_IR c).mpr hn; rw [hIR] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> contradiction
  have hb := two_sided_merged00_bound c hn5 hL0 hm0
  have h0notML : (0 : ZMod 5) ∉ ML c := fun h => hL0 ((mem_ML c).mp h).1
  have h0notMR : (0 : ZMod 5) ∉ MR c := fun h => hR0 ((mem_MR c).mp h).1
  have h1notMR : (1 : ZMod 5) ∉ MR c := fun h => hR1 ((mem_MR c).mp h).1
  have h4notML : (4 : ZMod 5) ∉ ML c := by
    intro h4; obtain ⟨_, j, hj⟩ := (mem_ML c).mp h4
    rcases matched_idx c hj with h | h
    · rw [h] at hj
      have hfb := matched_type0_forbids_nextR c hn5 hj 0
      rw [show (4 : ZMod 5) + 1 = 0 by decide] at hfb; exact hfb hm0
    · rw [show (4 : ZMod 5) + 1 = 0 by decide] at h; rw [h] at hj
      exact (by decide : (4 : ZMod 5) ≠ 0) (orEnd_Lx_inj c hn5 (hj.trans hm0.symm))
  have hkv_Lx4 : kv W (c.Lx 4) = 1 := by
    unfold kv; rw [Finset.card_eq_one]; refine ⟨W.orEnd (c.Lx 4), ?_⟩
    ext w; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨u, huT, rfl⟩, hval⟩
      rcases c.hcover u with ⟨i', rfl⟩ | ⟨j', rfl⟩
      · by_cases heq : i' = 4
        · subst heq; rfl
        · rw [val_orEnd_Lx_ne c hn5 heq] at hval; cases hval
      · rcases val_orEnd_Ry_Lx_idx c hval with h' | h'
        · rw [h'] at hval
          have hadj : W.G.Adj (c.Ry 4) (c.Ry 0) := (matched_type0_Ry_adj c hm0 (by decide) (by decide)).symm
          have hna : ¬ W.G.Adj (c.Lx 4) (c.Ry 0) := fun ha => ((c.hcross 4 0).mp ha).2 (by decide)
          rw [val_orEnd_sep W (c.Ry 4) (c.Lx 4) (c.Ry 0) hadj hna] at hval; cases hval
        · rw [show (4 : ZMod 5) + 1 = 0 by decide] at h'; rw [h'] at huT; exact absurd huT hR0
    · rintro rfl; exact ⟨⟨c.Lx 4, hLx_other 4 (by decide), rfl⟩, W.hself_orEnd _⟩
  by_cases hex0 : W.extra = 0
  · by_cases hsub : ML c ⊆ {1}
    · have hML_eq : ML c = {1} := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton]; omega)
      have h1ML : (1 : ZMod 5) ∈ ML c := by rw [hML_eq]; decide
      obtain ⟨_, j1, hj1⟩ := (mem_ML c).mp h1ML
      have hm12 : W.orEnd (c.Lx 1) = W.orEnd (c.Ry 2) := by
        rcases matched_idx c hj1 with h | h
        · exfalso; rw [h] at hj1; exact hR1 ((W.horEnd_eq_mem_T _ _ hj1).mp (hLx_other 1 (by decide)))
        · rw [show (1 : ZMod 5) + 1 = 2 by decide] at h; rwa [h] at hj1
      have h2MR : (2 : ZMod 5) ∈ MR c := (mem_MR c).mpr ⟨hRy_other 2 (by decide) (by decide), 1, hm12⟩
      have hkv_Lx2 : kv W (c.Lx 2) = 1 := by
        unfold kv; rw [Finset.card_eq_one]; refine ⟨W.orEnd (c.Lx 2), ?_⟩
        ext w; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨u, _, rfl⟩, hval⟩
          rcases c.hcover u with ⟨i', rfl⟩ | ⟨j', rfl⟩
          · by_cases heq : i' = 2
            · subst heq; rfl
            · rw [val_orEnd_Lx_ne c hn5 heq] at hval; cases hval
          · rcases val_orEnd_Ry_Lx_idx c hval with h' | h'
            · rw [h', ← hm12] at hval; rw [val_orEnd_Lx_ne c hn5 (by decide)] at hval; cases hval
            · rw [show (2 : ZMod 5) + 1 = 3 by decide] at h'; rw [h'] at hval
              have hf := val_orEnd_Ry_Lx_of_prev_MR c hn5 (by rwa [show (3 : ZMod 5) - 1 = 2 by decide] : (3 : ZMod 5) - 1 ∈ MR c)
              rw [show (3 : ZMod 5) - 1 = 2 by decide] at hf; rw [hf] at hval; cases hval
        · rintro rfl; exact ⟨⟨c.Lx 2, hLx_other 2 (by decide), rfl⟩, W.hself_orEnd _⟩
      apply saturationCut W (c.Lx 2) (hLx_other 2 (by decide)) {c.Ry 0, c.Ry 1}
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact (c.hcross 2 0).mpr (by decide)
        · exact (c.hcross 2 1).mpr (by decide)
      · intro u1 hu1 u2 hu2 heq; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
        rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
        · rfl
        · exact absurd (orEnd_Ry_inj c hn5 heq) (by decide)
        · exact absurd (orEnd_Ry_inj c hn5 heq) (by decide)
        · rfl
      · rw [Finset.card_pair (fun e => (by decide : (0 : ZMod 5) ≠ 1) (c.hRy_inj e)), hkv_Lx2, hex0]
      · intro _
        refine ⟨c.Ry 4, hRy_other 4 (by decide) (by decide), (c.hcross 2 4).mpr (by decide), ?_⟩
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact val_orEnd_Ry_ne c hn5 (by decide)
        · exact val_orEnd_Ry_ne c hn5 (by decide)
    · rw [Finset.not_subset] at hsub
      obtain ⟨a, ha, ha1⟩ := hsub; rw [Finset.mem_singleton] at ha1
      have ha0 : a ≠ 0 := fun e => h0notML (e ▸ ha)
      have ham1 : a ≠ -1 := fun e => h4notML (by rw [show (-1 : ZMod 5) = 4 by decide] at e; exact e ▸ ha)
      exact kill_two_sided3_merged00_via_ML c hn5 hIR hex0 ha ha0 ha1 ham1
  · have hex1 : W.extra = 1 := by omega
    have hML2 : (ML c).card = 2 := by omega
    have hMR2 : (MR c).card = 2 := by rw [← ML_card_eq_MR c hn5]; exact hML2
    have hMR_sub : MR c ⊆ {2, 3, 4} := by
      intro j hj; rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl
      · exact absurd hj h0notMR
      · exact absurd hj h1notMR
      all_goals simp
    have h2MR : (2 : ZMod 5) ∈ MR c := by
      by_contra h2
      have hEq : MR c = {3, 4} := Finset.eq_of_subset_of_card_le
        (fun j hj => by have := hMR_sub hj; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl; exact absurd hj h2; all_goals simp)
        (by rw [hMR2]; decide)
      have h3 : (3 : ZMod 5) ∈ MR c := by rw [hEq]; decide
      have h4 : (4 : ZMod 5) ∈ MR c := by rw [hEq]; decide
      obtain ⟨_, hm44, _, _⟩ := MR_consec_pair c hn5 h3 (by rwa [show (3 : ZMod 5) + 1 = 4 by decide])
      rw [show (3 : ZMod 5) + 1 = 4 by decide] at hm44
      exact h4notML ((mem_ML c).mpr ⟨hLx_other 4 (by decide), 4, hm44⟩)
    have h4_fR0 : W.valOn (c.Lx 4) (W.orEnd (c.Ry 0)) = false := by
      rw [← hm0]; exact val_orEnd_Lx_ne c hn5 (by decide)
    have h1_fR1 : W.valOn (c.Lx 1) (W.orEnd (c.Ry 1)) = false :=
      val_orEnd_Ry_Lx_of_next_MR c hn5 (by rwa [show (1 : ZMod 5) + 1 = 2 by decide])
    by_cases h3MR : (3 : ZMod 5) ∈ MR c
    · obtain ⟨hm12, hm33, _, _⟩ := MR_consec_pair c hn5 h2MR (by rwa [show (2 : ZMod 5) + 1 = 3 by decide])
      rw [show (2 : ZMod 5) - 1 = 1 by decide] at hm12
      rw [show (2 : ZMod 5) + 1 = 3 by decide] at hm33
      have hm12' : W.orEnd (c.Lx 1) = W.orEnd (c.Ry (1 + 1)) := by rwa [show (1 : ZMod 5) + 1 = 2 by decide]
      have h1ML : (1 : ZMod 5) ∈ ML c := (mem_ML c).mpr ⟨hLx_other 1 (by decide), 2, hm12⟩
      have h3ML : (3 : ZMod 5) ∈ ML c := (mem_ML c).mpr ⟨hLx_other 3 (by decide), 3, hm33⟩
      exact propPair W hex1 (c.Lx 3) (c.Lx 1) (c.Lx 4) (c.Ry 0) (c.Ry 1)
        (hLx_other 3 (by decide)) (hLx_other 1 (by decide)) (hLx_other 4 (by decide))
        (kv_eq_one_of_ML c hn5 h3ML) (kv_eq_one_of_ML c hn5 h1ML) hkv_Lx4
        (fun e => (by decide : (1 : ZMod 5) ≠ 4) (orEnd_Lx_inj c hn5 e))
        hR0 hR1 (fun e => (by decide : (0 : ZMod 5) ≠ 1) (orEnd_Ry_inj c hn5 e))
        ((c.hcross 3 0).mpr (by decide)) ((c.hcross 3 1).mpr (by decide))
        (matched_type1_Lx_adj c hm12' (by decide) (by decide)).symm
        (matched_type0_Lx_adj c hm33 (by decide) (by decide))
        (matched_type1_Lx_adj c hm12' (by decide) (by decide))
        ((c.hcross 1 0).mpr (by decide)) ((c.hcross 4 1).mpr (by decide))
        h1_fR1 h4_fR0
    · have h4MR : (4 : ZMod 5) ∈ MR c := by
        by_contra h4
        have hsub : MR c ⊆ {2} := by
          intro j hj; have := hMR_sub hj; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · simp
          · exact absurd hj h3MR
          · exact absurd hj h4
        have hc := Finset.card_le_card hsub; rw [Finset.card_singleton] at hc; omega
      obtain ⟨_, i4, hm4⟩ := (mem_MR c).mp h4MR
      have hm34 : W.orEnd (c.Lx 3) = W.orEnd (c.Ry 4) := by
        rcases matched_idx c hm4 with h | h
        · exfalso; rw [← h] at hm4; exact h4notML ((mem_ML c).mpr ⟨hLx_other 4 (by decide), 4, hm4⟩)
        · have : i4 = 3 := by have h' : i4 = (i4 + 1) - 1 := (by ring); rw [h', ← h]; decide
          rwa [this] at hm4
      have hm34' : W.orEnd (c.Lx 3) = W.orEnd (c.Ry (3 + 1)) := by rwa [show (3 : ZMod 5) + 1 = 4 by decide]
      have h3ML : (3 : ZMod 5) ∈ ML c := (mem_ML c).mpr ⟨hLx_other 3 (by decide), 4, hm34⟩
      obtain ⟨_, i2, hm2⟩ := (mem_MR c).mp h2MR
      rcases matched_idx c hm2 with h | h
      · rw [← h] at hm2
        have h2ML : (2 : ZMod 5) ∈ ML c := (mem_ML c).mpr ⟨hLx_other 2 (by decide), 2, hm2⟩
        have hkv_Lx1 : kv W (c.Lx 1) = 1 :=
          kv_eq_one_of_no_UR c hn5 (hLx_other 1 (by decide))
            (fun h => hR1 ((mem_UR c).mp h).1)
            (fun h => ((mem_UR c).mp h).2 (by rw [show (1 : ZMod 5) + 1 = 2 by decide]; exact ((mem_MR c).mp h2MR).2))
        exact q7Dist1a W hex1 (c.Lx 2) (c.Lx 3) (c.Lx 1) (c.Lx 4) (c.Ry 3) (c.Ry 0) (c.Ry 1)
          (hLx_other 2 (by decide)) (hLx_other 3 (by decide)) (hLx_other 1 (by decide)) (hLx_other 4 (by decide))
          (kv_eq_one_of_ML c hn5 h2ML) (kv_eq_one_of_ML c hn5 h3ML) hkv_Lx1 hkv_Lx4
          (fun e => (by decide : (2 : ZMod 5) ≠ 3) (orEnd_Lx_inj c hn5 e))
          hR0 hR1 (fun e => (by decide : (0 : ZMod 5) ≠ 1) (orEnd_Ry_inj c hn5 e))
          ((c.hcross 2 0).mpr (by decide)) ((c.hcross 2 1).mpr (by decide))
          ((c.hcross 3 0).mpr (by decide)) ((c.hcross 3 1).mpr (by decide))
          (matched_type0_Lx_adj c hm2 (by decide) (by decide))
          (matched_type1_Lx_adj c hm34' (by decide) (by decide))
          (matched_type0_Lx_adj c hm2 (by decide) (by decide))
          ((c.hcross 1 3).mpr (by decide)) ((c.hcross 4 3).mpr (by decide))
          ((c.hcross 1 0).mpr (by decide)) ((c.hcross 4 1).mpr (by decide))
          h1_fR1 h4_fR0 (val_orEnd_Ry_ne c hn5 (by decide)) (val_orEnd_Ry_ne c hn5 (by decide))
      · have hi2 : i2 = 1 := by have h' : i2 = (i2 + 1) - 1 := (by ring); rw [h', ← h]; decide
        rw [hi2] at hm2
        have hm12' : W.orEnd (c.Lx 1) = W.orEnd (c.Ry (1 + 1)) := by rwa [show (1 : ZMod 5) + 1 = 2 by decide]
        have h1ML : (1 : ZMod 5) ∈ ML c := (mem_ML c).mpr ⟨hLx_other 1 (by decide), 2, hm2⟩
        have hkv_Lx2 : kv W (c.Lx 2) = 1 := by
          unfold kv; rw [Finset.card_eq_one]; refine ⟨W.orEnd (c.Lx 2), ?_⟩
          ext w; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨u, _, rfl⟩, hval⟩
            rcases c.hcover u with ⟨i', rfl⟩ | ⟨j', rfl⟩
            · by_cases heq : i' = 2
              · subst heq; rfl
              · rw [val_orEnd_Lx_ne c hn5 heq] at hval; cases hval
            · rcases val_orEnd_Ry_Lx_idx c hval with h' | h'
              · rw [h', ← hm2] at hval; rw [val_orEnd_Lx_ne c hn5 (by decide)] at hval; cases hval
              · rw [show (2 : ZMod 5) + 1 = 3 by decide] at h'; rw [h'] at hval
                have hf := val_orEnd_Ry_Lx_of_prev_MR c hn5 (by rwa [show (3 : ZMod 5) - 1 = 2 by decide] : (3 : ZMod 5) - 1 ∈ MR c)
                rw [show (3 : ZMod 5) - 1 = 2 by decide] at hf; rw [hf] at hval; cases hval
          · rintro rfl; exact ⟨⟨c.Lx 2, hLx_other 2 (by decide), rfl⟩, W.hself_orEnd _⟩
        exact q7Dist1b W hex1 (c.Lx 3) (c.Lx 2) (c.Lx 1) (c.Lx 4) (c.Ry 3) (c.Ry 0) (c.Ry 1)
          (hLx_other 3 (by decide)) (hLx_other 2 (by decide)) (hLx_other 1 (by decide)) (hLx_other 4 (by decide))
          (kv_eq_one_of_ML c hn5 h3ML) hkv_Lx2 (kv_eq_one_of_ML c hn5 h1ML) hkv_Lx4
          (fun e => (by decide : (3 : ZMod 5) ≠ 2) (orEnd_Lx_inj c hn5 e))
          hR0 hR1 (fun e => (by decide : (0 : ZMod 5) ≠ 1) (orEnd_Ry_inj c hn5 e))
          ((c.hcross 3 0).mpr (by decide)) ((c.hcross 3 1).mpr (by decide))
          ((c.hcross 2 0).mpr (by decide)) ((c.hcross 2 1).mpr (by decide))
          (matched_type1_Lx_adj c hm34' (by decide) (by decide))
          (matched_type1_Lx_adj c hm34' (by decide) (by decide))
          (matched_type1_Lx_adj c hm12' (by decide) (by decide))
          ((c.hcross 1 3).mpr (by decide)) ((c.hcross 4 3).mpr (by decide))
          ((c.hcross 1 0).mpr (by decide)) ((c.hcross 4 1).mpr (by decide))
          h1_fR1 h4_fR0 (val_orEnd_Ry_ne c hn5 (by decide)) (val_orEnd_Ry_ne c hn5 (by decide))

lemma contra_5_two_sided3 (W : SatWitness 5) (c : Ctx 5 W)
    (hIL : IL c = {0}) (hIR : IR c = {0, 1}) : False := by
  have hn5 : (5 : ℕ) ≤ 5 := le_rfl
  by_cases hm0 : W.orEnd (c.Lx 0) = W.orEnd (c.Ry 0)
  · exact contra_5_two_sided3_merged00 W c hIL hIR hm0
  · by_cases hm1 : W.orEnd (c.Lx 0) = W.orEnd (c.Ry 1)
    · obtain ⟨hIL', hIR'⟩ := reflect_two_sided3 c hIL hIR
      exact contra_5_two_sided3_merged00 W c.reflect hIL' hIR' (by simpa [Ctx.reflect] using hm1)
    · have hsurp := surplus_ineq c hn5
      rw [hIL, hIR, Finset.card_singleton, Finset.card_pair (by decide : (0 : ZMod 5) ≠ 1)] at hsurp
      have hb := two_sided3_unmerged_bound c hn5 hIL hIR hm0 hm1
      have hL0 : c.Lx 0 ∉ W.T := (mem_IL c).mp (by rw [hIL]; simp)
      have hR0 : c.Ry 0 ∉ W.T := (mem_IR c).mp (by rw [hIR]; simp)
      have hR1 : c.Ry 1 ∉ W.T := (mem_IR c).mp (by rw [hIR]; simp)
      have h0notML : (0 : ZMod 5) ∉ ML c := fun h => hL0 ((mem_ML c).mp h).1
      have hLx_other : ∀ i : ZMod 5, i ≠ 0 → c.Lx i ∈ W.T := by
        intro i hi; by_contra hn; have : i ∈ IL c := (mem_IL c).mpr hn; rw [hIL, Finset.mem_singleton] at this; exact hi this
      have hRy_other : ∀ j : ZMod 5, j ≠ 0 → j ≠ 1 → c.Ry j ∈ W.T := by
        intro j hj0 hj1; by_contra hn; have : j ∈ IR c := (mem_IR c).mpr hn; rw [hIR] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> contradiction
      by_cases hsub : ML c ⊆ {1, -1}
      · by_cases hex0 : W.extra = 0
        · have hne : (ML c).Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨a, ha⟩ := hne
          have hmem := hsub ha; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · obtain ⟨h1T, j1, hj1⟩ := (mem_ML c).mp ha
            have hm12 : W.orEnd (c.Lx 1) = W.orEnd (c.Ry (1 + 1)) := by
              rcases matched_idx c hj1 with h | h
              · exfalso; rw [h] at hj1; exact hR1 ((W.horEnd_eq_mem_T _ _ hj1).mp h1T)
              · rwa [h] at hj1
            apply saturationCut W (c.Lx 1) h1T {c.Lx 0, c.Ry 0}
            · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
            · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact matched_type1_Lx_adj c hm12 (by decide) (by decide)
              · exact (c.hcross 1 0).mpr (by decide)
            · intro u1 hu1 u2 hu2 heq; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
              rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
              · rfl
              · exact absurd heq hm0
              · exact absurd heq.symm hm0
              · rfl
            · rw [Finset.card_pair (c.hdisj 0 0), kv_eq_one_of_ML c hn5 ha, hex0]
            · intro _
              refine ⟨c.Ry 3, hRy_other 3 (by decide) (by decide), (c.hcross 1 3).mpr (by decide), ?_⟩
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact val_orEnd_adj W (c.Lx 0) (c.Ry 3) ((c.hcross 0 3).mpr (by decide))
              · exact val_orEnd_Ry_ne c hn5 (by decide)
          · have h4ML : (4 : ZMod 5) ∈ ML c := by rwa [show (-1 : ZMod 5) = 4 by decide] at ha
            obtain ⟨h4T, j4, hj4⟩ := (mem_ML c).mp h4ML
            have hm44 : W.orEnd (c.Lx 4) = W.orEnd (c.Ry 4) := by
              rcases matched_idx c hj4 with h | h
              · rwa [h] at hj4
              · exfalso; rw [show (4 : ZMod 5) + 1 = 0 by decide] at h; rw [h] at hj4
                exact hR0 ((W.horEnd_eq_mem_T _ _ hj4).mp h4T)
            apply saturationCut W (c.Lx 4) h4T {c.Lx 0, c.Ry 1}
            · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
            · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact matched_type0_Lx_adj c hm44 (by decide) (by decide)
              · exact (c.hcross 4 1).mpr (by decide)
            · intro u1 hu1 u2 hu2 heq; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
              rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
              · rfl
              · exact absurd heq hm1
              · exact absurd heq.symm hm1
              · rfl
            · rw [Finset.card_pair (c.hdisj 0 1), kv_eq_one_of_ML c hn5 h4ML, hex0]
            · intro _
              refine ⟨c.Ry 2, hRy_other 2 (by decide) (by decide), (c.hcross 4 2).mpr (by decide), ?_⟩
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact val_orEnd_adj W (c.Lx 0) (c.Ry 2) ((c.hcross 0 2).mpr (by decide))
              · exact val_orEnd_Ry_ne c hn5 (by decide)
        · have hex1 : W.extra = 1 := by omega
          have hML2 : (ML c).card = 2 := by omega
          have hML_eq : ML c = {1, 4} := Finset.eq_of_subset_of_card_le
            (fun x hx => by
              have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl
              · left; rfl
              · right; decide)
            (by rw [hML2]; decide)
          have h1ML : (1 : ZMod 5) ∈ ML c := by rw [hML_eq]; decide
          have h4ML : (4 : ZMod 5) ∈ ML c := by rw [hML_eq]; decide
          obtain ⟨_, j1, hj1⟩ := (mem_ML c).mp h1ML
          have hm12 : W.orEnd (c.Lx 1) = W.orEnd (c.Ry 2) := by
            rcases matched_idx c hj1 with h | h
            · exfalso; rw [h] at hj1; exact hR1 ((W.horEnd_eq_mem_T _ _ hj1).mp (hLx_other 1 (by decide)))
            · rw [show (1 : ZMod 5) + 1 = 2 by decide] at h; rwa [h] at hj1
          have hm12' : W.orEnd (c.Lx 1) = W.orEnd (c.Ry (1 + 1)) := by rwa [show (1 : ZMod 5) + 1 = 2 by decide]
          obtain ⟨_, j4, hj4⟩ := (mem_ML c).mp h4ML
          have hm44 : W.orEnd (c.Lx 4) = W.orEnd (c.Ry 4) := by
            rcases matched_idx c hj4 with h | h
            · rwa [h] at hj4
            · exfalso; rw [show (4 : ZMod 5) + 1 = 0 by decide] at h; rw [h] at hj4
              exact hR0 ((W.horEnd_eq_mem_T _ _ hj4).mp (hLx_other 4 (by decide)))
          have h2MR : (2 : ZMod 5) ∈ MR c := (mem_MR c).mpr ⟨hRy_other 2 (by decide) (by decide), 1, hm12⟩
          have hkv_Lx2 : kv W (c.Lx 2) = 1 := by
            unfold kv; rw [Finset.card_eq_one]; refine ⟨W.orEnd (c.Lx 2), ?_⟩
            ext w; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨u, _, rfl⟩, hval⟩
              rcases c.hcover u with ⟨i', rfl⟩ | ⟨j', rfl⟩
              · by_cases heq : i' = 2
                · subst heq; rfl
                · rw [val_orEnd_Lx_ne c hn5 heq] at hval; cases hval
              · rcases val_orEnd_Ry_Lx_idx c hval with h' | h'
                · rw [h', ← hm12] at hval; rw [val_orEnd_Lx_ne c hn5 (by decide)] at hval; cases hval
                · rw [show (2 : ZMod 5) + 1 = 3 by decide] at h'; rw [h'] at hval
                  have hf := val_orEnd_Ry_Lx_of_prev_MR c hn5 (by rwa [show (3 : ZMod 5) - 1 = 2 by decide] : (3 : ZMod 5) - 1 ∈ MR c)
                  rw [show (3 : ZMod 5) - 1 = 2 by decide] at hf; rw [hf] at hval; cases hval
            · rintro rfl; exact ⟨⟨c.Lx 2, hLx_other 2 (by decide), rfl⟩, W.hself_orEnd _⟩
          exact twoSharedExits_three_2I W hex1
            (hLx_other 1 (by decide)) (hLx_other 2 (by decide)) (hLx_other 4 (by decide))
            (kv_eq_one_of_ML c hn5 h1ML) hkv_Lx2 (kv_eq_one_of_ML c hn5 h4ML)
            (fun e => (by decide : (1 : ZMod 5) ≠ 2) (orEnd_Lx_inj c hn5 e))
            hR1 hL0 hR0
            (Ne.symm hm1) (fun e => (by decide : (1 : ZMod 5) ≠ 0) (orEnd_Ry_inj c hn5 e)) hm0
            (matched_type1_Lx_adj c hm12' (by decide) (by decide)) ((c.hcross 1 0).mpr (by decide)) ((c.hcross 1 3).mpr (by decide))
            ((c.hcross 2 1).mpr (by decide)) ((c.hcross 2 0).mpr (by decide)) ((c.hcross 2 4).mpr (by decide))
            ((c.hcross 4 1).mpr (by decide)) (matched_type0_Lx_adj c hm44 (by decide) (by decide)) ((c.hcross 4 2).mpr (by decide))
            (val_orEnd_adj W (c.Lx 0) (c.Ry 3) ((c.hcross 0 3).mpr (by decide))) (val_orEnd_Ry_ne c hn5 (by decide))
            (val_orEnd_Ry_ne c hn5 (by decide)) (val_orEnd_adj W (c.Lx 0) (c.Ry 4) ((c.hcross 0 4).mpr (by decide))) (val_orEnd_Ry_ne c hn5 (by decide))
            (val_orEnd_Ry_ne c hn5 (by decide)) (val_orEnd_adj W (c.Lx 0) (c.Ry 2) ((c.hcross 0 2).mpr (by decide))) (val_orEnd_Ry_ne c hn5 (by decide))
      · rw [Finset.not_subset] at hsub
        obtain ⟨a, ha, hnot⟩ := hsub
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact kill_two_sided3_unmerged_via_ML c hn5 hIL hIR hm0 hm1 (by omega) ha (fun e => h0notML (e ▸ ha)) hnot.1 hnot.2

lemma contra_eq5 (W : SatWitness 5) : False := by
  obtain ⟨c, hc⟩ := classify_I (by omega) W
  rcases hc with ⟨hIL, h0IR⟩ | ⟨hIL, hIR⟩ | ⟨hIL, hIR⟩
  · exact contra_5_one_sided W c hIL h0IR
  · exact contra_5_two_sided2 W c hIL hIR
  · exact contra_5_two_sided3 W c hIL hIR

end ContraEq5

end PEqualNP.Outside.L_meta_17168.Aux

open PEqualNP.Outside.L_meta_17168.Aux PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_17168 :
∀ n s : ℕ, 5 ≤ n → PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (v ≠ u ∧ v.val ≠ (u.val + 1) % n)) s → 3 * n + 1 ≤ s := by
  classical
  intro n s hn hrep
  by_contra hlt
  have hs : s ≤ 3 * n := by omega
  obtain ⟨C, hmono, hsz, hC⟩ := hrep
  let P : ℕ → Prop := fun k => ∃ C0 : Circuit, Monotone2 C0 ∧ C0.size = k ∧ Represents (BAdj n) C0
  have hex : ∃ k, P k := ⟨C.size, C, hmono, rfl, hC⟩
  let s0 := Nat.find hex
  have hs0_le : s0 ≤ 3 * n := le_trans (Nat.find_min' hex ⟨C, hmono, rfl, hC⟩) (le_trans hsz hs)
  obtain ⟨C0, hC0mono, hC0size, hC0rep⟩ := Nat.find_spec hex
  have hmin : ∀ C' : Circuit, Monotone2 C' → C'.size < s0 →
      (∀ x : Fin (n + n) → Bool, C'.eval (List.ofFn x) = C0.eval (List.ofFn x)) → False := by
    intro C' hm' hsz' heq'
    have hrep' : Represents (BAdj n) C' := by
      intro u v
      rw [← list_ofFn_pair_LR u v, heq', list_ofFn_pair_LR u v, hC0rep u v]
    exact Nat.find_min hex hsz' ⟨C', hm', rfl, hrep'⟩
  obtain ⟨W⟩ := buildSatWitness hn hs0_le C0 hC0size hC0mono hC0rep hmin
  by_cases hn5 : n = 5
  · subst hn5; exact contra_eq5 W
  · by_cases hn6 : n = 6
    · subst hn6; exact contra_eq6 W
    · have : NeZero n := ⟨by omega⟩
      exact contra_ge7 (by omega) W
