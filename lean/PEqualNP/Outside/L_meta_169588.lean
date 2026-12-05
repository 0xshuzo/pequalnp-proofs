import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169588.Simplifier

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def stepWires (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWires x := rfl

theorem foldl_length (gs : List Gate) (x : List Bool) :
    (gs.foldl stepWires x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, stepWires, List.length_append, List.length_cons, List.length_nil]
    omega

theorem foldl_getD_lt (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (gs.foldl stepWires x).getD i false = x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hi' : i < (stepWires x g).length := by simp [stepWires]; omega
    rw [ih (stepWires x g) hi']
    simp only [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem foldl_append (gs1 gs2 : List Gate) (x : List Bool) :
    (gs1 ++ gs2).foldl stepWires x = gs2.foldl stepWires (gs1.foldl stepWires x) :=
  List.foldl_append

theorem wires_getD_input (C : Circuit) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false :=
  foldl_getD_lt C.gates x i hi

theorem wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size :=
  foldl_length C.gates x

theorem wires_getD_ge (C : Circuit) (x : List Bool) (w : ℕ) (hw : x.length + C.size ≤ w) :
    (C.wires x).getD w false = false := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by rw [wires_length]; omega)]
  rfl

theorem wires_getD_gate (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun i => ((C.gates.take j).foldl stepWires x).getD i false) := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    have := List.take_append_drop j C.gates
    have hdrop : C.gates.drop j = C.gates[j] :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [← hdrop]; exact this.symm
  rw [wires_eq_foldl]
  conv_lhs => rw [hsplit]
  rw [foldl_append, List.foldl_cons]
  set wj := (C.gates.take j).foldl stepWires x
  have hlen : wj.length = x.length + j := by
    rw [foldl_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hlt : x.length + j < (stepWires wj C.gates[j]).length := by
    simp [stepWires, hlen]
  rw [foldl_getD_lt _ _ _ hlt]
  simp only [stepWires, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

theorem wires_getD_gate_full (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun i => if i < x.length + j then (C.wires x).getD i false else false) := by
  rw [wires_getD_gate C x j hj]
  congr 1
  apply List.map_congr_left
  intro i _
  set wj := (C.gates.take j).foldl stepWires x
  have hlen : wj.length = x.length + j := by
    rw [foldl_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  by_cases hi : i < x.length + j
  · simp only [hi, ite_true]
    have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
    rw [wires_eq_foldl]
    conv_rhs => rw [hsplit]
    rw [foldl_append]
    exact (foldl_getD_lt _ _ _ (by omega)).symm
  · simp only [hi, ite_false]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega)]
    rfl

theorem bool_le_all {l1 l2 : List Bool} (hlen : l1.length = l2.length)
    (hle : ∀ k (h1 : k < l1.length) (h2 : k < l2.length), l1[k] = true → l2[k] = true) :
    l1.all id = true → l2.all id = true := by
  intro h1
  rw [List.all_eq_true] at h1 ⊢
  intro b hb
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  have hk1 : k < l1.length := by omega
  have : l1[k] = true := h1 l1[k] (List.getElem_mem hk1)
  exact hle k hk1 hk this

theorem bool_le_any {l1 l2 : List Bool} (hlen : l1.length = l2.length)
    (hle : ∀ k (h1 : k < l1.length) (h2 : k < l2.length), l1[k] = true → l2[k] = true) :
    l1.any id = true → l2.any id = true := by
  intro h1
  rw [List.any_eq_true] at h1 ⊢
  obtain ⟨b, hb, hbt⟩ := h1
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  have hk2 : k < l2.length := by omega
  exact ⟨l2[k], List.getElem_mem hk2, hle k hk hk2 hbt⟩

theorem wires_mono_except (C : Circuit) (hM : Monotone2 C) (x y : List Bool)
    (hlen : x.length = y.length)
    (exc : ℕ → Prop)
    (hle_in : ∀ i < x.length, ¬ exc i → x.getD i false = true → y.getD i false = true)
    (hle_exc : ∀ j (hj : j < C.gates.length),
      (∃ i ∈ (C.gates[j]).inputs, exc i) →
      (C.wires x).getD (x.length + j) false = true → (C.wires y).getD (y.length + j) false = true) :
    ∀ w, ¬ exc w → (C.wires x).getD w false = true → (C.wires y).getD w false = true := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hne hw
    by_cases hlt : w < x.length
    · rw [wires_getD_input C x w hlt] at hw
      rw [wires_getD_input C y w (by omega)]
      exact hle_in w hlt hne hw
    · by_cases hge : x.length + C.size ≤ w
      · exfalso; rw [wires_getD_ge C x w hge] at hw; cases hw
      · have hj : w - x.length < C.gates.length := by simp [Circuit.size] at hge; omega
        have hw_eq : w = x.length + (w - x.length) := by omega
        have hw_eq_y : w = y.length + (w - x.length) := by omega
        by_cases hex : ∃ i ∈ (C.gates[w - x.length]).inputs, exc i
        · rw [hw_eq] at hw; rw [hw_eq_y]
          exact hle_exc (w - x.length) hj hex hw
        · rw [hw_eq] at hw
          rw [wires_getD_gate_full C x (w - x.length) hj] at hw
          rw [hw_eq_y, wires_getD_gate_full C y (w - x.length) hj]
          set g := C.gates[w - x.length]
          have hgM := hM g (List.getElem_mem hj)
          have hop : g.op = GateOp.and ∨ g.op = GateOp.or := by simpa using hgM.1
          have hstep : ∀ k (h1 : k < (g.inputs.map fun i => if i < x.length + (w - x.length) then (C.wires x).getD i false else false).length)
              (h2 : k < (g.inputs.map fun i => if i < y.length + (w - x.length) then (C.wires y).getD i false else false).length),
              (g.inputs.map fun i => if i < x.length + (w - x.length) then (C.wires x).getD i false else false)[k] = true →
              (g.inputs.map fun i => if i < y.length + (w - x.length) then (C.wires y).getD i false else false)[k] = true := by
            intro k h1 h2 hk
            have hk' : k < g.inputs.length := by simpa using h1
            simp only [List.getElem_map] at hk ⊢
            split at hk
            · rename_i hilt
              simp only [show g.inputs[k]'hk' < y.length + (w - x.length) by omega, ite_true]
              have hne_i : ¬ exc (g.inputs[k]'hk') := fun h => hex ⟨g.inputs[k]'hk', List.getElem_mem hk', h⟩
              exact ih (g.inputs[k]'hk') (by omega) hne_i hk
            · cases hk
          rcases hop with hand | hor
          · simp only [hand, GateOp.eval] at hw ⊢
            exact bool_le_all (by simp) hstep hw
          · simp only [hor, GateOp.eval] at hw ⊢
            exact bool_le_any (by simp) hstep hw

theorem wires_mono (C : Circuit) (hM : Monotone2 C) (x y : List Bool)
    (hlen : x.length = y.length)
    (hle : ∀ i < x.length, x.getD i false = true → y.getD i false = true) :
    ∀ w, (C.wires x).getD w false = true → (C.wires y).getD w false = true :=
  fun w => wires_mono_except C hM x y hlen (fun _ => False) (fun i hi _ => hle i hi) (fun _ _ ⟨_, _, h⟩ => h.elim) w id

def remapElim (N j dead : ℕ) (rep : Option ℕ) (w : ℕ) : ℕ :=
  if w < N + j then w
  else if w = N + j then rep.getD dead
  else w - 1

def elimGate (N : ℕ) (C : Circuit) (j : ℕ) (rep : Option ℕ) : Circuit :=
  let dead := N + C.size
  let f := remapElim N j dead rep
  let gs := C.gates.take j ++ (C.gates.drop (j + 1)).map (fun g => ⟨g.op, g.inputs.map f⟩)
  ⟨gs, f C.output⟩

theorem elimGate_size (N : ℕ) (C : Circuit) (j : ℕ) (hj : j < C.gates.length) (rep : Option ℕ) :
    (elimGate N C j rep).size = C.size - 1 := by
  simp [elimGate, Circuit.size, List.length_append, List.length_take, List.length_drop]
  omega

theorem elimGate_mono (N : ℕ) (C : Circuit) (hM : Monotone2 C) (j : ℕ) (rep : Option ℕ) :
    Monotone2 (elimGate N C j rep) := by
  intro g hg
  simp only [elimGate, List.mem_append, List.mem_map] at hg
  rcases hg with h1 | ⟨g0, hg0, rfl⟩
  · exact hM g (List.mem_of_mem_take h1)
  · have := hM g0 (List.mem_of_mem_drop hg0)
    exact ⟨this.1, by simp [this.2]⟩

theorem elimGate_wires (N : ℕ) (C : Circuit) (j : ℕ) (hj : j < C.gates.length)
    (rep : Option ℕ) (hrep : ∀ r, rep = some r → r < N + j)
    (x : List Bool) (hx : x.length = N)
    (hval : (C.wires x).getD (N + j) false =
      match rep with | none => false | some r => (C.wires x).getD r false) :
    ∀ w < N + C.size, w ≠ N + j →
      ((elimGate N C j rep).wires x).getD (if w < N + j then w else w - 1) false =
        (C.wires x).getD w false := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw hne
    set C' := elimGate N C j rep
    have hsz' : C'.size = C.size - 1 := elimGate_size N C j hj rep
    by_cases hltj : w < N + j
    · simp only [hltj, ite_true]
      have hlen_take : ((C.gates.take j).foldl stepWires x).length = N + j := by
        rw [foldl_length, hx, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
      have h1 : (C'.wires x).getD w false = ((C.gates.take j).foldl stepWires x).getD w false := by
        rw [wires_eq_foldl]
        change ((C.gates.take j ++ (C.gates.drop (j + 1)).map _).foldl stepWires x).getD w false = _
        rw [foldl_append]
        exact foldl_getD_lt _ _ _ (by omega)
      have h2 : (C.wires x).getD w false = ((C.gates.take j).foldl stepWires x).getD w false := by
        rw [wires_eq_foldl]
        conv_lhs => rw [← List.take_append_drop j C.gates]
        rw [foldl_append]
        exact foldl_getD_lt _ _ _ (by omega)
      rw [h1, h2]
    · simp only [hltj, ite_false]
      have hw_gt : N + j < w := by omega
      have hk : w - N < C.gates.length := by simp [Circuit.size] at hw; omega
      have hk' : w - 1 - N < C'.gates.length := by simp [Circuit.size] at hsz' ⊢; omega
      have heq1 : w - 1 = x.length + (w - 1 - N) := by omega
      have heq2 : w = x.length + (w - N) := by omega
      conv_lhs => rw [heq1]
      conv_rhs => rw [heq2]
      rw [wires_getD_gate_full C' x (w - 1 - N) hk', wires_getD_gate_full C x (w - N) hk]
      have hg' : C'.gates[w - 1 - N]'hk' =
          ⟨(C.gates[w - N]'hk).op, (C.gates[w - N]'hk).inputs.map (remapElim N j (N + C.size) rep)⟩ := by
        have hlt_take : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
        have hle : (C.gates.take j).length ≤ w - 1 - N := by omega
        simp only [C', elimGate, List.getElem_append_right hle, hlt_take, List.getElem_map, List.getElem_drop]
        congr 1
        · congr 1; congr 1; omega
        · congr 1; congr 1; congr 1; omega
      rw [hg']
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, remapElim]
      by_cases hi : i < N + (w - N)
      · simp only [hx, show i < N + (w - N) from hi, ite_true]
        by_cases h1 : i < N + j
        · simp only [h1, ite_true, show i < N + (w - 1 - N) by omega]
          have := ih i (by omega) (by omega) (by omega)
          simpa [h1] using this
        · by_cases h2 : i = N + j
          · subst h2
            simp only [h1, ite_false, ite_true]
            cases rep with
            | none =>
              simp only [Option.getD_none, show ¬ N + C.size < N + (w - 1 - N) by omega, ite_false]
              exact hval.symm
            | some r =>
              have hr : r < N + j := hrep r rfl
              simp only [Option.getD_some, show r < N + (w - 1 - N) by omega, ite_true]
              have hrw := ih r (by omega) (by omega) (by omega)
              simp only [hr, ite_true] at hrw
              rw [hrw]
              exact hval.symm
          · simp only [h1, h2, ite_false, show i - 1 < N + (w - 1 - N) by omega, ite_true]
            have := ih i (by omega) (by omega) h2
            simpa [h1] using this
      · simp only [hx, hi, ite_false]
        have h1 : ¬ i < N + j := by omega
        have h2 : i ≠ N + j := by omega
        simp only [h1, h2, ite_false, show ¬ i - 1 < N + (w - 1 - N) by omega, ite_false]

theorem elimGate_eval (N : ℕ) (C : Circuit) (j : ℕ) (hj : j < C.gates.length)
    (rep : Option ℕ) (hrep : ∀ r, rep = some r → r < N + j)
    (x : List Bool) (hx : x.length = N)
    (hval : (C.wires x).getD (N + j) false =
      match rep with | none => false | some r => (C.wires x).getD r false) :
    (elimGate N C j rep).eval x = C.eval x := by
  unfold Circuit.eval
  set C' := elimGate N C j rep
  have hsz' : C'.size = C.size - 1 := elimGate_size N C j hj rep
  change (C'.wires x).getD (remapElim N j (N + C.size) rep C.output) false = (C.wires x).getD C.output false
  unfold remapElim
  by_cases h1 : C.output < N + j
  · simp only [h1, ite_true]
    have := elimGate_wires N C j hj rep hrep x hx hval C.output (by simp [Circuit.size]; omega) (by omega)
    simpa [h1] using this
  · by_cases h2 : C.output = N + j
    · rw [h2]
      simp only [lt_irrefl, ite_false, ite_true]
      cases rep with
      | none =>
        simp only [Option.getD_none]
        rw [wires_getD_ge C' x (N + C.size) (by omega)]
        exact hval.symm
      | some r =>
        have hr : r < N + j := hrep r rfl
        simp only [Option.getD_some]
        have hrw := elimGate_wires N C j hj (some r) hrep x hx hval r (by simp [Circuit.size]; omega) (by omega)
        simp only [hr, ite_true] at hrw
        rw [hrw]
        exact hval.symm
    · simp only [h1, h2, ite_false]
      by_cases hlt : C.output < N + C.size
      · have := elimGate_wires N C j hj rep hrep x hx hval C.output hlt h2
        simpa [h1] using this
      · rw [wires_getD_ge C' x (C.output - 1) (by omega), wires_getD_ge C x C.output (by omega)]

inductive WVal where
  | vfalse
  | vtrue
  | vwire (w : ℕ)

inductive WStatus where
  | cfalse
  | ctrue
  | wref (w : ℕ)
  | kept (newWire : ℕ)

def WStatus.isKept : WStatus → Bool
  | .kept _ => true
  | _ => false

def resolveWire (N : ℕ) (Z : ℕ → Bool) (st : List WStatus) (i : ℕ) : WVal :=
  if i < N then
    if Z i then .vfalse else .vwire i
  else
    match st[i - N]? with
    | none => .vfalse
    | some .cfalse => .vfalse
    | some .ctrue => .vtrue
    | some (.wref w) => .vwire w
    | some (.kept nw) => .vwire nw

def evalWVal (nw : List Bool) : WVal → Bool
  | .vfalse => false
  | .vtrue => true
  | .vwire w => nw.getD w false

def simpStep (N : ℕ) (Z : ℕ → Bool) (acc : List WStatus × List Gate) (g : Gate) :
    List WStatus × List Gate :=
  let (st, keptGates) := acc
  match g.op with
  | GateOp.and =>
    match g.inputs with
    | [] => (st ++ [.ctrue], keptGates)
    | [a] =>
      match resolveWire N Z st a with
      | .vfalse => (st ++ [.cfalse], keptGates)
      | .vtrue => (st ++ [.ctrue], keptGates)
      | .vwire ra => (st ++ [.wref ra], keptGates)
    | [a, b] =>
      match resolveWire N Z st a, resolveWire N Z st b with
      | .vfalse, _ => (st ++ [.cfalse], keptGates)
      | _, .vfalse => (st ++ [.cfalse], keptGates)
      | .vtrue, .vtrue => (st ++ [.ctrue], keptGates)
      | .vtrue, .vwire rb => (st ++ [.wref rb], keptGates)
      | .vwire ra, .vtrue => (st ++ [.wref ra], keptGates)
      | .vwire ra, .vwire rb =>
        if ra = rb then (st ++ [.wref ra], keptGates)
        else (st ++ [.kept (N + keptGates.length)], keptGates ++ [⟨.and, [ra, rb]⟩])
    | _ => (st ++ [.cfalse], keptGates)
  | GateOp.or =>
    match g.inputs with
    | [] => (st ++ [.cfalse], keptGates)
    | [a] =>
      match resolveWire N Z st a with
      | .vfalse => (st ++ [.cfalse], keptGates)
      | .vtrue => (st ++ [.ctrue], keptGates)
      | .vwire ra => (st ++ [.wref ra], keptGates)
    | [a, b] =>
      match resolveWire N Z st a, resolveWire N Z st b with
      | .vtrue, _ => (st ++ [.ctrue], keptGates)
      | _, .vtrue => (st ++ [.ctrue], keptGates)
      | .vfalse, .vfalse => (st ++ [.cfalse], keptGates)
      | .vfalse, .vwire rb => (st ++ [.wref rb], keptGates)
      | .vwire ra, .vfalse => (st ++ [.wref ra], keptGates)
      | .vwire ra, .vwire rb =>
        if ra = rb then (st ++ [.wref ra], keptGates)
        else (st ++ [.kept (N + keptGates.length)], keptGates ++ [⟨.or, [ra, rb]⟩])
    | _ => (st ++ [.cfalse], keptGates)
  | _ => (st ++ [.cfalse], keptGates)

def simpRes (N : ℕ) (Z : ℕ → Bool) (C : Circuit) : List WStatus × List Gate :=
  C.gates.foldl (simpStep N Z) ([], [])

def simpCircuit (N : ℕ) (Z : ℕ → Bool) (C : Circuit) : Circuit :=
  let res := simpRes N Z C
  match resolveWire N Z res.1 C.output with
  | .vfalse => ⟨res.2, N + res.2.length + 1⟩
  | .vtrue => ⟨res.2 ++ [⟨.and, []⟩], N + res.2.length⟩
  | .vwire w => ⟨res.2, w⟩

def SimpShape (N : ℕ) (st : List WStatus) (kept : List Gate) : Prop :=
  (∀ g ∈ kept, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
  (∀ s ∈ st, match s with
    | .cfalse => True
    | .ctrue => True
    | .wref w => w < N + kept.length
    | .kept nw => nw < N + kept.length) ∧
  kept.length = st.countP WStatus.isKept

theorem resolveWire_lt (N : ℕ) (Z : ℕ → Bool) (st : List WStatus) (kept : List Gate)
    (hS : SimpShape N st kept) (i w : ℕ) (h : resolveWire N Z st i = .vwire w) :
    w < N + kept.length := by
  unfold resolveWire at h
  split at h
  · split at h
    · cases h
    · cases h; omega
  · cases hget : st[i - N]? with
    | none => rw [hget] at h; cases h
    | some s =>
      rw [hget] at h
      have hs := hS.2.1 s (List.mem_of_getElem? hget)
      cases s with
      | cfalse => cases h
      | ctrue => cases h
      | wref u => cases h; exact hs
      | kept nw => cases h; exact hs

theorem simpStep_shape (N : ℕ) (Z : ℕ → Bool) (st : List WStatus) (kept : List Gate)
    (hS : SimpShape N st kept) (g : Gate) :
    SimpShape N (simpStep N Z (st, kept) g).1 (simpStep N Z (st, kept) g).2 := by
  have hpush_del : ∀ s : WStatus, s.isKept = false →
      (match s with | .cfalse => True | .ctrue => True | .wref w => w < N + kept.length | .kept nw => nw < N + kept.length) →
      SimpShape N (st ++ [s]) kept := by
    intro s hsk hsb
    refine ⟨hS.1, ?_, ?_⟩
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hS.2.1 x hx
      · exact hsb
    · rw [List.countP_append, List.countP_singleton, hsk]; simp [hS.2.2]
  have hpush_keep : ∀ (op : GateOp) (ra rb : ℕ), (op = .and ∨ op = .or) →
      SimpShape N (st ++ [.kept (N + kept.length)]) (kept ++ [⟨op, [ra, rb]⟩]) := by
    intro op ra rb hop
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hS.1 x hx
      · exact ⟨hop, rfl⟩
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · have h := hS.2.1 x hx
        cases x <;> simp_all <;> omega
      · simp
    · rw [List.length_append, List.length_singleton, List.countP_append, List.countP_singleton]
      simp [WStatus.isKept, hS.2.2]
  unfold simpStep
  cases g.op with
  | and =>
    cases g.inputs with
    | nil => exact hpush_del .ctrue rfl trivial
    | cons a t =>
      cases t with
      | nil =>
        cases hr : resolveWire N Z st a with
        | vfalse => simp only [hr]; exact hpush_del .cfalse rfl trivial
        | vtrue => simp only [hr]; exact hpush_del .ctrue rfl trivial
        | vwire ra => simp only [hr]; exact hpush_del (.wref ra) rfl (resolveWire_lt N Z st kept hS a ra hr)
      | cons b t2 =>
        cases t2 with
        | nil =>
          cases hra : resolveWire N Z st a <;> cases hrb : resolveWire N Z st b <;> simp only [hra, hrb]
          · exact hpush_del .cfalse rfl trivial
          · exact hpush_del .cfalse rfl trivial
          · exact hpush_del .cfalse rfl trivial
          · exact hpush_del .cfalse rfl trivial
          · exact hpush_del .ctrue rfl trivial
          · exact hpush_del (.wref _) rfl (resolveWire_lt N Z st kept hS b _ hrb)
          · exact hpush_del .cfalse rfl trivial
          · exact hpush_del (.wref _) rfl (resolveWire_lt N Z st kept hS a _ hra)
          · split
            · exact hpush_del (.wref _) rfl (resolveWire_lt N Z st kept hS a _ hra)
            · exact hpush_keep .and _ _ (Or.inl rfl)
        | cons _ _ => exact hpush_del .cfalse rfl trivial
  | or =>
    cases g.inputs with
    | nil => exact hpush_del .cfalse rfl trivial
    | cons a t =>
      cases t with
      | nil =>
        cases hr : resolveWire N Z st a with
        | vfalse => simp only [hr]; exact hpush_del .cfalse rfl trivial
        | vtrue => simp only [hr]; exact hpush_del .ctrue rfl trivial
        | vwire ra => simp only [hr]; exact hpush_del (.wref ra) rfl (resolveWire_lt N Z st kept hS a ra hr)
      | cons b t2 =>
        cases t2 with
        | nil =>
          cases hra : resolveWire N Z st a <;> cases hrb : resolveWire N Z st b <;> simp only [hra, hrb]
          · exact hpush_del .cfalse rfl trivial
          · exact hpush_del .ctrue rfl trivial
          · exact hpush_del (.wref _) rfl (resolveWire_lt N Z st kept hS b _ hrb)
          · exact hpush_del .ctrue rfl trivial
          · exact hpush_del .ctrue rfl trivial
          · exact hpush_del .ctrue rfl trivial
          · exact hpush_del (.wref _) rfl (resolveWire_lt N Z st kept hS a _ hra)
          · exact hpush_del .ctrue rfl trivial
          · split
            · exact hpush_del (.wref _) rfl (resolveWire_lt N Z st kept hS a _ hra)
            · exact hpush_keep .or _ _ (Or.inr rfl)
        | cons _ _ => exact hpush_del .cfalse rfl trivial
  | not => exact hpush_del .cfalse rfl trivial
  | mod _ => exact hpush_del .cfalse rfl trivial
  | maj => exact hpush_del .cfalse rfl trivial

def SimpEval (N : ℕ) (Z : ℕ → Bool) (x : List Bool) (ow : List Bool) (st : List WStatus) (kept : List Gate) : Prop :=
  ow.length = N + st.length ∧
  ∀ i, evalWVal (kept.foldl stepWires x) (resolveWire N Z st i) = ow.getD i false

theorem resolveWire_append_lt (N : ℕ) (Z : ℕ → Bool) (st : List WStatus) (s : WStatus) (i : ℕ)
    (hi : i < N + st.length) :
    resolveWire N Z (st ++ [s]) i = resolveWire N Z st i := by
  unfold resolveWire
  split
  · rfl
  · rw [List.getElem?_append_left (by omega)]

theorem resolveWire_append_eq (N : ℕ) (Z : ℕ → Bool) (st : List WStatus) (s : WStatus) :
    resolveWire N Z (st ++ [s]) (N + st.length) =
      match s with
      | .cfalse => .vfalse
      | .ctrue => .vtrue
      | .wref w => .vwire w
      | .kept nw => .vwire nw := by
  unfold resolveWire
  simp only [show ¬ N + st.length < N by omega, ite_false, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  cases s <;> rfl

theorem resolveWire_ge (N : ℕ) (Z : ℕ → Bool) (st : List WStatus) (i : ℕ) (hi : N + st.length ≤ i) :
    resolveWire N Z st i = .vfalse := by
  unfold resolveWire
  simp only [show ¬ i < N by omega, ite_false]
  rw [List.getElem?_eq_none (by omega)]

theorem simpStep_eval (N : ℕ) (Z : ℕ → Bool) (x : List Bool) (hx : x.length = N)
    (ow : List Bool) (st : List WStatus) (kept : List Gate)
    (hS : SimpShape N st kept) (hE : SimpEval N Z x ow st kept)
    (g : Gate) (hgM : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    SimpEval N Z x (stepWires ow g) (simpStep N Z (st, kept) g).1 (simpStep N Z (st, kept) g).2 := by
  set nw := kept.foldl stepWires x
  have hnw_len : nw.length = N + kept.length := by rw [foldl_length, hx]
  have hstep_del : ∀ s : WStatus,
      evalWVal nw (match s with | .cfalse => .vfalse | .ctrue => .vtrue | .wref w => .vwire w | .kept w => .vwire w) =
        g.op.eval (g.inputs.map fun i => ow.getD i false) →
      SimpEval N Z x (stepWires ow g) (st ++ [s]) kept := by
    intro s hs
    refine ⟨by simp [stepWires, hE.1]; omega, fun i => ?_⟩
    by_cases hi : i < N + st.length
    · rw [resolveWire_append_lt N Z st s i hi, hE.2 i]
      simp only [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hE.1]; omega)]
    · by_cases heq : i = N + st.length
      · rw [heq, resolveWire_append_eq N Z st s, hs]
        simp only [stepWires, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (Nat.le_of_eq hE.1), hE.1, Nat.sub_self]; rfl
      · rw [resolveWire_ge N Z (st ++ [s]) i (by simp; omega)]
        simp only [evalWVal, stepWires, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp [hE.1]; omega)]; rfl
  have hstep_keep : ∀ (op : GateOp) (ra rb : ℕ),
      op.eval [nw.getD ra false, nw.getD rb false] = g.op.eval (g.inputs.map fun i => ow.getD i false) →
      SimpEval N Z x (stepWires ow g) (st ++ [.kept (N + kept.length)]) (kept ++ [({ op := op, inputs := [ra, rb] } : Gate)]) := by
    intro op ra rb hop
    have hfold : (kept ++ [({ op := op, inputs := [ra, rb] } : Gate)]).foldl stepWires x = stepWires nw ⟨op, [ra, rb]⟩ := by
      rw [foldl_append]; rfl
    refine ⟨by simp [stepWires, hE.1]; omega, fun i => ?_⟩
    rw [hfold]
    by_cases hi : i < N + st.length
    · rw [resolveWire_append_lt N Z st _ i hi]
      have hprev := hE.2 i
      have hpres : evalWVal (stepWires nw ⟨op, [ra, rb]⟩) (resolveWire N Z st i) = evalWVal nw (resolveWire N Z st i) := by
        cases hrv : resolveWire N Z st i with
        | vfalse => rfl
        | vtrue => rfl
        | vwire w =>
          have hw := resolveWire_lt N Z st kept hS i w hrv
          simp only [evalWVal, stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hnw_len]; omega)]
      rw [hpres, hprev]
      simp only [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hE.1]; omega)]
    · by_cases heq : i = N + st.length
      · rw [heq, resolveWire_append_eq N Z st _]
        simp only [evalWVal, stepWires, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (Nat.le_of_eq hnw_len), hnw_len, Nat.sub_self]
        rw [List.getElem?_append_right (Nat.le_of_eq hE.1), hE.1, Nat.sub_self]
        simpa [List.map, List.getD_eq_getElem?_getD] using hop
      · rw [resolveWire_ge N Z (st ++ [_]) i (by simp; omega)]
        simp only [evalWVal, stepWires, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp [hE.1]; omega)]; rfl
  have hop : g.op = .and ∨ g.op = .or := by simpa using hgM.1
  have hlen := hgM.2
  unfold simpStep
  rcases hop with hand | hor
  · rw [hand]
    cases hgi : g.inputs with
    | nil => apply hstep_del .ctrue; simp only [hand, hgi, List.map_nil, GateOp.eval, evalWVal, List.all_nil]
    | cons a t =>
      cases ht : t with
      | nil =>
        have ha : ow.getD a false = evalWVal nw (resolveWire N Z st a) := (hE.2 a).symm
        cases hra : resolveWire N Z st a <;> simp only [hra, evalWVal] at ha ⊢
        · apply hstep_del .cfalse; simp only [hand, hgi, ht, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, List.all_cons, List.all_nil, id_eq, Bool.and_true]
        · apply hstep_del .ctrue; simp only [hand, hgi, ht, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, List.all_cons, List.all_nil, id_eq, Bool.and_true]
        · apply hstep_del (.wref _); simp only [hand, hgi, ht, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, List.all_cons, List.all_nil, id_eq, Bool.and_true]
      | cons b t2 =>
        cases ht2 : t2 with
        | nil =>
          have ha : ow.getD a false = evalWVal nw (resolveWire N Z st a) := (hE.2 a).symm
          have hb : ow.getD b false = evalWVal nw (resolveWire N Z st b) := (hE.2 b).symm
          cases hra : resolveWire N Z st a <;> cases hrb : resolveWire N Z st b <;> simp only [hra, hrb, evalWVal] at ha hb ⊢
          · apply hstep_del .cfalse; simp only [hand, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, hb, List.all_cons, List.all_nil, id_eq, Bool.false_and]
          · apply hstep_del .cfalse; simp only [hand, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, hb, List.all_cons, List.all_nil, id_eq, Bool.false_and]
          · apply hstep_del .cfalse; simp only [hand, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, hb, List.all_cons, List.all_nil, id_eq, Bool.false_and]
          · apply hstep_del .cfalse; simp only [hand, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, hb, List.all_cons, List.all_nil, id_eq, Bool.false_and, Bool.true_and]
          · apply hstep_del .ctrue; simp only [hand, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, hb, List.all_cons, List.all_nil, id_eq, Bool.and_true]
          · apply hstep_del (.wref _); simp only [hand, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, hb, List.all_cons, List.all_nil, id_eq, Bool.true_and, Bool.and_true]
          · apply hstep_del .cfalse; simp only [hand, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, hb, List.all_cons, List.all_nil, id_eq, Bool.and_false, Bool.false_and]
          · apply hstep_del (.wref _); simp only [hand, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, hb, List.all_cons, List.all_nil, id_eq, Bool.and_true]
          · split
            · rename_i heq; subst heq
              apply hstep_del (.wref _); simp only [hand, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, hb, List.all_cons, List.all_nil, id_eq, Bool.and_true, Bool.and_self]
            · apply hstep_keep .and; simp only [hand, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, ha, hb]
        | cons _ _ => simp [hgi, ht, ht2] at hlen
  · rw [hor]
    cases hgi : g.inputs with
    | nil => apply hstep_del .cfalse; simp only [hor, hgi, List.map_nil, GateOp.eval, evalWVal, List.any_nil]
    | cons a t =>
      cases ht : t with
      | nil =>
        have ha : ow.getD a false = evalWVal nw (resolveWire N Z st a) := (hE.2 a).symm
        cases hra : resolveWire N Z st a <;> simp only [hra, evalWVal] at ha ⊢
        · apply hstep_del .cfalse; simp only [hor, hgi, ht, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, List.any_cons, List.any_nil, id_eq, Bool.or_false]
        · apply hstep_del .ctrue; simp only [hor, hgi, ht, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, List.any_cons, List.any_nil, id_eq, Bool.or_false]
        · apply hstep_del (.wref _); simp only [hor, hgi, ht, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, List.any_cons, List.any_nil, id_eq, Bool.or_false]
      | cons b t2 =>
        cases ht2 : t2 with
        | nil =>
          have ha : ow.getD a false = evalWVal nw (resolveWire N Z st a) := (hE.2 a).symm
          have hb : ow.getD b false = evalWVal nw (resolveWire N Z st b) := (hE.2 b).symm
          cases hra : resolveWire N Z st a <;> cases hrb : resolveWire N Z st b <;> simp only [hra, hrb, evalWVal] at ha hb ⊢
          · apply hstep_del .cfalse; simp only [hor, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, hb, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          · apply hstep_del .ctrue; simp only [hor, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, hb, List.any_cons, List.any_nil, id_eq, Bool.false_or, Bool.true_or]
          · apply hstep_del (.wref _); simp only [hor, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, hb, List.any_cons, List.any_nil, id_eq, Bool.false_or, Bool.or_false]
          · apply hstep_del .ctrue; simp only [hor, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, hb, List.any_cons, List.any_nil, id_eq, Bool.true_or]
          · apply hstep_del .ctrue; simp only [hor, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, hb, List.any_cons, List.any_nil, id_eq, Bool.true_or]
          · apply hstep_del .ctrue; simp only [hor, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, hb, List.any_cons, List.any_nil, id_eq, Bool.true_or]
          · apply hstep_del (.wref _); simp only [hor, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, hb, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          · apply hstep_del .ctrue; simp only [hor, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, hb, List.any_cons, List.any_nil, id_eq, Bool.or_true, Bool.true_or]
          · split
            · rename_i heq; subst heq
              apply hstep_del (.wref _); simp only [hor, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, evalWVal, ha, hb, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.or_self]
            · apply hstep_keep .or; simp only [hor, hgi, ht, ht2, List.map_cons, List.map_nil, GateOp.eval, ha, hb]
        | cons _ _ => simp [hgi, ht, ht2] at hlen

theorem simpRes_props (N : ℕ) (Z : ℕ → Bool) (C : Circuit) (hM : Monotone2 C) :
    (simpRes N Z C).1.length = C.size ∧
    SimpShape N (simpRes N Z C).1 (simpRes N Z C).2 ∧
    ∀ (x : List Bool), x.length = N → (∀ i < N, Z i = true → x.getD i false = false) →
      SimpEval N Z x (C.wires x) (simpRes N Z C).1 (simpRes N Z C).2 := by
  have hgen : ∀ (gs : List Gate), (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      ∀ (st : List WStatus) (kept : List Gate), SimpShape N st kept →
      let res := gs.foldl (simpStep N Z) (st, kept)
      res.1.length = st.length + gs.length ∧
      SimpShape N res.1 res.2 ∧
      ∀ (x ow : List Bool), x.length = N → SimpEval N Z x ow st kept →
        SimpEval N Z x (gs.foldl stepWires ow) res.1 res.2 := by
    intro gs
    induction gs with
    | nil =>
      intro _ st kept hS
      exact ⟨by simp, hS, fun _ _ _ hE => hE⟩
    | cons g gs ih =>
      intro hMg st kept hS
      have hgM := hMg g (List.mem_cons_self ..)
      have hS1 := simpStep_shape N Z st kept hS g
      have hlen1 : (simpStep N Z (st, kept) g).1.length = st.length + 1 := by
        unfold simpStep; dsimp only
        rcases (show g.op = .and ∨ g.op = .or by simpa using hgM.1) with h | h <;> rw [h]
        · cases g.inputs with
          | nil => simp
          | cons a t =>
            cases t with
            | nil => cases ha : resolveWire N Z st a <;> simp [ha]
            | cons b t2 =>
              cases t2 with
              | nil => cases ha : resolveWire N Z st a <;> cases hb : resolveWire N Z st b <;> simp only [ha, hb] <;> (try split) <;> simp
              | cons _ _ => simp
        · cases g.inputs with
          | nil => simp
          | cons a t =>
            cases t with
            | nil => cases ha : resolveWire N Z st a <;> simp [ha]
            | cons b t2 =>
              cases t2 with
              | nil => cases ha : resolveWire N Z st a <;> cases hb : resolveWire N Z st b <;> simp only [ha, hb] <;> (try split) <;> simp
              | cons _ _ => simp
      have hrec := ih (fun g' hg' => hMg g' (List.mem_cons_of_mem _ hg')) _ _ hS1
      refine ⟨by simp [List.foldl_cons, hrec.1, hlen1]; omega, hrec.2.1, ?_⟩
      intro x ow hx hE
      exact hrec.2.2 x (stepWires ow g) hx (simpStep_eval N Z x hx ow st kept hS hE g hgM)
  have hS0 : SimpShape N [] [] := ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), rfl⟩
  have h := hgen C.gates hM [] [] hS0
  refine ⟨by simpa [simpRes, Circuit.size] using h.1, h.2.1, fun x hx hZ => ?_⟩
  apply h.2.2 x x hx
  refine ⟨by simpa using hx, fun i => ?_⟩
  unfold resolveWire
  by_cases hi : i < N
  · simp only [hi, ite_true]
    by_cases hzi : Z i = true
    · simp only [hzi, ite_true, evalWVal]
      exact (hZ i hi hzi).symm
    · simp only [hzi, Bool.false_eq_true, ite_false, evalWVal, List.foldl_nil]
  · simp only [hi, ite_false, List.getElem?_nil, evalWVal, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega)]; rfl

theorem simpCircuit_mono (N : ℕ) (Z : ℕ → Bool) (C : Circuit) (hM : Monotone2 C) :
    Monotone2 (simpCircuit N Z C) := by
  have hS := (simpRes_props N Z C hM).2.1
  unfold simpCircuit
  dsimp only
  cases resolveWire N Z (simpRes N Z C).1 C.output with
  | vfalse =>
    intro g hg; have := hS.1 g hg; exact ⟨by simpa using this.1, by omega⟩
  | vtrue =>
    intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · have := hS.1 g hg; exact ⟨by simpa using this.1, by omega⟩
    · exact ⟨by simp, by simp⟩
  | vwire w =>
    intro g hg; have := hS.1 g hg; exact ⟨by simpa using this.1, by omega⟩

theorem simpCircuit_eval (N : ℕ) (Z : ℕ → Bool) (C : Circuit) (hM : Monotone2 C)
    (x : List Bool) (hx : x.length = N) (hZ : ∀ i < N, Z i = true → x.getD i false = false) :
    (simpCircuit N Z C).eval x = C.eval x := by
  have hE := (simpRes_props N Z C hM).2.2 x hx hZ
  have hout := hE.2 C.output
  unfold simpCircuit Circuit.eval
  dsimp only
  cases hrv : resolveWire N Z (simpRes N Z C).1 C.output with
  | vfalse =>
    rw [hrv] at hout
    rw [wires_getD_ge ⟨(simpRes N Z C).2, N + (simpRes N Z C).2.length + 1⟩ x _ (by simp [Circuit.size, hx])]
    exact hout
  | vtrue =>
    rw [hrv] at hout
    set ks := (simpRes N Z C).2
    have hlen : (ks.foldl stepWires x).length = N + ks.length := by rw [foldl_length, hx]
    rw [wires_eq_foldl]
    change ((ks ++ [({ op := .and, inputs := [] } : Gate)]).foldl stepWires x).getD (N + ks.length) false = _
    rw [foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, stepWires, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    simpa [evalWVal, GateOp.eval] using hout
  | vwire w =>
    rw [hrv] at hout
    exact hout

end PEqualNP.Outside.L_meta_169588.Simplifier

namespace PEqualNP.Outside.L_meta_169588.Basis18.Pad36319
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def W (gs : List Gate) (x : List Bool) : List Bool := gs.foldl stp x

def Good (g : Gate) : Prop := (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = stp (W gs x) g := by simp [W]

theorem W_len (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_snoc, stp]; simp [ih]; omega

theorem getD_lt (l : List Bool) (b : Bool) (i : ℕ) (h : i < l.length) :
    (l ++ [b]).getD i false = l.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_len (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_big (l : List Bool) (i : ℕ) (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

def lf (i : ℕ) : ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416].getD i 0

def X (p : ℕ) : List Bool :=
  oneEach (⟨p / 5 % 5, by omega⟩ : Fin 5) (⟨p % 5, by omega⟩ : Fin 5)

theorem X_len (p : ℕ) : (X p).length = 10 := by simp [X, oneEach]

theorem lf_X : ∀ i < 10, ∀ p < 25, (lf i).testBit p = (X p).getD i false := by decide +kernel

def ev (gs : List Gate) (g : Gate) (x : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => (W gs x).getD i false)

def Irr (gs : List Gate) : Prop := ∀ pre g post, gs = pre ++ g :: post →
  (∀ a < 10 + pre.length, ¬ ∀ p < 25, ev pre g (X p) = (W pre (X p)).getD a false) ∧
  ¬ ∀ p < 25, ev pre g (X p) = false

theorem Irr_prefix (gs : List Gate) (g : Gate) (h : Irr (gs ++ [g])) : Irr gs := by
  intro pre g' post e
  exact h pre g' (post ++ [g]) (by rw [e]; simp)

def rho (k a i : ℕ) : ℕ := if i < k then i else if i = k then a else i - 1

def ren (k a : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (rho k a)⟩

theorem ren_wires (pre : List Gate) (g : Gate) (x : List Bool) (hx : x.length = 10) (a L : ℕ)
    (ha : (a < 10 + pre.length ∧ ev pre g x = (W pre x).getD a false) ∨
      (a = 10 + pre.length + L ∧ ev pre g x = false)) (post : List Gate) : post.length ≤ L →
    ∀ i, (W (pre ++ post.map (ren (10 + pre.length) a)) x).getD (rho (10 + pre.length) a i) false =
      (W (pre ++ g :: post) x).getD i false := by
  set k := 10 + pre.length with hk
  induction post using List.reverseRecOn with
  | nil =>
    intro _ i
    have h1 : W (pre ++ [g]) x = W pre x ++ [ev pre g x] := by rw [W_snoc]; rfl
    have hl : (W pre x).length = k := by rw [W_len, hx]
    simp only [List.map_nil, List.append_nil]
    rw [h1]
    rcases lt_trichotomy i k with h | h | h
    · rw [rho, ite_eq_left h, getD_lt _ _ _ (by omega)]
    · rw [rho, ite_eq_right (by omega), ite_eq_left h]
      have h2 := getD_len (W pre x) (ev pre g x)
      rw [hl] at h2
      rw [h, h2]
      rcases ha with ⟨_, h3⟩ | ⟨h3, h4⟩
      · exact h3.symm
      · rw [h4, getD_big _ _ (by omega)]
    · rw [rho, ite_eq_right (by omega), ite_eq_right (by omega), getD_big _ _ (by omega),
        getD_big _ _ (by simp; omega)]
  | append_singleton post h ih =>
    intro hL i
    simp only [List.length_append, List.length_singleton] at hL
    have IH := ih (by omega)
    set w0 := W (pre ++ g :: post) x with hw0
    set w1 := W (pre ++ post.map (ren k a)) x with hw1
    have l0 : w0.length = k + 1 + post.length := by rw [hw0, W_len, hx]; simp; omega
    have l1 : w1.length = k + post.length := by rw [hw1, W_len, hx]; simp; omega
    have e0 : W (pre ++ g :: (post ++ [h])) x = w0 ++ [ev (pre ++ g :: post) h x] := by
      rw [show pre ++ g :: (post ++ [h]) = (pre ++ g :: post) ++ [h] by simp, W_snoc]; rfl
    have e1 : W (pre ++ (post ++ [h]).map (ren k a)) x =
        w1 ++ [ev (pre ++ post.map (ren k a)) (ren k a h) x] := by
      rw [show pre ++ (post ++ [h]).map (ren k a) =
        (pre ++ post.map (ren k a)) ++ [ren k a h] by simp, W_snoc]; rfl
    have ee : ev (pre ++ post.map (ren k a)) (ren k a h) x = ev (pre ++ g :: post) h x := by
      unfold ev ren
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      exact IH j
    rw [e0, e1, ee]
    rcases lt_trichotomy i w0.length with hi | hi | hi
    · rw [getD_lt _ _ _ hi, ← IH i]
      rcases lt_trichotomy i k with h' | h' | h'
      · rw [rho, ite_eq_left h', getD_lt _ _ _ (by omega)]
      · rw [rho, ite_eq_right (by omega), ite_eq_left h']
        rcases ha with ⟨h3, _⟩ | ⟨h3, _⟩
        · rw [getD_lt _ _ _ (by omega)]
        · rw [getD_big _ _ (by simp; omega), getD_big _ _ (by omega)]
      · rw [rho, ite_eq_right (by omega), ite_eq_right (by omega), getD_lt _ _ _ (by omega)]
    · have h2 := getD_len w0 (ev (pre ++ g :: post) h x)
      rw [hi, h2, rho, ite_eq_right (by omega), ite_eq_right (by omega)]
      have h3 := getD_len w1 (ev (pre ++ g :: post) h x)
      rw [show w0.length - 1 = w1.length by omega, h3]
    · rw [rho, ite_eq_right (by omega), ite_eq_right (by omega), getD_big _ _ (by simp; omega),
        getD_big _ _ (by simp; omega)]

theorem min_circ (A : Fin 5 → Fin 5 → Bool) (s : ℕ) (h : RepSizeAtMost A s) :
    ∃ C : Circuit, (∀ g ∈ C.gates, Good g) ∧ C.gates.length ≤ s ∧ Represents A C ∧ Irr C.gates := by
  classical
  have hex : ∃ t, ∃ C : Circuit, (∀ g ∈ C.gates, Good g) ∧ C.gates.length = t ∧ Represents A C := by
    obtain ⟨C, hC, _, hr⟩ := h
    exact ⟨_, C, fun g hg => by simpa [Good] using hC g hg, rfl, hr⟩
  obtain ⟨C, hC, hlen, hrep⟩ := Nat.find_spec hex
  have hle : C.gates.length ≤ s := by
    obtain ⟨C', hC', hs, hr⟩ := h
    rw [hlen]
    exact (Nat.find_min' hex ⟨C', fun g hg => by simpa [Good] using hC' g hg, rfl, hr⟩).trans hs
  refine ⟨C, hC, hle, hrep, ?_⟩

  have key : ∀ pre g post, C.gates = pre ++ g :: post → ∀ a,
      (∀ p < 25, (a < 10 + pre.length ∧ ev pre g (X p) = (W pre (X p)).getD a false) ∨
        (a = 10 + pre.length + post.length ∧ ev pre g (X p) = false)) → False := by
    intro pre g post e a ha
    have hnew : ∃ C' : Circuit, (∀ g ∈ C'.gates, Good g) ∧
        C'.gates.length = C.gates.length - 1 ∧ Represents A C' := by
      refine ⟨⟨pre ++ post.map (ren (10 + pre.length) a), rho (10 + pre.length) a C.output⟩,
        ?_, ?_, ?_⟩
      · intro g' hg'
        rcases List.mem_append.mp hg' with h1 | h1
        · exact hC g' (by rw [e]; simp [h1])
        · obtain ⟨h2, h3, rfl⟩ := List.mem_map.mp h1
          have := hC h2 (by rw [e]; simp [h3])
          exact ⟨this.1, by simpa [ren] using this.2⟩
      · rw [e]; simp
      · intro u v
        have hp : 5 * (u : ℕ) + v < 25 := by omega
        have hX : X (5 * (u : ℕ) + v) = oneEach u v := by
          unfold X
          congr 1 <;> apply Fin.ext <;> simp <;> omega
        have h1 := ren_wires pre g (X (5 * (u : ℕ) + v)) (X_len _) a post.length (ha _ hp) post
          le_rfl C.output
        rw [← e, hX] at h1
        exact h1.trans (hrep u v)
    have := Nat.find_min' hex hnew
    have hpos : 0 < C.gates.length := by rw [e]; simp
    omega
  intro pre g post e
  refine ⟨fun a ha hall => key pre g post e a (fun p hp => Or.inl ⟨ha, hall p hp⟩),
    fun hall => key pre g post e _ (fun p hp => Or.inr ⟨rfl, hall p hp⟩)⟩

def MM : ℕ := 36319

def FULL : ℕ := 2 ^ 25 - 1

def RO (ng : Bool) (lv : ℕ → ℕ) (K S m : ℕ) : Prop :=
  ∀ Q : ℕ → ℕ → Prop, (∀ i < K, Q (2 ^ i) (lv i)) →
    (∀ A B a b, (∀ i, A.testBit i = true → B.testBit i = false) → Q A a → Q B b →
      Q (A ||| B) (a &&& b) ∧ Q (A ||| B) (a ||| b)) →
    (ng = true → ∀ A a, Q A a → Q A (FULL ^^^ a)) → Q S m

theorem RO_leaf (ng : Bool) (lv : ℕ → ℕ) (K i : ℕ) (h : i < K) : RO ng lv K (2 ^ i) (lv i) :=
  fun _ h1 _ _ => h1 i h

theorem RO_and {ng : Bool} {lv : ℕ → ℕ} {K A B a b : ℕ}
    (h : ∀ i, A.testBit i = true → B.testBit i = false)
    (ha : RO ng lv K A a) (hb : RO ng lv K B b) : RO ng lv K (A ||| B) (a &&& b) :=
  fun Q h1 h2 h3 => (h2 A B a b h (ha Q h1 h2 h3) (hb Q h1 h2 h3)).1

theorem RO_or {ng : Bool} {lv : ℕ → ℕ} {K A B a b : ℕ}
    (h : ∀ i, A.testBit i = true → B.testBit i = false)
    (ha : RO ng lv K A a) (hb : RO ng lv K B b) : RO ng lv K (A ||| B) (a ||| b) :=
  fun Q h1 h2 h3 => (h2 A B a b h (ha Q h1 h2 h3) (hb Q h1 h2 h3)).2

theorem RO_not {lv : ℕ → ℕ} {K A a : ℕ} (ha : RO true lv K A a) : RO true lv K A (FULL ^^^ a) :=
  fun Q h1 h2 h3 => h3 rfl A a (ha Q h1 h2 h3)

theorem RO_true {ng : Bool} {lv : ℕ → ℕ} {K A a : ℕ} (ha : RO ng lv K A a) : RO true lv K A a :=
  fun Q h1 h2 h3 => ha Q h1 h2 (fun _ => h3 rfl)

theorem FULL_bit (p : ℕ) (hp : p < 25) (m : ℕ) : (FULL ^^^ m).testBit p = !m.testBit p := by
  rw [Nat.testBit_xor]
  have : FULL.testBit p = true := by
    unfold FULL; rw [Nat.testBit_two_pow_sub_one]; simpa using hp
  rw [this]; simp

def ext (lv : ℕ → ℕ) (K z i : ℕ) : ℕ := if i < K then lv i else z

theorem RO_lift (ng : Bool) (lv : ℕ → ℕ) (K z S m : ℕ) (h : RO ng lv K S m) :
    RO ng (ext lv K z) (K + 2) S m := by
  intro Q h1 h2 h3
  refine h Q (fun i hi => ?_) h2 h3
  have := h1 i (by omega)
  simpa [ext, hi] using this

def Fam (ng : Bool) (lv : ℕ → ℕ) (K : ℕ) (D : ℕ → Prop) (I : Finset ℕ) (val : ℕ → ℕ → Bool) : Prop :=
  ∃ S m : ℕ → ℕ, (∀ w ∈ I, RO ng lv K (S w) (m w)) ∧
    (∀ w ∈ I, ∀ p < 25, (m w).testBit p = val w p) ∧
    (∀ w ∈ I, ∀ w' ∈ I, w ≠ w' → ∀ i, (S w).testBit i = true → (S w').testBit i = false) ∧
    (∀ i, (∃ w ∈ I, (S w).testBit i = true) ↔ D i)

def Sh (ng : Bool) : ℕ → (ℕ → ℕ) → ℕ → (ℕ → Prop) → Finset ℕ → (ℕ → ℕ → Bool) → Prop
  | 0, lv, K, D, I, val => Fam ng lv K D I val
  | j + 1, lv, K, D, I, val => ∃ Sc mc : ℕ, RO ng lv K Sc mc ∧ (∀ i, Sc.testBit i = true → D i) ∧
      Sh ng j (ext lv K mc) (K + 2) (fun i => (D i ∧ Sc.testBit i = false) ∨ i = K ∨ i = K + 1) I val

theorem Sh_map (ng : Bool) (I I' : Finset ℕ) (val val' : ℕ → ℕ → Bool)
    (h : ∀ lv K D, Fam ng lv K D I val → Fam ng lv K D I' val') :
    ∀ j lv K D, Sh ng j lv K D I val → Sh ng j lv K D I' val' := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih =>
    rintro lv K D ⟨Sc, mc, h1, h2, h3⟩
    exact ⟨Sc, mc, h1, h2, ih _ _ _ h3⟩

theorem Fam_true (ng : Bool) (lv : ℕ → ℕ) (K : ℕ) (D : ℕ → Prop) (I : Finset ℕ)
    (val : ℕ → ℕ → Bool) (h : Fam ng lv K D I val) : Fam true lv K D I val := by
  obtain ⟨S, m, h1, h2⟩ := h
  exact ⟨S, m, fun w hw => RO_true (h1 w hw), h2⟩

theorem Sh_true (ng : Bool) (I : Finset ℕ) (val : ℕ → ℕ → Bool) :
    ∀ j lv K D, Sh ng j lv K D I val → Sh true j lv K D I val := by
  intro j
  induction j with
  | zero => exact fun lv K D h => Fam_true ng lv K D I val h
  | succ j ih =>
    rintro lv K D ⟨Sc, mc, h1, h2, h3⟩
    exact ⟨Sc, mc, RO_true h1, h2, ih _ _ _ h3⟩

theorem Fam_not (I : Finset ℕ) (val : ℕ → ℕ → Bool) (a e : ℕ) (ha : a ∈ I) (he : e ∉ I.erase a)
    (hv : ∀ p < 25, val e p = !val a p) (lv : ℕ → ℕ) (K : ℕ) (D : ℕ → Prop)
    (hF : Fam true lv K D I val) : Fam true lv K D (insert e (I.erase a)) val := by
  obtain ⟨S, m, hRO, hval, hdis, hun⟩ := hF
  have hR : ∀ w ∈ I.erase a, w ≠ e ∧ w ≠ a ∧ w ∈ I := by
    intro w hw
    have h1 := Finset.mem_erase.mp hw
    exact ⟨fun h => he (h ▸ hw), h1.1, h1.2⟩
  refine ⟨fun w => if w = e then S a else S w, fun w => if w = e then FULL ^^^ m a else m w,
    ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases Finset.mem_insert.mp hw with h | h
    · simp only [h, ↓reduceIte]; exact RO_not (hRO a ha)
    · simp only [(hR w h).1, ↓reduceIte]; exact hRO w (hR w h).2.2
  · intro w hw p hp
    rcases Finset.mem_insert.mp hw with h | h
    · simp only [h, ↓reduceIte]
      rw [FULL_bit p hp, hval a ha p hp, hv p hp]
    · simp only [(hR w h).1, ↓reduceIte]; exact hval w (hR w h).2.2 p hp
  · intro w hw w' hw' hww i hi
    rcases Finset.mem_insert.mp hw with h | h
    · rcases Finset.mem_insert.mp hw' with h' | h'
      · exact absurd (h.trans h'.symm) hww
      · obtain ⟨e1, e2, e3⟩ := hR w' h'
        simp only [h, ↓reduceIte] at hi
        simp only [e1, ↓reduceIte]
        exact hdis a ha w' e3 e2.symm i hi
    · obtain ⟨e1, e2, e3⟩ := hR w h
      simp only [e1, ↓reduceIte] at hi
      rcases Finset.mem_insert.mp hw' with h' | h'
      · simp only [h', ↓reduceIte]
        exact hdis w e3 a ha e2 i hi
      · obtain ⟨e1', e2', e3'⟩ := hR w' h'
        simp only [e1', ↓reduceIte]
        exact hdis w e3 w' e3' hww i hi
  · intro i
    rw [← hun i]
    constructor
    · rintro ⟨w, hw, hb'⟩
      rcases Finset.mem_insert.mp hw with h | h
      · simp only [h, ↓reduceIte] at hb'
        exact ⟨a, ha, hb'⟩
      · simp only [(hR w h).1, ↓reduceIte] at hb'
        exact ⟨w, (hR w h).2.2, hb'⟩
    · rintro ⟨w, hw, hb'⟩
      by_cases h1 : w = a
      · refine ⟨e, Finset.mem_insert_self _ _, ?_⟩
        simp only [↓reduceIte]; rw [← h1]; exact hb'
      · have hw' : w ∈ I.erase a := Finset.mem_erase.mpr ⟨h1, hw⟩
        refine ⟨w, Finset.mem_insert_of_mem hw', ?_⟩
        simp only [(hR w hw').1, ↓reduceIte]; exact hb'

theorem Fam_congr (ng : Bool) (I : Finset ℕ) (val val' : ℕ → ℕ → Bool)
    (h : ∀ w ∈ I, ∀ p < 25, val w p = val' w p) (lv : ℕ → ℕ) (K : ℕ) (D : ℕ → Prop)
    (hF : Fam ng lv K D I val) : Fam ng lv K D I val' := by
  obtain ⟨S, m, h1, h2, h3, h4⟩ := hF
  exact ⟨S, m, h1, fun w hw p hp => by rw [h2 w hw p hp, h w hw p hp], h3, h4⟩

theorem Fam_bin (ng : Bool) (I : Finset ℕ) (val : ℕ → ℕ → Bool) (a b e : ℕ) (ha : a ∈ I) (hb : b ∈ I)
    (hab : a ≠ b) (he : e ∉ (I.erase a).erase b)
    (hv : (∀ p < 25, val e p = (val a p && val b p)) ∨ (∀ p < 25, val e p = (val a p || val b p)))
    (lv : ℕ → ℕ) (K : ℕ) (D : ℕ → Prop) (hF : Fam ng lv K D I val) :
    Fam ng lv K D (insert e ((I.erase a).erase b)) val := by
  obtain ⟨S, m, hRO, hval, hdis, hun⟩ := hF
  have hSab := hdis a ha b hb hab
  obtain ⟨mk, hmk1, hmk2⟩ : ∃ mk, RO ng lv K (S a ||| S b) mk ∧ ∀ p < 25,
      mk.testBit p = val e p := by
    rcases hv with hv | hv
    · exact ⟨_, RO_and hSab (hRO a ha) (hRO b hb), fun p hp => by
        rw [hv p hp, Nat.testBit_and, hval a ha p hp, hval b hb p hp]⟩
    · exact ⟨_, RO_or hSab (hRO a ha) (hRO b hb), fun p hp => by
        rw [hv p hp, Nat.testBit_or, hval a ha p hp, hval b hb p hp]⟩
  have hR : ∀ w ∈ (I.erase a).erase b, w ≠ e ∧ w ≠ a ∧ w ≠ b ∧ w ∈ I := by
    intro w hw
    have h1 := Finset.mem_erase.mp hw
    have h2 := Finset.mem_erase.mp h1.2
    exact ⟨fun h => he (h ▸ hw), h2.1, h1.1, h2.2⟩
  refine ⟨fun w => if w = e then S a ||| S b else S w, fun w => if w = e then mk else m w,
    ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases Finset.mem_insert.mp hw with h | h
    · simp only [h, ↓reduceIte]; exact hmk1
    · simp only [(hR w h).1, ↓reduceIte]; exact hRO w (hR w h).2.2.2
  · intro w hw p hp
    rcases Finset.mem_insert.mp hw with h | h
    · simp only [h, ↓reduceIte]; exact hmk2 p hp
    · simp only [(hR w h).1, ↓reduceIte]; exact hval w (hR w h).2.2.2 p hp
  · intro w hw w' hw' hww i hi
    rcases Finset.mem_insert.mp hw with h | h
    · rcases Finset.mem_insert.mp hw' with h' | h'
      · exact absurd (h.trans h'.symm) hww
      · obtain ⟨e1, e2, e3, e4⟩ := hR w' h'
        simp only [h, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at hi
        simp only [e1, ↓reduceIte]
        rcases hi with hi | hi
        · exact hdis a ha w' e4 e2.symm i hi
        · exact hdis b hb w' e4 e3.symm i hi
    · obtain ⟨e1, e2, e3, e4⟩ := hR w h
      simp only [e1, ↓reduceIte] at hi
      rcases Finset.mem_insert.mp hw' with h' | h'
      · simp only [h', ↓reduceIte, Nat.testBit_or, Bool.or_eq_false_iff]
        exact ⟨hdis w e4 a ha e2 i hi, hdis w e4 b hb e3 i hi⟩
      · obtain ⟨e1', e2', e3', e4'⟩ := hR w' h'
        simp only [e1', ↓reduceIte]
        exact hdis w e4 w' e4' hww i hi
  · intro i
    rw [← hun i]
    constructor
    · rintro ⟨w, hw, hb'⟩
      rcases Finset.mem_insert.mp hw with h | h
      · simp only [h, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at hb'
        rcases hb' with hb' | hb'
        · exact ⟨a, ha, hb'⟩
        · exact ⟨b, hb, hb'⟩
      · simp only [(hR w h).1, ↓reduceIte] at hb'
        exact ⟨w, (hR w h).2.2.2, hb'⟩
    · rintro ⟨w, hw, hb'⟩
      by_cases h1 : w = a ∨ w = b
      · refine ⟨e, Finset.mem_insert_self _ _, ?_⟩
        simp only [↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
        rcases h1 with rfl | rfl
        · exact Or.inl hb'
        · exact Or.inr hb'
      · rw [not_or] at h1
        have hw' : w ∈ (I.erase a).erase b :=
          Finset.mem_erase.mpr ⟨h1.2, Finset.mem_erase.mpr ⟨h1.1, hw⟩⟩
        refine ⟨w, Finset.mem_insert_of_mem hw', ?_⟩
        simp only [(hR w hw').1, ↓reduceIte]; exact hb'

theorem Fam_dup (ng : Bool) (I : Finset ℕ) (val : ℕ → ℕ → Bool) (a e : ℕ) (ha : a ∈ I) (he : e ∉ I)
    (hv : ∀ p < 25, val e p = val a p) (lv : ℕ → ℕ) (K : ℕ) (D : ℕ → Prop)
    (hDK : ∀ i, D i → i < K) (hF : Fam ng lv K D I val) : Sh ng 1 lv K D (insert e I) val := by
  obtain ⟨S, m, hRO, hval, hdis, hun⟩ := hF
  have hlt : ∀ w ∈ I, ∀ i, (S w).testBit i = true → i < K := fun w hw i hi =>
    hDK i ((hun i).mp ⟨w, hw, hi⟩)
  refine ⟨S a, m a, hRO a ha, fun i hi => (hun i).mp ⟨a, ha, hi⟩, ?_⟩
  have hRK : RO ng (ext lv K (m a)) (K + 2) (2 ^ K) (m a) := by
    have := RO_leaf ng (ext lv K (m a)) (K + 2) K (by omega)
    simpa [ext] using this
  have hRK1 : RO ng (ext lv K (m a)) (K + 2) (2 ^ (K + 1)) (m a) := by
    have := RO_leaf ng (ext lv K (m a)) (K + 2) (K + 1) (by omega)
    simpa [ext] using this
  have hb0 : ∀ i, (2 ^ K : ℕ).testBit i = true ↔ i = K := by
    intro i; rw [Nat.testBit_two_pow]; simp [eq_comm]
  have hb1 : ∀ i, (2 ^ (K + 1) : ℕ).testBit i = true ↔ i = K + 1 := by
    intro i; rw [Nat.testBit_two_pow]; simp [eq_comm]
  have hea : e ≠ a := fun h => he (h ▸ ha)
  set SS : ℕ → ℕ := fun w => if w = e then 2 ^ (K + 1) else if w = a then 2 ^ K else S w with hSS
  have eE : SS e = 2 ^ (K + 1) := by simp [hSS]
  have eA : SS a = 2 ^ K := by simp [hSS, hea.symm]
  have eO : ∀ w, w ≠ e → w ≠ a → SS w = S w := fun w h1 h2 => by simp [hSS, h1, h2]
  have key : ∀ w ∈ insert e I, ∀ i, (SS w).testBit i = true →
      (w = e ∧ i = K + 1) ∨ (w = a ∧ i = K) ∨ (w ≠ e ∧ w ≠ a ∧ w ∈ I ∧ (S w).testBit i = true) := by
    intro w hw i hi
    by_cases h1 : w = e
    · rw [h1, eE, hb1] at hi; exact Or.inl ⟨h1, hi⟩
    · by_cases h2 : w = a
      · rw [h2, eA, hb0] at hi; exact Or.inr (Or.inl ⟨h2, hi⟩)
      · rw [eO w h1 h2] at hi
        exact Or.inr (Or.inr ⟨h1, h2, (Finset.mem_insert.mp hw).resolve_left h1, hi⟩)
  refine ⟨SS, fun w => if w = e then m a else m w, ?_, ?_, ?_, ?_⟩
  · intro w hw
    by_cases h1 : w = e
    · rw [h1, eE]; simp only [↓reduceIte]; exact hRK1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : w = a
      · rw [h2, eA]; exact hRK
      · rw [eO w h1 h2]
        exact RO_lift _ _ _ _ _ _ (hRO w ((Finset.mem_insert.mp hw).resolve_left h1))
  · intro w hw p hp
    by_cases h1 : w = e
    · simp only [h1, ↓reduceIte]; rw [hv p hp]; exact hval a ha p hp
    · simp only [h1, ↓reduceIte]
      exact hval w ((Finset.mem_insert.mp hw).resolve_left h1) p hp
  · intro w hw w' hw' hww i hi
    by_contra hne
    have k1 := key w hw i hi
    have k2 := key w' hw' i (by simpa using hne)
    rcases k1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, e3, e4⟩
    · rcases k2 with ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2, f3, f4⟩
      · exact hww (e1.trans f1.symm)
      · omega
      · have := hlt w' f3 i f4; omega
    · rcases k2 with ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2, f3, f4⟩
      · omega
      · exact hww (e1.trans f1.symm)
      · have := hlt w' f3 i f4; omega
    · rcases k2 with ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2, f3, f4⟩
      · have := hlt w e3 i e4; omega
      · have := hlt w e3 i e4; omega
      · have := hdis w e3 w' f3 hww i e4
        rw [this] at f4; exact absurd f4 (by simp)
  · intro i
    constructor
    · rintro ⟨w, hw, hi⟩
      rcases key w hw i hi with ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨e1, e2, e3, e4⟩
      · exact Or.inr (Or.inr e2)
      · exact Or.inr (Or.inl e2)
      · exact Or.inl ⟨(hun i).mp ⟨w, e3, e4⟩, hdis w e3 a ha e2 i e4⟩
    · rintro (⟨hiD, hia⟩ | rfl | rfl)
      · obtain ⟨w, hw, hi⟩ := (hun i).mpr hiD
        have h2 : w ≠ a := by
          rintro rfl; rw [hi] at hia; exact absurd hia (by simp)
        have h1 : w ≠ e := fun h => he (h ▸ hw)
        exact ⟨w, Finset.mem_insert_of_mem hw, by rw [eO w h1 h2]; exact hi⟩
      · exact ⟨a, Finset.mem_insert_of_mem ha, by rw [eA, hb0]⟩
      · exact ⟨e, Finset.mem_insert_self _ _, by rw [eE, hb1]⟩

theorem Sh_dup (ng : Bool) (I : Finset ℕ) (val : ℕ → ℕ → Bool) (a e : ℕ) (ha : a ∈ I) (he : e ∉ I)
    (hv : ∀ p < 25, val e p = val a p) : ∀ j lv K (D : ℕ → Prop), (∀ i, D i → i < K) →
    Sh ng j lv K D I val → Sh ng (j + 1) lv K D (insert e I) val := by
  intro j
  induction j with
  | zero => intro lv K D hDK h; exact Fam_dup ng I val a e ha he hv lv K D hDK h
  | succ j ih =>
    rintro lv K D hDK ⟨Sc, mc, h1, h2, h3⟩
    refine ⟨Sc, mc, h1, h2, ih _ _ _ ?_ h3⟩
    rintro i (⟨h, _⟩ | h | h)
    · have := hDK i h; omega
    · omega
    · omega

def Det (gs : List Gate) (pend D : Finset ℕ) : Prop :=
  ∀ x y : List Bool, x.length = 10 → y.length = 10 →
    (∀ i ∈ D, x.getD i false = y.getD i false) →
    ∀ w ∈ pend, (W gs x).getD w false = (W gs y).getD w false

def vl (gs : List Gate) (w p : ℕ) : Bool := (W gs (X p)).getD w false

theorem main (gs : List Gate) : (∀ g ∈ gs, Good g) → Irr gs → ∀ pend : Finset ℕ,
    (∀ w ∈ pend, w < 10 + gs.length) → (∀ w ∈ pend, ∃ p < 25, vl gs w p = false) →
    ∃ D : Finset ℕ, D ⊆ Finset.range 10 ∧ Det gs pend D ∧
      ∃ j, D.card + j ≤ pend.card + gs.length ∧ Sh false j lf 10 (· ∈ D) pend (vl gs) := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ _ pend hp _
    refine ⟨pend, fun w hw => by simpa using hp w hw, fun x y _ _ h w hw => by
      simpa [W] using h w hw, 0, by simp, fun w => 2 ^ w, lf,
      fun w hw => RO_leaf false lf 10 w (by simpa using hp w hw),
      fun w hw p hpp => by simpa [W, vl] using lf_X w (by simpa using hp w hw) p hpp,
      fun w hw w' hw' hne i hi => ?_, fun i => ?_⟩
    · rw [Nat.testBit_two_pow] at hi ⊢
      have : w = i := by simpa using hi
      simp only [decide_eq_false_iff_not]
      omega
    · simp [Nat.testBit_two_pow]
  | append_singleton gs g ih =>
    intro hg hirr pend hp hnt
    have hg' : ∀ g ∈ gs, Good g := fun g' h => hg g' (by simp [h])
    have hgg : Good g := hg g (by simp)
    have hlen : (gs ++ [g]).length = gs.length + 1 := by simp
    have IH := ih hg' (Irr_prefix gs g hirr)
    have hI := hirr gs g [] rfl
    set k := 10 + gs.length with hk
    have hlo : ∀ x : List Bool, x.length = 10 → ∀ w, w < k →
        (W (gs ++ [g]) x).getD w false = (W gs x).getD w false := by
      intro x hx w hw
      rw [W_snoc, stp, getD_lt _ _ _ (by rw [W_len, hx]; exact hw)]
    have hto : ∀ x : List Bool, x.length = 10 →
        (W (gs ++ [g]) x).getD k false = ev gs g x := by
      intro x hx
      have h := getD_len (W gs x) (ev gs g x)
      rw [W_len, hx] at h
      rw [W_snoc]; exact h
    have hvlo : ∀ w, w < k → ∀ p, vl (gs ++ [g]) w p = vl gs w p := fun w hw p =>
      hlo _ (X_len p) w hw
    have hvto : ∀ p, vl (gs ++ [g]) k p = ev gs g (X p) := fun p => hto _ (X_len p)
    have hpk : ∀ w ∈ pend, w ≠ k → w < k := by
      intro w hw hwk
      have h1 := hp w hw
      rw [hlen] at h1; omega
    have hbig : ∀ x : List Bool, x.length = 10 → ∀ i, k ≤ i → (W gs x).getD i false = false := by
      intro x hx i hi
      exact getD_big _ _ (by rw [W_len, hx]; omega)
    by_cases hkp : k ∈ pend
    swap
    · have hp' : ∀ w ∈ pend, w < k := fun w hw => hpk w hw (fun h => hkp (h ▸ hw))
      obtain ⟨D, h1, h2, j, h3, h4⟩ := IH pend hp' (fun w hw => by
        obtain ⟨p, hpp, h⟩ := hnt w hw
        exact ⟨p, hpp, by rw [← hvlo w (hp' w hw) p]; exact h⟩)
      refine ⟨D, h1, ?_, j, by rw [hlen]; omega, ?_⟩
      · intro x y hx hy hxy w hw
        rw [hlo x hx w (hp' w hw), hlo y hy w (hp' w hw)]
        exact h2 x y hx hy hxy w hw
      · exact Sh_map false _ _ _ _ (Fam_congr false pend _ _ fun w hw p _ => (hvlo w (hp' w hw) p).symm)
          _ _ _ _ h4
    ·
      obtain ⟨a, b, hak, hbk, hab, hev⟩ : ∃ a b, a < k ∧ b < k ∧ a ≠ b ∧
          ((∀ x : List Bool, x.length = 10 → ev gs g x = ((W gs x).getD a false && (W gs x).getD b false)) ∨
           (∀ x : List Bool, x.length = 10 → ev gs g x = ((W gs x).getD a false || (W gs x).getD b false))) := by
        have hcopy : ∀ a < k, (∀ x : List Bool, x.length = 10 → ev gs g x = (W gs x).getD a false) →
            False := fun a ha h => hI.1 a ha (fun p _ => h _ (X_len p))
        have hfalse : (∀ x : List Bool, x.length = 10 → ev gs g x = false) → False :=
          fun h => hI.2 (fun p _ => h _ (X_len p))
        have hl2 := hgg.2
        rcases hins : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨t, l⟩⟩⟩
        · exfalso
          rcases hgg.1 with ho | ho
          · obtain ⟨p, _, h⟩ := hnt k hkp
            rw [hvto p] at h
            simp [ev, hins, ho, GateOp.eval] at h
          · apply hfalse; intro x _
            simp [ev, hins, ho, GateOp.eval]
        · exfalso
          have he : ∀ x, ev gs g x = (W gs x).getD a false := by
            intro x
            rcases hgg.1 with ho | ho <;> simp [ev, hins, ho, GateOp.eval]
          by_cases hak : a < k
          · exact hcopy a hak (fun x _ => he x)
          · exact hfalse (fun x hx => by rw [he x, hbig x hx a (by omega)])
        · rcases hgg.1 with ho | ho
          · have he : ∀ x, ev gs g x = ((W gs x).getD a false && (W gs x).getD b false) := by
              intro x; simp [ev, hins, ho, GateOp.eval]
            by_cases hak : a < k
            · by_cases hbk : b < k
              · by_cases hab : a = b
                · exact (hcopy b hbk fun x _ => by rw [he x, hab, Bool.and_self]).elim
                · exact ⟨a, b, hak, hbk, hab, Or.inl fun x _ => he x⟩
              · exact (hfalse fun x hx => by
                  rw [he x, hbig x hx b (by omega), Bool.and_false]).elim
            · exact (hfalse fun x hx => by
                rw [he x, hbig x hx a (by omega), Bool.false_and]).elim
          · have he : ∀ x, ev gs g x = ((W gs x).getD a false || (W gs x).getD b false) := by
              intro x; simp [ev, hins, ho, GateOp.eval]
            by_cases hak : a < k
            · by_cases hbk : b < k
              · by_cases hab : a = b
                · exact (hcopy b hbk fun x _ => by rw [he x, hab, Bool.or_self]).elim
                · exact ⟨a, b, hak, hbk, hab, Or.inr fun x _ => he x⟩
              · exact (hcopy a hak fun x hx => by
                  rw [he x, hbig x hx b (by omega), Bool.or_false]).elim
            · by_cases hbk : b < k
              · exact (hcopy b hbk fun x hx => by
                  rw [he x, hbig x hx a (by omega), Bool.false_or]).elim
              · exact (hfalse fun x hx => by
                  rw [he x, hbig x hx a (by omega), hbig x hx b (by omega)]; rfl).elim
        · rw [hins] at hl2; simp at hl2

      obtain ⟨p0, hp0, hk0⟩ := hnt k hkp
      rw [hvto p0] at hk0
      have hant : (∃ p < 25, vl gs a p = false) ∧ (∃ p < 25, vl gs b p = false) := by
        rcases hev with hev | hev
        · constructor
          · by_contra hne
            push_neg at hne
            exact hI.1 b hbk fun p hpp => by
              have h1 := hne p hpp
              rw [hev _ (X_len p)]
              have h2 : (W gs (X p)).getD a false = true := by simpa [vl] using h1
              rw [h2, Bool.true_and]
          · by_contra hne
            push_neg at hne
            exact hI.1 a hak fun p hpp => by
              have h1 := hne p hpp
              rw [hev _ (X_len p)]
              have h2 : (W gs (X p)).getD b false = true := by simpa [vl] using h1
              rw [h2, Bool.and_true]
        · rw [hev _ (X_len p0), Bool.or_eq_false_iff] at hk0
          exact ⟨⟨p0, hp0, hk0.1⟩, ⟨p0, hp0, hk0.2⟩⟩
      set E := pend.erase k with hE
      have hEc : E.card + 1 = pend.card := Finset.card_erase_add_one hkp
      have hElt : ∀ w ∈ E, w < k := fun w hw =>
        hpk w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw)
      have hEnt : ∀ w ∈ E, ∃ p < 25, vl gs w p = false := by
        intro w hw
        obtain ⟨p, hpp, h⟩ := hnt w (Finset.mem_of_mem_erase hw)
        exact ⟨p, hpp, by rw [← hvlo w (hElt w hw) p]; exact h⟩
      have hpE : pend = insert k E := (Finset.insert_erase hkp).symm

      have hdet : ∀ (P : Finset ℕ) D, (∀ w ∈ E, w ∈ P) → a ∈ P → b ∈ P → Det gs P D →
          Det (gs ++ [g]) pend D := by
        intro P D hEP haP hbP hD x y hx hy hxy w hw
        by_cases hwk : w = k
        · rw [hwk, hto x hx, hto y hy]
          have h1 := hD x y hx hy hxy a haP
          have h2 := hD x y hx hy hxy b hbP
          rcases hev with hev | hev <;> rw [hev x hx, hev y hy, h1, h2]
        · have hwe : w ∈ E := Finset.mem_erase.mpr ⟨hwk, hw⟩
          rw [hlo x hx w (hElt w hwe), hlo y hy w (hElt w hwe)]
          exact hD x y hx hy hxy w (hEP w hwe)
      set v' : ℕ → ℕ → Bool := fun w p => if w = k + 1 then vl gs a p else
        if w = k + 2 then vl gs b p else vl (gs ++ [g]) w p with hv'
      have v'1 : ∀ p, v' (k + 1) p = vl gs a p := fun p => by simp [hv']
      have v'2 : ∀ p, v' (k + 2) p = vl gs b p := fun p => by simp [hv']
      have v'k : ∀ p, v' k p = ev gs g (X p) := fun p => by
        simp only [hv']
        rw [ite_eq_right (by omega), ite_eq_right (by omega), hvto p]
      have v'l : ∀ w, w < k → ∀ p, v' w p = vl gs w p := fun w hw p => by
        simp only [hv']
        rw [ite_eq_right (by omega), ite_eq_right (by omega), hvlo w hw p]
      have hstart : ∀ (P : Finset ℕ) D j, (∀ w ∈ P, w < k) → Sh false j lf 10 D P (vl gs) →
          Sh false j lf 10 D P v' := fun P D j hP h =>
        Sh_map false _ _ _ _ (Fam_congr false P _ _ fun w hw p _ => (v'l w (hP w hw) p).symm) _ _ _ _ h
      have hend : ∀ D j, Sh false j lf 10 D (insert k E) v' → Sh false j lf 10 D pend (vl (gs ++ [g])) := by
        intro D j h
        rw [hpE]
        refine Sh_map false _ _ _ _ (Fam_congr false _ _ _ fun w hw p _ => ?_) _ _ _ _ h
        rcases Finset.mem_insert.mp hw with rfl | hw
        · rw [v'k, hvto]
        · rw [v'l w (hElt w hw), hvlo w (hElt w hw)]
      have hcomb : ∀ (P : Finset ℕ) D j c d, c ∈ P → d ∈ P → c ≠ d → (P.erase c).erase d = E →
          (∀ p, v' c p = vl gs a p) → (∀ p, v' d p = vl gs b p) → Sh false j lf 10 D P v' →
          Sh false j lf 10 D pend (vl (gs ++ [g])) := by
        intro P D j c d hc hd hcd hPE hvc hvd h
        apply hend
        rw [← hPE]
        refine Sh_map false _ _ _ _ (Fam_bin false P v' c d k hc hd hcd ?_ ?_) _ _ _ _ h
        · rw [hPE]; exact Finset.notMem_erase _ _
        · rcases hev with hev | hev
          · left; intro p _
            rw [v'k, hvc, hvd, hev _ (X_len p)]; rfl
          · right; intro p _
            rw [v'k, hvc, hvd, hev _ (X_len p)]; rfl
      have hD8 : ∀ D : Finset ℕ, D ⊆ Finset.range 10 → ∀ i, i ∈ D → i < 10 := fun D hD i hi => by
        simpa using hD hi
      have hk1E : k + 1 ∉ E := fun h => by have := hElt _ h; omega
      have hk2E : k + 2 ∉ E := fun h => by have := hElt _ h; omega
      by_cases haE : a ∈ E
      · by_cases hbE : b ∈ E
        ·
          obtain ⟨D, h1, h2, j, h3, h4⟩ := IH E hElt hEnt
          refine ⟨D, h1, hdet E D (fun w hw => hw) haE hbE h2, j + 2, by rw [hlen]; omega, ?_⟩
          have s1 := hstart E _ j hElt h4
          have s2 := Sh_dup false E v' a (k + 1) haE hk1E (fun p _ => by rw [v'1, v'l a hak]) j lf 10 _
            (hD8 D h1) s1
          have s3 := Sh_dup false (insert (k + 1) E) v' b (k + 2) (Finset.mem_insert_of_mem hbE)
            (by simp [hk2E]) (fun p _ => by rw [v'2, v'l b hbk]) (j + 1) lf 10 _ (hD8 D h1) s2
          refine hcomb (insert (k + 2) (insert (k + 1) E)) _ _ (k + 1) (k + 2) (by simp) (by simp)
            (by omega) ?_ v'1 v'2 s3
          ext w
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨n2, n1, h | h | h⟩
            · exact absurd h n2
            · exact absurd h n1
            · exact h
          · intro h
            have := hElt w h
            exact ⟨by omega, by omega, Or.inr (Or.inr h)⟩
        ·
          have hP : ∀ w ∈ insert b E, w < k := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hbk
            · exact hElt w hw
          obtain ⟨D, h1, h2, j, h3, h4⟩ := IH (insert b E) hP (by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hant.2
            · exact hEnt w hw)
          rw [Finset.card_insert_of_notMem hbE] at h3
          refine ⟨D, h1, hdet (insert b E) D (fun w hw => Finset.mem_insert_of_mem hw)
            (Finset.mem_insert_of_mem haE) (Finset.mem_insert_self _ _) h2, j + 1,
            by rw [hlen]; omega, ?_⟩
          have s1 := hstart (insert b E) _ j hP h4
          have s2 := Sh_dup false (insert b E) v' a (k + 1) (Finset.mem_insert_of_mem haE)
            (by rw [Finset.mem_insert, not_or]; exact ⟨by omega, hk1E⟩)
            (fun p _ => by rw [v'1, v'l a hak]) j lf 10 _ (hD8 D h1) s1
          refine hcomb (insert (k + 1) (insert b E)) _ _ (k + 1) b (by simp) (by simp)
            (by omega) ?_ v'1 (v'l b hbk) s2
          ext w
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨n2, n1, h | h | h⟩
            · exact absurd h n1
            · exact absurd h n2
            · exact h
          · intro h
            have := hElt w h
            exact ⟨fun h' => hbE (h' ▸ h), by omega, Or.inr (Or.inr h)⟩
      · have hP : ∀ w ∈ insert a E, w < k := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hak
          · exact hElt w hw
        by_cases hbE : b ∈ E
        ·
          obtain ⟨D, h1, h2, j, h3, h4⟩ := IH (insert a E) hP (by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hant.1
            · exact hEnt w hw)
          rw [Finset.card_insert_of_notMem haE] at h3
          refine ⟨D, h1, hdet (insert a E) D (fun w hw => Finset.mem_insert_of_mem hw)
            (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hbE) h2, j + 1,
            by rw [hlen]; omega, ?_⟩
          have s1 := hstart (insert a E) _ j hP h4
          have s2 := Sh_dup false (insert a E) v' b (k + 2) (Finset.mem_insert_of_mem hbE)
            (by rw [Finset.mem_insert, not_or]; exact ⟨by omega, hk2E⟩)
            (fun p _ => by rw [v'2, v'l b hbk]) j lf 10 _ (hD8 D h1) s1
          refine hcomb (insert (k + 2) (insert a E)) _ _ a (k + 2) (by simp) (by simp)
            (by omega) ?_ (v'l a hak) v'2 s2
          ext w
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨n2, n1, h | h | h⟩
            · exact absurd h n2
            · exact absurd h n1
            · exact h
          · intro h
            have := hElt w h
            exact ⟨by omega, fun h' => haE (h' ▸ h), Or.inr (Or.inr h)⟩
        ·
          have hbaE : b ∉ insert a E := by
            rw [Finset.mem_insert, not_or]; exact ⟨fun h => hab h.symm, hbE⟩
          have hP2 : ∀ w ∈ insert b (insert a E), w < k := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hbk
            · exact hP w hw
          obtain ⟨D, h1, h2, j, h3, h4⟩ := IH (insert b (insert a E)) hP2 (by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hant.2
            · rcases Finset.mem_insert.mp hw with rfl | hw
              · exact hant.1
              · exact hEnt w hw)
          rw [Finset.card_insert_of_notMem hbaE, Finset.card_insert_of_notMem haE] at h3
          refine ⟨D, h1, hdet _ D (fun w hw => Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem hw)) (by simp) (by simp) h2, j, by rw [hlen]; omega, ?_⟩
          have s1 := hstart _ _ j hP2 h4
          refine hcomb (insert b (insert a E)) _ _ a b (by simp) (by simp) hab ?_ (v'l a hak)
            (v'l b hbk) s1
          ext w
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨n2, n1, h | h | h⟩
            · exact absurd h n2
            · exact absurd h n1
            · exact h
          · intro h
            exact ⟨fun h' => hbE (h' ▸ h), fun h' => haE (h' ▸ h), Or.inr (Or.inr h)⟩

theorem mono (gs : List Gate) : (∀ g ∈ gs, Good g) → ∀ x y : List Bool, x.length = y.length →
    (∀ i, x.getD i false = true → y.getD i false = true) →
    ∀ i, (W gs x).getD i false = true → (W gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => intro _ x y _ h i hi; exact h i hi
  | append_singleton gs g ih =>
    intro hg x y hxy h i hi
    have IH := ih (fun g' h => hg g' (by simp [h])) x y hxy h
    have hgg : Good g := hg g (by simp)
    have hL : (W gs x).length = (W gs y).length := by rw [W_len, W_len, hxy]
    rw [W_snoc, stp] at hi ⊢
    rcases lt_trichotomy i (W gs x).length with h1 | h1 | h1
    · rw [getD_lt _ _ _ h1] at hi
      rw [getD_lt _ _ _ (hL ▸ h1)]
      exact IH i hi
    · rw [h1, getD_len] at hi
      rw [h1, hL, getD_len]
      rcases hgg.1 with ho | ho
      · rw [ho] at hi ⊢
        simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id] at hi ⊢
        exact fun j hj => IH j (hi j hj)
      · rw [ho] at hi ⊢
        simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id] at hi ⊢
        obtain ⟨j, hj, hj'⟩ := hi
        exact ⟨j, hj, IH j hj'⟩
    · rw [getD_big _ _ (by simp; omega)] at hi
      exact absurd hi (by simp)

def ro (v : Fin 5) : List Bool := List.replicate 5 false ++ List.ofFn (fun j : Fin 5 => decide (j = v))
def lo (u : Fin 5) : List Bool := List.ofFn (fun j : Fin 5 => decide (j = u)) ++ List.replicate 5 false

theorem agree1 : ∀ (u : Fin 5) (v : Fin 5), ∀ i < 10, i ≠ (u : ℕ) →
    (oneEach u v).getD i false = (ro v).getD i false := by decide +kernel
theorem agree2 : ∀ (u : Fin 5) (v : Fin 5), ∀ i < 10, i ≠ 5 + (v : ℕ) →
    (oneEach u v).getD i false = (lo u).getD i false := by decide +kernel
theorem below1 : ∀ (u : Fin 5) (v : Fin 5), ∀ i < 10, (ro v).getD i false = true →
    (oneEach u v).getD i false = true := by decide +kernel
theorem below2 : ∀ (u : Fin 5) (v : Fin 5), ∀ i < 10, (lo u).getD i false = true →
    (oneEach u v).getD i false = true := by decide +kernel
theorem oe_len : ∀ (u : Fin 5) (v : Fin 5), (oneEach u v).length = 10 := by decide +kernel
theorem ro_len : ∀ v : Fin 5, (ro v).length = 10 := by decide +kernel
theorem lo_len : ∀ v : Fin 5, (lo v).length = 10 := by decide +kernel

theorem below_of (x y : List Bool) (hx : x.length = 10)
    (h : ∀ i < 10, x.getD i false = true → y.getD i false = true) :
    ∀ i, x.getD i false = true → y.getD i false = true := by
  intro i hi
  by_cases h8 : i < 10
  · exact h i h8 hi
  · rw [getD_big _ _ (by omega)] at hi; exact absurd hi (by simp)

theorem row_in (C : Circuit) (hC : ∀ g ∈ C.gates, Good g) (A : Fin 5 → Fin 5 → Bool)
    (hrep : Represents A C) (D : Finset ℕ) (hD8 : D ⊆ Finset.range 10)
    (hD : ∀ x y : List Bool, x.length = 10 → y.length = 10 →
      (∀ i ∈ D, x.getD i false = y.getD i false) → C.eval x = C.eval y) (u : Fin 5)
    (hu : (u : ℕ) ∉ D) : ∀ u' v, A u v = true → A u' v = true := by
  intro u' v h
  rw [← hrep u v, hD (oneEach u v) (ro v) (oe_len u v) (ro_len v) (fun i hi =>
    agree1 u v i (by simpa using hD8 hi) (fun h => hu (h ▸ hi)))] at h
  rw [← hrep u' v]
  exact mono C.gates hC (ro v) (oneEach u' v) (by rw [ro_len, oe_len])
    (below_of _ _ (ro_len v) (below1 u' v)) C.output h

theorem col_in (C : Circuit) (hC : ∀ g ∈ C.gates, Good g) (A : Fin 5 → Fin 5 → Bool)
    (hrep : Represents A C) (D : Finset ℕ) (hD8 : D ⊆ Finset.range 10)
    (hD : ∀ x y : List Bool, x.length = 10 → y.length = 10 →
      (∀ i ∈ D, x.getD i false = y.getD i false) → C.eval x = C.eval y) (v : Fin 5)
    (hv : 5 + (v : ℕ) ∉ D) : ∀ v' u, A u v = true → A u v' = true := by
  intro v' u h
  rw [← hrep u v, hD (oneEach u v) (lo u) (oe_len u v) (lo_len u) (fun i hi =>
    agree2 u v i (by simpa using hD8 hi) (fun h => hv (h ▸ hi)))] at h
  rw [← hrep u v']
  exact mono C.gates hC (lo u) (oneEach u v') (by rw [lo_len, oe_len])
    (below_of _ _ (lo_len u) (below2 u v')) C.output h

def OO : List ℕ := [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 15]
def ZZ : List ℕ := [5, 9, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24]

def po (i : ℕ) : ℕ := OO.getD (i / 32) 0
def zo (i : ℕ) : ℕ := ZZ.getD (i % 32) 0
def V (i : ℕ) : Prop := i / 32 < OO.length ∧ i % 32 < ZZ.length

theorem OO_ok : ∀ r < OO.length, OO.getD r 0 < 25 ∧ MM.testBit (OO.getD r 0) = true := by decide +kernel
theorem ZZ_ok : ∀ r < ZZ.length, ZZ.getD r 0 < 25 ∧ MM.testBit (ZZ.getD r 0) = false := by decide +kernel
theorem ZZ_len : ZZ.length ≤ 16 := by decide

def dn (j x : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x j)
def up (j x : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x j)
def ONE : ℕ := 3121748551042830955846434448392195761173861469553377210925551749450926617608515916953419850934372115559970022585814835838873106672153732883415041
def rowf (x : ℕ) : ℕ := up 8 (up 4 (up 2 (up 1 (Nat.land (dn 8 (dn 4 (dn 2 (dn 1 x)))) ONE))))
def colf (x : ℕ) : ℕ := up 256 (up 128 (up 64 (up 32 (dn 256 (dn 128 (dn 64 (dn 32 x)))))))

theorem dn_bit (j x i : ℕ) (h : (dn j x).testBit i = true) :
    x.testBit i = true ∨ x.testBit (i + j) = true := by
  have h : (x ||| x >>> j).testBit i = true := h
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true, Nat.add_comm] at h
  exact h

theorem up_bit (j x i : ℕ) (h : (up j x).testBit i = true) :
    x.testBit i = true ∨ (j ≤ i ∧ x.testBit (i - j) = true) := by
  have h : (x ||| x <<< j).testBit i = true := h
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact h

theorem ONE_bit (i : ℕ) (h : ONE.testBit i = true) : i % 32 = 0 := by
  by_cases hi : i < 512
  · have : ∀ i < 512, ONE.testBit i = true → i % 32 = 0 := by decide +kernel
    exact this i hi h
  · have h1 : ONE.testBit i = false := by
      apply Nat.testBit_lt_two_pow
      calc ONE < 2 ^ 512 := by decide +kernel
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [h1] at h; exact absurd h (by simp)

theorem land_bit (x y i : ℕ) (h : (Nat.land x y).testBit i = true) :
    x.testBit i = true ∧ y.testBit i = true := by
  have h : (x &&& y).testBit i = true := h
  rwa [Nat.testBit_and, Bool.and_eq_true] at h

theorem rowf_bit (x i : ℕ) (h : (rowf x).testBit i = true) :
    ∃ j, x.testBit j = true ∧ j / 32 = i / 32 := by
  have u : ∀ n j y c : ℕ, (∀ i, y.testBit i = true → ∃ a, a ≤ c ∧ a ≤ i ∧ (i - a) % 32 = 0 ∧
      n.testBit (i - a) = true) → ∀ i, (up j y).testBit i = true → ∃ a, a ≤ c + j ∧ a ≤ i ∧
      (i - a) % 32 = 0 ∧ n.testBit (i - a) = true := by
    intro n j y c hy i hi
    rcases up_bit _ _ _ hi with hi | ⟨hl, hi⟩
    · obtain ⟨a, h1, h2, h3, h4⟩ := hy i hi
      exact ⟨a, by omega, h2, h3, h4⟩
    · obtain ⟨a, h1, h2, h3, h4⟩ := hy _ hi
      exact ⟨a + j, by omega, by omega, by rw [show i - (a + j) = i - j - a by omega]; exact h3,
        by rw [show i - (a + j) = i - j - a by omega]; exact h4⟩
  have d : ∀ j y c : ℕ, (∀ i, y.testBit i = true → ∃ a, a ≤ c ∧ x.testBit (i + a) = true) →
      ∀ i, (dn j y).testBit i = true → ∃ a, a ≤ c + j ∧ x.testBit (i + a) = true := by
    intro j y c hy i hi
    rcases dn_bit _ _ _ hi with hi | hi
    · obtain ⟨a, h1, h2⟩ := hy i hi
      exact ⟨a, by omega, h2⟩
    · obtain ⟨a, h1, h2⟩ := hy _ hi
      exact ⟨j + a, by omega, by rw [← Nat.add_assoc]; exact h2⟩
  set n := dn 8 (dn 4 (dn 2 (dn 1 x))) with hn
  have h0 : ∀ i, (Nat.land n ONE).testBit i = true → ∃ a, a ≤ 0 ∧ a ≤ i ∧ (i - a) % 32 = 0 ∧
      n.testBit (i - a) = true := by
    intro i hi
    have h1 := land_bit _ _ _ hi
    exact ⟨0, le_refl _, by omega, by simpa using ONE_bit i h1.2, by simpa using h1.1⟩
  obtain ⟨a, h1, h2, h3, h4⟩ := u n 8 _ _ (u n 4 _ _ (u n 2 _ _ (u n 1 _ _ h0))) i h
  obtain ⟨b, h5, h6⟩ := d 8 _ _ (d 4 _ _ (d 2 _ _ (d 1 x 0 (fun i hi => ⟨0, le_refl _, hi⟩)))) _ h4
  exact ⟨i - a + b, h6, by omega⟩

theorem colf_bit (x i : ℕ) (h : (colf x).testBit i = true) :
    ∃ j, x.testBit j = true ∧ j % 32 = i % 32 := by
  have hd : ∀ j y : ℕ, j % 32 = 0 →
      (∀ n, y.testBit n = true → ∃ t, x.testBit t = true ∧ t % 32 = n % 32) →
      ∀ n, (dn j y).testBit n = true → ∃ t, x.testBit t = true ∧ t % 32 = n % 32 := by
    intro j y hj hy n hn
    rcases dn_bit _ _ _ hn with hn | hn
    · exact hy n hn
    · obtain ⟨t, h1, h2⟩ := hy _ hn
      exact ⟨t, h1, by omega⟩
  have hu : ∀ j y : ℕ, j % 32 = 0 →
      (∀ n, y.testBit n = true → ∃ t, x.testBit t = true ∧ t % 32 = n % 32) →
      ∀ n, (up j y).testBit n = true → ∃ t, x.testBit t = true ∧ t % 32 = n % 32 := by
    intro j y hj hy n hn
    rcases up_bit _ _ _ hn with hn | ⟨hl, hn⟩
    · exact hy n hn
    · obtain ⟨t, h1, h2⟩ := hy _ hn
      exact ⟨t, h1, by omega⟩
  exact hu 256 _ rfl (hu 128 _ rfl (hu 64 _ rfl (hu 32 _ rfl (hd 256 _ rfl (hd 128 _ rfl
    (hd 64 _ rfl (hd 32 x rfl (fun n hn => ⟨n, hn, rfl⟩)))))))) i h

def cz : List ℕ → ℕ → ℕ
  | [], _ => 0
  | z :: l, x => Nat.add (Nat.mul 2 (cz l x)) (bif Nat.testBit x z then 1 else 0)

theorem cz_bit (x : ℕ) : ∀ (l : List ℕ) (t : ℕ), (cz l x).testBit t = true →
    t < l.length ∧ x.testBit (l.getD t 0) = true := by
  intro l
  induction l with
  | nil => intro t h; simp [cz] at h
  | cons z l ih =>
    intro t h
    have e : cz (z :: l) x = 2 * cz l x + (bif Nat.testBit x z then 1 else 0) := rfl
    rw [e] at h
    cases t with
    | zero =>
      rw [Nat.testBit_zero, decide_eq_true_eq] at h
      refine ⟨by simp, ?_⟩
      cases hz : Nat.testBit x z
      · rw [hz] at h; simp at h
      · simpa using hz
    | succ t =>
      rw [Nat.testBit_succ] at h
      have e2 : (2 * cz l x + (bif Nat.testBit x z then 1 else 0)) / 2 = cz l x := by
        cases Nat.testBit x z <;> simp <;> omega
      rw [e2] at h
      have := ih t h
      exact ⟨by simpa using this.1, by simpa using this.2⟩

theorem cz_of (x : ℕ) : ∀ (l : List ℕ) (t : ℕ), t < l.length → x.testBit (l.getD t 0) = true →
    (cz l x).testBit t = true := by
  intro l
  induction l with
  | nil => intro t h; simp at h
  | cons z l ih =>
    intro t h h2
    have e : cz (z :: l) x = 2 * cz l x + (bif Nat.testBit x z then 1 else 0) := rfl
    rw [e]
    cases t with
    | zero =>
      rw [Nat.testBit_zero, decide_eq_true_eq]
      have hz : Nat.testBit x z = true := by simpa using h2
      rw [hz]; simp
    | succ t =>
      rw [Nat.testBit_succ]
      have e2 : (2 * cz l x + (bif Nat.testBit x z then 1 else 0)) / 2 = cz l x := by
        cases Nat.testBit x z <;> simp <;> omega
      rw [e2]
      exact ih t (by simpa using h) (by simpa using h2)

def FZ : ℕ := 2 ^ ZZ.length - 1

def matL : List ℕ → ℕ
  | [] => 0
  | r :: l => Nat.lor r (Nat.shiftLeft (matL l) 32)

theorem matL_bit : ∀ (l : List ℕ), (∀ r ∈ l, ∀ t, r.testBit t = true → t < 32) → ∀ i,
    (matL l).testBit i = true → i / 32 < l.length ∧ (l.getD (i / 32) 0).testBit (i % 32) = true := by
  intro l
  induction l with
  | nil => intro _ i h; simp [matL] at h
  | cons r l ih =>
    intro hl i h
    have h : (r ||| (matL l) <<< 32).testBit i = true := h
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have hi := hl r List.mem_cons_self i h
      rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      exact ⟨by simp, by simpa using h⟩
    · have := ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) _ h2
      have e1 : i / 32 = (i - 32) / 32 + 1 := by omega
      have e2 : i % 32 = (i - 32) % 32 := by omega
      rw [e1, e2]
      exact ⟨by simpa using this.1, by simpa using this.2⟩

def ns (x : ℕ) : ℕ := matL (OO.map fun p => bif Nat.testBit x p then cz ZZ x else FZ)
def nsp (x : ℕ) : ℕ := matL (OO.map fun p => bif Nat.testBit x p then cz ZZ x else Nat.xor FZ (cz ZZ x))
def P0 : ℕ := matL (OO.map fun _ => FZ)

theorem FZ_bit (t : ℕ) (h : FZ.testBit t = true) : t < ZZ.length := by
  unfold FZ at h
  rw [Nat.testBit_two_pow_sub_one] at h
  simpa using h

theorem ns_bit (x i : ℕ) (h : (ns x).testBit i = true) : V i ∧
    ¬ (x.testBit (po i) = true ∧ x.testBit (zo i) = false) := by
  have hr : ∀ r ∈ OO.map (fun p => bif Nat.testBit x p then cz ZZ x else FZ), ∀ t,
      r.testBit t = true → t < ZZ.length := by
    intro r hr t ht
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    cases hp : Nat.testBit x p
    · rw [hp] at ht; exact FZ_bit t ht
    · rw [hp] at ht; exact (cz_bit x ZZ t ht).1
  obtain ⟨h1, h2⟩ := matL_bit _ (fun r hr' t ht => by
    have := hr r hr' t ht; have := ZZ_len; omega) i h
  rw [List.length_map] at h1
  have e : (OO.map (fun p => bif Nat.testBit x p then cz ZZ x else FZ)).getD (i / 32) 0 =
      (bif Nat.testBit x (po i) then cz ZZ x else FZ) := by
    unfold po
    rw [List.getD_eq_getElem _ _ (by simpa using h1), List.getD_eq_getElem _ _ h1, List.getElem_map]
  have hlt : i % 32 < ZZ.length := by
    apply hr _ _ _ h2
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]
    exact List.getElem_mem _
  refine ⟨⟨h1, hlt⟩, ?_⟩
  rintro ⟨h3, h4⟩
  rw [e, h3] at h2
  have := (cz_bit x ZZ _ h2).2
  unfold zo at h4
  rw [h4] at this; exact absurd this (by simp)

theorem nsp_bit (x i : ℕ) (h : (nsp x).testBit i = true) : V i ∧
    x.testBit (po i) = x.testBit (zo i) := by
  have hx : ∀ t, (Nat.xor FZ (cz ZZ x)).testBit t = (FZ.testBit t ^^ (cz ZZ x).testBit t) := fun t =>
    Nat.testBit_xor ..
  have hr : ∀ r ∈ OO.map (fun p => bif Nat.testBit x p then cz ZZ x else Nat.xor FZ (cz ZZ x)), ∀ t,
      r.testBit t = true → t < ZZ.length := by
    intro r hr t ht
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    cases hp : Nat.testBit x p
    · rw [hp, Bool.cond_false, hx t] at ht
      cases hF : FZ.testBit t
      · rw [hF, Bool.false_xor] at ht; exact (cz_bit x ZZ t ht).1
      · exact FZ_bit t hF
    · rw [hp] at ht; exact (cz_bit x ZZ t ht).1
  obtain ⟨h1, h2⟩ := matL_bit _ (fun r hr' t ht => by
    have := hr r hr' t ht; have := ZZ_len; omega) i h
  rw [List.length_map] at h1
  have e : (OO.map (fun p => bif Nat.testBit x p then cz ZZ x else Nat.xor FZ (cz ZZ x))).getD (i / 32) 0 =
      (bif Nat.testBit x (po i) then cz ZZ x else Nat.xor FZ (cz ZZ x)) := by
    unfold po
    rw [List.getD_eq_getElem _ _ (by simpa using h1), List.getD_eq_getElem _ _ h1, List.getElem_map]
  have hlt : i % 32 < ZZ.length := by
    apply hr _ _ _ h2
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]
    exact List.getElem_mem _
  refine ⟨⟨h1, hlt⟩, ?_⟩
  rw [e] at h2
  cases hp : x.testBit (po i)
  · rw [hp, Bool.cond_false, hx] at h2
    have hF : FZ.testBit (i % 32) = true := by
      unfold FZ; rw [Nat.testBit_two_pow_sub_one]; simpa using hlt
    rw [hF, Bool.true_xor, Bool.not_eq_true'] at h2
    cases hz : x.testBit (zo i)
    · rfl
    · exfalso
      have := cz_of x ZZ (i % 32) hlt hz
      rw [this] at h2; exact absurd h2 (by simp)
  · rw [hp, Bool.cond_true] at h2
    exact ((cz_bit x ZZ _ h2).2).symm

theorem P0_bit (i : ℕ) (h : P0.testBit i = true) : V i := by
  have hr : ∀ r ∈ OO.map (fun _ : ℕ => FZ), ∀ t, r.testBit t = true → t < ZZ.length := by
    intro r hr t ht
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    exact FZ_bit t ht
  obtain ⟨h1, h2⟩ := matL_bit _ (fun r hr' t ht => by
    have := hr r hr' t ht; have := ZZ_len; omega) i h
  refine ⟨by simpa using h1, hr _ ?_ _ h2⟩
  rw [List.getD_eq_getElem _ _ h1]
  exact List.getElem_mem _

def nsl (l : List ℕ) : ℕ := l.foldr (fun x acc => Nat.land x acc) (2 ^ 512 - 1)

theorem nsl_bit (l : List ℕ) (i : ℕ) (h : (nsl l).testBit i = true) :
    ∀ x ∈ l, x.testBit i = true := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h' := land_bit x (nsl l) i h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h'.1
    · exact ih h'.2 y hy

def frc {α : Type} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (Nat.succ n)

theorem frc_eq {α : Type} (x : ℕ) (k : ℕ → α) : frc x k = k x := by cases x <;> rfl

def frcl {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | x :: l, k => frc x fun x => frcl l fun l => k (x :: l)

theorem frcl_eq {α : Type} : ∀ (l : List ℕ) (k : List ℕ → α), frcl l k = k l := by
  intro l
  induction l with
  | nil => intro k; rfl
  | cons x l ih => intro k; simp only [frcl, frc_eq, ih]

def splits : List ℕ → List (List ℕ × List ℕ)
  | [] => [([], [])]
  | x :: l => (splits l).flatMap fun s => [(x :: s.1, s.2), (s.1, x :: s.2)]

theorem mem_splits (c : ℕ → Bool) (v : ℕ → ℕ) (l : List ℕ) :
    ((l.filter c).map v, (l.filter fun i => !c i).map v) ∈ splits (l.map v) := by
  induction l with
  | nil => simp [splits]
  | cons x l ih =>
    simp only [List.map_cons, splits, List.mem_flatMap]
    refine ⟨_, ih, ?_⟩
    cases hx : c x <;> simp [hx]

def rowc (P a b : ℕ) : Bool := Nat.beq (Nat.land (rowf (Nat.land P a)) (rowf (Nat.land P b))) 0
def colc (P a b : ℕ) : Bool := Nat.beq (Nat.land (colf (Nat.land P a)) (colf (Nat.land P b))) 0

def go (rec : List ℕ → ℕ → Bool) (P : ℕ) : List ℕ → List ℕ → ℕ → List ℕ → ℕ → Bool
  | [], A, a, B, b => !B.isEmpty &&
      ((rowc P a b && (rec A (Nat.land P (rowf (Nat.land P b))) &&
          rec B (Nat.land P (rowf (Nat.land P a))))) ||
       (colc P a b && (rec A (Nat.land P (colf (Nat.land P b))) &&
          rec B (Nat.land P (colf (Nat.land P a))))))
  | x :: l, A, a, B, b =>
      (rowc P (Nat.land a (nsl (x :: l))) (Nat.land b (nsl (x :: l))) ||
       colc P (Nat.land a (nsl (x :: l))) (Nat.land b (nsl (x :: l)))) &&
      (go rec P l (x :: A) (Nat.land x a) B b || go rec P l A a (x :: B) (Nat.land x b))

def q : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => false
  | f + 1, x :: l, P =>
    Nat.beq P 0 || (Nat.beq (Nat.land P (nsl (x :: l))) 0 && (l.isEmpty ||
      go (q f) P l [x] (nsl [x]) [] (nsl [])))

def gen : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, x :: l => bif l.isEmpty then [x] else
    (splits l).flatMap fun s => bif s.2.isEmpty then [] else
      (gen f (x :: s.1)).flatMap fun a => (gen f s.2).flatMap fun b =>
        frc (Nat.land a b) fun x => frc (Nat.lor a b) fun y => [x, y]

def Sem (P : ℕ) (u : ℕ → Bool) : Prop := ∀ i, P.testBit i = true →
  V i ∧ u (po i) = true ∧ u (zo i) = false

def Enum (l : List ℕ) (S : ℕ) : Prop := ∀ i, i ∈ l ↔ S.testBit i = true

theorem beq_zero (x : ℕ) (h : ∀ i, x.testBit i = true → False) : Nat.beq x 0 = true := by
  have : x = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.zero_testBit]
    by_contra hne
    exact h i (by simpa using hne)
  rw [this]; rfl

def Bad (P : ℕ) (u : ℕ → Bool) (x : ℕ) : Prop := ∀ i, x.testBit i = true → P.testBit i = true ∧
  ¬ (u (po i) = true ∧ u (zo i) = false)

def Bp (nu : ℕ → ℕ) (S : ℕ) (u : ℕ → Bool) : Prop := ∀ P x, (∀ i, x.testBit i = true →
  P.testBit i = true ∧ ∀ j, S.testBit j = true → (nu j).testBit i = true) → Bad P u x

theorem or_cond (P : ℕ) (a b : ℕ → Bool) (x y : ℕ) (hP : Sem P (fun p => a p || b p)) (hx : Bad P a x) (hy : Bad P b y) :
    Nat.beq (Nat.land (rowf x) (rowf y)) 0 = true ∧ Sem (Nat.land P (rowf y)) a ∧
      Sem (Nat.land P (rowf x)) b := by
  have c1 : ∀ i, (rowf x).testBit i = true → a (po i) = false := by
    intro i hc
    obtain ⟨j, hj, he⟩ := rowf_bit _ _ hc
    have h1 := hx j hj
    have h2 := (hP j h1.1).2
    simp only [Bool.or_eq_false_iff] at h2
    have e : po i = po j := by unfold po; rw [he]
    rw [e]
    by_contra h3
    exact h1.2 ⟨by simpa using h3, h2.2.1⟩
  have c2 : ∀ i, (rowf y).testBit i = true → b (po i) = false := by
    intro i hc
    obtain ⟨j, hj, he⟩ := rowf_bit _ _ hc
    have h1 := hy j hj
    have h2 := (hP j h1.1).2
    simp only [Bool.or_eq_false_iff] at h2
    have e : po i = po j := by unfold po; rw [he]
    rw [e]
    by_contra h3
    exact h1.2 ⟨by simpa using h3, h2.2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · apply beq_zero
    intro i hi
    have hi := land_bit _ _ _ hi
    have h1 := c1 i hi.1
    have h2 := c2 i hi.2
    obtain ⟨j, hj, he⟩ := rowf_bit _ _ hi.1
    have h3 := (hP j (hx j hj).1).2.1
    have e : po j = po i := by unfold po; rw [he]
    simp only [e, h1, h2] at h3
    exact absurd h3 (by simp)
  · intro i hi
    have hi := land_bit _ _ _ hi
    have h2 := hP i hi.1
    simp only [Bool.or_eq_false_iff, Bool.or_eq_true] at h2
    refine ⟨h2.1, ?_, h2.2.2.1⟩
    have h3 := c2 i hi.2
    simpa [h3] using h2.2.1
  · intro i hi
    have hi := land_bit _ _ _ hi
    have h2 := hP i hi.1
    simp only [Bool.or_eq_false_iff, Bool.or_eq_true] at h2
    refine ⟨h2.1, ?_, h2.2.2.2⟩
    have h3 := c1 i hi.2
    simpa [h3] using h2.2.1

theorem and_cond (P : ℕ) (a b : ℕ → Bool) (x y : ℕ) (hP : Sem P (fun p => a p && b p)) (hx : Bad P a x) (hy : Bad P b y) :
    Nat.beq (Nat.land (colf x) (colf y)) 0 = true ∧ Sem (Nat.land P (colf y)) a ∧
      Sem (Nat.land P (colf x)) b := by
  have c1 : ∀ i, (colf x).testBit i = true → a (zo i) = true := by
    intro i hc
    obtain ⟨j, hj, he⟩ := colf_bit _ _ hc
    have h1 := hx j hj
    have h2 := (hP j h1.1).2
    simp only [Bool.and_eq_true] at h2
    have e : zo i = zo j := by unfold zo; rw [he]
    rw [e]
    by_contra h3
    exact h1.2 ⟨h2.1.1, by simpa using h3⟩
  have c2 : ∀ i, (colf y).testBit i = true → b (zo i) = true := by
    intro i hc
    obtain ⟨j, hj, he⟩ := colf_bit _ _ hc
    have h1 := hy j hj
    have h2 := (hP j h1.1).2
    simp only [Bool.and_eq_true] at h2
    have e : zo i = zo j := by unfold zo; rw [he]
    rw [e]
    by_contra h3
    exact h1.2 ⟨h2.1.2, by simpa using h3⟩
  refine ⟨?_, ?_, ?_⟩
  · apply beq_zero
    intro i hi
    have hi := land_bit _ _ _ hi
    have h1 := c1 i hi.1
    have h2 := c2 i hi.2
    obtain ⟨j, hj, he⟩ := colf_bit _ _ hi.1
    have h3 := (hP j (hx j hj).1).2.2
    have e : zo j = zo i := by unfold zo; rw [he]
    simp only [e, h1, h2] at h3
    exact absurd h3 (by simp)
  · intro i hi
    have hi := land_bit _ _ _ hi
    have h2 := hP i hi.1
    simp only [Bool.and_eq_true] at h2
    refine ⟨h2.1, h2.2.1.1, ?_⟩
    have h3 := c2 i hi.2
    simpa [h3] using h2.2.2
  · intro i hi
    have hi := land_bit _ _ _ hi
    have h2 := hP i hi.1
    simp only [Bool.and_eq_true] at h2
    refine ⟨h2.1, h2.2.1.2, ?_⟩
    have h3 := c1 i hi.2
    simpa [h3] using h2.2.2

theorem go_true (nu : ℕ → ℕ) (f P A B : ℕ) (a b : ℕ → Bool)
    (hAB : ∀ i, A.testBit i = true → B.testBit i = false) (hAs : Bp nu A a) (hBs : Bp nu B b)
    (hBne : ∃ z, B.testBit z = true)
    (hP : Sem P (fun p => a p && b p) ∨ Sem P (fun p => a p || b p))
    (qA : ∀ l, Enum l A → l.Nodup → l.length ≤ f → ∀ P', Sem P' a →
      q f (l.map nu) P' = true)
    (qB : ∀ l, Enum l B → l.Nodup → l.length ≤ f → ∀ P', Sem P' b →
      q f (l.map nu) P' = true) :
    ∀ l LA LB : List ℕ, (∀ i ∈ LA, A.testBit i = true) → (∀ i ∈ LB, B.testBit i = true) →
      (∀ i, A.testBit i = true → i ∈ LA ∨ i ∈ l) → (∀ i, B.testBit i = true → i ∈ LB ∨ i ∈ l) →
      (∀ i ∈ l, A.testBit i = true ∨ B.testBit i = true) → LA.Nodup → LB.Nodup → l.Nodup →
      (∀ i ∈ l, i ∉ LA ∧ i ∉ LB) → 1 ≤ LA.length → LA.length + LB.length + l.length ≤ f + 1 →
      go (q f) P (l.map nu) (LA.map nu)
        (nsl (LA.map nu)) (LB.map nu)
        (nsl (LB.map nu)) = true := by
  intro l
  induction l with
  | nil =>
    intro LA LB hA hB hA' hB' _ nA nB _ _ h1 hlen
    have eA : Enum LA A := fun i => ⟨hA i, fun h => (hA' i h).resolve_right (by simp)⟩
    have eB : Enum LB B := fun i => ⟨hB i, fun h => (hB' i h).resolve_right (by simp)⟩
    obtain ⟨z, hz⟩ := hBne
    have hzB := (eB z).mpr hz
    have hl2 : 1 ≤ LB.length := List.length_pos_of_mem hzB
    simp only [List.length_nil] at hlen
    have bA : Bad P a (Nat.land P (nsl (LA.map nu))) :=
      hAs P _ (fun i hi => by
        have hi := land_bit _ _ _ hi
        exact ⟨hi.1, fun j hj => nsl_bit _ _ hi.2 _
          (List.mem_map_of_mem (f := nu) ((eA j).mpr hj))⟩)
    have bB : Bad P b (Nat.land P (nsl (LB.map nu))) :=
      hBs P _ (fun i hi => by
        have hi := land_bit _ _ _ hi
        exact ⟨hi.1, fun j hj => nsl_bit _ _ hi.2 _
          (List.mem_map_of_mem (f := nu) ((eB j).mpr hj))⟩)
    have hne : (LB.map nu).isEmpty = false := by
      cases hc : LB with
      | nil => rw [hc] at hl2; simp at hl2
      | cons => rfl
    simp only [List.map_nil, go, hne, Bool.not_false, Bool.true_and, Bool.or_eq_true,
      Bool.and_eq_true]
    rcases hP with hP | hP
    · right
      obtain ⟨h1', h2, h3⟩ := and_cond P a b _ _ hP bA bB
      exact ⟨h1', qA LA eA nA (by omega) _ h2, qB LB eB nB (by omega) _ h3⟩
    · left
      obtain ⟨h1', h2, h3⟩ := or_cond P a b _ _ hP bA bB
      exact ⟨h1', qA LA eA nA (by omega) _ h2, qB LB eB nB (by omega) _ h3⟩
  | cons x l ih =>
    intro LA LB hA hB hA' hB' hl nA nB nl hdj h1 hlen
    have nl' := List.nodup_cons.mp nl
    simp only [List.length_cons] at hlen
    have bd : ∀ (S : ℕ) (m : ℕ → Bool) (L : List ℕ), Bp nu S m → (∀ i, S.testBit i = true → i ∈ L ∨ i ∈ x :: l) →
        Bad P m (Nat.land P (Nat.land (nsl (L.map nu))
          (nsl ((x :: l).map nu)))) := by
      intro S m L hs hS
      refine hs P _ (fun i hi => ?_)
      have hi := land_bit _ _ _ hi
      have hi2 := land_bit _ _ _ hi.2
      refine ⟨hi.1, fun j hj => ?_⟩
      rcases hS j hj with h | h
      · exact nsl_bit _ _ hi2.1 _ (List.mem_map_of_mem (f := nu) h)
      · exact nsl_bit _ _ hi2.2 _ (List.mem_map_of_mem (f := nu) h)
    have bA := bd A a LA hAs hA'
    have bB := bd B b LB hBs hB'
    simp only [List.map_cons] at bA bB ⊢
    rw [go, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true]
    constructor
    · rcases hP with hP | hP
      · right; exact (and_cond P a b _ _ hP bA bB).1
      · left; exact (or_cond P a b _ _ hP bA bB).1
    · have hxd := hdj x List.mem_cons_self
      rcases hl x List.mem_cons_self with hx | hx
      · left
        have := ih (x :: LA) LB (by
            intro i hi; rcases List.mem_cons.mp hi with rfl | hi
            · exact hx
            · exact hA i hi) hB (by
            intro i hi; rcases hA' i hi with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · rcases List.mem_cons.mp h with rfl | h
              · exact Or.inl List.mem_cons_self
              · exact Or.inr h) (by
            intro i hi; rcases hB' i hi with h | h
            · exact Or.inl h
            · rcases List.mem_cons.mp h with rfl | h
              · rw [hAB _ hx] at hi; exact absurd hi (by simp)
              · exact Or.inr h) (fun i hi => hl i (List.mem_cons_of_mem _ hi))
          (List.nodup_cons.mpr ⟨hxd.1, nA⟩) nB nl'.2 (by
            intro i hi
            have h2 := hdj i (List.mem_cons_of_mem _ hi)
            refine ⟨fun h => ?_, h2.2⟩
            rcases List.mem_cons.mp h with rfl | h
            · exact nl'.1 hi
            · exact h2.1 h) (by simp) (by simp only [List.length_cons]; omega)
        simp only [List.map_cons] at this
        exact this
      · right
        have := ih LA (x :: LB) hA (by
            intro i hi; rcases List.mem_cons.mp hi with rfl | hi
            · exact hx
            · exact hB i hi) (by
            intro i hi; rcases hA' i hi with h | h
            · exact Or.inl h
            · rcases List.mem_cons.mp h with rfl | h
              · rw [hAB _ hi] at hx; exact absurd hx (by simp)
              · exact Or.inr h) (by
            intro i hi; rcases hB' i hi with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · rcases List.mem_cons.mp h with rfl | h
              · exact Or.inl List.mem_cons_self
              · exact Or.inr h) (fun i hi => hl i (List.mem_cons_of_mem _ hi))
          nA (List.nodup_cons.mpr ⟨hxd.2, nB⟩) nl'.2 (by
            intro i hi
            have h2 := hdj i (List.mem_cons_of_mem _ hi)
            refine ⟨h2.1, fun h => ?_⟩
            rcases List.mem_cons.mp h with rfl | h
            · exact nl'.1 hi
            · exact h2.2 h) h1 (by simp only [List.length_cons]; omega)
        simp only [List.map_cons] at this
        exact this

def Gd (nu : ℕ → ℕ) (S : ℕ) (u : ℕ → Bool) : Prop := (∃ i, S.testBit i = true) ∧ Bp nu S u ∧
  ∀ l, Enum l S → l.Nodup → ∀ f, l.length ≤ f → ∀ P, Sem P u → q f (l.map nu) P = true

theorem enum_one (i : ℕ) (l : List ℕ) (hl : Enum l (2 ^ i)) (hn : l.Nodup) : l = [i] := by
  have hb : ∀ j, (2 ^ i).testBit j = true ↔ j = i := by
    intro j; rw [Nat.testBit_two_pow]; simp [eq_comm]
  have : l.Perm [i] := (List.perm_ext_iff_of_nodup hn (by simp)).mpr
    (fun j => by rw [hl j, hb j]; simp)
  exact List.perm_singleton.mp this

theorem Gd_leaf (nu : ℕ → ℕ) (i : ℕ) (u : ℕ → Bool)
    (h : ∀ t, (nu i).testBit t = true → ¬ (u (po t) = true ∧ u (zo t) = false)) :
    Gd nu (2 ^ i) u := by
  have hb : ∀ j, (2 ^ i).testBit j = true ↔ j = i := by
    intro j; rw [Nat.testBit_two_pow]; simp [eq_comm]
  refine ⟨⟨i, (hb i).mpr rfl⟩, ?_, ?_⟩
  · intro P x hx t ht
    exact ⟨(hx t ht).1, h t ((hx t ht).2 i ((hb i).mpr rfl))⟩
  · intro l hl hn f hf P hP
    have hl' := enum_one i l hl hn
    rw [hl'] at hf ⊢
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have h0 : Nat.beq (Nat.land P (nsl ([i].map nu))) 0 = true := by
      apply beq_zero
      intro j hj
      have hj := land_bit _ _ _ hj
      have h1 := nsl_bit _ _ hj.2 (nu i) (by simp)
      exact h j h1 (hP j hj.1).2
    simp only [List.map_cons, List.map_nil] at h0 ⊢
    rw [q, h0]
    simp

theorem Gd_half (nu : ℕ → ℕ) (A B : ℕ) (a b : ℕ → Bool)
    (h : ∀ i, A.testBit i = true → B.testBit i = false) (hA : Gd nu A a) (hB : Gd nu B b)
    (x : ℕ) (l : List ℕ) (hl : Enum (x :: l) (A ||| B)) (hn : (x :: l).Nodup)
    (hx : A.testBit x = true) (f : ℕ) (hf : (x :: l).length ≤ f) (P : ℕ)
    (hP : Sem P (fun p => a p && b p) ∨ Sem P (fun p => a p || b p)) :
    q f ((x :: l).map nu) P = true := by
  obtain ⟨_, hAs, hAq⟩ := hA
  obtain ⟨⟨z, hz⟩, hBs, hBq⟩ := hB
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
  have hor : ∀ i, (A ||| B).testBit i = true ↔ A.testBit i = true ∨ B.testBit i = true := by
    intro i; rw [Nat.testBit_or, Bool.or_eq_true]
  have hN := List.nodup_cons.mp hn
  have hAl : ∀ i, A.testBit i = true → i ∈ x :: l := fun i hi =>
    (hl i).mpr ((hor i).mpr (Or.inl hi))
  have hBl : ∀ i, B.testBit i = true → i ∈ x :: l := fun i hi =>
    (hl i).mpr ((hor i).mpr (Or.inr hi))
  have h0 : Nat.beq (Nat.land P (nsl ((x :: l).map nu))) 0 = true := by
    apply beq_zero
    intro i hi
    have key : ∀ S u, Bp nu S u → (∀ j, S.testBit j = true → j ∈ x :: l) →
        ¬ (u (po i) = true ∧ u (zo i) = false) := by
      intro S u hs hS
      refine (hs P (Nat.land P (nsl ((x :: l).map nu))) (fun t ht => ?_) i hi).2
      have ht := land_bit _ _ _ ht
      exact ⟨ht.1, fun j hj => nsl_bit _ _ ht.2 _ (List.mem_map_of_mem (f := nu) (hS j hj))⟩
    have kA := key A a hAs hAl
    have kB := key B b hBs hBl
    have hi := land_bit _ _ _ hi
    rcases hP with hP | hP
    · have := (hP i hi.1).2
      simp only [Bool.and_eq_true, Bool.and_eq_false_iff] at this
      rcases this.2 with h3 | h3
      · exact kA ⟨this.1.1, h3⟩
      · exact kB ⟨this.1.2, h3⟩
    · have := (hP i hi.1).2
      simp only [Bool.or_eq_true, Bool.or_eq_false_iff] at this
      rcases this.1 with h3 | h3
      · exact kA ⟨h3, this.2.1⟩
      · exact kB ⟨h3, this.2.2⟩
  by_cases hlne : l = []
  · subst hlne
    simp only [List.map_cons, List.map_nil] at h0 ⊢
    rw [q, h0]
    simp
  · have hgo := go_true nu f P A B a b h hAs hBs ⟨z, hz⟩ hP
      (fun l hl hn hf P' hP' => hAq l hl hn f hf P' hP')
      (fun l hl hn hf P' hP' => hBq l hl hn f hf P' hP') l [x] []
      (by intro i hi; rw [List.mem_singleton] at hi; rw [hi]; exact hx) (by simp)
      (by
        intro i hi
        rcases List.mem_cons.mp (hAl i hi) with h1 | h1
        · exact Or.inl (by rw [h1]; simp)
        · exact Or.inr h1)
      (by
        intro i hi
        rcases List.mem_cons.mp (hBl i hi) with h1 | h1
        · have := h x hx
          rw [h1, this] at hi; exact absurd hi (by simp)
        · exact Or.inr h1)
      (fun i hi => (hor i).mp ((hl i).mp (List.mem_cons_of_mem _ hi)))
      (by simp) (by simp) hN.2
      (fun i hi => ⟨fun h1 => by rw [List.mem_singleton] at h1; exact hN.1 (h1 ▸ hi), by simp⟩)
      (by simp) (by simp at hf ⊢; omega)
    simp only [List.map_cons, List.map_nil] at hgo h0 ⊢
    rw [q, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true]
    exact Or.inr ⟨h0, Or.inr hgo⟩

theorem Gd_step (nu : ℕ → ℕ) (A B : ℕ) (a b : ℕ → Bool)
    (h : ∀ i, A.testBit i = true → B.testBit i = false) (hA : Gd nu A a) (hB : Gd nu B b) :
    Gd nu (A ||| B) (fun p => a p && b p) ∧ Gd nu (A ||| B) (fun p => a p || b p) := by
  have h' : ∀ i, B.testBit i = true → A.testBit i = false := by
    intro i hi
    by_contra hne
    have := h i (by simpa using hne)
    rw [this] at hi; exact absurd hi (by simp)
  have both : ∀ l, Enum l (A ||| B) → l.Nodup → ∀ f, l.length ≤ f → ∀ P,
      (Sem P (fun p => a p && b p) ∨ Sem P (fun p => a p || b p)) → q f (l.map nu) P = true := by
    intro l hl hn f hf P hP
    match l, hl, hn, hf with
    | [], hl, _, _ =>
      obtain ⟨i, hi⟩ := hA.1
      have := (hl i).mpr (by rw [Nat.testBit_or, hi]; rfl)
      simp at this
    | x :: l, hl, hn, hf =>
      have hx := (hl x).mp List.mem_cons_self
      rw [Nat.testBit_or, Bool.or_eq_true] at hx
      rcases hx with hx | hx
      · exact Gd_half nu A B a b h hA hB x l hl hn hx f hf P hP
      · refine Gd_half nu B A b a h' hB hA x l (by rw [Nat.or_comm]; exact hl) hn hx f hf P ?_
        simpa only [Bool.and_comm, Bool.or_comm] using hP
  obtain ⟨⟨i0, hi0⟩, hAs, _⟩ := hA
  obtain ⟨_, hBs, _⟩ := hB
  have hex : ∃ i, (A ||| B).testBit i = true := ⟨i0, by rw [Nat.testBit_or, hi0]; rfl⟩
  have sA : ∀ P x, (∀ i, x.testBit i = true → P.testBit i = true ∧
      ∀ j, (A ||| B).testBit j = true → (nu j).testBit i = true) → Bad P a x := fun P x hx =>
    hAs P x (fun i hi => ⟨(hx i hi).1, fun j hj => (hx i hi).2 j (by rw [Nat.testBit_or, hj]; rfl)⟩)
  have sB : ∀ P x, (∀ i, x.testBit i = true → P.testBit i = true ∧
      ∀ j, (A ||| B).testBit j = true → (nu j).testBit i = true) → Bad P b x := fun P x hx =>
    hBs P x (fun i hi => ⟨(hx i hi).1, fun j hj => (hx i hi).2 j (by rw [Nat.testBit_or, hj]; simp)⟩)
  refine ⟨⟨hex, ?_, fun l hl hn f hf P hP => both l hl hn f hf P (Or.inl hP)⟩,
    ⟨hex, ?_, fun l hl hn f hf P hP => both l hl hn f hf P (Or.inr hP)⟩⟩
  · intro P x hx i hi
    refine ⟨(hx i hi).1, ?_⟩
    rintro ⟨h1, h2⟩
    simp only [Bool.and_eq_true, Bool.and_eq_false_iff] at h1 h2
    rcases h2 with h2 | h2
    · exact (sA P x hx i hi).2 ⟨h1.1, h2⟩
    · exact (sB P x hx i hi).2 ⟨h1.2, h2⟩
  · intro P x hx i hi
    refine ⟨(hx i hi).1, ?_⟩
    rintro ⟨h1, h2⟩
    simp only [Bool.or_eq_true, Bool.or_eq_false_iff] at h1 h2
    rcases h1 with h1 | h1
    · exact (sA P x hx i hi).2 ⟨h1, h2.1⟩
    · exact (sB P x hx i hi).2 ⟨h1, h2.2⟩

theorem po_lt (i : ℕ) : po i < 25 := by
  unfold po
  by_cases h : i / 32 < OO.length
  · exact (OO_ok _ h).1
  · rw [List.getD_eq_default _ _ (by omega)]; norm_num

theorem zo_lt (i : ℕ) : zo i < 25 := by
  unfold zo
  by_cases h : i % 32 < ZZ.length
  · exact (ZZ_ok _ h).1
  · rw [List.getD_eq_default _ _ (by omega)]; norm_num

theorem po_ok (i : ℕ) (h : V i) : po i < 25 ∧ MM.testBit (po i) = true := OO_ok _ h.1
theorem zo_ok (i : ℕ) (h : V i) : zo i < 25 ∧ MM.testBit (zo i) = false := ZZ_ok _ h.2

def labs (K S : ℕ) : List ℕ := (List.range K).filter (Nat.testBit S)

theorem labs_enum (K S : ℕ) (hS : ∀ i, S.testBit i = true → i < K) : Enum (labs K S) S := by
  intro i
  unfold labs
  rw [List.mem_filter, List.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨hS i h, h⟩⟩

theorem labs_nodup (K S : ℕ) : (labs K S).Nodup := List.Nodup.filter _ List.nodup_range

theorem labs_len (K S : ℕ) : (labs K S).length ≤ K := by
  unfold labs
  refine (List.length_filter_le _ _).trans ?_
  simp

def xt (lv : ℕ → ℕ) (K z i : ℕ) : ℕ := bif Nat.blt i K then lv i else z

theorem xt_eq (lv : ℕ → ℕ) (K z : ℕ) : xt lv K z = ext lv K z := by
  funext i
  unfold xt ext
  by_cases h : i < K
  · have : Nat.blt i K = true := by rw [Nat.blt_eq]; exact h
    simp [this, h]
  · have : Nat.blt i K = false := by
      rw [Bool.eq_false_iff]; intro h'; rw [Nat.blt_eq] at h'; exact h h'
    simp [this, h]

def nw (K D Sc : ℕ) : ℕ := Nat.lor (Nat.xor D Sc) (Nat.lor (2 ^ K) (2 ^ (K + 1)))

theorem nw_bit (K D Sc : ℕ) (hSc : ∀ i, Sc.testBit i = true → D.testBit i = true) (i : ℕ) :
    (nw K D Sc).testBit i = true ↔ (D.testBit i = true ∧ Sc.testBit i = false) ∨ i = K ∨ i = K + 1 := by
  change ((D ^^^ Sc) ||| (2 ^ K ||| 2 ^ (K + 1))).testBit i = true ↔ _
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_xor, Bool.or_eq_true, Bool.or_eq_true,
    Nat.testBit_two_pow, Nat.testBit_two_pow, decide_eq_true_eq, decide_eq_true_eq]
  have e : ((D.testBit i ^^ Sc.testBit i) = true) ↔ (D.testBit i = true ∧ Sc.testBit i = false) := by
    cases hs : Sc.testBit i
    · simp
    · rw [hSc i hs]; simp
  rw [e, eq_comm (a := K), eq_comm (a := K + 1)]

theorem Fam_one (ng : Bool) (lv : ℕ → ℕ) (K D o : ℕ) (val : ℕ → ℕ → Bool)
    (h : Fam ng lv K (fun i => D.testBit i = true) {o} val) :
    ∃ m, RO ng lv K D m ∧ ∀ p < 25, m.testBit p = val o p := by
  obtain ⟨S, m, hRO, hval, _, hun⟩ := h
  have hS : S o = D := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Bool.eq_iff_iff]
    have := hun i
    simpa using this
  have hR := hRO o (by simp)
  rw [hS] at hR
  exact ⟨m o, hR, hval o (by simp)⟩

def Sp (lv : ℕ → ℕ) (S m : ℕ) : Prop := ∀ p r, m.testBit p = true → m.testBit r = false →
  ∃ j, S.testBit j = true ∧ (lv j).testBit p = true ∧ (lv j).testBit r = false

theorem RO_Sp (lv : ℕ → ℕ) (K S m : ℕ) (h : RO false lv K S m) : Sp lv S m := by
  refine h (Sp lv) ?_ ?_ (by simp)
  · intro i _ p r h1 h2
    exact ⟨i, by rw [Nat.testBit_two_pow]; simp, h1, h2⟩
  · intro A B a b _ hA hB
    constructor
    · intro p r h1 h2
      rw [Nat.testBit_and, Bool.and_eq_true] at h1
      rw [Nat.testBit_and, Bool.and_eq_false_iff] at h2
      rcases h2 with h2 | h2
      · obtain ⟨j, hj, h3⟩ := hA p r h1.1 h2
        exact ⟨j, by rw [Nat.testBit_or, hj]; rfl, h3⟩
      · obtain ⟨j, hj, h3⟩ := hB p r h1.2 h2
        exact ⟨j, by rw [Nat.testBit_or, hj]; simp, h3⟩
    · intro p r h1 h2
      rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at h2
      rcases h1 with h1 | h1
      · obtain ⟨j, hj, h3⟩ := hA p r h1 h2.1
        exact ⟨j, by rw [Nat.testBit_or, hj]; rfl, h3⟩
      · obtain ⟨j, hj, h3⟩ := hB p r h1 h2.2
        exact ⟨j, by rw [Nat.testBit_or, hj]; simp, h3⟩

theorem RO_Gd (lv : ℕ → ℕ) (K S m : ℕ) (h : RO false lv K S m) :
    Gd (fun i => ns (lv i)) S (fun p => m.testBit p) := by
  refine h (fun S m => Gd (fun i => ns (lv i)) S (fun p => m.testBit p)) ?_ ?_ (by simp)
  · intro i _
    exact Gd_leaf _ i _ (fun t ht => (ns_bit _ _ ht).2)
  · intro A B a b hd hA hB
    have := Gd_step _ A B _ _ hd hA hB
    simp only [Nat.testBit_and, Nat.testBit_or]
    exact this

theorem split_enum (A B : ℕ) (h : ∀ i, A.testBit i = true → B.testBit i = false) (l : List ℕ)
    (hl : Enum l (A ||| B)) : Enum (l.filter fun i => A.testBit i) A ∧
      Enum (l.filter fun i => !A.testBit i) B := by
  have hor : ∀ i, (A ||| B).testBit i = true ↔ A.testBit i = true ∨ B.testBit i = true := by
    intro i; rw [Nat.testBit_or, Bool.or_eq_true]
  constructor
  · intro i
    rw [List.mem_filter]
    exact ⟨fun h => h.2, fun hi => ⟨(hl i).mpr ((hor i).mpr (Or.inl hi)), hi⟩⟩
  · intro i
    rw [List.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      rcases (hor i).mp ((hl i).mp h1) with h3 | h3
      · simp [h3] at h2
      · exact h3
    · intro hi
      have hiA : A.testBit i = false := by
        by_contra hne
        have := h i (by simpa using hne)
        rw [this] at hi; exact absurd hi (by simp)
      exact ⟨(hl i).mpr ((hor i).mpr (Or.inr hi)), by simp [hiA]⟩

theorem enum_ne (S : ℕ) (l : List ℕ) (hl : Enum l S) (hS : ∃ i, S.testBit i = true) : l ≠ [] := by
  obtain ⟨i, hi⟩ := hS
  exact List.ne_nil_of_mem ((hl i).mpr hi)

theorem map_ne {l : List ℕ} (v : ℕ → ℕ) (h : l ≠ []) : (l.map v).isEmpty = false := by
  cases l with
  | nil => exact absurd rfl h
  | cons => rfl

def Gn (lv : ℕ → ℕ) (S m : ℕ) : Prop := (∃ i, S.testBit i = true) ∧
  ∀ l, Enum l S → l.Nodup → ∀ f, l.length ≤ f → m ∈ gen f (l.map lv)

theorem gen_half (lv : ℕ → ℕ) (A B a b : ℕ) (h : ∀ i, A.testBit i = true → B.testBit i = false)
    (hA : Gn lv A a) (hB : Gn lv B b) (x : ℕ) (l : List ℕ) (hl : Enum (x :: l) (A ||| B))
    (hn : (x :: l).Nodup) (hx : A.testBit x = true) (f : ℕ) (hf : (x :: l).length ≤ f) :
    (a &&& b) ∈ gen f ((x :: l).map lv) ∧ (a ||| b) ∈ gen f ((x :: l).map lv) := by
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
  obtain ⟨e1, e2⟩ := split_enum A B h (x :: l) hl
  have hN := List.nodup_cons.mp hn
  have f1 : (x :: l).filter (fun i => A.testBit i) = x :: l.filter (fun i => A.testBit i) := by
    simp [hx]
  have f2 : (x :: l).filter (fun i => !A.testBit i) = l.filter (fun i => !A.testBit i) := by
    simp [hx]
  rw [f1] at e1; rw [f2] at e2
  set l1 := l.filter (fun i => A.testBit i) with hl1
  set l2 := l.filter (fun i => !A.testBit i) with hl2
  have hne2 := enum_ne B l2 e2 hB.1
  have hlen : l1.length + l2.length = l.length := by
    rw [hl1, hl2]; exact (List.length_eq_length_filter_add _).symm
  have hlen2 : 0 < l2.length := List.length_pos_of_ne_nil hne2
  have hlf : l.length ≤ f := by simp at hf; omega
  have hlne : l ≠ [] := by
    intro h0
    rw [h0] at hlen
    have : ([] : List ℕ).length = 0 := rfl
    omega
  have hN1 : (x :: l1).Nodup := List.nodup_cons.mpr
    ⟨fun hm => hN.1 (List.mem_of_mem_filter hm), hN.2.filter _⟩
  have hg1 := hA.2 _ e1 hN1 f (by simp; omega)
  have hg2 := hB.2 _ e2 (hN.2.filter _) f (by omega)
  have hs := mem_splits (fun i => A.testBit i) lv l
  rw [← hl1, ← hl2] at hs
  simp only [List.map_cons, gen, map_ne lv hlne, Bool.cond_false, List.mem_flatMap]
  refine ⟨⟨_, hs, ?_⟩, ⟨_, hs, ?_⟩⟩ <;> simp only [map_ne lv hne2, Bool.cond_false, List.mem_flatMap, frc_eq]
  · exact ⟨a, by simpa using hg1, b, hg2, List.mem_cons_self⟩
  · exact ⟨a, by simpa using hg1, b, hg2, List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem RO_gen (lv : ℕ → ℕ) (K S m : ℕ) (h : RO false lv K S m) : Gn lv S m := by
  refine h (Gn lv) ?_ ?_ (by simp)
  · intro i _
    refine ⟨⟨i, by rw [Nat.testBit_two_pow]; simp⟩, fun l hl hn f hf => ?_⟩
    rw [enum_one i l hl hn] at hf ⊢
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp [gen]
  · intro A B a b hd hA hB
    have h' : ∀ i, B.testBit i = true → A.testBit i = false := by
      intro i hi
      by_contra hne
      have := hd i (by simpa using hne)
      rw [this] at hi; exact absurd hi (by simp)
    have hex : ∃ i, (A ||| B).testBit i = true := by
      obtain ⟨i, hi⟩ := hA.1
      exact ⟨i, by rw [Nat.testBit_or, hi]; rfl⟩
    have both : ∀ l, Enum l (A ||| B) → l.Nodup → ∀ f, l.length ≤ f →
        (a &&& b) ∈ gen f (l.map lv) ∧ (a ||| b) ∈ gen f (l.map lv) := by
      intro l hl hn f hf
      match l, hl, hn, hf with
      | [], hl, _, _ => exact absurd rfl (enum_ne _ _ hl hex)
      | x :: l, hl, hn, hf =>
        have hx := (hl x).mp List.mem_cons_self
        rw [Nat.testBit_or, Bool.or_eq_true] at hx
        rcases hx with hx | hx
        · exact gen_half lv A B a b hd hA hB x l hl hn hx f hf
        · have := gen_half lv B A b a h' hB hA x l (by rw [Nat.or_comm]; exact hl) hn hx f hf
          rw [Nat.and_comm b a, Nat.or_comm b a] at this
          exact this
    exact ⟨⟨hex, fun l hl hn f hf => (both l hl hn f hf).1⟩,
      ⟨hex, fun l hl hn f hf => (both l hl hn f hf).2⟩⟩

def cv (x : ℕ) : ℕ := cz (OO ++ ZZ) x

theorem cz_iff (L : List ℕ) (x t : ℕ) : (cz L x).testBit t = true ↔ t < L.length ∧ x.testBit (L.getD t 0) = true :=
  ⟨cz_bit x L t, fun h => cz_of x L t h.1 h.2⟩

theorem cv_and (a b : ℕ) : cv (a &&& b) = cv a &&& cv b := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Bool.eq_iff_iff, Nat.testBit_and, Bool.and_eq_true]
  unfold cv
  rw [cz_iff, cz_iff, cz_iff, Nat.testBit_and, Bool.and_eq_true]
  tauto

theorem cv_or (a b : ℕ) : cv (a ||| b) = cv a ||| cv b := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Bool.eq_iff_iff, Nat.testBit_or, Bool.or_eq_true]
  unfold cv
  rw [cz_iff, cz_iff, cz_iff, Nat.testBit_or, Bool.or_eq_true]
  tauto

theorem RO_cv (lv : ℕ → ℕ) (K S m : ℕ) (h : RO false lv K S m) :
    RO false (fun i => cv (lv i)) K S (cv m) := by
  intro Q h1 h2 _
  refine h (fun S m => Q S (cv m)) h1 (fun A B a b hd hA hB => ?_) (by simp)
  have := h2 A B (cv a) (cv b) hd hA hB
  rw [cv_and, cv_or]
  exact this

def fits (l n z : ℕ) : Bool := Nat.beq (Nat.land l z) l && Nat.beq (Nat.land n z) 0

def qx : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, L, l, n => Nat.beq l 0 || Nat.beq n 0 ||
    (bif Nat.ble L.length 4 then (gen 14 L).any (fits l n) else
      (splits L).any fun s => Nat.ble s.1.length 4 && !s.1.isEmpty && !s.2.isEmpty &&
        (gen 14 s.1).any fun a =>
          (Nat.beq (Nat.land n a) 0 && frc (Nat.xor l (Nat.land l a)) fun l' => qx f s.2 l' n) ||
          (Nat.beq (Nat.land l a) l && frc (Nat.land n a) fun n' => qx f s.2 l n'))

def In (l n m : ℕ) : Prop := (∀ t, l.testBit t = true → m.testBit t = true) ∧
  (∀ t, n.testBit t = true → m.testBit t = false)

theorem land_eq (l a : ℕ) (h : ∀ t, l.testBit t = true → a.testBit t = true) :
    Nat.beq (Nat.land l a) l = true := by
  have : Nat.land l a = l := by
    change l &&& a = l
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_and]
    cases hl : l.testBit t
    · rfl
    · rw [h t hl]; rfl
  rw [this]; exact Nat.beq_refl l

theorem land_zero (n a : ℕ) (h : ∀ t, n.testBit t = true → a.testBit t = false) :
    Nat.beq (Nat.land n a) 0 = true := by
  apply beq_zero
  intro t ht
  have ht := land_bit _ _ _ ht
  rw [h t ht.1] at ht; exact absurd ht.2 (by simp)

def Qx (lv : ℕ → ℕ) (S m : ℕ) : Prop := RO false lv 100 S m ∧
  ∀ L, Enum L S → L.Nodup → L.length ≤ 8 → ∀ f, L.length ≤ f → ∀ l n,
    In l n m → qx f (L.map lv) l n = true

theorem qx_small (lv : ℕ → ℕ) (S m : ℕ) (h : RO false lv 100 S m) (L : List ℕ) (hL : Enum L S)
    (hn : L.Nodup) (hlen : L.length ≤ 4) (f : ℕ) (l n : ℕ) (hP : In l n m) :
    qx (f + 1) (L.map lv) l n = true := by
  have hg := (RO_gen lv 100 S m h).2 L hL hn 14 (by omega)
  have hb : Nat.ble (L.map lv).length 4 = true := by
    rw [List.length_map]; exact Nat.ble_eq.mpr hlen
  rw [qx, hb]
  simp only [Bool.cond_true, Bool.or_eq_true, List.any_eq_true]
  right
  refine ⟨m, hg, ?_⟩
  unfold fits
  rw [land_eq l m hP.1, land_zero n m hP.2]; rfl

theorem qx_half (lv : ℕ → ℕ) (A B a b : ℕ) (hA : Qx lv A a) (hB : Qx lv B b) (L lA lB : List ℕ)
    (eA : Enum lA A) (eB : Enum lB B) (nA : lA.Nodup) (nB : lB.Nodup)
    (hs : (lA.map lv, lB.map lv) ∈ splits (L.map lv)) (h4 : lA.length ≤ 4) (h8 : lB.length ≤ 8)
    (f : ℕ) (hf : lB.length ≤ f) (l n : ℕ) (hlen : ¬ L.length ≤ 4)
    (hP : In l n (a &&& b) ∨ In l n (a ||| b)) :
    qx (f + 1) (L.map lv) l n = true := by
  have hb : Nat.ble (L.map lv).length 4 = false := by
    rw [List.length_map, Bool.eq_false_iff]; intro h; exact hlen (Nat.ble_eq.mp h)
  have hga := (RO_gen lv 100 A a hA.1).2 lA eA nA 14 (by omega)
  have n1 := map_ne lv (enum_ne A lA eA (RO_gen lv 100 A a hA.1).1)
  have n2 := map_ne lv (enum_ne B lB eB (RO_gen lv 100 B b hB.1).1)
  rw [qx, hb]
  simp only [Bool.cond_false, Bool.or_eq_true, List.any_eq_true]
  right
  refine ⟨_, hs, ?_⟩
  have hb4 : Nat.ble (lA.map lv).length 4 = true := by
    rw [List.length_map]; exact Nat.ble_eq.mpr h4
  simp only [hb4, n1, n2, Bool.not_false, Bool.true_and, List.any_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, frc_eq]
  refine ⟨a, hga, ?_⟩
  rcases hP with hP | hP
  · right
    refine ⟨land_eq l a fun t ht => ?_, ?_⟩
    · have := hP.1 t ht
      rw [Nat.testBit_and, Bool.and_eq_true] at this
      exact this.1
    · apply hB.2 lB eB nB h8 f hf
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · have := hP.1 t ht
        rw [Nat.testBit_and, Bool.and_eq_true] at this
        exact this.2
      · have ht := land_bit _ _ _ ht
        have := hP.2 t ht.1
        rw [Nat.testBit_and, ht.2, Bool.true_and] at this
        exact this
  · left
    refine ⟨land_zero n a fun t ht => ?_, ?_⟩
    · have := hP.2 t ht
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
      exact this.1
    · apply hB.2 lB eB nB h8 f hf
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · have ht : (l ^^^ (l &&& a)).testBit t = true := ht
        rw [Nat.testBit_xor, Nat.testBit_and] at ht
        cases hl : l.testBit t
        · rw [hl] at ht; simp at ht
        · rw [hl, Bool.true_and] at ht
          have := hP.1 t hl
          rw [Nat.testBit_or, Bool.or_eq_true] at this
          rcases this with h | h
          · rw [h] at ht; simp at ht
          · exact h
      · have := hP.2 t ht
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.2

theorem RO_up (lv : ℕ → ℕ) (K S m : ℕ) (hK : K ≤ 100) (h : RO false lv K S m) :
    RO false lv 100 S m := fun Q h1 h2 h3 => h Q (fun i hi => h1 i (by omega)) h2 h3

theorem RO_qx (lv : ℕ → ℕ) (K S m : ℕ) (hK : K ≤ 100) (h : RO false lv K S m) : Qx lv S m := by
  refine RO_up lv K S m hK h (Qx lv) ?_ ?_ (by simp)
  · intro i hi
    have hR := RO_leaf false lv 100 i hi
    refine ⟨hR, fun L hl hn h8 f hf l n hP => ?_⟩
    have hne := enum_ne _ L hl ⟨i, by rw [Nat.testBit_two_pow]; simp⟩
    have hpos := List.length_pos_of_ne_nil hne
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    refine qx_small lv _ _ hR L hl hn ?_ f l n hP
    rw [enum_one i L hl hn]; simp
  · intro A B a b hd hA hB
    have hRa := RO_and hd hA.1 hB.1
    have hRo := RO_or hd hA.1 hB.1
    have main : ∀ m, RO false lv 100 (A ||| B) m → (m = a &&& b ∨ m = a ||| b) →
        Qx lv (A ||| B) m := by
      intro m hR hm
      refine ⟨hR, fun L hl hn h8 f hf l n hP => ?_⟩
      have hne := enum_ne _ L hl (RO_gen lv 100 _ _ hR).1
      have hpos := List.length_pos_of_ne_nil hne
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      by_cases h4 : L.length ≤ 4
      · exact qx_small lv _ _ hR L hl hn h4 f l n hP
      · obtain ⟨e1, e2⟩ := split_enum A B hd L hl
        have hlen : (L.filter fun i => A.testBit i).length + (L.filter fun i => !A.testBit i).length =
            L.length := (List.length_eq_length_filter_add _).symm
        have hne1 := List.length_pos_of_ne_nil (enum_ne A _ e1 (RO_gen lv 100 A a hA.1).1)
        have hne2 := List.length_pos_of_ne_nil (enum_ne B _ e2 (RO_gen lv 100 B b hB.1).1)
        have hP' : In l n (a &&& b) ∨ In l n (a ||| b) := by
          rcases hm with rfl | rfl
          · exact Or.inl hP
          · exact Or.inr hP
        by_cases hA4 : (L.filter fun i => A.testBit i).length ≤ 4
        · exact qx_half lv A B a b hA hB L _ _ e1 e2 (hn.filter _) (hn.filter _)
            (mem_splits (fun i => A.testBit i) lv L) hA4 (by omega) f (by omega) l n h4 hP'
        · have hs := mem_splits (fun i => !A.testBit i) lv L
          simp only [Bool.not_not] at hs
          refine qx_half lv B A b a hB hA L _ _ e2 e1 (hn.filter _) (hn.filter _) hs (by omega)
            (by omega) f (by omega) l n h4 ?_
          rw [Nat.and_comm b a, Nat.or_comm b a]; exact hP'
    exact ⟨main _ hRa (Or.inl rfl), main _ hRo (Or.inr rfl)⟩

def L0 : ℕ := 2 ^ OO.length - 1
def N0 : ℕ := Nat.xor (2 ^ (OO ++ ZZ).length - 1) (2 ^ OO.length - 1)

def qe (lv : ℕ → ℕ) (K D : ℕ) : Bool := frcl ((labs K D).map fun i => cv (lv i)) fun L =>
  qx 14 L L0 N0

theorem qe_of (lv : ℕ → ℕ) (K D m : ℕ) (hK : K ≤ 14) (hDK : ∀ i, D.testBit i = true → i < K)
    (h8 : (labs K D).length ≤ 8) (hR : RO false lv K D m)
    (hm : ∀ p < 25, m.testBit p = MM.testBit p) : qe lv K D = true := by
  unfold qe
  rw [frcl_eq]
  have hR' := RO_cv lv K D m hR
  refine (RO_qx _ K _ _ (by omega) hR').2 (labs K D) (labs_enum K D hDK) (labs_nodup K D) h8 14
    (by omega) L0 N0 ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have ht : t < OO.length := by
      unfold L0 at ht; rw [Nat.testBit_two_pow_sub_one] at ht; simpa using ht
    unfold cv
    rw [cz_iff]
    have h1 := OO_ok t ht
    refine ⟨by simp; omega, ?_⟩
    have e : (OO ++ ZZ).getD t 0 = OO.getD t 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left ht, List.getD_eq_getElem?_getD]
    rw [e, hm _ h1.1]; exact h1.2
  · have ht : ((2 ^ (OO ++ ZZ).length - 1) ^^^ (2 ^ OO.length - 1)).testBit t = true := ht
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one] at ht
    have h2 : t < (OO ++ ZZ).length ∧ ¬ t < OO.length := by
      by_cases a1 : t < (OO ++ ZZ).length <;> by_cases a2 : t < OO.length
      · rw [decide_eq_true a1, decide_eq_true a2] at ht; exact absurd ht (by decide)
      · exact ⟨a1, a2⟩
      · exfalso; rw [List.length_append] at a1; omega
      · rw [decide_eq_false a1, decide_eq_false a2] at ht; exact absurd ht (by decide)
    rw [Bool.eq_false_iff]
    intro hc
    unfold cv at hc
    rw [cz_iff] at hc
    have hz : t - OO.length < ZZ.length := by
      have := h2.1; rw [List.length_append] at this; omega
    have h1 := ZZ_ok _ hz
    have e : (OO ++ ZZ).getD t 0 = ZZ.getD (t - OO.length) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        List.getD_eq_getElem?_getD]
    rw [e, hm _ h1.1, h1.2] at hc
    exact absurd hc.2 (by simp)

def dd : List ℕ → List ℕ
  | [] => []
  | x :: l => bif (dd l).any (Nat.beq x) then dd l else x :: dd l

theorem mem_dd (l : List ℕ) (x : ℕ) (h : x ∈ l) : x ∈ dd l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    unfold dd
    cases hb : (dd l).any (Nat.beq y)
    · rw [Bool.cond_false]
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    · rw [Bool.cond_true]
      rcases List.mem_cons.mp h with rfl | h
      · rw [List.any_eq_true] at hb
        obtain ⟨t, ht, hxt⟩ := hb
        rw [Nat.eq_of_beq_eq_true hxt]; exact ht
      · exact ih h

def bd (rec : (ℕ → ℕ) → ℕ → ℕ → Bool) (lv : ℕ → ℕ) (K D Sc : ℕ) : Bool :=
  Nat.beq Sc 0 || !(Nat.beq (Nat.land Sc D) Sc) ||
  (fun U : ℕ => !(q 14 ((labs K Sc).map fun i => ns (lv i)) (Nat.land (rowf U) (colf U))) ||
    (dd ((gen 14 ((labs K Sc).map lv)).filter fun z => Nat.beq (Nat.land U (ns z)) 0)).all fun z =>
      rec (xt lv K z) (K + 2) (nw K D Sc))
    (Nat.land P0 (nsl ((labs K (Nat.xor D Sc)).map fun i => ns (lv i))))

def top (lv : ℕ → ℕ) (K D : ℕ) : Bool := !(q 14 ((labs K D).map fun i => ns (lv i)) P0) ||
  (Nat.ble (labs K D).length 8 && !(qe lv K D))

def chkM : ℕ → (ℕ → ℕ) → ℕ → ℕ → Bool
  | 0, lv, K, D => top lv K D
  | j + 1, lv, K, D => top lv K D && (List.range (2 ^ K)).all (bd (chkM j) lv K D)

theorem chk_split (j : ℕ) (lv : ℕ → ℕ) (K D : ℕ) (hv lt : List ℕ) (h0 : top lv K D = true)
    (hcov : ∀ Sc < 2 ^ K, Sc ∈ hv ∨ Sc ∈ lt) (h1 : ∀ Sc ∈ hv, bd (chkM j) lv K D Sc = true)
    (h2 : lt.all (bd (chkM j) lv K D) = true) : chkM (j + 1) lv K D = true := by
  rw [chkM, h0, Bool.true_and, List.all_eq_true]
  intro Sc hS
  rcases hcov Sc (List.mem_range.mp hS) with h | h
  · exact h1 Sc h
  · exact List.all_eq_true.mp h2 Sc h

theorem Sh_sep (o : ℕ) (val : ℕ → ℕ → Bool) : ∀ j lv K (D : ℕ → Prop), (∀ i, D i → i < K) →
    Sh false j lv K D {o} val → ∀ p < 25, ∀ r < 25, val o p = true → val o r = false →
    ∃ i, D i ∧ (lv i).testBit p = true ∧ (lv i).testBit r = false := by
  intro j
  induction j with
  | zero =>
    rintro lv K D _ ⟨S, m, hRO, hval, _, hun⟩ p hp r hr h1 h2
    have hm := RO_Sp lv K _ _ (hRO o (by simp)) p r
      (by rw [hval o (by simp) p hp]; exact h1) (by rw [hval o (by simp) r hr]; exact h2)
    obtain ⟨i, hi, h3⟩ := hm
    exact ⟨i, (hun i).mp ⟨o, by simp, hi⟩, h3⟩
  | succ j ih =>
    rintro lv K D hDK ⟨Sc, mc, hR, hSc, hS⟩ p hp r hr h1 h2
    obtain ⟨i, hi, h3, h4⟩ := ih (ext lv K mc) (K + 2) _ (by
      rintro i (⟨h, _⟩ | h | h)
      · have := hDK i h; omega
      · omega
      · omega) hS p hp r hr h1 h2
    rcases hi with ⟨hiD, _⟩ | hi
    · have hlt := hDK i hiD
      simp only [ext, hlt, ↓reduceIte] at h3 h4
      exact ⟨i, hiD, h3, h4⟩
    · have hge : ¬ i < K := by omega
      simp only [ext, hge, ↓reduceIte] at h3 h4
      obtain ⟨t, ht, h5⟩ := RO_Sp lv K _ _ hR p r h3 h4
      exact ⟨t, hSc t ht, h5⟩

theorem chkM_sound (o : ℕ) (val : ℕ → ℕ → Bool) (hv : ∀ p < 25, val o p = MM.testBit p) :
    ∀ j' j lv K D, j' ≤ j → K + 2 * j' ≤ 14 → (∀ i, D.testBit i = true → i < K) →
      Sh false j' lv K (fun i => D.testBit i = true) {o} val → chkM j lv K D = true → False := by
  intro j'
  induction j' with
  | zero =>
    rintro j lv K D _ hK hDK hF hc
    obtain ⟨m, hR, hm⟩ := Fam_one false lv K D o val hF
    have hsem : Sem P0 (fun p => m.testBit p) := fun i hi => by
      have hV := P0_bit i hi
      have h1 := po_ok i hV
      have h2 := zo_ok i hV
      exact ⟨hV, (hm _ h1.1).trans ((hv _ h1.1).trans h1.2), (hm _ h2.1).trans ((hv _ h2.1).trans h2.2)⟩
    have hlen := labs_len K D
    have hq := (RO_Gd lv K _ _ hR).2.2 (labs K D) (labs_enum K D hDK) (labs_nodup K D) 14
      (by omega) P0 hsem
    have ht : top lv K D = true := by
      cases j with
      | zero => exact hc
      | succ j => rw [chkM, Bool.and_eq_true] at hc; exact hc.1
    unfold top at ht
    rw [hq] at ht
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at ht
    have h8 := Nat.ble_eq.mp ht.1
    have hqx := qe_of lv K D m (by omega) hDK h8 hR (fun p hp => (hm p hp).trans (hv p hp))
    rw [hqx] at ht
    exact absurd ht.2 (by simp)
  | succ j' ih =>
    rintro j lv K D hj hK hDK ⟨Sc, mc, hR, hSc, hS⟩ hc
    obtain ⟨j, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
    rw [chkM, Bool.and_eq_true, List.all_eq_true] at hc
    have hScK : ∀ i, Sc.testBit i = true → i < K := fun i hi => hDK i (hSc i hi)
    have hSclt : Sc < 2 ^ K := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      by_contra hne
      have := hScK i (by simpa using hne)
      omega
    have h := hc.2 Sc (List.mem_range.mpr hSclt)
    have hGc := RO_Gd lv K _ _ hR
    have e0 : Nat.beq Sc 0 = false := by
      obtain ⟨i, hi⟩ := hGc.1
      cases hb : Nat.beq Sc 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb
        rw [this] at hi; simp at hi
    have e1 : Nat.beq (Nat.land Sc D) Sc = true := by
      have : Nat.land Sc D = Sc := by
        change Sc &&& D = Sc
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and]
        cases hs : Sc.testBit i
        · rfl
        · rw [hSc i hs]; rfl
      rw [this]; exact Nat.beq_refl Sc
    unfold bd at h
    rw [e0, e1] at h
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
    set U := Nat.land P0 (nsl ((labs K (Nat.xor D Sc)).map fun i => ns (lv i))) with hU
    have hDK' : ∀ i, ((D.testBit i = true ∧ Sc.testBit i = false) ∨ i = K ∨ i = K + 1) → i < K + 2 := by
      rintro i (⟨h, _⟩ | h | h)
      · have := hDK i h; omega
      · omega
      · omega

    have hUs : ∀ i, U.testBit i = true → V i ∧ mc.testBit (po i) = true ∧ mc.testBit (zo i) = false := by
      intro i hi
      have hi := land_bit _ _ _ hi
      have hV := P0_bit i hi.1
      have h1 := po_ok i hV
      have h2 := zo_ok i hV
      obtain ⟨t, ht, h3, h4⟩ := Sh_sep o val j' (ext lv K mc) (K + 2) _ hDK' hS (po i) h1.1 (zo i) h2.1
        (by rw [hv _ h1.1]; exact h1.2) (by rw [hv _ h2.1]; exact h2.2)
      refine ⟨hV, ?_⟩
      rcases ht with ⟨htD, htS⟩ | ht
      · exfalso
        have hlt := hDK t htD
        simp only [ext, hlt, ↓reduceIte] at h3 h4
        have hx : (Nat.xor D Sc).testBit t = true := by
          change (D ^^^ Sc).testBit t = true
          rw [Nat.testBit_xor, htD, htS]; rfl
        have hmem : t ∈ labs K (Nat.xor D Sc) := by
          unfold labs; rw [List.mem_filter, List.mem_range]; exact ⟨hlt, hx⟩
        have := nsl_bit _ _ hi.2 _ (List.mem_map_of_mem (f := fun i => ns (lv i)) hmem)
        exact (ns_bit _ _ this).2 ⟨h3, h4⟩
      · have hge : ¬ t < K := by omega
        simp only [ext, hge, ↓reduceIte] at h3 h4
        exact ⟨h3, h4⟩
    have hE := labs_enum K Sc hScK
    have hlen : (labs K Sc).length ≤ 14 := by have := labs_len K Sc; omega
    rcases h with h | h
    · have := hGc.2.2 (labs K Sc) hE (labs_nodup K Sc) 14 hlen (Nat.land (rowf U) (colf U))
        (fun i hi => by
          have hi := land_bit _ _ _ hi
          obtain ⟨a, ha, ea⟩ := rowf_bit _ _ hi.1
          obtain ⟨b, hb, eb⟩ := colf_bit _ _ hi.2
          have h1 := hUs a ha
          have h2 := hUs b hb
          have e2 : po i = po a := by unfold po; rw [ea]
          have e3 : zo i = zo b := by unfold zo; rw [eb]
          exact ⟨⟨by rw [← ea]; exact h1.1.1, by rw [← eb]; exact h2.1.2⟩,
            by rw [e2]; exact h1.2.1, by rw [e3]; exact h2.2.2⟩)
      rw [this] at h; exact absurd h (by simp)
    · have hg := (RO_gen lv K _ _ hR).2 (labs K Sc) hE (labs_nodup K Sc) 14 hlen
      have hfit : Nat.beq (Nat.land U (ns mc)) 0 = true := by
        apply beq_zero
        intro i hi
        have hi := land_bit _ _ _ hi
        exact (ns_bit _ _ hi.2).2 (hUs i hi.1).2
      have hmem := mem_dd _ _ ((List.mem_filter
        (p := fun z => Nat.beq (Nat.land U (ns z)) 0)).mpr ⟨hg, hfit⟩)
      have h := List.all_eq_true.mp h mc hmem
      rw [xt_eq] at h
      refine ih j (ext lv K mc) (K + 2) (nw K D Sc) (by omega) (by omega) ?_ ?_ h
      · intro i hi
        exact hDK' i ((nw_bit K D Sc hSc i).mp hi)
      · have e : (fun i => (nw K D Sc).testBit i = true) =
            (fun i => (D.testBit i = true ∧ Sc.testBit i = false) ∨ i = K ∨ i = K + 1) := by
          funext i; exact propext (nw_bit K D Sc hSc i)
        rw [e]; exact hS

theorem lower (s c : ℕ) (R : Finset ℕ) (DL : List ℕ)
    (hrow : ∀ u : Fin 5, (u : ℕ) ∈ R → ∃ (u' : Fin 5) (v : Fin 5),
      MM.testBit (5 * u + v) = true ∧ MM.testBit (5 * u' + v) = false)
    (hcol : ∀ v : Fin 5, 5 + (v : ℕ) ∈ R → ∃ (v' : Fin 5) (u : Fin 5),
      MM.testBit (5 * u + v) = true ∧ MM.testBit (5 * u + v') = false)
    (hR8 : ∀ i ∈ R, i < 10) (hR0 : 1 ≤ R.card)
    (hcode : ∀ i < 10, c.testBit i = decide (i ∈ R)) (hcbig : ∀ i, 10 ≤ i → c.testBit i = false) (hs : s + 1 ≤ R.card + 2)
    (hnt : ∃ p < 25, MM.testBit p = false)
    (hDL : ∀ D < 1024, Nat.land c D = c → D ∈ DL)
    (hchk : ∀ D ∈ DL, chkM (s + 1 - (labs 10 D).length) lf 10 D = true) :
    ¬ RepSizeAtMost (fun (u : Fin 5) (v : Fin 5) => MM.testBit (5 * u.val + v.val)) s := by
  intro hrs
  obtain ⟨C, hgood, hsize, hrep, hirr⟩ := min_circ _ s hrs
  have hRD : ∀ D : Finset ℕ, D ⊆ Finset.range 10 →
      (∀ x y : List Bool, x.length = 10 → y.length = 10 →
        (∀ i ∈ D, x.getD i false = y.getD i false) → C.eval x = C.eval y) → R ⊆ D := by
    intro D hD8 hD i hi
    by_contra hiD
    have hi8 := hR8 i hi
    by_cases h4 : i < 5
    · obtain ⟨u', v, h1, h2⟩ := hrow ⟨i, h4⟩ hi
      have := row_in C hgood _ hrep D hD8 hD ⟨i, h4⟩ hiD u' v h1
      rw [h2] at this; exact absurd this (by simp)
    · have e : 5 + (i - 5) = i := by omega
      obtain ⟨v', u, h1, h2⟩ := hcol ⟨i - 5, by omega⟩ (by simpa [e] using hi)
      have := col_in C hgood _ hrep D hD8 hD ⟨i - 5, by omega⟩ (by simpa [e] using hiD) v' u h1
      rw [h2] at this; exact absurd this (by simp)
  have hev : ∀ x, C.eval x = (W C.gates x).getD C.output false := fun x => rfl
  have hv : ∀ p < 25, vl C.gates C.output p = MM.testBit p := by
    intro p hp
    unfold vl
    rw [← hev]
    have h := hrep ⟨p / 5 % 5, by omega⟩ ⟨p % 5, by omega⟩
    have e : 5 * (p / 5 % 5) + p % 5 = p := by omega
    simp only [e] at h
    exact h
  by_cases ho : C.output < 10 + C.gates.length
  swap
  · have := Finset.card_le_card (hRD ∅ (by simp) (fun x y hx hy _ => by
      rw [hev, hev, getD_big _ _ (by rw [W_len]; omega), getD_big _ _ (by rw [W_len]; omega)]))
    rw [Finset.card_empty] at this; omega
  · obtain ⟨D, d1, d2, j, d3, d4⟩ := main C.gates hgood hirr {C.output} (by simpa using ho) (by
      intro w hw
      rw [Finset.mem_singleton] at hw
      obtain ⟨p, hp, h⟩ := hnt
      exact ⟨p, hp, by rw [hw, hv p hp]; exact h⟩)
    rw [Finset.card_singleton] at d3
    have hsub := hRD D d1 (fun x y hx hy hxy => d2 x y hx hy hxy C.output (by simp))
    have hle := Finset.card_le_card hsub

    obtain ⟨dm, hdm⟩ : ∃ dm : ℕ, ∀ i, dm.testBit i = true ↔ i ∈ D := by
      refine ⟨Nat.ofBits (fun i : Fin 10 => decide ((i : ℕ) ∈ D)), fun i => ?_⟩
      by_cases h8 : i < 10
      · rw [Nat.testBit_ofBits_lt _ _ h8]; simp
      · rw [Nat.testBit_ofBits_ge _ _ (by omega)]
        constructor
        · intro h; exact absurd h (by simp)
        · intro h; have := d1 h; simp at this; omega
    have hdK : ∀ i, dm.testBit i = true → i < 10 := fun i hi => by
      have := d1 ((hdm i).mp hi); simpa using this
    have hdlt : dm < 1024 := by
      have : dm < 2 ^ 10 := by
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        by_contra hne
        have := hdK i (by simpa using hne)
        omega
      simpa using this
    have hlen : (labs 10 dm).length = D.card := by
      rw [← List.toFinset_card_of_nodup (labs_nodup 10 dm)]
      congr 1
      ext i
      rw [List.mem_toFinset, labs_enum 10 dm hdK i, hdm i]
    have hcd : Nat.land c dm = c := by
      change c &&& dm = c
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and]
      cases hc : c.testBit i
      · rfl
      · by_cases h8 : i < 10
        · rw [hcode i h8, decide_eq_true_eq] at hc
          rw [(hdm i).mpr (hsub hc)]; rfl
        · exact absurd hc (by
            have := hcbig i (by omega)
            simp [this])
    have hc := hchk dm (hDL dm hdlt hcd)
    rw [hlen] at hc
    refine chkM_sound C.output (vl C.gates) hv j _ lf 10 dm (by omega) (by omega) hdK ?_ hc
    have e : (fun i => dm.testBit i = true) = (· ∈ D) := by
      funext i; exact propext (hdm i)
    rw [e]; exact d4

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem c495 : chkM 1 lf 10 495 = true := by decide +kernel

theorem c511 : chkM 0 lf 10 511 = true := by decide +kernel
theorem c1007 : chkM 0 lf 10 1007 = true := by decide +kernel
theorem c1023 : chkM 0 lf 10 1023 = true := by decide +kernel

theorem paddedLower : ¬ RepSizeAtMost (fun u v : Fin 5 => (36319 : ℕ).testBit (5 * u.val + v.val)) 8 := by
  refine lower 8 495 {0, 1, 2, 3, 5, 6, 7, 8} [495, 511, 1007, 1023]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (fun i hi => ?_) (by decide) (by decide +kernel) (by decide +kernel) ?_
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 495 < 2 ^ 10)
      (Nat.pow_le_pow_right (by norm_num) hi))
  · intro D hD
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact c495
    · exact c511
    · exact c1007
    · exact c1023

end PEqualNP.Outside.L_meta_169588.Basis18.Pad36319

namespace PEqualNP.Outside.L_meta_169588.Basis18.Pad36319
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def shift (i : ℕ) : ℕ := if i < 4 then i else i + 1
def shiftGate (g : Gate) : Gate := ⟨g.op, g.inputs.map shift⟩

theorem shifted_eval (x y : List Bool) (hx : x.length = 9) (hy : y.length = 10)
    (h : ∀ i, y.getD (shift i) false = x.getD i false) (gs : List Gate) :
    ∀ i, (W (gs.map shiftGate) y).getD (shift i) false = (W gs x).getD i false := by
  induction gs using List.reverseRecOn with
  | nil => exact h
  | append_singleton gs g ih =>
    intro i
    simp only [List.map_append, List.map_cons, List.map_nil, W_snoc]
    have L : (W gs x).length = 9 + gs.length := by rw [W_len, hx]
    have R : (W (gs.map shiftGate) y).length = 10 + gs.length := by rw [W_len, hy, List.length_map]
    have he : (shiftGate g).op.eval ((shiftGate g).inputs.map
        (fun i => (W (gs.map shiftGate) y).getD i false)) =
        g.op.eval (g.inputs.map fun i => (W gs x).getD i false) := by
      simp only [shiftGate, List.map_map, Function.comp_def, ih]
    rcases lt_trichotomy i (9 + gs.length) with hi | hi | hi
    · unfold stp
      rw [getD_lt _ _ _ (by rw [R]; unfold shift; split <;> omega),
          getD_lt _ _ _ (by rw [L]; omega)]
      exact ih i
    · have hsi : shift i = (W (gs.map shiftGate) y).length := by
        rw [R]; unfold shift; split <;> omega
      have hii : i = (W gs x).length := hi.trans L.symm
      unfold stp
      conv_lhs => rw [hsi, getD_len]
      conv_rhs => rw [hii, getD_len]
      exact he
    · unfold stp
      rw [getD_big _ _ (by simp [R]; unfold shift; split <;> omega),
          getD_big _ _ (by simp [L]; omega)]

theorem stp_imp (g : Gate) (hg : Good g) (x y : List Bool)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    g.op.eval (g.inputs.map fun i => x.getD i false) = true →
    g.op.eval (g.inputs.map fun i => y.getD i false) = true := by
  rcases hg.1 with hg | hg
  · simp only [hg, GateOp.eval, List.all_map, Function.comp_def, id_eq, List.all_eq_true]
    exact fun H i hi => h i (H i hi)
  · simp only [hg, GateOp.eval, List.any_map, Function.comp_def, id_eq, List.any_eq_true]
    rintro ⟨i, hi, ht⟩
    exact ⟨i, hi, h i ht⟩

theorem W_imp (gs : List Gate) (hx : x.length = y.length) (hg : ∀ g ∈ gs, Good g)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (W gs x).getD i false = true → (W gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => exact h
  | append_singleton gs g ih =>
    have hh := ih (fun g' hm => hg g' (List.mem_append_left _ hm))
    have hgood : Good g := hg g (by simp)
    intro i hi
    have el : (W gs x).length = (W gs y).length := by simp only [W_len, hx]
    rw [W_snoc, stp] at hi ⊢
    rcases lt_trichotomy i (W gs x).length with ht | ht | ht
    · rw [getD_lt _ _ _ ht] at hi
      rw [getD_lt _ _ _ (by rwa [← el])]
      exact hh i hi
    · have ht' := ht.trans el
      rw [ht, getD_len] at hi
      rw [ht', getD_len]
      exact stp_imp g hgood _ _ hh hi
    · rw [getD_big _ _ (by simp; omega)] at hi
      contradiction

def zeroRowInput (v : Fin 5) : List Bool :=
  List.replicate 4 false ++ List.ofFn (fun j : Fin 5 => decide (j = v))

theorem shifted_oneEach : ∀ (u : Fin 4) (v : Fin 5) (i : Fin 9),
    (oneEach (Fin.castSucc u) v).getD (shift i) false = (oneEach u v).getD i false := by decide +kernel

theorem shifted_zeroRow : ∀ (v : Fin 5) (i : Fin 9),
    (oneEach (4 : Fin 5) v).getD (shift i) false = (zeroRowInput v).getD i false := by decide +kernel

theorem zeroRow_imp : ∀ (u : Fin 4) (v : Fin 5) (i : Fin 9),
    (zeroRowInput v).getD i false = true → (oneEach u v).getD i false = true := by decide +kernel

theorem shift_base {x y : List Bool} (hx : x.length = 9) (hy : y.length = 10)
    (h : ∀ i : Fin 9, y.getD (shift i) false = x.getD i false) :
    ∀ i, y.getD (shift i) false = x.getD i false := by
  intro i
  by_cases hi : i < 9
  · exact h ⟨i, hi⟩
  · rw [getD_big _ _ (by rw [hy]; unfold shift; split <;> omega),
      getD_big _ _ (by rw [hx]; omega)]

theorem zeroRowPadding (A : Fin 4 → Fin 5 → Bool) (s : ℕ)
    (hz : ∀ v, ∃ u, A u v = false) :
    RepSizeAtMost A s →
    RepSizeAtMost (fun (u : Fin 5) v => if hu : u.val < 4 then A ⟨u.val, hu⟩ v else false) s := by
  rintro ⟨C, hm, hs, hrep⟩
  have hgood : ∀ g ∈ C.gates, Good g := fun g hg => hm g hg
  refine ⟨⟨C.gates.map shiftGate, shift C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    have hh := hgood g' hg'
    exact ⟨hh.1, by simpa [shiftGate] using hh.2⟩
  · simpa [Circuit.size] using hs
  · intro u v
    change (W (C.gates.map shiftGate) (oneEach u v)).getD (shift C.output) false =
      if hu : u.val < 4 then A ⟨u.val, hu⟩ v else false
    by_cases hu : u.val < 4
    · rw [dif_pos hu]
      let j : Fin 4 := ⟨u.val, hu⟩
      have he : Fin.castSucc j = u := Fin.ext rfl
      conv_lhs => rw [← he]
      rw [shifted_eval (oneEach j v) (oneEach (Fin.castSucc j) v) (by simp [oneEach])
        (by simp [oneEach]) (shift_base (by simp [oneEach]) (by simp [oneEach]) (shifted_oneEach j v))]
      exact hrep j v
    · rw [dif_neg hu]
      have e : u = 4 := Fin.ext (by change (u : ℕ) = 4; omega)
      rw [e, shifted_eval (zeroRowInput v) (oneEach (4 : Fin 5) v) (by simp [zeroRowInput])
        (by simp [oneEach]) (shift_base (by simp [zeroRowInput]) (by simp [oneEach]) (shifted_zeroRow v))]
      obtain ⟨j, hj⟩ := hz v
      have hzero : (W C.gates (oneEach j v)).getD C.output false = false := (hrep j v).trans hj
      by_contra ht
      have hcase : (W C.gates (zeroRowInput v)).getD C.output false = true := by simpa using ht
      apply Bool.noConfusion (hzero.symm.trans (W_imp C.gates (by simp [zeroRowInput, oneEach])
        hgood (fun i h => by
          by_cases hi : i < 9
          · exact zeroRow_imp j v ⟨i, hi⟩ h
          · rw [getD_big _ _ (by simp [zeroRowInput]; omega)] at h
            contradiction) C.output hcase))

theorem lower36319 : ¬ RepSizeAtMost
    (fun (u : Fin 4) (v : Fin 5) => (36319 : ℕ).testBit (5 * u.val + v.val)) 8 := by
  intro h
  apply paddedLower
  have e : (fun (u : Fin 5) (v : Fin 5) => if hu : u.val < 4 then
        (36319 : ℕ).testBit (5 * (⟨u.val, hu⟩ : Fin 4).val + v.val) else false) =
      (fun (u v : Fin 5) => (36319 : ℕ).testBit (5 * u.val + v.val)) := by
    funext u v
    exact (show ∀ u v : Fin 5, (if hu : u.val < 4 then
        (36319 : ℕ).testBit (5 * (⟨u.val, hu⟩ : Fin 4).val + v.val) else false) =
        (36319 : ℕ).testBit (5 * u.val + v.val) by decide +kernel) u v
  rw [← e]
  exact zeroRowPadding _ _ (by decide +kernel) h

end PEqualNP.Outside.L_meta_169588.Basis18.Pad36319

namespace PEqualNP.Outside.L_meta_169588.Basis18
open PEqualNP.CircuitLowerBounds PEqualNP.Represents
def candidate36319 : Circuit :=
  ⟨[⟨.or, [5,6]⟩, ⟨.or, [9,7]⟩, ⟨.and, [1,10]⟩,
    ⟨.or, [4,5]⟩, ⟨.and, [2,12]⟩, ⟨.and, [3,4]⟩,
    ⟨.or, [0,11]⟩, ⟨.or, [15,13]⟩, ⟨.or, [16,14]⟩],17⟩
theorem upper36319 : RepSizeAtMost
    (fun (u : Fin 4) (v : Fin 5) => (36319 : ℕ).testBit (5 * u.val + v.val)) 9 := by
  refine ⟨candidate36319, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [candidate36319, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem exact36319 :
    RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (36319 : ℕ).testBit (5 * u.val + v.val)) 9 ∧
    ¬ RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (36319 : ℕ).testBit (5 * u.val + v.val)) 8 :=
  ⟨upper36319, PEqualNP.Outside.L_meta_169588.Basis18.Pad36319.lower36319⟩

end PEqualNP.Outside.L_meta_169588.Basis18

namespace PEqualNP.Outside.L_meta_169588.Basis18.FromAenkod40415

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest))

variable {bop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop goal k av) (hle : k ≤ n) :
    build bop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem compress {k : ℕ} {av : Finset α} (h : build bop goal k av) :
    ∃ s ⊆ av, live bop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega

theorem first_live {k : ℕ} {s : Finset α} (h : live bop goal (k + 1) s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live bop goal k (insert z rest)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact Or.inr step

theorem live_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

end Live

section Lists

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

def sortL : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (sortL xs)

theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x (sortL xs)).trans (ih.cons x)

theorem sortL_toFinset (l : List ℕ) : (sortL l).toFinset = l.toFinset := by
  ext x; simp [(sortL_perm l).mem_iff]

theorem sortL_nodup {l : List ℕ} (hn : l.Nodup) : (sortL l).Nodup :=
  (sortL_perm l).nodup_iff.mpr hn

theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem forall_first {β : Type} {P : β → Prop} (L : List β) (c : ℕ)
    (h1 : ∀ x ∈ L.take c, P x) (h2 : ∀ x ∈ L.drop c, P x) : ∀ x ∈ L, P x := by
  intro x hx; rw [← List.take_append_drop c L, List.mem_append] at hx
  exact hx.elim (h1 x) (h2 x)

theorem forall_next {β : Type} {P : β → Prop} (L : List β) (s c : ℕ)
    (h1 : ∀ x ∈ (L.drop s).take c, P x) (h2 : ∀ x ∈ L.drop (s + c), P x) :
    ∀ x ∈ L.drop s, P x := by
  intro x hx; rw [← List.take_append_drop c (L.drop s), List.mem_append, List.drop_drop] at hx
  exact hx.elim (h1 x) (h2 x)

lemma all_sub_drop_take {β : Type} {L : List β} {f : β → Bool} (h : L.all f = true) (s c : ℕ) :
    ((L.drop s).take c).all f = true :=
  List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp h x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))

lemma all_sub_drop {β : Type} {L : List β} {f : β → Bool} (h : L.all f = true) (s : ℕ) :
    (L.drop s).all f = true :=
  List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp h x (List.mem_of_mem_drop hx))

end Lists

section FastP

def R : ℕ := 4
def C : ℕ := 5
def RC : ℕ := 20
def NT : ℕ := 12
def NF : ℕ := 8
def P : ℕ := 96
def M60 : ℕ := 0xffffffffffffffffffffffff
def P60 : ℕ := 0x1000000000000000000000000
def ALL2 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffff
def T_CELLS : List ℕ := [0,1,2,3,4,6,7,8,10,11,12,15]
def F_CELLS : List ℕ := [5,9,13,14,16,17,18,19]
def T_MASKS : List (ℕ × ℕ) := [(1,0xff),(2,0xff00),(4,0xff0000),(8,0xff000000),(16,0xff00000000),(32,0xff0000000000),(64,0xff000000000000),(128,0xff00000000000000),(256,0xff0000000000000000),(512,0xff000000000000000000),(1024,0xff00000000000000000000),(2048,0xff0000000000000000000000)]
def F_MASKS : List (ℕ × ℕ) := [(1,0x10101010101010101010101),(2,0x20202020202020202020202),(4,0x40404040404040404040404),(8,0x80808080808080808080808),(16,0x101010101010101010101010),(32,0x202020202020202020202020),(64,0x404040404040404040404040),(128,0x808080808080808080808080)]
def T_GROUPS : List (ℕ × List (ℕ × ℕ)) := [(0xffffffff,[(1,0xff),(2,0xff00),(4,0xff0000),(8,0xff000000)]),(0xffffffff00000000,[(16,0xff00000000),(32,0xff0000000000),(64,0xff000000000000),(128,0xff00000000000000)]),(0xffffffff0000000000000000,[(256,0xff0000000000000000),(512,0xff000000000000000000),(1024,0xff00000000000000000000),(2048,0xff0000000000000000000000)])]
def T_M : List ℕ := T_MASKS.map Prod.snd
def F_M : List ℕ := F_MASKS.map Prod.snd

lemma hRC_def : RC = R * C := by decide +kernel
lemma hP_def : P = NT * NF := by decide +kernel
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
lemma hALL2_def : ALL2 = 2 ^ (2 * P) - 1 := by decide +kernel
lemma hP_pos : 0 < P ∧ 0 < NT ∧ 0 < NF := by decide +kernel

lemma hT_CELLS : T_CELLS.length = NT ∧ (List.range NT).all (fun ti =>
    let c := T_CELLS.getD ti 0
    Nat.blt c RC && (40415 : ℕ).testBit c) = true := by decide +kernel
lemma hF_CELLS : F_CELLS.length = NF ∧ (List.range NF).all (fun fi =>
    let c := F_CELLS.getD fi 0
    Nat.blt c RC && !(40415 : ℕ).testBit c) = true := by decide +kernel

lemma hT_GROUPS : T_GROUPS.all (fun g => g.2.all (fun tm =>
    let ti := Nat.log2 tm.1
    tm.1 == 2 ^ ti && Nat.blt ti NT && Nat.blt tm.2 P60 &&
    (List.range P).all (fun p => !tm.2.testBit p || p / NF == ti))) = true := by decide +kernel
lemma hF_MASKS : F_MASKS.all (fun fm =>
    let fi := Nat.log2 fm.1
    fm.1 == 2 ^ fi && Nat.blt fi NF && Nat.blt fm.2 P60 &&
    (List.range P).all (fun p => !fm.2.testBit p || p % NF == fi)) = true := by decide +kernel

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl

lemma testBit_M60 (i : ℕ) : M60.testBit i = decide (i < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

lemma testBit_ALL2 (i : ℕ) : ALL2.testBit i = decide (i < 2 * P) := by
  rw [hALL2_def, Nat.testBit_two_pow_sub_one]

lemma testBit_mod_P60 (x i : ℕ) : (x % P60).testBit i = (decide (i < P) && x.testBit i) := by
  rw [hP60_def, Nat.testBit_mod_two_pow]

lemma testBit_lt_P60 {x : ℕ} (hx : x < P60) {i : ℕ} (hi : P ≤ i) : x.testBit i = false := by
  rw [hP60_def] at hx
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi))

lemma testBit_lt_2P {x : ℕ} (hx : x < 2 ^ (2 * P)) {i : ℕ} (hi : 2 * P ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi))

lemma lt_2P_of_testBit {x : ℕ} (h : ∀ i, 2 * P ≤ i → x.testBit i = false) : x < 2 ^ (2 * P) := by
  by_contra hge
  have hge' : 2 ^ (2 * P) ≤ x := Nat.le_of_not_lt hge
  have hpos : 0 < 2 ^ (2 * P) := Nat.two_pow_pos (2 * P)
  have hlog : 2 * P ≤ Nat.log2 x := (Nat.le_log2 (by omega)).mpr hge'
  have htb : x.testBit (Nat.log2 x) = true := Nat.testBit_log2 (by omega)
  rw [h (Nat.log2 x) hlog] at htb; exact Bool.noConfusion htb

def consistent (w : ℕ) : Prop :=
  w < 2 ^ (2 * P) ∧
  (∀ p q, p < P → q < P → p / NF = q / NF → w.testBit p = w.testBit q) ∧
  (∀ p q, p < P → q < P → p % NF = q % NF → w.testBit (P + p) = w.testBit (P + q))

lemma consistent_zero : consistent 0 := ⟨Nat.two_pow_pos _, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => by simp⟩

lemma consistent_ALL2 : consistent ALL2 := by
  refine ⟨by rw [hALL2_def]; have := Nat.two_pow_pos (2 * P); omega, ?_, ?_⟩
  · intro p q hp hq _; rw [testBit_ALL2, testBit_ALL2]; simp [show p < 2 * P by omega, show q < 2 * P by omega]
  · intro p q hp hq _; rw [testBit_ALL2, testBit_ALL2]; simp [show P + p < 2 * P by omega, show P + q < 2 * P by omega]

lemma consistent_M60 : consistent M60 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hM60_def]
    have h1 : 2 ^ P ≤ 2 ^ (2 * P) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 0 < 2 ^ P := Nat.two_pow_pos P
    omega
  · intro p q hp hq _; rw [testBit_M60, testBit_M60]; simp [hp, hq]
  · intro p q hp hq _; rw [testBit_M60, testBit_M60]; simp [show ¬(P + p < P) by omega, show ¬(P + q < P) by omega]

lemma consistent_and {a b : ℕ} (ha : consistent a) (hb : consistent b) : consistent (a &&& b) := by
  refine ⟨lt_2P_of_testBit (fun i hi => by rw [Nat.testBit_land, testBit_lt_2P ha.1 hi]; rfl), ?_, ?_⟩
  · intro p q hp hq he; rw [Nat.testBit_land, Nat.testBit_land, ha.2.1 p q hp hq he, hb.2.1 p q hp hq he]
  · intro p q hp hq he; rw [Nat.testBit_land, Nat.testBit_land, ha.2.2 p q hp hq he, hb.2.2 p q hp hq he]

lemma consistent_or {a b : ℕ} (ha : consistent a) (hb : consistent b) : consistent (a ||| b) := by
  refine ⟨lt_2P_of_testBit (fun i hi => by rw [Nat.testBit_lor, testBit_lt_2P ha.1 hi, testBit_lt_2P hb.1 hi]; rfl), ?_, ?_⟩
  · intro p q hp hq he; rw [Nat.testBit_lor, Nat.testBit_lor, ha.2.1 p q hp hq he, hb.2.1 p q hp hq he]
  · intro p q hp hq he; rw [Nat.testBit_lor, Nat.testBit_lor, ha.2.2 p q hp hq he, hb.2.2 p q hp hq he]

def bopP (a b : ℕ) : Finset ℕ :=
  ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z % P60 ≠ 0 ∧ z >>> P ≠ M60)

theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def orB (x y : Bool) : Bool := Bool.rec y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frcT_eq {α : Type} (w : ℕ) (k : ℕ → α) : frcT w k = k w := by cases w <;> rfl

def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = ws.contains w := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memN w xs) true (Nat.beq w x) = _
    rw [brec, ih, List.contains_cons]
    have hq : Nat.beq w x = (w == x) := rfl
    rw [hq]; cases w == x <;> simp

def nsep (x : ℕ) : ℕ := Nat.land (Nat.mod x P60) (Nat.xor M60 (Nat.shiftRight x P))
def ncuts (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep w) ih) ws
def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq (Nat.shiftRight w P) M60)) false (Nat.beq (Nat.mod w P60) 0)

lemma testBit_nsep (x p : ℕ) :
    (nsep x).testBit p = (decide (p < P) && x.testBit p && !(x.testBit (P + p))) := by
  unfold nsep
  rw [land_eq, mod_eq, xor_eq, shr_eq, Nat.testBit_land, testBit_mod_P60, Nat.testBit_xor, testBit_M60, Nat.testBit_shiftRight]
  cases decide (p < P) <;> cases x.testBit p <;> cases x.testBit (P + p) <;> rfl

lemma testBit_ncuts (ws : List ℕ) (p : ℕ) :
    (ncuts ws).testBit p = ws.any (fun w => (nsep w).testBit p) := by
  induction ws with
  | nil => simp [ncuts]
  | cons w rest ih => change (Nat.lor (nsep w) (ncuts rest)).testBit p = _; simp [ih]

lemma ncuts_append (xs ys : List ℕ) : ncuts (xs ++ ys) = Nat.lor (ncuts xs) (ncuts ys) := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [lor_eq, Nat.testBit_lor, testBit_ncuts, testBit_ncuts, testBit_ncuts, List.any_append]

lemma ncuts_reverse (xs : List ℕ) : ncuts xs.reverse = ncuts xs := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [testBit_ncuts, testBit_ncuts]; simp

lemma ncuts_ins (w : ℕ) (l : List ℕ) : ncuts (ins w l) = Nat.lor (nsep w) (ncuts l) := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [lor_eq, Nat.testBit_lor, testBit_ncuts, testBit_ncuts]
  have hp : ∀ a, a ∈ ins w l ↔ a ∈ w :: l := fun a => (ins_perm w l).mem_iff
  cases h : (ins w l).any (fun x => (nsep x).testBit p)
  · symm; rw [Bool.or_eq_false_iff]; constructor
    · by_contra h1; have h1' : (nsep w).testBit p = true := by simpa using h1
      have : (ins w l).any (fun x => (nsep x).testBit p) = true :=
        List.any_eq_true.mpr ⟨w, (hp w).mpr (by simp), h1'⟩
      rw [h] at this; exact Bool.noConfusion this
    · cases ha : l.any (fun x => (nsep x).testBit p)
      · rfl
      · exfalso; obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp ha
        have : (ins w l).any (fun y => (nsep y).testBit p) = true :=
          List.any_eq_true.mpr ⟨x, (hp x).mpr (by simp [hx]), hxp⟩
        rw [h] at this; exact Bool.noConfusion this
  · symm; rw [Bool.or_eq_true]
    obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp h
    rcases List.mem_cons.mp ((hp x).mp hx) with rfl | hxl
    · exact Or.inl hxp
    · exact Or.inr (List.any_eq_true.mpr ⟨x, hxl, hxp⟩)

def uniqPairsGo (ws : List ℕ) (z1 z2 : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun z1 z2 => Nat.land z1 (Nat.xor M60 z2))
    (fun w _ ih z1 z2 =>
      frcT (nsep w) (fun s =>
      frcT (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
      frcT (Nat.lor z1 s) (fun z1' => ih z1' z2'))))
    ws z1 z2

def maskBits (ms : List (ℕ × ℕ)) (u : ℕ) (acc : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun p _ ih acc => Bool.rec (frcT (Nat.lor acc p.1) ih) (ih acc) (Nat.beq (Nat.land u p.2) 0))
    ms acc

def maskGroups (gs : List (ℕ × List (ℕ × ℕ))) (u : ℕ) (acc : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun g _ ih acc => Bool.rec (frcT (maskBits g.2 u acc) ih) (ih acc) (Nat.beq (Nat.land u g.1) 0))
    gs acc

def fConflict (u1 u2 : ℕ) (ms : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun m _ ih => Bool.rec (Bool.rec true ih (Nat.beq (Nat.land u2 m) 0)) ih (Nat.beq (Nat.land u1 m) 0))
    ms

def pairConflict (ts1 u1 : ℕ) (rest : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun p _ ih =>
      Bool.rec (Bool.rec ih true (fConflict u1 p.2 F_M)) ih (Nat.beq (Nat.land ts1 p.1) 0))
    rest

def buildSigsN (U : ℕ) (ns : List ℕ) (acc : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → Bool)
    (fun _ => true)
    (fun s _ ih acc =>
      frc (Nat.land s U) (fun u =>
        Bool.rec
          (frc (maskGroups T_GROUPS u 0) (fun ts =>
            Bool.rec (ih ((ts, u) :: acc)) false (pairConflict ts u acc)))
          (ih acc)
          (Nat.beq u 0)))
    ns acc

def okLcaGo (ws : List ℕ) (z1 z2 : ℕ) (ns : List ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → List ℕ → Bool)
    (fun z1 z2 ns =>
      frc (Nat.land z1 (Nat.xor M60 z2)) (fun U =>
        Bool.rec (buildSigsN U ns []) true (Nat.beq U 0)))
    (fun w _ ih z1 z2 ns =>
      frc (nsep w) (fun s =>
      frc (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
      frc (Nat.lor z1 s) (fun z1' => ih z1' z2' (s :: ns)))))
    ws z1 z2 ns

def okLcaCons (sw : ℕ) (r : List ℕ) : Bool := okLcaGo r sw 0 [sw]
def okLca (ws : List ℕ) : Bool := okLcaGo ws 0 0 []

lemma okLcaGo_eq (ws : List ℕ) : ∀ z1 z2 ns,
    okLcaGo ws z1 z2 ns =
      frc (uniqPairsGo ws z1 z2) (fun U => Bool.rec (buildSigsN U (ws.reverse.map nsep ++ ns) []) true (Nat.beq U 0)) := by
  induction ws with
  | nil => intro z1 z2 ns; rfl
  | cons w rest ih =>
    intro z1 z2 ns
    change frc (nsep w) (fun s => frc (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
      frc (Nat.lor z1 s) (fun z1' => okLcaGo rest z1' z2' (s :: ns)))) = _
    simp only [frc_eq]
    rw [ih, frc_eq]
    have hu : uniqPairsGo (w :: rest) z1 z2 = uniqPairsGo rest (Nat.lor z1 (nsep w)) (Nat.lor z2 (Nat.land z1 (nsep w))) := by
      change frcT (nsep w) (fun s => frcT (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
        frcT (Nat.lor z1 s) (fun z1' => uniqPairsGo rest z1' z2'))) = _
      simp only [frcT_eq]
    rw [hu]; simp [List.reverse_cons]

lemma okLcaCons_eq (w : ℕ) (r : List ℕ) : okLcaCons (nsep w) r = okLca (w :: r) := by
  unfold okLcaCons okLca
  change okLcaGo r (nsep w) 0 [nsep w] =
    frc (nsep w) (fun s => frc (Nat.lor 0 (Nat.land 0 s)) (fun z2' =>
      frc (Nat.lor 0 s) (fun z1' => okLcaGo r z1' z2' [s])))
  simp only [frc_eq, lor_eq, land_eq, Nat.zero_and, Nat.zero_or]

def mergeBip (ts u : ℕ) (comps : List (List (ℕ × ℕ) × List (ℕ × ℕ)))
    (newA newB : List (ℕ × ℕ)) (unhit : List (List (ℕ × ℕ) × List (ℕ × ℕ)))
    (k : List (List (ℕ × ℕ) × List (ℕ × ℕ)) → Bool) : Bool :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → List (ℕ × ℕ) → List (List (ℕ × ℕ) × List (ℕ × ℕ)) → Bool)
    (fun newA newB unhit => k ((newA, newB) :: unhit))
    (fun comp _ ih newA newB unhit =>
      Bool.rec
        (Bool.rec
          (ih newA newB (comp :: unhit))
          (ih (comp.1 ++ newA) (comp.2 ++ newB) unhit)
          (pairConflict ts u comp.2))
        (Bool.rec
          (ih (comp.2 ++ newA) (comp.1 ++ newB) unhit)
          false
          (pairConflict ts u comp.2))
        (pairConflict ts u comp.1))
    comps newA newB unhit

def buildBipN (U : ℕ) (ns : List ℕ) (comps : List (List (ℕ × ℕ) × List (ℕ × ℕ))) : Bool :=
  List.rec (motive := fun _ => List (List (ℕ × ℕ) × List (ℕ × ℕ)) → Bool)
    (fun _ => true)
    (fun s _ ih comps =>
      frc (Nat.land s U) (fun u =>
        Bool.rec
          (frc (maskGroups T_GROUPS u 0) (fun ts =>
            mergeBip ts u comps [(ts, u)] [] [] ih))
          (ih comps)
          (Nat.beq u 0)))
    ns comps

def okBipGo (ws : List ℕ) (z1 z2 : ℕ) (ns : List ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → List ℕ → Bool)
    (fun z1 z2 ns =>
      frc (Nat.land z1 (Nat.xor M60 z2)) (fun U =>
        Bool.rec (buildBipN U ns []) true (Nat.beq U 0)))
    (fun w _ ih z1 z2 ns =>
      frc (nsep w) (fun s =>
      frc (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
      frc (Nat.lor z1 s) (fun z1' => ih z1' z2' (s :: ns)))))
    ws z1 z2 ns

def okBipCons (sw : ℕ) (r : List ℕ) : Bool := okBipGo r sw 0 [sw]
def okBip (ws : List ℕ) : Bool := okBipGo ws 0 0 []

lemma okBipGo_eq (ws : List ℕ) : ∀ z1 z2 ns,
    okBipGo ws z1 z2 ns =
      frc (uniqPairsGo ws z1 z2) (fun U => Bool.rec (buildBipN U (ws.reverse.map nsep ++ ns) []) true (Nat.beq U 0)) := by
  induction ws with
  | nil => intro z1 z2 ns; rfl
  | cons w rest ih =>
    intro z1 z2 ns
    change frc (nsep w) (fun s => frc (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
      frc (Nat.lor z1 s) (fun z1' => okBipGo rest z1' z2' (s :: ns)))) = _
    simp only [frc_eq]
    rw [ih, frc_eq]
    have hu : uniqPairsGo (w :: rest) z1 z2 = uniqPairsGo rest (Nat.lor z1 (nsep w)) (Nat.lor z2 (Nat.land z1 (nsep w))) := by
      change frcT (nsep w) (fun s => frcT (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
        frcT (Nat.lor z1 s) (fun z1' => uniqPairsGo rest z1' z2'))) = _
      simp only [frcT_eq]
    rw [hu]; simp [List.reverse_cons]

lemma okBipCons_eq (w : ℕ) (r : List ℕ) : okBipCons (nsep w) r = okBip (w :: r) := by
  unfold okBipCons okBip
  change okBipGo r (nsep w) 0 [nsep w] =
    frc (nsep w) (fun s => frc (Nat.lor 0 (Nat.land 0 s)) (fun z2' =>
      frc (Nat.lor 0 s) (fun z1' => okBipGo r z1' z2' [s])))
  simp only [frc_eq, lor_eq, land_eq, Nat.zero_and, Nat.zero_or]

def isGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a M60) (fun _ _ _ => false) t) ws

theorem isGoal_eq (ws : List ℕ) : isGoal ws = (ws == [M60]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoal]; rfl
    | cons _ _ => simp [isGoal]

def reach1 (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq a M60)
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2 (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq a M60)
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (orB (Nat.beq a M60) (Nat.beq b M60))
             (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60)))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (orB (Nat.beq (Nat.land (Nat.land a b) c) M60)
          (orB (Nat.beq (Nat.lor (Nat.lor a b) c) M60)
          (orB (Nat.beq (Nat.lor (Nat.land a b) c) M60)
          (orB (Nat.beq (Nat.land (Nat.lor a b) c) M60)
          (orB (Nat.beq (Nat.lor (Nat.land a c) b) M60)
          (orB (Nat.beq (Nat.land (Nat.lor a c) b) M60)
          (orB (Nat.beq (Nat.lor (Nat.land b c) a) M60)
               (Nat.beq (Nat.land (Nat.lor b c) a) M60))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def revK (xs acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call; cases next c <;> rfl

def chkSlack (maxNext csz : ℕ) (sw : ℕ) (r : List ℕ) (k : Bool) : Bool :=
  Bool.rec k
    (Bool.rec
      (Bool.rec k (Bool.rec false k (okBipCons sw r)) (Nat.beq (Nat.succ csz) maxNext))
      (Bool.rec false k (okLcaCons sw r))
      (Nat.beq csz maxNext))
    (Nat.ble 4 maxNext)

def bOne (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (frc (nsep w2) (fun sw =>
       revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false
              (chkSlack maxNext (Nat.sub sz 1) sw r (insK w2 r (fun c => call next c)))
              (Nat.beq (Nat.lor sw base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false
              (chkSlack maxNext sz sw (a :: r) (insK a r (fun r1 => insK w2 r1 (fun c => call next c))))
              (Nat.beq (Nat.lor (Nat.lor sw base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false
              (chkSlack maxNext sz sw (b :: r) (insK b r (fun r1 => insK w2 r1 (fun c => call next c))))
              (Nat.beq (Nat.lor (Nat.lor sw base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (chkSlack maxNext (Nat.succ sz) sw (a :: b :: r) (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c)))))
            (Nat.ble (Nat.succ sz) maxNext))))))))
      (isFresh w2 ws))

def bOneT (chkL : Bool) (next : List ℕ → Bool) (ws : List ℕ) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (frc (nsep w2) (fun sw =>
        Bool.rec false
          (revK mid post (fun m => revK pre m (fun r =>
            Bool.rec (insK w2 r (fun c => call next c))
              (Bool.rec false (insK w2 r (fun c => call next c)) (okLcaCons sw r))
              chkL)))
          (Nat.beq (Nat.lor sw base) M60)))
      (isFresh w2 ws))

def bPair (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne maxNext sz next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne maxNext sz next ws a b sa sb base pre mid post (Nat.lor a b))

def bPairT (chkL : Bool) (next : List ℕ → Bool) (ws : List ℕ)
    (a b _ _ base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOneT chkL next ws base pre mid post (Nat.land a b))
      (bOneT chkL next ws base pre mid post (Nat.lor a b))

def innerAux (F : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      frc (nsep b) (fun sb =>
      frc (Nat.lor (Nat.lor preCut midCut) (ncuts post)) (fun base =>
        Bool.rec (frc (Nat.lor midCut sb) (fun mc1 => ih (b :: mid) mc1)) true
          (F a b sa sb base pre mid post))))
    rest mid midCut

def outerAux (F : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      frc (nsep a) (fun sa =>
        Bool.rec (frc (Nat.lor preCut sa) (fun pc1 => ih (a :: pre) pc1)) true
          (innerAux F a sa pre preCut rest [] 0)))
    ws pre preCut

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  frc (len ws) (fun sz =>
    orB (isGoal ws)
      (Bool.rec
        (outerAux (bPair (Nat.succ k1) sz next ws) ws [] 0)
        (outerAux (bPairT (Nat.ble 4 (Nat.succ k1)) next ws) ws [] 0)
        (Nat.beq sz (Nat.succ (Nat.succ k1)))))

def nopt2 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach2
    (fun k ih ws => stepF (Nat.succ (Nat.succ k)) ih ws)

def nopt : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | 1, ws => reach1 ws
  | k + 2, ws => nopt2 k ws

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepL (chkL : Bool) (raw c : List ℕ) : List (List ℕ) :=
  if chkL then (if okLca raw then [c] else []) else [c]

def keepS (maxNext csz : ℕ) (raw c : List ℕ) : List (List ℕ) :=
  if Nat.ble 4 maxNext then
    if Nat.beq csz maxNext then (if okLca raw then [c] else [])
    else if Nat.beq (Nat.succ csz) maxNext then (if okBip raw then [c] else [])
    else [c]
  else [c]

def kidsBOne (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws then
    let sw := nsep w
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor sw base) M60 then
      keepS maxNext (Nat.sub sz 1) (w :: r) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor sw base) sa) M60 then
      keepS maxNext sz (w :: a :: r) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor sw base) sb) M60 then
      keepS maxNext sz (w :: b :: r) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then
      keepS maxNext (Nat.succ sz) (w :: a :: b :: r) (ins w (ins a (ins b r))) else [])
  else []

def kidsBOneT (chkL : Bool) (ws : List ℕ) (base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws && Nat.beq (Nat.lor (nsep w) base) M60 then keepL chkL (w :: r) (ins w r) else []

def innerKids (maxNext sz : ℕ) (tight : Bool) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      let sb := nsep b
      let base := Nat.lor (Nat.lor preCut midCut) (ncuts post)
      let r := rOf pre mid post
      (if tight then kidsBOneT (Nat.ble 4 maxNext) ws base r (Nat.land a b) ++ kidsBOneT (Nat.ble 4 maxNext) ws base r (Nat.lor a b)
       else kidsBOne maxNext sz ws a b sa sb base r (Nat.land a b) ++ kidsBOne maxNext sz ws a b sa sb base r (Nat.lor a b)) ++
      innerKids maxNext sz tight ws a sa pre preCut post (b :: mid) (Nat.lor midCut sb)

def outerKids (maxNext sz : ℕ) (tight : Bool) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep a
      innerKids maxNext sz tight ws a sa pre preCut rest [] 0 ++
      outerKids maxNext sz tight ws rest (a :: pre) (Nat.lor preCut sa)

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  let sz := len ws
  outerKids (Nat.succ k1) sz (Nat.beq sz (Nat.succ (Nat.succ k1))) ws ws [] 0

def expand (k1 : ℕ) (L : List (List ℕ)) : List (List ℕ) := L.flatMap (kidsL k1)

lemma keepL_any (chkL : Bool) (raw c : List ℕ) (next : List ℕ → Bool) :
    (Bool.rec (next c) (Bool.rec false (next c) (okLca raw)) chkL) = (keepL chkL raw c).any next := by
  unfold keepL; rw [brec]; cases chkL <;> cases okLca raw <;> simp

lemma chkSlack_eq (maxNext csz w : ℕ) (r c : List ℕ) (next : List ℕ → Bool) :
    chkSlack maxNext csz (nsep w) r (next c) = (keepS maxNext csz (w :: r) c).any next := by
  unfold chkSlack keepS
  simp only [brec, okLcaCons_eq, okBipCons_eq]
  cases Nat.ble 4 maxNext <;> cases Nat.beq csz maxNext <;> cases Nat.beq (Nat.succ csz) maxNext <;>
    cases okLca (w :: r) <;> cases okBip (w :: r) <;> simp

theorem bOne_eq (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  unfold bOne kidsBOne rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, call_eq, chkSlack_eq]
  cases isFresh w ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    have harm : ∀ (b1 b2 : Bool) (L : List (List ℕ)),
        (if b1 = true then if b2 = true then L.any next else false else false) =
        (if (b1 && b2) = true then L else []).any next := by
      intro b1 b2 L; cases b1 <;> cases b2 <;> simp
    have harm4 : ∀ (b1 : Bool) (L : List (List ℕ)),
        (if b1 = true then L.any next else false) =
        (if b1 = true then L else []).any next := by
      intro b1 L; cases b1 <;> simp
    rw [harm, harm, harm, harm4]; simp [Bool.or_assoc]

theorem bOneT_eq (chkL : Bool) (next : List ℕ → Bool) (ws : List ℕ)
    (base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOneT chkL next ws base pre mid post w =
      (kidsBOneT chkL ws base (rOf pre mid post) w).any next := by
  unfold bOneT kidsBOneT keepL rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, call_eq, okLcaCons_eq]
  cases isFresh w ws <;> cases Nat.beq (Nat.lor (nsep w) base) M60 <;> cases chkL <;> cases okLca (w :: (pre.reverse ++ (mid.reverse ++ post))) <;> simp

theorem innerAux_eq (maxNext sz : ℕ) (tight : Bool) (next : List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ rest mid midCut,
      innerAux (if tight then bPairT (Nat.ble 4 maxNext) next ws else bPair maxNext sz next ws) a sa pre preCut rest mid midCut =
        (innerKids maxNext sz tight ws a sa pre preCut rest mid midCut).any next := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change frc (nsep b) (fun sb =>
      frc (Nat.lor (Nat.lor preCut midCut) (ncuts post)) (fun base =>
        Bool.rec (motive := fun _ => Bool)
          (frc (Nat.lor midCut sb) (fun mc1 =>
            innerAux (if tight then bPairT (Nat.ble 4 maxNext) next ws else bPair maxNext sz next ws) a sa pre preCut post (b :: mid) mc1))
          true
          ((if tight then bPairT (Nat.ble 4 maxNext) next ws else bPair maxNext sz next ws) a b sa sb base pre mid post))) = _
    simp only [frc_eq, brec, ih, innerKids, List.any_append]
    cases tight
    · simp only [Bool.false_eq_true, ↓reduceIte, bPair, orB_eq, bOne_eq, List.any_append]
      cases (kidsBOne maxNext sz ws a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) (rOf pre mid post) (Nat.land a b)).any next <;>
      cases (kidsBOne maxNext sz ws a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) (rOf pre mid post) (Nat.lor a b)).any next <;> simp
    · simp only [↓reduceIte, bPairT, orB_eq, bOneT_eq, List.any_append]
      cases (kidsBOneT (Nat.ble 4 maxNext) ws (Nat.lor (Nat.lor preCut midCut) (ncuts post)) (rOf pre mid post) (Nat.land a b)).any next <;>
      cases (kidsBOneT (Nat.ble 4 maxNext) ws (Nat.lor (Nat.lor preCut midCut) (ncuts post)) (rOf pre mid post) (Nat.lor a b)).any next <;> simp

theorem outerAux_eq (maxNext sz : ℕ) (tight : Bool) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux (if tight then bPairT (Nat.ble 4 maxNext) next ws else bPair maxNext sz next ws) rem pre preCut =
        (outerKids maxNext sz tight ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change frc (nsep a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (frc (Nat.lor preCut sa) (fun pc1 =>
          outerAux (if tight then bPairT (Nat.ble 4 maxNext) next ws else bPair maxNext sz next ws) rest (a :: pre) pc1))
        true
        (innerAux (if tight then bPairT (Nat.ble 4 maxNext) next ws else bPair maxNext sz next ws) a sa pre preCut rest [] 0)) = _
    simp only [frc_eq, brec, ih, innerAux_eq, outerKids, List.any_append]
    cases (innerKids maxNext sz tight ws a (nsep a) pre preCut rest [] 0).any next <;> simp

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = ((ws == [M60]) || (kidsL k1 ws).any next) := by
  unfold stepF kidsL
  simp only [frc_eq, orB_eq, isGoal_eq, brec]
  congr 1
  cases h : Nat.beq (len ws) (Nat.succ (Nat.succ k1))
  · simpa [h] using outerAux_eq (Nat.succ k1) (len ws) false next ws ws [] 0
  · simpa [h] using outerAux_eq (Nat.succ k1) (len ws) true next ws ws [] 0

theorem expand_refute (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand (k + 2) L).all (fun c => !nopt (k + 2) c) = true) :
    L.all (fun ws => !nopt (k + 3) ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !stepF (k + 2) (nopt (k + 2)) ws = true
  rw [stepF_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL (k + 2) ws).any (nopt (k + 2))
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ expand (k + 2) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

lemma bopP_mon (p : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit p = true ∧ z.testBit (P + p) = false) :
    (a.testBit p = true ∧ a.testBit (P + p) = false) ∨ (b.testBit p = true ∧ b.testBit (P + p) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit (P + p) <;> cases b.testBit p <;> cases b.testBit (P + p) <;> simp

lemma sep_of_live {k : ℕ} {s : Finset ℕ} (h : live bopP M60 k s) {p : ℕ} (hp : p < P) :
    ∃ w ∈ s, w.testBit p = true ∧ w.testBit (P + p) = false := by
  have hm1 : M60.testBit p = true := by rw [testBit_M60]; exact decide_eq_true hp
  have hm2 : M60.testBit (P + p) = false := by rw [testBit_M60]; exact decide_eq_false (by omega)
  exact live_separates (fun w => w.testBit p = true ∧ w.testBit (P + p) = false) ⟨hm1, hm2⟩ (bopP_mon p) h

lemma ncuts_of_live {k : ℕ} {ws : List ℕ} (h : live bopP M60 k ws.toFinset) : ncuts ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [testBit_ncuts, testBit_M60]
  by_cases hp : p < P
  · simp only [hp, decide_true]
    obtain ⟨w, hw, h1, h2⟩ := sep_of_live h hp
    exact List.any_eq_true.mpr ⟨w, List.mem_toFinset.mp hw, by rw [testBit_nsep]; simp [hp, h1, h2]⟩
  · simp only [hp, decide_false]
    cases ha : ws.any (fun w => (nsep w).testBit p)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp ha
      rw [testBit_nsep] at hw; simp [hp] at hw

def uniqSep (s : Finset ℕ) (u : ℕ) (p : ℕ) : Prop :=
  p < P ∧ u.testBit p = true ∧ u.testBit (P + p) = false ∧
  ∀ w ∈ s, w ≠ u → ¬(w.testBit p = true ∧ w.testBit (P + p) = false)

theorem live_tight_no_lca_conflict : ∀ k (s : Finset ℕ),
    (∀ x ∈ s, consistent x) →
    live bopP M60 k s → s.card = k + 1 →
    ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      ∀ p1 p2 q1 q2,
        uniqSep s u p1 → uniqSep s v p2 → p1 / NF = p2 / NF →
        uniqSep s u q1 → uniqSep s v q2 → q1 % NF = q2 % NF → False := by
  intro k; induction k with
  | zero =>
    intro s _ h _ u hu v hv huv _ _ _ _ _ _ _ _ _ _
    change s = {M60} at h; subst h
    simp only [Finset.mem_singleton] at hu hv; exact huv (hu.trans hv.symm)
  | succ k ih =>
    intro s hcons h hc u hu v hv huv p1 p2 q1 q2 hu1 hv2 hp12 hu3 hv4 hq12
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hrc : rest.card = k := by omega
      have ha_nr : a ∉ rest := by
        intro hm; rw [Finset.insert_comm, Finset.insert_eq_of_mem hm] at hc
        have := Finset.card_insert_le b rest; omega
      have hb_nr : b ∉ rest := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hc
        have := Finset.card_insert_le a rest; omega
      have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr, hrc]
      have hz_form : z = a &&& b ∨ z = a ||| b := by
        simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz; exact hz.1
      have hcons_z : consistent z := by
        rcases hz_form with rfl | rfl
        · exact consistent_and (hcons a (by simp)) (hcons b (by simp))
        · exact consistent_or (hcons a (by simp)) (hcons b (by simp))
      have hcons_tail : ∀ x ∈ insert z rest, consistent x := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hcons_z
        · exact hcons x (by simp [hx'])
      have transfer_same : ∀ x, x ∈ insert a (insert b rest) → (x = a ∨ x = b) →
          ∀ p0, uniqSep (insert a (insert b rest)) x p0 → uniqSep (insert z rest) z p0 := by
        intro x _ hxab p0 hux
        have hno_r : ∀ w ∈ rest, ¬(w.testBit p0 = true ∧ w.testBit (P + p0) = false) := by
          intro w hw
          have hwx : w ≠ x := by rcases hxab with rfl | rfl <;> (intro he; subst he; first | exact ha_nr hw | exact hb_nr hw)
          exact hux.2.2.2 w (by simp [hw]) hwx
        obtain ⟨w, hw, hwt, hwf⟩ := sep_of_live tail hux.1
        rcases Finset.mem_insert.mp hw with rfl | hwr
        · refine ⟨hux.1, hwt, hwf, fun y hy hyz => ?_⟩
          have hyr : y ∈ rest := (Finset.mem_insert.mp hy).resolve_left hyz
          exact hno_r y hyr
        · exact False.elim (hno_r w hwr ⟨hwt, hwf⟩)
      have transfer_rest : ∀ x ∈ rest, ∀ p0,
          uniqSep (insert a (insert b rest)) x p0 → uniqSep (insert z rest) x p0 := by
        intro x hxr p0 hux
        have hxa : a ≠ x := fun he => ha_nr (he ▸ hxr)
        have hxb : b ≠ x := fun he => hb_nr (he ▸ hxr)
        refine ⟨hux.1, hux.2.1, hux.2.2.1, fun y hy hyx => ?_⟩
        rcases Finset.mem_insert.mp hy with hyz | hyr
        · subst hyz; intro hsep
          rcases bopP_mon p0 a b y hz hsep with hma | hmb
          · exact hux.2.2.2 a (by simp) hxa hma
          · exact hux.2.2.2 b (by simp) hxb hmb
        · exact hux.2.2.2 y (by simp [hyr]) hyx
      have case_ab : ∀ (x y : ℕ), x ∈ insert a (insert b rest) → y ∈ insert a (insert b rest) →
          ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
          uniqSep (insert a (insert b rest)) x p1 → uniqSep (insert a (insert b rest)) y p2 →
          uniqSep (insert a (insert b rest)) x q1 → uniqSep (insert a (insert b rest)) y q2 → False := by
        intro x y hx hy hxy hx1 hy2 hx3 hy4
        have hxy_ne : x ≠ y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab; exact hab.symm
        have hcy : consistent y := hcons y hy
        rcases hz_form with hz_and | hz_or
        · have hy_q1f : y.testBit (P + q1) = false := by
            rw [hcy.2.2 q1 q2 hx3.1 hy4.1 hq12]; exact hy4.2.2.1
          have hy_q1t : y.testBit q1 = false := by
            cases hyt : y.testBit q1
            · rfl
            · exact False.elim (hx3.2.2.2 y hy hxy_ne.symm ⟨hyt, hy_q1f⟩)
          have hz_q1t : z.testBit q1 = false := by
            rw [hz_and, Nat.testBit_land]; rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hy_q1t]
          have hzx := (transfer_same x hx (by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp) q1 hx3).2.1
          rw [hz_q1t] at hzx; exact Bool.noConfusion hzx
        · have hy_p1t : y.testBit p1 = true := by
            rw [hcy.2.1 p1 p2 hx1.1 hy2.1 hp12]; exact hy2.2.1
          have hy_p1f : y.testBit (P + p1) = true := by
            cases hyf : y.testBit (P + p1)
            · exact False.elim (hx1.2.2.2 y hy hxy_ne.symm ⟨hy_p1t, hyf⟩)
            · rfl
          have hz_p1f : z.testBit (P + p1) = true := by
            rw [hz_or, Nat.testBit_lor]; rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hy_p1f]
          have hzx := (transfer_same x hx (by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp) p1 hx1).2.2.1
          rw [hz_p1f] at hzx; exact Bool.noConfusion hzx
      rcases Finset.mem_insert.mp hu with hua | hu'
      · rcases Finset.mem_insert.mp hv with hva | hv'
        · exact huv (hua.trans hva.symm)
        · rcases Finset.mem_insert.mp hv' with hvb | hvr
          · exact case_ab u v hu hv (Or.inl ⟨hua, hvb⟩) hu1 hv2 hu3 hv4
          · exact ih (insert z rest) hcons_tail tail ht_eq z (by simp) v (by simp [hvr]) (fun he => hzr (he ▸ hvr))
              p1 p2 q1 q2 (transfer_same u hu (Or.inl hua) p1 hu1) (transfer_rest v hvr p2 hv2) hp12
              (transfer_same u hu (Or.inl hua) q1 hu3) (transfer_rest v hvr q2 hv4) hq12
      · rcases Finset.mem_insert.mp hu' with hub | hur
        · rcases Finset.mem_insert.mp hv with hva | hv'
          · exact case_ab u v hu hv (Or.inr ⟨hub, hva⟩) hu1 hv2 hu3 hv4
          · rcases Finset.mem_insert.mp hv' with hvb | hvr
            · exact huv (hub.trans hvb.symm)
            · exact ih (insert z rest) hcons_tail tail ht_eq z (by simp) v (by simp [hvr]) (fun he => hzr (he ▸ hvr))
                p1 p2 q1 q2 (transfer_same u hu (Or.inr hub) p1 hu1) (transfer_rest v hvr p2 hv2) hp12
                (transfer_same u hu (Or.inr hub) q1 hu3) (transfer_rest v hvr q2 hv4) hq12
        · rcases Finset.mem_insert.mp hv with hva | hv'
          · exact ih (insert z rest) hcons_tail tail ht_eq u (by simp [hur]) z (by simp) (fun he => hzr (he.symm ▸ hur))
              p1 p2 q1 q2 (transfer_rest u hur p1 hu1) (transfer_same v hv (Or.inl hva) p2 hv2) hp12
              (transfer_rest u hur q1 hu3) (transfer_same v hv (Or.inl hva) q2 hv4) hq12
          · rcases Finset.mem_insert.mp hv' with hvb | hvr
            · exact ih (insert z rest) hcons_tail tail ht_eq u (by simp [hur]) z (by simp) (fun he => hzr (he.symm ▸ hur))
                p1 p2 q1 q2 (transfer_rest u hur p1 hu1) (transfer_same v hv (Or.inr hvb) p2 hv2) hp12
                (transfer_rest u hur q1 hu3) (transfer_same v hv (Or.inr hvb) q2 hv4) hq12
            · exact ih (insert z rest) hcons_tail tail ht_eq u (by simp [hur]) v (by simp [hvr]) huv
                p1 p2 q1 q2 (transfer_rest u hur p1 hu1) (transfer_rest v hvr p2 hv2) hp12
                (transfer_rest u hur q1 hu3) (transfer_rest v hvr q2 hv4) hq12

lemma testBit_uniqPairsGo (p : ℕ) (hp : p < P) : ∀ (ws : List ℕ) (z1 z2 : ℕ),
    ws.Nodup →
    (uniqPairsGo ws z1 z2).testBit p = true →
    z1.testBit p = false → z2.testBit p = false →
    ∃ u ∈ ws, u.testBit p = true ∧ u.testBit (P + p) = false ∧
      ∀ w ∈ ws, w ≠ u → ¬(w.testBit p = true ∧ w.testBit (P + p) = false) := by
  intro ws; induction ws with
  | nil =>
    intro z1 z2 _ h hz1 _
    change (Nat.land z1 (Nat.xor M60 z2)).testBit p = true at h
    rw [land_eq, Nat.testBit_land, hz1] at h; simp at h
  | cons w rest ih =>
    intro z1 z2 hnd h hz1 hz2
    obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hnd
    change (frcT (nsep w) (fun s => frcT (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
      frcT (Nat.lor z1 s) (fun z1' => uniqPairsGo rest z1' z2')))).testBit p = true at h
    simp only [frcT_eq] at h
    cases hsw : (nsep w).testBit p
    · have hz1' : (Nat.lor z1 (nsep w)).testBit p = false := by rw [lor_eq, Nat.testBit_lor, hz1, hsw]; rfl
      have hz2' : (Nat.lor z2 (Nat.land z1 (nsep w))).testBit p = false := by rw [lor_eq, land_eq, Nat.testBit_lor, Nat.testBit_land, hz2, hsw]; simp
      obtain ⟨u, hu, hut, huf, huniq⟩ := ih _ _ hrest_nd h hz1' hz2'
      refine ⟨u, List.mem_cons_of_mem _ hu, hut, huf, fun y hy hyu => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · intro ⟨h1, h2⟩; rw [testBit_nsep] at hsw; simp [hp, h1, h2] at hsw
      · exact huniq y hy' hyu
    · have hwsep : w.testBit p = true ∧ w.testBit (P + p) = false := by
        rw [testBit_nsep] at hsw; simp only [hp, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hsw; exact hsw
      have hstep : ∀ (L : List ℕ) (a1 a2 : ℕ), a1.testBit p = true →
          (uniqPairsGo L a1 a2).testBit p = true →
          a2.testBit p = false ∧ ∀ y ∈ L, ¬(y.testBit p = true ∧ y.testBit (P + p) = false) := by
        intro L; induction L with
        | nil =>
          intro a1 a2 _ hl
          change (Nat.land a1 (Nat.xor M60 a2)).testBit p = true at hl
          rw [land_eq, xor_eq, Nat.testBit_land, Nat.testBit_xor, testBit_M60, decide_eq_true hp] at hl
          cases ha2 : a2.testBit p <;> simp [ha2] at hl
          exact ⟨rfl, fun _ hy => by simp at hy⟩
        | cons y ys ihy =>
          intro a1 a2 ha1 hl
          change (frcT (nsep y) (fun s => frcT (Nat.lor a2 (Nat.land a1 s)) (fun a2' =>
            frcT (Nat.lor a1 s) (fun a1' => uniqPairsGo ys a1' a2')))).testBit p = true at hl
          simp only [frcT_eq] at hl
          have ha1' : (Nat.lor a1 (nsep y)).testBit p = true := by rw [lor_eq, Nat.testBit_lor, ha1]; rfl
          obtain ⟨ha2'f, hys⟩ := ihy _ _ ha1' hl
          rw [lor_eq, land_eq, Nat.testBit_lor, Nat.testBit_land, ha1] at ha2'f
          cases ha2v : a2.testBit p <;> cases hsy : (nsep y).testBit p <;> simp [ha2v, hsy] at ha2'f
          refine ⟨rfl, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · intro ⟨h1, h2⟩; rw [testBit_nsep] at hsy; simp [hp, h1, h2] at hsy
          · exact hys q hq'
      have hz1' : (Nat.lor z1 (nsep w)).testBit p = true := by rw [lor_eq, Nat.testBit_lor, hsw]; simp
      have hno_rest := (hstep rest _ _ hz1' h).2
      refine ⟨w, by simp, hwsep.1, hwsep.2, fun y hy hyw => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact False.elim (hyw rfl)
      · exact hno_rest y hy'

lemma uniqSep_of_U {ws : List ℕ} (hnd : ws.Nodup) {w p : ℕ} (hw : w ∈ ws)
    (hbit : (Nat.land (nsep w) (uniqPairsGo ws 0 0)).testBit p = true) : uniqSep ws.toFinset w p := by
  rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at hbit
  have hns := hbit.1; rw [testBit_nsep] at hns
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hns
  obtain ⟨⟨hp, hwt⟩, hwf⟩ := hns
  obtain ⟨u, hu, hut, huf, huniq⟩ := testBit_uniqPairsGo p hp ws 0 0 hnd hbit.2 (by simp) (by simp)
  have heq : w = u := by by_contra hne; exact huniq w hw hne ⟨hwt, hwf⟩
  subst heq
  exact ⟨hp, hut, huf, fun y hy hyu => huniq y (List.mem_toFinset.mp hy) hyu⟩

lemma maskBits_sound (key : ℕ → ℕ) (u : ℕ) :
    ∀ (ms : List (ℕ × ℕ)) (acc : ℕ),
      (∀ m ∈ ms, ∃ k, m.1 = 2 ^ k ∧ ∀ p, m.2.testBit p = true → p < P ∧ key p = k) →
      (∀ k, acc.testBit k = true → ∃ p, u.testBit p = true ∧ key p = k) →
      ∀ k, (maskBits ms u acc).testBit k = true → ∃ p, u.testBit p = true ∧ key p = k := by
  intro ms; induction ms with
  | nil => intro acc _ hacc; exact hacc
  | cons m rest ih =>
    intro acc hms hacc
    obtain ⟨k0, hm1, hm2⟩ := hms m (by simp)
    have hrest : ∀ q ∈ rest, ∃ k, q.1 = 2 ^ k ∧ ∀ p, q.2.testBit p = true → p < P ∧ key p = k :=
      fun q hq => hms q (List.mem_cons_of_mem _ hq)
    change ∀ k, (Bool.rec (motive := fun _ => ℕ) (frcT (Nat.lor acc m.1) (maskBits rest u))
      (maskBits rest u acc) (Nat.beq (Nat.land u m.2) 0)).testBit k = true → _
    rw [brec]
    by_cases h0 : Nat.beq (Nat.land u m.2) 0 = true
    · simp only [h0, ↓reduceIte]; exact ih acc hrest hacc
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, frcT_eq]
      apply ih (Nat.lor acc m.1) hrest
      intro k hk
      rw [lor_eq, Nat.testBit_lor, Bool.or_eq_true] at hk
      rcases hk with ha | hmbit
      · exact hacc k ha
      · rw [hm1, Nat.testBit_two_pow] at hmbit
        have heq : k0 = k := of_decide_eq_true hmbit
        subst heq
        have hne : Nat.land u m.2 ≠ 0 := fun he => h0 (Nat.beq_eq.mpr he)
        have htb := Nat.testBit_log2 hne
        rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at htb
        exact ⟨Nat.log2 (Nat.land u m.2), htb.1, (hm2 _ htb.2).2⟩

lemma maskGroups_sound (key : ℕ → ℕ) (u : ℕ) :
    ∀ (gs : List (ℕ × List (ℕ × ℕ))) (acc : ℕ),
      (∀ g ∈ gs, ∀ m ∈ g.2, ∃ k, m.1 = 2 ^ k ∧ ∀ p, m.2.testBit p = true → p < P ∧ key p = k) →
      (∀ k, acc.testBit k = true → ∃ p, u.testBit p = true ∧ key p = k) →
      ∀ k, (maskGroups gs u acc).testBit k = true → ∃ p, u.testBit p = true ∧ key p = k := by
  intro gs; induction gs with
  | nil => intro acc _ hacc; exact hacc
  | cons g rest ih =>
    intro acc hgs hacc
    have hrest : ∀ q ∈ rest, ∀ m ∈ q.2, ∃ k, m.1 = 2 ^ k ∧ ∀ p, m.2.testBit p = true → p < P ∧ key p = k :=
      fun q hq => hgs q (List.mem_cons_of_mem _ hq)
    change ∀ k, (Bool.rec (motive := fun _ => ℕ) (frcT (maskBits g.2 u acc) (maskGroups rest u))
      (maskGroups rest u acc) (Nat.beq (Nat.land u g.1) 0)).testBit k = true → _
    rw [brec]
    by_cases h0 : Nat.beq (Nat.land u g.1) 0 = true
    · simp only [h0, ↓reduceIte]; exact ih acc hrest hacc
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, frcT_eq]
      exact ih (maskBits g.2 u acc) hrest (maskBits_sound key u g.2 acc (hgs g (by simp)) hacc)

lemma hT_GROUPS_spec : ∀ g ∈ T_GROUPS, ∀ m ∈ g.2, ∃ ti, m.1 = 2 ^ ti ∧ ∀ p, m.2.testBit p = true → p < P ∧ p / NF = ti := by
  intro g hg m hm
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hT_GROUPS g hg) m hm
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h1
  refine ⟨Nat.log2 m.1, h1.1.1.1, fun p hp => ?_⟩
  have hlt : p < P := by
    by_contra hge; rw [testBit_lt_P60 h1.1.2 (Nat.le_of_not_lt hge)] at hp; exact Bool.noConfusion hp
  have h2 := List.all_eq_true.mp h1.2 p (List.mem_range.mpr hlt)
  simp only [hp, Bool.not_true, Bool.false_or, beq_iff_eq] at h2
  exact ⟨hlt, h2⟩

lemma hF_M_spec : ∀ m ∈ F_M, ∃ fi, ∀ p, m.testBit p = true → p < P ∧ p % NF = fi := by
  intro m hm
  obtain ⟨fm, hfm, rfl⟩ := List.mem_map.mp hm
  have h1 := List.all_eq_true.mp hF_MASKS fm hfm
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h1
  refine ⟨Nat.log2 fm.1, fun p hp => ?_⟩
  have hlt : p < P := by
    by_contra hge; rw [testBit_lt_P60 h1.1.2 (Nat.le_of_not_lt hge)] at hp; exact Bool.noConfusion hp
  have h2 := List.all_eq_true.mp h1.2 p (List.mem_range.mpr hlt)
  simp only [hp, Bool.not_true, Bool.false_or, beq_iff_eq] at h2
  exact ⟨hlt, h2⟩

lemma fConflict_false_of (u1 u2 : ℕ) (ms : List ℕ)
    (hno : ∀ m ∈ ms, Nat.land u1 m = 0 ∨ Nat.land u2 m = 0) :
    fConflict u1 u2 ms = false := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    change Bool.rec (motive := fun _ => Bool)
      (Bool.rec true (fConflict u1 u2 rest) (Nat.beq (Nat.land u2 m) 0))
      (fConflict u1 u2 rest) (Nat.beq (Nat.land u1 m) 0) = false
    rw [brec, brec]
    have hih := ih (fun q hq => hno q (List.mem_cons_of_mem _ hq))
    rcases hno m (by simp) with h1 | h2
    · rw [Nat.beq_eq.mpr h1]; simp [hih]
    · rw [Nat.beq_eq.mpr h2]; cases Nat.beq (Nat.land u1 m) 0 <;> simp [hih]

lemma pairConflict_false_of (ts1 u1 : ℕ) (rest : List (ℕ × ℕ))
    (hno : ∀ p ∈ rest, Nat.land ts1 p.1 = 0 ∨ fConflict u1 p.2 F_M = false) :
    pairConflict ts1 u1 rest = false := by
  induction rest with
  | nil => rfl
  | cons p ps ih =>
    change Bool.rec (motive := fun _ => Bool)
      (Bool.rec (pairConflict ts1 u1 ps) true (fConflict u1 p.2 F_M))
      (pairConflict ts1 u1 ps) (Nat.beq (Nat.land ts1 p.1) 0) = false
    rw [brec, brec]
    have hih := ih (fun q hq => hno q (List.mem_cons_of_mem _ hq))
    rcases hno p (by simp) with h1 | h2
    · rw [Nat.beq_eq.mpr h1]; simp [hih]
    · rw [h2]; cases Nat.beq (Nat.land ts1 p.1) 0 <;> simp [hih]

lemma okLca_of_live {k : ℕ} {ws : List ℕ} (hnd : ws.Nodup) (hcons : ∀ x ∈ ws, consistent x)
    (h : live bopP M60 k ws.toFinset) (hc : ws.length = k + 1) : okLca ws = true := by
  unfold okLca; rw [okLcaGo_eq, frc_eq, brec, List.append_nil]
  set U := uniqPairsGo ws 0 0
  by_cases hU0 : Nat.beq U 0 = true
  · simp [hU0]
  · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
    have hcard : ws.toFinset.card = k + 1 := by rw [List.toFinset_card_of_nodup hnd, hc]
    have hcons_fs : ∀ x ∈ ws.toFinset, consistent x := fun x hx => hcons x (List.mem_toFinset.mp hx)
    suffices hgo : ∀ (L : List ℕ) (acc : List (ℕ × ℕ)),
        L.Nodup → (∀ w ∈ L, w ∈ ws) →
        (∀ s ∈ acc, ∃ v ∈ ws, v ∉ L ∧
          (∀ ti, s.1.testBit ti = true → ∃ p, uniqSep ws.toFinset v p ∧ p / NF = ti) ∧
          (∀ q, s.2.testBit q = true → uniqSep ws.toFinset v q)) →
        buildSigsN U (L.map nsep) acc = true by
      exact hgo ws.reverse [] (List.nodup_reverse.mpr hnd) (fun _ hx => List.mem_reverse.mp hx) (fun _ hs => by simp at hs)
    intro L; induction L with
    | nil => intro _ _ _ _; rfl
    | cons w rest ih =>
      intro acc hLnd hsub hacc
      obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hLnd
      have hw_ws : w ∈ ws := hsub w (by simp)
      have hsub_r : ∀ x ∈ rest, x ∈ ws := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      have hacc_r : ∀ s ∈ acc, ∃ v ∈ ws, v ∉ rest ∧
          (∀ ti, s.1.testBit ti = true → ∃ p, uniqSep ws.toFinset v p ∧ p / NF = ti) ∧
          (∀ q, s.2.testBit q = true → uniqSep ws.toFinset v q) := by
        intro s hs; obtain ⟨v, hv, hvL, h1, h2⟩ := hacc s hs
        exact ⟨v, hv, fun hm => hvL (List.mem_cons_of_mem _ hm), h1, h2⟩
      rw [List.map_cons]
      change frc (Nat.land (nsep w) U) (fun u =>
        Bool.rec (motive := fun _ => Bool)
          (frc (maskGroups T_GROUPS u 0) (fun ts =>
            Bool.rec (buildSigsN U (rest.map nsep) ((ts, u) :: acc)) false (pairConflict ts u acc)))
          (buildSigsN U (rest.map nsep) acc)
          (Nat.beq u 0)) = true
      simp only [frc_eq, brec]
      by_cases hu0 : Nat.beq (Nat.land (nsep w) U) 0 = true
      · simp only [hu0, ↓reduceIte]; exact ih acc hrest_nd hsub_r hacc_r
      · simp only [hu0, Bool.false_eq_true, ↓reduceIte]
        set u := Nat.land (nsep w) U
        set ts := maskGroups T_GROUPS u 0
        have hu_sep : ∀ q, u.testBit q = true → uniqSep ws.toFinset w q :=
          fun q hq => uniqSep_of_U hnd hw_ws hq
        have hts : ∀ ti, ts.testBit ti = true → ∃ p, uniqSep ws.toFinset w p ∧ p / NF = ti := by
          intro ti hti
          obtain ⟨p, hpu, hpk⟩ := maskGroups_sound (· / NF) u T_GROUPS 0 hT_GROUPS_spec (fun _ h0 => by simp at h0) ti hti
          exact ⟨p, hu_sep p hpu, hpk⟩
        have hpc : pairConflict ts u acc = false := by
          apply pairConflict_false_of; intro s hs
          by_cases hT0 : Nat.land ts s.1 = 0
          · exact Or.inl hT0
          · right; apply fConflict_false_of; intro m hm
            by_contra hboth; push Not at hboth
            obtain ⟨v, hv_ws, hvL, hvT, hvU⟩ := hacc s hs
            have hwv : w ≠ v := fun he => hvL (he ▸ by simp)
            set ti := Nat.log2 (Nat.land ts s.1)
            have htbT := Nat.testBit_log2 hT0
            rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at htbT
            obtain ⟨p1, hp1, hp1k⟩ := hts ti htbT.1
            obtain ⟨p2, hp2, hp2k⟩ := hvT ti htbT.2
            obtain ⟨fi, hfm⟩ := hF_M_spec m hm
            set q1 := Nat.log2 (Nat.land u m)
            set q2 := Nat.log2 (Nat.land s.2 m)
            have htb1 := Nat.testBit_log2 hboth.1
            have htb2 := Nat.testBit_log2 hboth.2
            rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at htb1 htb2
            have hq1 := hu_sep q1 htb1.1
            have hq2 := hvU q2 htb2.1
            have hq1k := (hfm q1 htb1.2).2
            have hq2k := (hfm q2 htb2.2).2
            exact live_tight_no_lca_conflict k ws.toFinset hcons_fs h hcard
              w (List.mem_toFinset.mpr hw_ws) v (List.mem_toFinset.mpr hv_ws) hwv
              p1 p2 q1 q2 hp1 hp2 (hp1k.trans hp2k.symm) hq1 hq2 (hq1k.trans hq2k.symm)
        simp only [hpc, Bool.false_eq_true, ↓reduceIte]
        apply ih ((ts, u) :: acc) hrest_nd hsub_r
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact ⟨w, hw_ws, hw_nr, hts, hu_sep⟩
        · exact hacc_r s hs'

def lcaConflict (s : Finset ℕ) (u v : ℕ) : Prop :=
  u ≠ v ∧
  (∃ p1 p2, uniqSep s u p1 ∧ uniqSep s v p2 ∧ p1 / NF = p2 / NF) ∧
  (∃ q1 q2, uniqSep s u q1 ∧ uniqSep s v q2 ∧ q1 % NF = q2 % NF)

theorem live_slack1_lca_bipartite : ∀ k (s : Finset ℕ),
    (∀ x ∈ s, consistent x) →
    live bopP M60 k s → s.card = k →
    ∃ col : ℕ → Bool, ∀ u ∈ s, ∀ v ∈ s, lcaConflict s u v → col u ≠ col v := by
  intro k; induction k with
  | zero =>
    intro s _ h hc
    change s = {M60} at h; subst h; simp at hc
  | succ k ih =>
    intro s hcons h hc
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · refine ⟨fun _ => false, fun u hu v hv ⟨huv, ⟨p1, p2, hu1, hv2, hp12⟩, ⟨q1, q2, hu3, hv4, hq12⟩⟩ => ?_⟩
      exact False.elim (live_tight_no_lca_conflict k s hcons skip hc u hu v hv huv p1 p2 q1 q2 hu1 hv2 hp12 hu3 hv4 hq12)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hz_form : z = a &&& b ∨ z = a ||| b := by
        simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz; exact hz.1
      have hcons_z : consistent z := by
        rcases hz_form with rfl | rfl
        · exact consistent_and (hcons a (by simp)) (hcons b (by simp))
        · exact consistent_or (hcons a (by simp)) (hcons b (by simp))
      have hcons_tail : ∀ x ∈ insert z rest, consistent x := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hcons_z
        · exact hcons x (by simp [hx'])
      by_cases ha_r : a ∈ rest
      · have hb_nr : b ∉ rest := by
          intro hb_r
          have hs_eq : insert a (insert b rest) = rest := by
            rw [Finset.insert_eq_of_mem hb_r, Finset.insert_eq_of_mem ha_r]
          rw [hs_eq] at hc; omega
        have hrc : rest.card = k := by
          have hs_eq : insert a (insert b rest) = insert b rest := by
            rw [Finset.insert_comm, Finset.insert_eq_of_mem ha_r]
          rw [hs_eq, Finset.card_insert_of_notMem hb_nr] at hc; omega
        have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr, hrc]
        refine ⟨fun x => decide (x = a), fun u hu v hv ⟨huv, ⟨p1, p2, hu1, hv2, hp12⟩, ⟨q1, q2, hu3, hv4, hq12⟩⟩ => ?_⟩
        by_cases hua : u = a
        · subst hua; simp [Ne.symm huv]
        · by_cases hva : v = a
          · subst hva; simp [hua]
          · have transfer_b : ∀ p0, uniqSep (insert a (insert b rest)) b p0 → uniqSep (insert z rest) z p0 := by
              intro p0 hub
              have hno_r : ∀ w ∈ rest, ¬(w.testBit p0 = true ∧ w.testBit (P + p0) = false) := by
                intro w hw; exact hub.2.2.2 w (by simp [hw]) (fun he => hb_nr (he ▸ hw))
              obtain ⟨w, hw, hwt, hwf⟩ := sep_of_live tail hub.1
              rcases Finset.mem_insert.mp hw with rfl | hwr
              · refine ⟨hub.1, hwt, hwf, fun y hy hyz => hno_r y ((Finset.mem_insert.mp hy).resolve_left hyz)⟩
              · exact False.elim (hno_r w hwr ⟨hwt, hwf⟩)
            have transfer_r : ∀ x ∈ rest, x ≠ a → ∀ p0, uniqSep (insert a (insert b rest)) x p0 → uniqSep (insert z rest) x p0 := by
              intro x hxr hxa p0 hux
              have hxb : b ≠ x := fun he => hb_nr (he ▸ hxr)
              refine ⟨hux.1, hux.2.1, hux.2.2.1, fun y hy hyx => ?_⟩
              rcases Finset.mem_insert.mp hy with rfl | hyr
              · intro hsep; rcases bopP_mon p0 a b y hz hsep with hma | hmb
                · exact hux.2.2.2 a (by simp) (Ne.symm hxa) hma
                · exact hux.2.2.2 b (by simp) hxb hmb
              · exact hux.2.2.2 y (by simp [hyr]) hyx
            have hu' : u = b ∨ u ∈ rest := by
              rcases Finset.mem_insert.mp hu with h | h; exact absurd h hua
              exact Finset.mem_insert.mp h
            have hv' : v = b ∨ v ∈ rest := by
              rcases Finset.mem_insert.mp hv with h | h; exact absurd h hva
              exact Finset.mem_insert.mp h
            exfalso
            rcases hu' with rfl | hur <;> rcases hv' with rfl | hvr
            · exact huv rfl
            · exact live_tight_no_lca_conflict k (insert z rest) hcons_tail tail ht_eq
                z (by simp) v (by simp [hvr]) (fun he => hzr (he ▸ hvr))
                p1 p2 q1 q2 (transfer_b p1 hu1) (transfer_r v hvr hva p2 hv2) hp12
                (transfer_b q1 hu3) (transfer_r v hvr hva q2 hv4) hq12
            · exact live_tight_no_lca_conflict k (insert z rest) hcons_tail tail ht_eq
                u (by simp [hur]) z (by simp) (fun he => hzr (he.symm ▸ hur))
                p1 p2 q1 q2 (transfer_r u hur hua p1 hu1) (transfer_b p2 hv2) hp12
                (transfer_r u hur hua q1 hu3) (transfer_b q2 hv4) hq12
            · exact live_tight_no_lca_conflict k (insert z rest) hcons_tail tail ht_eq
                u (by simp [hur]) v (by simp [hvr]) huv
                p1 p2 q1 q2 (transfer_r u hur hua p1 hu1) (transfer_r v hvr hva p2 hv2) hp12
                (transfer_r u hur hua q1 hu3) (transfer_r v hvr hva q2 hv4) hq12
      · by_cases hb_r : b ∈ rest
        · have hrc : rest.card = k := by
            have hs_eq : insert a (insert b rest) = insert a rest := by rw [Finset.insert_eq_of_mem hb_r]
            rw [hs_eq, Finset.card_insert_of_notMem ha_r] at hc; omega
          have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr, hrc]
          refine ⟨fun x => decide (x = b), fun u hu v hv ⟨huv, ⟨p1, p2, hu1, hv2, hp12⟩, ⟨q1, q2, hu3, hv4, hq12⟩⟩ => ?_⟩
          by_cases hub : u = b
          · subst hub; simp [Ne.symm huv]
          · by_cases hvb : v = b
            · subst hvb; simp [hub]
            · have transfer_a : ∀ p0, uniqSep (insert a (insert b rest)) a p0 → uniqSep (insert z rest) z p0 := by
                intro p0 hua
                have hno_r : ∀ w ∈ rest, ¬(w.testBit p0 = true ∧ w.testBit (P + p0) = false) := by
                  intro w hw; exact hua.2.2.2 w (by simp [hw]) (fun he => ha_r (he ▸ hw))
                obtain ⟨w, hw, hwt, hwf⟩ := sep_of_live tail hua.1
                rcases Finset.mem_insert.mp hw with rfl | hwr
                · refine ⟨hua.1, hwt, hwf, fun y hy hyz => hno_r y ((Finset.mem_insert.mp hy).resolve_left hyz)⟩
                · exact False.elim (hno_r w hwr ⟨hwt, hwf⟩)
              have transfer_r : ∀ x ∈ rest, x ≠ b → ∀ p0, uniqSep (insert a (insert b rest)) x p0 → uniqSep (insert z rest) x p0 := by
                intro x hxr hxb p0 hux
                have hxa : a ≠ x := fun he => ha_r (he ▸ hxr)
                refine ⟨hux.1, hux.2.1, hux.2.2.1, fun y hy hyx => ?_⟩
                rcases Finset.mem_insert.mp hy with rfl | hyr
                · intro hsep; rcases bopP_mon p0 a b y hz hsep with hma | hmb
                  · exact hux.2.2.2 a (by simp) hxa hma
                  · exact hux.2.2.2 b (by simp) (Ne.symm hxb) hmb
                · exact hux.2.2.2 y (by simp [hyr]) hyx
              have hu' : u = a ∨ u ∈ rest := by
                rcases Finset.mem_insert.mp hu with h | h; exact Or.inl h
                rcases Finset.mem_insert.mp h with h2 | h2; exact absurd h2 hub; exact Or.inr h2
              have hv' : v = a ∨ v ∈ rest := by
                rcases Finset.mem_insert.mp hv with h | h; exact Or.inl h
                rcases Finset.mem_insert.mp h with h2 | h2; exact absurd h2 hvb; exact Or.inr h2
              exfalso
              rcases hu' with rfl | hur <;> rcases hv' with rfl | hvr
              · exact huv rfl
              · exact live_tight_no_lca_conflict k (insert z rest) hcons_tail tail ht_eq
                  z (by simp) v (by simp [hvr]) (fun he => hzr (he ▸ hvr))
                  p1 p2 q1 q2 (transfer_a p1 hu1) (transfer_r v hvr hvb p2 hv2) hp12
                  (transfer_a q1 hu3) (transfer_r v hvr hvb q2 hv4) hq12
              · exact live_tight_no_lca_conflict k (insert z rest) hcons_tail tail ht_eq
                  u (by simp [hur]) z (by simp) (fun he => hzr (he.symm ▸ hur))
                  p1 p2 q1 q2 (transfer_r u hur hub p1 hu1) (transfer_a p2 hv2) hp12
                  (transfer_r u hur hub q1 hu3) (transfer_a q2 hv4) hq12
              · exact live_tight_no_lca_conflict k (insert z rest) hcons_tail tail ht_eq
                  u (by simp [hur]) v (by simp [hvr]) huv
                  p1 p2 q1 q2 (transfer_r u hur hub p1 hu1) (transfer_r v hvr hvb p2 hv2) hp12
                  (transfer_r u hur hub q1 hu3) (transfer_r v hvr hvb q2 hv4) hq12
        · have ha_nbr : a ∉ insert b rest := by simp [hab, ha_r]
          have hrc : rest.card = k - 1 := by
            rw [Finset.card_insert_of_notMem ha_nbr, Finset.card_insert_of_notMem hb_r] at hc; omega
          have hk_pos : 1 ≤ k := by
            rw [Finset.card_insert_of_notMem ha_nbr, Finset.card_insert_of_notMem hb_r] at hc; omega
          have ht_eq : (insert z rest).card = k := by rw [Finset.card_insert_of_notMem hzr, hrc]; omega
          obtain ⟨col', hcol'⟩ := ih (insert z rest) hcons_tail tail ht_eq
          have transfer_same : ∀ x, x ∈ insert a (insert b rest) → (x = a ∨ x = b) →
              ∀ p0, uniqSep (insert a (insert b rest)) x p0 → uniqSep (insert z rest) z p0 := by
            intro x _ hxab p0 hux
            have hno_r : ∀ w ∈ rest, ¬(w.testBit p0 = true ∧ w.testBit (P + p0) = false) := by
              intro w hw
              have hwx : w ≠ x := by rcases hxab with rfl | rfl <;> (intro he; subst he; first | exact ha_r hw | exact hb_r hw)
              exact hux.2.2.2 w (by simp [hw]) hwx
            obtain ⟨w, hw, hwt, hwf⟩ := sep_of_live tail hux.1
            rcases Finset.mem_insert.mp hw with rfl | hwr
            · refine ⟨hux.1, hwt, hwf, fun y hy hyz => hno_r y ((Finset.mem_insert.mp hy).resolve_left hyz)⟩
            · exact False.elim (hno_r w hwr ⟨hwt, hwf⟩)
          have transfer_rest : ∀ x ∈ rest, ∀ p0,
              uniqSep (insert a (insert b rest)) x p0 → uniqSep (insert z rest) x p0 := by
            intro x hxr p0 hux
            have hxa : a ≠ x := fun he => ha_r (he ▸ hxr)
            have hxb : b ≠ x := fun he => hb_r (he ▸ hxr)
            refine ⟨hux.1, hux.2.1, hux.2.2.1, fun y hy hyx => ?_⟩
            rcases Finset.mem_insert.mp hy with rfl | hyr
            · intro hsep; rcases bopP_mon p0 a b y hz hsep with hma | hmb
              · exact hux.2.2.2 a (by simp) hxa hma
              · exact hux.2.2.2 b (by simp) hxb hmb
            · exact hux.2.2.2 y (by simp [hyr]) hyx
          have case_ab : ∀ (x y : ℕ), x ∈ insert a (insert b rest) → y ∈ insert a (insert b rest) →
              ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
              ∀ p1 p2 q1 q2,
                uniqSep (insert a (insert b rest)) x p1 → uniqSep (insert a (insert b rest)) y p2 → p1 / NF = p2 / NF →
                uniqSep (insert a (insert b rest)) x q1 → uniqSep (insert a (insert b rest)) y q2 → q1 % NF = q2 % NF → False := by
            intro x y hx hy hxy p1 p2 q1 q2 hx1 hy2 hp12 hx3 hy4 hq12
            have hxy_ne : x ≠ y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab; exact hab.symm
            have hcy : consistent y := hcons y hy
            rcases hz_form with hz_and | hz_or
            · have hy_q1f : y.testBit (P + q1) = false := by rw [hcy.2.2 q1 q2 hx3.1 hy4.1 hq12]; exact hy4.2.2.1
              have hy_q1t : y.testBit q1 = false := by
                cases hyt : y.testBit q1; rfl; exact False.elim (hx3.2.2.2 y hy hxy_ne.symm ⟨hyt, hy_q1f⟩)
              have hz_q1t : z.testBit q1 = false := by
                rw [hz_and, Nat.testBit_land]; rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hy_q1t]
              have hzx := (transfer_same x hx (by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp) q1 hx3).2.1
              rw [hz_q1t] at hzx; exact Bool.noConfusion hzx
            · have hy_p1t : y.testBit p1 = true := by rw [hcy.2.1 p1 p2 hx1.1 hy2.1 hp12]; exact hy2.2.1
              have hy_p1f : y.testBit (P + p1) = true := by
                cases hyf : y.testBit (P + p1); exact False.elim (hx1.2.2.2 y hy hxy_ne.symm ⟨hy_p1t, hyf⟩); rfl
              have hz_p1f : z.testBit (P + p1) = true := by
                rw [hz_or, Nat.testBit_lor]; rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hy_p1f]
              have hzx := (transfer_same x hx (by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp) p1 hx1).2.2.1
              rw [hz_p1f] at hzx; exact Bool.noConfusion hzx
          refine ⟨fun x => if x = a ∨ x = b then col' z else col' x,
            fun u hu v hv ⟨huv, ⟨p1, p2, hu1, hv2, hp12⟩, ⟨q1, q2, hu3, hv4, hq12⟩⟩ => ?_⟩
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact absurd rfl huv
            · rcases Finset.mem_insert.mp hv' with rfl | hvr
              · exact False.elim (case_ab u v hu hv (Or.inl ⟨rfl, rfl⟩) p1 p2 q1 q2 hu1 hv2 hp12 hu3 hv4 hq12)
              · have hvn : ¬(v = u ∨ v = b) := by rintro (rfl | rfl); exact ha_r hvr; exact hb_r hvr
                simp only [true_or, ↓reduceIte, hvn]
                exact hcol' z (by simp) v (by simp [hvr])
                  ⟨fun he => hzr (he ▸ hvr), ⟨p1, p2, transfer_same u hu (Or.inl rfl) p1 hu1, transfer_rest v hvr p2 hv2, hp12⟩,
                    ⟨q1, q2, transfer_same u hu (Or.inl rfl) q1 hu3, transfer_rest v hvr q2 hv4, hq12⟩⟩
          · rcases Finset.mem_insert.mp hu' with rfl | hur
            · rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact False.elim (case_ab u v hu hv (Or.inr ⟨rfl, rfl⟩) p1 p2 q1 q2 hu1 hv2 hp12 hu3 hv4 hq12)
              · rcases Finset.mem_insert.mp hv' with rfl | hvr
                · exact absurd rfl huv
                · have hvn : ¬(v = a ∨ v = u) := by rintro (rfl | rfl); exact ha_r hvr; exact hb_r hvr
                  simp only [or_true, ↓reduceIte, hvn]
                  exact hcol' z (by simp) v (by simp [hvr])
                    ⟨fun he => hzr (he ▸ hvr), ⟨p1, p2, transfer_same u hu (Or.inr rfl) p1 hu1, transfer_rest v hvr p2 hv2, hp12⟩,
                      ⟨q1, q2, transfer_same u hu (Or.inr rfl) q1 hu3, transfer_rest v hvr q2 hv4, hq12⟩⟩
            · have hun : ¬(u = a ∨ u = b) := by rintro (rfl | rfl); exact ha_r hur; exact hb_r hur
              rcases Finset.mem_insert.mp hv with rfl | hv'
              · simp only [hun, true_or, ↓reduceIte]
                exact hcol' u (by simp [hur]) z (by simp)
                  ⟨fun he => hzr (he.symm ▸ hur), ⟨p1, p2, transfer_rest u hur p1 hu1, transfer_same v hv (Or.inl rfl) p2 hv2, hp12⟩,
                    ⟨q1, q2, transfer_rest u hur q1 hu3, transfer_same v hv (Or.inl rfl) q2 hv4, hq12⟩⟩
              · rcases Finset.mem_insert.mp hv' with rfl | hvr
                · simp only [hun, or_true, ↓reduceIte]
                  exact hcol' u (by simp [hur]) z (by simp)
                    ⟨fun he => hzr (he.symm ▸ hur), ⟨p1, p2, transfer_rest u hur p1 hu1, transfer_same v hv (Or.inr rfl) p2 hv2, hp12⟩,
                      ⟨q1, q2, transfer_rest u hur q1 hu3, transfer_same v hv (Or.inr rfl) q2 hv4, hq12⟩⟩
                · have hvn : ¬(v = a ∨ v = b) := by rintro (rfl | rfl); exact ha_r hvr; exact hb_r hvr
                  simp only [hun, hvn, ↓reduceIte]
                  exact hcol' u (by simp [hur]) v (by simp [hvr])
                    ⟨huv, ⟨p1, p2, transfer_rest u hur p1 hu1, transfer_rest v hvr p2 hv2, hp12⟩,
                      ⟨q1, q2, transfer_rest u hur q1 hu3, transfer_rest v hvr q2 hv4, hq12⟩⟩

lemma fConflict_true_ex (u1 u2 : ℕ) (ms : List ℕ) (h : fConflict u1 u2 ms = true) :
    ∃ m ∈ ms, Nat.land u1 m ≠ 0 ∧ Nat.land u2 m ≠ 0 := by
  induction ms with
  | nil => simp [fConflict] at h
  | cons m rest ih =>
    change Bool.rec (motive := fun _ => Bool)
      (Bool.rec true (fConflict u1 u2 rest) (Nat.beq (Nat.land u2 m) 0))
      (fConflict u1 u2 rest) (Nat.beq (Nat.land u1 m) 0) = true at h
    rw [brec, brec] at h
    by_cases h1 : Nat.beq (Nat.land u1 m) 0 = true
    · simp only [h1, ↓reduceIte] at h
      obtain ⟨q, hq, hq1, hq2⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : Nat.beq (Nat.land u2 m) 0 = true
      · simp only [h2, ↓reduceIte] at h
        obtain ⟨q, hq, hq1, hq2⟩ := ih h
        exact ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2⟩
      · exact ⟨m, by simp, fun he => h1 (Nat.beq_eq.mpr he), fun he => h2 (Nat.beq_eq.mpr he)⟩

lemma pairConflict_true_ex (ts1 u1 : ℕ) (rest : List (ℕ × ℕ)) (h : pairConflict ts1 u1 rest = true) :
    ∃ s ∈ rest, Nat.land ts1 s.1 ≠ 0 ∧ fConflict u1 s.2 F_M = true := by
  induction rest with
  | nil => simp [pairConflict] at h
  | cons p ps ih =>
    change Bool.rec (motive := fun _ => Bool)
      (Bool.rec (pairConflict ts1 u1 ps) true (fConflict u1 p.2 F_M))
      (pairConflict ts1 u1 ps) (Nat.beq (Nat.land ts1 p.1) 0) = true at h
    rw [brec, brec] at h
    by_cases h1 : Nat.beq (Nat.land ts1 p.1) 0 = true
    · simp only [h1, ↓reduceIte] at h
      obtain ⟨s, hs, hs1, hs2⟩ := ih h
      exact ⟨s, List.mem_cons_of_mem _ hs, hs1, hs2⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : fConflict u1 p.2 F_M = true
      · exact ⟨p, by simp, fun he => h1 (Nat.beq_eq.mpr he), h2⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨s, hs, hs1, hs2⟩ := ih h
        exact ⟨s, List.mem_cons_of_mem _ hs, hs1, hs2⟩

lemma okBip_of_live {k : ℕ} {ws : List ℕ} (hnd : ws.Nodup) (hcons : ∀ x ∈ ws, consistent x)
    (h : live bopP M60 k ws.toFinset) (hc : ws.length = k) : okBip ws = true := by
  unfold okBip; rw [okBipGo_eq, frc_eq, brec, List.append_nil]
  set U := uniqPairsGo ws 0 0
  by_cases hU0 : Nat.beq U 0 = true
  · simp [hU0]
  · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
    have hcard : ws.toFinset.card = k := by rw [List.toFinset_card_of_nodup hnd, hc]
    have hcons_fs : ∀ x ∈ ws.toFinset, consistent x := fun x hx => hcons x (List.mem_toFinset.mp hx)
    obtain ⟨col, hcol⟩ := live_slack1_lca_bipartite k ws.toFinset hcons_fs h hcard
    let sigAt (L : List ℕ) (b : Bool) (s : ℕ × ℕ) : Prop :=
      ∃ v ∈ ws, v ∉ L ∧ col v = b ∧
        (∀ ti, s.1.testBit ti = true → ∃ p, uniqSep ws.toFinset v p ∧ p / NF = ti) ∧
        (∀ q, s.2.testBit q = true → uniqSep ws.toFinset v q)
    let compOk (L : List ℕ) (comp : List (ℕ × ℕ) × List (ℕ × ℕ)) : Prop :=
      ∃ b : Bool, (∀ s ∈ comp.1, sigAt L b s) ∧ (∀ s ∈ comp.2, sigAt L (!b) s)
    suffices hgo : ∀ (L : List ℕ) (comps : List (List (ℕ × ℕ) × List (ℕ × ℕ))),
        L.Nodup → (∀ w ∈ L, w ∈ ws) →
        (∀ comp ∈ comps, compOk L comp) →
        buildBipN U (L.map nsep) comps = true by
      exact hgo ws.reverse [] (List.nodup_reverse.mpr hnd) (fun _ hx => List.mem_reverse.mp hx) (fun _ hc => by simp at hc)
    intro L; induction L with
    | nil => intro _ _ _ _; rfl
    | cons w rest ih =>
      intro comps hLnd hsub hcomps
      obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hLnd
      have hw_ws : w ∈ ws := hsub w (by simp)
      have hsub_r : ∀ x ∈ rest, x ∈ ws := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      have sig_weak : ∀ b s, sigAt (w :: rest) b s → sigAt rest b s := by
        intro b s ⟨v, hv, hvL, hcv, h1, h2⟩
        exact ⟨v, hv, fun hm => hvL (List.mem_cons_of_mem _ hm), hcv, h1, h2⟩
      have comp_weak : ∀ comp, compOk (w :: rest) comp → compOk rest comp := by
        intro comp ⟨b, hA, hB⟩; exact ⟨b, fun s hs => sig_weak b s (hA s hs), fun s hs => sig_weak (!b) s (hB s hs)⟩
      rw [List.map_cons]
      change frc (Nat.land (nsep w) U) (fun u =>
        Bool.rec (motive := fun _ => Bool)
          (frc (maskGroups T_GROUPS u 0) (fun ts =>
            mergeBip ts u comps [(ts, u)] [] [] (buildBipN U (rest.map nsep))))
          (buildBipN U (rest.map nsep) comps)
          (Nat.beq u 0)) = true
      simp only [frc_eq, brec]
      by_cases hu0 : Nat.beq (Nat.land (nsep w) U) 0 = true
      · simp only [hu0, ↓reduceIte]
        exact ih comps hrest_nd hsub_r (fun comp hc => comp_weak comp (hcomps comp hc))
      · simp only [hu0, Bool.false_eq_true, ↓reduceIte]
        set u := Nat.land (nsep w) U
        set ts := maskGroups T_GROUPS u 0
        have hu_sep : ∀ q, u.testBit q = true → uniqSep ws.toFinset w q :=
          fun q hq => uniqSep_of_U hnd hw_ws hq
        have hts : ∀ ti, ts.testBit ti = true → ∃ p, uniqSep ws.toFinset w p ∧ p / NF = ti := by
          intro ti hti
          obtain ⟨p, hpu, hpk⟩ := maskGroups_sound (· / NF) u T_GROUPS 0 hT_GROUPS_spec (fun _ h0 => by simp at h0) ti hti
          exact ⟨p, hu_sep p hpu, hpk⟩
        have hhit_col : ∀ (b : Bool) (side : List (ℕ × ℕ)),
            (∀ s ∈ side, sigAt (w :: rest) b s) →
            pairConflict ts u side = true → b = !(col w) := by
          intro b side hside hpc
          obtain ⟨s, hs, hT0, hf⟩ := pairConflict_true_ex ts u side hpc
          obtain ⟨m, hm, hm1, hm2⟩ := fConflict_true_ex u s.2 F_M hf
          obtain ⟨v, hv_ws, hvL, hcv, hvT, hvU⟩ := hside s hs
          have hwv : w ≠ v := fun he => hvL (he ▸ by simp)
          set ti := Nat.log2 (Nat.land ts s.1)
          have htbT := Nat.testBit_log2 hT0
          rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at htbT
          obtain ⟨p1, hp1, hp1k⟩ := hts ti htbT.1
          obtain ⟨p2, hp2, hp2k⟩ := hvT ti htbT.2
          obtain ⟨fi, hfm⟩ := hF_M_spec m hm
          set q1 := Nat.log2 (Nat.land u m)
          set q2 := Nat.log2 (Nat.land s.2 m)
          have htb1 := Nat.testBit_log2 hm1
          have htb2 := Nat.testBit_log2 hm2
          rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at htb1 htb2
          have hne : col w ≠ col v := hcol w (List.mem_toFinset.mpr hw_ws) v (List.mem_toFinset.mpr hv_ws)
            ⟨hwv, ⟨p1, p2, hp1, hp2, hp1k.trans hp2k.symm⟩,
              ⟨q1, q2, hu_sep q1 htb1.1, hvU q2 htb2.1, (hfm q1 htb1.2).2.trans (hfm q2 htb2.2).2.symm⟩⟩
          rw [hcv] at hne; cases hcw : col w <;> cases b <;> simp [hcw] at hne ⊢
        have hmerge : ∀ (cs : List (List (ℕ × ℕ) × List (ℕ × ℕ)))
            (newA newB : List (ℕ × ℕ)) (unhit : List (List (ℕ × ℕ) × List (ℕ × ℕ))),
            (∀ comp ∈ cs, compOk (w :: rest) comp) →
            (∀ s ∈ newA, sigAt rest (col w) s) →
            (∀ s ∈ newB, sigAt rest (!(col w)) s) →
            (∀ comp ∈ unhit, compOk rest comp) →
            mergeBip ts u cs newA newB unhit (buildBipN U (rest.map nsep)) = true := by
          intro cs; induction cs with
          | nil =>
            intro newA newB unhit _ hA hB hU
            change buildBipN U (rest.map nsep) ((newA, newB) :: unhit) = true
            apply ih ((newA, newB) :: unhit) hrest_nd hsub_r
            intro comp hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact ⟨col w, hA, hB⟩
            · exact hU comp hc'
          | cons comp cs' ihm =>
            intro newA newB unhit hcs hA hB hU
            have hcs' : ∀ c ∈ cs', compOk (w :: rest) c := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
            obtain ⟨b, hcA, hcB⟩ := hcs comp (by simp)
            change Bool.rec (motive := fun _ => Bool)
              (Bool.rec
                (mergeBip ts u cs' newA newB (comp :: unhit) (buildBipN U (rest.map nsep)))
                (mergeBip ts u cs' (comp.1 ++ newA) (comp.2 ++ newB) unhit (buildBipN U (rest.map nsep)))
                (pairConflict ts u comp.2))
              (Bool.rec
                (mergeBip ts u cs' (comp.2 ++ newA) (comp.1 ++ newB) unhit (buildBipN U (rest.map nsep)))
                false
                (pairConflict ts u comp.2))
              (pairConflict ts u comp.1) = true
            rw [brec]
            cases h1 : pairConflict ts u comp.1
            · simp only [Bool.false_eq_true, ↓reduceIte]; rw [brec]
              cases h2 : pairConflict ts u comp.2
              · simp only [Bool.false_eq_true, ↓reduceIte]
                apply ihm newA newB (comp :: unhit) hcs' hA hB
                intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
                · exact comp_weak c ⟨b, hcA, hcB⟩
                · exact hU c hc'
              · simp only [↓reduceIte]
                have hb2 : (!b) = !(col w) := hhit_col (!b) comp.2 hcB h2
                have hb : b = col w := by revert hb2; cases b <;> cases col w <;> simp
                apply ihm (comp.1 ++ newA) (comp.2 ++ newB) unhit hcs'
                · intro s hs; rcases List.mem_append.mp hs with h | h
                  · exact sig_weak (col w) s (hb ▸ hcA s h)
                  · exact hA s h
                · intro s hs; rcases List.mem_append.mp hs with h | h
                  · exact sig_weak (!(col w)) s (hb2 ▸ hcB s h)
                  · exact hB s h
                · exact hU
            · simp only [↓reduceIte]; rw [brec]
              have hb1 : b = !(col w) := hhit_col b comp.1 hcA h1
              cases h2 : pairConflict ts u comp.2
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hb2 : (!b) = col w := by rw [hb1, Bool.not_not]
                apply ihm (comp.2 ++ newA) (comp.1 ++ newB) unhit hcs'
                · intro s hs; rcases List.mem_append.mp hs with h | h
                  · exact sig_weak (col w) s (hb2 ▸ hcB s h)
                  · exact hA s h
                · intro s hs; rcases List.mem_append.mp hs with h | h
                  · exact sig_weak (!(col w)) s (hb1 ▸ hcA s h)
                  · exact hB s h
                · exact hU
              · have hb2 : (!b) = !(col w) := hhit_col (!b) comp.2 hcB h2
                rw [hb1, Bool.not_not] at hb2
                cases hcw : col w <;> simp [hcw] at hb2
        exact hmerge comps [(ts, u)] [] [] hcomps
          (fun s hs => by rcases List.mem_singleton.mp hs with rfl; exact ⟨w, hw_ws, hw_nr, rfl, hts, hu_sep⟩)
          (fun _ hs => by simp at hs)
          (fun _ hc => by simp at hc)

lemma reach1_complete {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP M60 1 ws.toFinset) : reach1 ws = true := by
  rcases h with h0 | ⟨a, _, b, _, hab, z, hz, hout, rest, hs, tail⟩
  · have := singleton_list hn h0; subst this; simp [reach1]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = M60 := Finset.singleton_injective (by simpa using tail)
    subst hzg
    have hs' : ws.toFinset = {a, b} := by simpa using hs
    have hlen : ws.length = 2 := by rw [← List.toFinset_card_of_nodup hn, hs', Finset.card_pair hab]
    match ws, hlen, hs' with
    | [x, y], _, hs' =>
      have hxy_fs : ({x, y} : Finset ℕ) = {a, b} := by simpa using hs'
      have hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        have hx : x ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        have hy : y ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hne : x ≠ y := by simpa using (List.nodup_cons.mp hn).1
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hz.1 with he | he <;> simp [reach1, orB_eq, ← he]
      · rcases hz.1 with he | he
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [Nat.and_comm, ← he]
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [Nat.or_comm, ← he]

lemma nat_and_or_abs (a b : ℕ) : (a &&& b) ||| a = a ∧ (a ||| b) &&& a = a ∧ (a &&& b) &&& a = a &&& b ∧ (a ||| b) ||| a = a ||| b := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_land, Nat.testBit_lor]; cases a.testBit i <;> cases b.testBit i <;> rfl)

lemma reach2_pair {a b : ℕ} (hab : a ≠ b) (h : live bopP M60 2 {a, b}) :
    a = M60 ∨ b = M60 ∨ a &&& b = M60 ∨ a ||| b = M60 := by
  rcases h with h1 | ⟨x, hx, y, hy, hxy, z, hz, hout, rest, hs, tail⟩
  · have hr := reach1_complete (ws := [a, b]) (by simp [hab]) (by simpa using h1)
    simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq] at hr
    rcases hr with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
  · have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hxy | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
    have hz_op : z = a &&& b ∨ z = a ||| b := by
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hz.1
      · rcases hz.1 with he | he
        · left; rw [he, Nat.and_comm]
        · right; rw [he, Nat.or_comm]
    have hrest_sub : rest ⊆ {a, b} := fun u hu => hs.symm ▸ by simp [hu]
    have htcard : rest.card + 1 ≤ 2 := by have := live_card tail; rwa [Finset.card_insert_of_notMem hzr] at this
    by_cases ha_r : a ∈ rest
    · have hb_nr : b ∉ rest := by
        intro hb_r; have hsub : ({a, b} : Finset ℕ) ⊆ rest := fun u hu => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hab] at hc; omega
      have hr_eq : rest = {a} := by
        ext u; constructor
        · intro hu; rcases Finset.mem_insert.mp (hrest_sub hu) with rfl | hu'
          · simp
          · exact False.elim (hb_nr ((Finset.mem_singleton.mp hu') ▸ hu))
        · intro hu; exact (Finset.mem_singleton.mp hu) ▸ ha_r
      subst hr_eq
      have hza : z ≠ a := fun he => hout (by simp [he])
      have hr := reach1_complete (ws := [z, a]) (by simp [hza]) (by simpa using tail)
      simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq] at hr
      have habs := nat_and_or_abs a b
      rcases hz_op with rfl | rfl <;> rcases hr with h | h
      · exact Or.inr (Or.inr (Or.inl (habs.2.2.1 ▸ h)))
      · exact Or.inl (habs.1 ▸ h)
      · exact Or.inl (habs.2.1 ▸ h)
      · exact Or.inr (Or.inr (Or.inr (habs.2.2.2 ▸ h)))
    · by_cases hb_r : b ∈ rest
      · have hr_eq : rest = {b} := by
          ext u; constructor
          · intro hu; rcases Finset.mem_insert.mp (hrest_sub hu) with rfl | hu'
            · exact False.elim (ha_r hu)
            · exact hu'
          · intro hu; exact (Finset.mem_singleton.mp hu) ▸ hb_r
        subst hr_eq
        have hzb : z ≠ b := fun he => hout (by simp [he])
        have hr := reach1_complete (ws := [z, b]) (by simp [hzb]) (by simpa using tail)
        simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq] at hr
        have habs := nat_and_or_abs b a
        rcases hz_op with rfl | rfl <;> rcases hr with h | h
        · rw [Nat.and_comm a b] at h; exact Or.inr (Or.inr (Or.inl (by rw [Nat.and_comm]; exact habs.2.2.1 ▸ h)))
        · rw [Nat.and_comm a b] at h; exact Or.inr (Or.inl (habs.1 ▸ h))
        · rw [Nat.or_comm a b] at h; exact Or.inr (Or.inl (habs.2.1 ▸ h))
        · rw [Nat.or_comm a b] at h; exact Or.inr (Or.inr (Or.inr (by rw [Nat.or_comm]; exact habs.2.2.2 ▸ h)))
      · have hr_eq : rest = ∅ := by
          ext u; simp only [Finset.notMem_empty, iff_false]; intro hu
          rcases Finset.mem_insert.mp (hrest_sub hu) with rfl | hu'
          · exact ha_r hu
          · exact hb_r ((Finset.mem_singleton.mp hu') ▸ hu)
        subst hr_eq
        have hr := reach1_complete (ws := [z]) (by simp) (by simpa using tail)
        simp only [reach1, Nat.beq_eq] at hr
        rcases hz_op with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl hr))
        · exact Or.inr (Or.inr (Or.inr hr))

lemma reach2_complete {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP M60 2 ws.toFinset) : reach2 ws = true := by
  have hlen : ws.length ≤ 3 := by
    have := live_card h; rwa [List.toFinset_card_of_nodup hn] at this
  match ws with
  | [] =>
    have := live_separates (fun _ => True) trivial (fun _ _ _ _ _ => Or.inl trivial) h
    simp at this
  | [a] =>
    have h1 : live bopP M60 1 {a} := by
      rcases h with skip | ⟨x, hx, y, hy, hxy, _⟩
      · exact skip
      · simp at hx hy; exact False.elim (hxy (hx.trans hy.symm))
    have h0 : {a} = ({M60} : Finset ℕ) := by
      rcases h1 with h0 | ⟨x, hx, y, hy, hxy, _⟩
      · exact h0
      · simp at hx hy; exact False.elim (hxy (hx.trans hy.symm))
    have ha := Finset.singleton_injective h0; subst ha; simp [reach2]
  | [a, b] =>
    have hab : a ≠ b := by simpa using (List.nodup_cons.mp hn).1
    rcases reach2_pair hab (by simpa using h) with h1 | h1 | h1 | h1 <;>
      simp [reach2, orB_eq, h1]
  | [a, b, c] =>
    have hnd1 := List.nodup_cons.mp hn
    have hnd2 := List.nodup_cons.mp hnd1.2
    rcases h with skip | ⟨x, hx, y, hy, hxy, z, hz, hout, rest, hs, tail⟩
    · have := live_card skip
      rw [List.toFinset_card_of_nodup hn] at this; simp at this
    · have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
      have hcard3 : (insert x (insert y rest)).card = 3 := by
        rw [← hs, List.toFinset_card_of_nodup hn]; rfl
      have htcard : rest.card + 1 ≤ 2 := by have := live_card tail; rwa [Finset.card_insert_of_notMem hzr] at this
      have hrc : rest.card = 1 := by
        have h1 := Finset.card_insert_le x (insert y rest)
        have h2 := Finset.card_insert_le y rest
        omega
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hrc
      subst hu_eq
      have hzu : z ≠ u := fun he => hzr (by simp [he])
      have hr := reach1_complete (ws := [z, u]) (by simp [hzu]) (by simpa using tail)
      simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq] at hr
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      have hxu : x ≠ u := by
        intro he; subst he
        have heq : insert x (insert y ({x} : Finset ℕ)) = insert y {x} := by ext q; simp [or_comm]
        have h1 : (insert x (insert y ({x} : Finset ℕ))).card ≤ 2 := by
          rw [heq]; have := Finset.card_insert_le y ({x} : Finset ℕ); simp at this; omega
        omega
      have hyu : y ≠ u := by
        intro he; subst he
        have heq : insert x (insert y ({y} : Finset ℕ)) = insert x {y} := by ext q; simp
        have h1 : (insert x (insert y ({y} : Finset ℕ))).card ≤ 2 := by
          rw [heq]; have := Finset.card_insert_le x ({y} : Finset ℕ); simp at this; omega
        omega
      have hperm : ∀ q, q ∈ ({x, y, u} : Finset ℕ) ↔ q = a ∨ q = b ∨ q = c := by
        intro q; have := congrArg (q ∈ ·) hs; simpa [or_assoc] using this.symm
      have hxa : x = a ∨ x = b ∨ x = c := (hperm x).mp (by simp)
      have hya : y = a ∨ y = b ∨ y = c := (hperm y).mp (by simp)
      have hua : u = a ∨ u = b ∨ u = c := (hperm u).mp (by simp)
      have h3ok : ∀ p q r : ℕ, (p &&& q) &&& r = M60 ∨ (p &&& q) ||| r = M60 ∨ (p ||| q) &&& r = M60 ∨ (p ||| q) ||| r = M60 →
          (p = a ∧ q = b ∧ r = c ∨ p = a ∧ q = c ∧ r = b ∨ p = b ∧ q = a ∧ r = c ∨
           p = b ∧ q = c ∧ r = a ∨ p = c ∧ q = a ∧ r = b ∨ p = c ∧ q = b ∧ r = a) →
          (a &&& b) &&& c = M60 ∨ (a ||| b) ||| c = M60 ∨ (a &&& b) ||| c = M60 ∨ (a ||| b) &&& c = M60 ∨
          (a &&& c) ||| b = M60 ∨ (a ||| c) &&& b = M60 ∨ (b &&& c) ||| a = M60 ∨ (b ||| c) &&& a = M60 := by
        intro p q r hor hpqr
        rcases hpqr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases hor with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inl h)
        · exact Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_land]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl))
        · exact Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_land]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl)
        · exact Or.inr (Or.inr (Or.inl (by rwa [Nat.and_comm] at h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by rwa [Nat.or_comm] at h))))
        · exact Or.inr (Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl))
        · exact Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_land]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        · exact Or.inr (Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl))
        · exact Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_land]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rwa [Nat.and_comm] at h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rwa [Nat.or_comm] at h))))))
        · exact Or.inr (Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl))
        · exact Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_land]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rwa [Nat.and_comm] at h)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rwa [Nat.or_comm] at h)))))))
        · exact Or.inr (Or.inl (by refine Eq.trans ?_ h; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]; cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl))
      simp only [reach2, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
      apply h3ok x y u
      · rcases hz.1 with rfl | rfl <;> rcases hr with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rcases hxa with rfl | rfl | rfl <;> rcases hya with rfl | rfl | rfl <;> rcases hua with rfl | rfl | rfl <;>
          first | exact absurd rfl hxy | exact absurd rfl hxu | exact absurd rfl hyu | simp
  | _ :: _ :: _ :: _ :: _ => simp [List.length_cons] at hlen; omega

lemma ncuts_rOf (pre mid post : List ℕ) :
    Nat.lor (Nat.lor (ncuts pre) (ncuts mid)) (ncuts post) = ncuts (rOf pre mid post) := by
  unfold rOf
  rw [ncuts_append, ncuts_append, ncuts_reverse, ncuts_reverse]
  simp only [lor_eq, Nat.or_assoc]

lemma mem_innerKids_app {maxNext sz a b : ℕ} {tight : Bool} {ws pre : List ℕ} :
    ∀ (l1 acc post c : List ℕ),
      (let r := rOf pre (l1.reverse ++ acc) post
       let base := ncuts r
       if tight then c ∈ kidsBOneT (Nat.ble 4 maxNext) ws base r (Nat.land a b) ∨ c ∈ kidsBOneT (Nat.ble 4 maxNext) ws base r (Nat.lor a b)
       else c ∈ kidsBOne maxNext sz ws a b (nsep a) (nsep b) base r (Nat.land a b) ∨ c ∈ kidsBOne maxNext sz ws a b (nsep a) (nsep b) base r (Nat.lor a b)) →
      c ∈ innerKids maxNext sz tight ws a (nsep a) pre (ncuts pre) (l1 ++ (b :: post)) acc (ncuts acc) := by
  intro l1; induction l1 with
  | nil =>
    intro acc post c hc
    simp only [List.nil_append, innerKids, List.mem_append, List.reverse_nil] at hc ⊢
    left
    have hbase : Nat.lor (Nat.lor (ncuts pre) (ncuts acc)) (ncuts post) = ncuts (rOf pre acc post) := ncuts_rOf pre acc post
    rw [hbase]; cases tight <;> simp_all
  | cons y ys ih =>
    intro acc post c hc
    simp only [List.cons_append, innerKids, List.mem_append]; right
    have hmc : Nat.lor (ncuts acc) (nsep y) = ncuts (y :: acc) := by
      change Nat.lor (ncuts acc) (nsep y) = Nat.lor (nsep y) (ncuts acc)
      simp only [lor_eq, Nat.or_comm]
    rw [hmc]
    apply ih (y :: acc) post c
    simpa [List.reverse_cons, List.append_assoc] using hc

lemma mem_outerKids_app {maxNext sz a b : ℕ} {tight : Bool} {ws : List ℕ} :
    ∀ (l0 acc l1 post c : List ℕ),
      (let r := rOf (l0.reverse ++ acc) l1.reverse post
       let base := ncuts r
       if tight then c ∈ kidsBOneT (Nat.ble 4 maxNext) ws base r (Nat.land a b) ∨ c ∈ kidsBOneT (Nat.ble 4 maxNext) ws base r (Nat.lor a b)
       else c ∈ kidsBOne maxNext sz ws a b (nsep a) (nsep b) base r (Nat.land a b) ∨ c ∈ kidsBOne maxNext sz ws a b (nsep a) (nsep b) base r (Nat.lor a b)) →
      c ∈ outerKids maxNext sz tight ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc (ncuts acc) := by
  intro l0; induction l0 with
  | nil =>
    intro acc l1 post c hc
    simp only [List.nil_append, outerKids, List.mem_append, List.reverse_nil] at hc ⊢
    left
    exact mem_innerKids_app l1 [] post c (by simpa using hc)
  | cons y ys ih =>
    intro acc l1 post c hc
    simp only [List.cons_append, outerKids, List.mem_append]; right
    have hpc : Nat.lor (ncuts acc) (nsep y) = ncuts (y :: acc) := by
      change Nat.lor (ncuts acc) (nsep y) = Nat.lor (nsep y) (ncuts acc)
      simp only [lor_eq, Nat.or_comm]
    rw [hpc]
    apply ih (y :: acc) l1 post c
    simpa [List.reverse_cons, List.append_assoc] using hc

lemma split_two {ws : List ℕ} {a b : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,
      ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨l1, post, hxs⟩ := List.append_of_mem hb'
      exact ⟨[], l1, post, Or.inl (by simp [hxs])⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l1, post, hxs⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr (by simp [hxs])⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

lemma isFresh_of_bop {w : ℕ} {ws : List ℕ} (hlo : w % P60 ≠ 0) (hhi : w >>> P ≠ M60) (hn : w ∉ ws) :
    isFresh w ws = true := by
  unfold isFresh; simp only [brec]
  have h1 : Nat.beq (Nat.mod w P60) 0 = false := by
    cases h : Nat.beq (Nat.mod w P60) 0; rfl; exact False.elim (hlo (Nat.beq_eq.mp h))
  have h2 : Nat.beq (Nat.shiftRight w P) M60 = false := by
    cases h : Nat.beq (Nat.shiftRight w P) M60; rfl; exact False.elim (hhi (Nat.beq_eq.mp h))
  have h3 : memN w ws = false := by
    rw [memN_eq]; cases h : ws.contains w; rfl; exact False.elim (hn (List.contains_iff_mem.mp h))
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

lemma mem_keepL {k : ℕ} {chkL : Bool} {raw c : List ℕ}
    (hperm : c.Perm raw) (hnd : c.Nodup) (hcons : ∀ x ∈ c, consistent x) (hlive : live bopP M60 k c.toFinset)
    (htight : chkL = true → c.length = k + 1) :
    c ∈ keepL chkL raw c := by
  unfold keepL
  cases hchk : chkL
  · simp
  · have hnd_r : raw.Nodup := hperm.nodup_iff.mp hnd
    have hcons_r : ∀ x ∈ raw, consistent x := fun x hx => hcons x (hperm.mem_iff.mpr hx)
    have hfs_r : raw.toFinset = c.toFinset := by ext x; simp [hperm.mem_iff]
    have hlen_r : raw.length = k + 1 := by rw [← hperm.length_eq]; exact htight hchk
    simp only [↓reduceIte, okLca_of_live hnd_r hcons_r (hfs_r.symm ▸ hlive) hlen_r, List.mem_singleton]

lemma mem_keepS {k csz : ℕ} {raw c : List ℕ}
    (hperm : c.Perm raw) (hnd : c.Nodup) (hcons : ∀ x ∈ c, consistent x) (hlive : live bopP M60 k c.toFinset)
    (hlen : c.length = csz) :
    c ∈ keepS (k + 1) csz raw c := by
  unfold keepS
  have hnd_r : raw.Nodup := hperm.nodup_iff.mp hnd
  have hcons_r : ∀ x ∈ raw, consistent x := fun x hx => hcons x (hperm.mem_iff.mpr hx)
  have hfs_r : raw.toFinset = c.toFinset := by ext x; simp [hperm.mem_iff]
  have hlen_r : raw.length = csz := by rw [← hperm.length_eq, hlen]
  by_cases h4 : Nat.ble 4 (k + 1) = true
  · simp only [h4, ↓reduceIte]
    by_cases h0 : Nat.beq csz (k + 1) = true
    · have hcsz : csz = k + 1 := Nat.beq_eq.mp h0
      simp only [h0, ↓reduceIte, okLca_of_live hnd_r hcons_r (hfs_r.symm ▸ hlive) (hlen_r.trans hcsz), List.mem_singleton]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : Nat.beq (Nat.succ csz) (k + 1) = true
      · have hcsz : csz = k := Nat.succ.inj (Nat.beq_eq.mp h1)
        simp only [h1, ↓reduceIte, okBip_of_live hnd_r hcons_r (hfs_r.symm ▸ hlive) (hlen_r.trans hcsz), List.mem_singleton]
      · simp [h1]
  · simp [h4]

lemma step_kidsL {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hcons : ∀ x ∈ ws, consistent x)
    (h : live bopP M60 (k + 1) ws.toFinset) (hng : ws ≠ [M60]) :
    ∃ c ∈ kidsL k ws, c.Nodup ∧ (∀ x ∈ c, consistent x) ∧ live bopP M60 k c.toFinset := by
  rcases first_live h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩
  · exact False.elim (hng (singleton_list hn h0))
  · have ha_ws : a ∈ ws := List.mem_toFinset.mp ha
    have hb_ws : b ∈ ws := List.mem_toFinset.mp hb
    obtain ⟨l0, l1, post, hsplit⟩ := split_two ha_ws hb_ws hab
    have hcore : ∀ (a b : ℕ), a ∈ ws.toFinset → b ∈ ws.toFinset → a ≠ b → z ∈ bopP a b →
        ws.toFinset = insert a (insert b rest) → ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ∃ c ∈ kidsL k ws, c.Nodup ∧ (∀ x ∈ c, consistent x) ∧ live bopP M60 k c.toFinset := by
      intro a b ha hb hab hz hs hsp
      have hca : consistent a := hcons a (by rw [hsp]; simp)
      have hcb : consistent b := hcons b (by rw [hsp]; simp)
      have hz_op : (z = Nat.land a b ∨ z = Nat.lor a b) ∧ z % P60 ≠ 0 ∧ z >>> P ≠ M60 := by
        simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        exact ⟨hz.1, hz.2.1, hz.2.2⟩
      have hcons_z : consistent z := by
        rcases hz_op.1 with rfl | rfl
        · exact consistent_and hca hcb
        · exact consistent_or hca hcb
      have hzf : isFresh z ws = true :=
        isFresh_of_bop hz_op.2.1 hz_op.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      let r := rOf l0.reverse l1.reverse post
      have hr_eq : r = l0 ++ (l1 ++ post) := by simp [r, rOf]
      have hperm_ws : ws.Perm (a :: b :: r) := by
        rw [hsp, hr_eq]
        have h1 : (l0 ++ a :: (l1 ++ b :: post)).Perm (a :: (l0 ++ (l1 ++ b :: post))) := List.perm_middle
        have h2 : (l0 ++ (l1 ++ b :: post)).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
        exact h1.trans (h2.cons a)
      have hnd_ab : (a :: b :: r).Nodup := hperm_ws.nodup_iff.mp hn
      have hnd1 := List.nodup_cons.mp hnd_ab
      have hnd2 := List.nodup_cons.mp hnd1.2
      have hab' : a ≠ b := fun he => hnd1.1 (by simp [he])
      have ha_nr : a ∉ r := fun hm => hnd1.1 (by simp [hm])
      have hb_nr : b ∉ r := hnd2.1
      have hnd_r : r.Nodup := hnd2.2
      have hcons_r : ∀ x ∈ r, consistent x := fun x hx =>
        hcons x (hperm_ws.mem_iff.mpr (by simp [hx]))
      have hlen_ws : ws.length = r.length + 2 := by simpa using hperm_ws.length_eq
      have hz_nr : z ∉ r := fun hm => hout (List.mem_toFinset.mpr (hperm_ws.mem_iff.mpr (by simp [hm])))
      have hz_na : z ≠ a := fun he => hout (he ▸ ha)
      have hz_nb : z ≠ b := fun he => hout (he ▸ hb)
      have hrest_sub : ∀ x, x ∈ rest → x = a ∨ x = b ∨ x ∈ r := by
        intro x hx
        have h1 : x ∈ ws := List.mem_toFinset.mp (hs.symm ▸ by simp [hx])
        simpa using hperm_ws.mem_iff.mp h1
      have hrest_has_r : ∀ x ∈ r, x ∈ rest := by
        intro x hx
        have h1 : x ∈ insert a (insert b rest) := hs ▸ List.mem_toFinset.mpr (hperm_ws.mem_iff.mpr (by simp [hx]))
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact False.elim (ha_nr hx)
        · rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact False.elim (hb_nr hx)
          · exact h3
      have hcard_tail : (insert z rest).card ≤ k + 1 := live_card tail
      have emit_c : ∀ (c : List ℕ), c.Nodup → (∀ x ∈ c, consistent x) → c.toFinset = insert z rest →
          (if Nat.beq ws.length (k + 2) then c ∈ kidsBOneT (Nat.ble 4 (k + 1)) ws (ncuts r) r z
           else c ∈ kidsBOne (k + 1) ws.length ws a b (nsep a) (nsep b) (ncuts r) r z) →
          ∃ c' ∈ kidsL k ws, c'.Nodup ∧ (∀ x ∈ c', consistent x) ∧ live bopP M60 k c'.toFinset := by
        intro c hc_nd hc_cons hc_fs hc_in
        refine ⟨c, ?_, hc_nd, hc_cons, hc_fs.symm ▸ tail⟩
        unfold kidsL; rw [len_eq]
        have hmem := mem_outerKids_app (maxNext := k + 1) (sz := ws.length) (a := a) (b := b)
          (tight := Nat.beq ws.length (k + 2)) (ws := ws) l0 [] l1 post c
        rw [← hsp] at hmem
        apply hmem
        simp only [List.append_nil]
        change (if Nat.beq ws.length (k + 2) = true then
            c ∈ kidsBOneT (Nat.ble 4 (k + 1)) ws (ncuts r) r (Nat.land a b) ∨ c ∈ kidsBOneT (Nat.ble 4 (k + 1)) ws (ncuts r) r (Nat.lor a b)
          else
            c ∈ kidsBOne (k + 1) ws.length ws a b (nsep a) (nsep b) (ncuts r) r (Nat.land a b) ∨ c ∈ kidsBOne (k + 1) ws.length ws a b (nsep a) (nsep b) (ncuts r) r (Nat.lor a b))
        cases htg : Nat.beq ws.length (k + 2)
        · simp only [htg, Bool.false_eq_true, ↓reduceIte] at hc_in ⊢
          rcases hz_op.1 with h1 | h2
          · left; exact h1 ▸ hc_in
          · right; exact h2 ▸ hc_in
        · simp only [htg, ↓reduceIte] at hc_in ⊢
          rcases hz_op.1 with h1 | h2
          · left; exact h1 ▸ hc_in
          · right; exact h2 ▸ hc_in
      by_cases ha_in : a ∈ rest <;> by_cases hb_in : b ∈ rest
      · set c := ins z (ins a (ins b r))
        have hc_nd : c.Nodup :=
          ins_nodup (by simp only [mem_ins, not_or]; exact ⟨hz_na, hz_nb, hz_nr⟩)
            (ins_nodup (by simp only [mem_ins, not_or]; exact ⟨hab', ha_nr⟩) (ins_nodup hb_nr hnd_r))
        have hc_cons : ∀ x ∈ c, consistent x := by
          intro x hx; simp only [c, mem_ins] at hx
          rcases hx with rfl | rfl | rfl | hxr
          · exact hcons_z
          · exact hca
          · exact hcb
          · exact hcons_r x hxr
        have hc_fs : c.toFinset = insert z rest := by
          ext x; simp only [c, ins_toFinset, Finset.mem_insert, List.mem_toFinset]
          constructor
          · rintro (rfl | rfl | rfl | hx)
            · exact Or.inl rfl
            · exact Or.inr ha_in
            · exact Or.inr hb_in
            · exact Or.inr (hrest_has_r x hx)
          · rintro (rfl | hx)
            · exact Or.inl rfl
            · rcases hrest_sub x hx with rfl | rfl | hxr
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr hxr))
        have hc_len : c.length = ws.length + 1 := by simp [c, ins_length, hlen_ws]
        have hle : ws.length + 1 ≤ k + 1 := by rw [← hc_len, ← List.toFinset_card_of_nodup hc_nd, hc_fs]; exact hcard_tail
        apply emit_c c hc_nd hc_cons hc_fs
        have hnt : Nat.beq ws.length (k + 2) = false := by cases h : Nat.beq ws.length (k + 2); rfl; have := Nat.beq_eq.mp h; omega
        simp only [hnt, Bool.false_eq_true, ↓reduceIte, kidsBOne, hzf]
        apply List.mem_append_right
        have hble : Nat.ble (Nat.succ ws.length) (k + 1) = true := Nat.ble_eq.mpr hle
        simp only [hble, ↓reduceIte]
        have hperm_c : c.Perm (z :: a :: b :: r) :=
          (ins_perm z _).trans (((ins_perm a _).trans ((ins_perm b r).cons a)).cons z)
        exact mem_keepS hperm_c hc_nd hc_cons (hc_fs.symm ▸ tail) hc_len
      · set c := ins z (ins a r)
        have hc_nd : c.Nodup := ins_nodup (by simp only [mem_ins, not_or]; exact ⟨hz_na, hz_nr⟩) (ins_nodup ha_nr hnd_r)
        have hc_cons : ∀ x ∈ c, consistent x := by
          intro x hx; simp only [c, mem_ins] at hx
          rcases hx with rfl | rfl | hxr
          · exact hcons_z
          · exact hca
          · exact hcons_r x hxr
        have hc_fs : c.toFinset = insert z rest := by
          ext x; simp only [c, ins_toFinset, Finset.mem_insert, List.mem_toFinset]
          constructor
          · rintro (rfl | rfl | hx)
            · exact Or.inl rfl
            · exact Or.inr ha_in
            · exact Or.inr (hrest_has_r x hx)
          · rintro (rfl | hx)
            · exact Or.inl rfl
            · rcases hrest_sub x hx with rfl | rfl | hxr
              · exact Or.inr (Or.inl rfl)
              · exact False.elim (hb_in hx)
              · exact Or.inr (Or.inr hxr)
        have hc_len : c.length = ws.length := by simp [c, ins_length, hlen_ws]
        have hle : ws.length ≤ k + 1 := by rw [← hc_len, ← List.toFinset_card_of_nodup hc_nd, hc_fs]; exact hcard_tail
        have hcut : Nat.lor (Nat.lor (nsep z) (ncuts r)) (nsep a) = M60 := by
          have hnc := ncuts_of_live (hc_fs.symm ▸ tail)
          rw [show c = ins z (ins a r) from rfl, ncuts_ins, ncuts_ins] at hnc
          rw [← hnc]; simp only [lor_eq]; apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_lor]; cases (nsep z).testBit i <;> cases (nsep a).testBit i <;> cases (ncuts r).testBit i <;> rfl
        apply emit_c c hc_nd hc_cons hc_fs
        have hnt : Nat.beq ws.length (k + 2) = false := by cases h : Nat.beq ws.length (k + 2); rfl; have := Nat.beq_eq.mp h; omega
        simp only [hnt, Bool.false_eq_true, ↓reduceIte, kidsBOne, hzf]
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
        have hble : Nat.ble ws.length (k + 1) = true := Nat.ble_eq.mpr hle
        have hceq : Nat.beq (Nat.lor (Nat.lor (nsep z) (ncuts r)) (nsep a)) M60 = true := Nat.beq_eq.mpr hcut
        simp only [hble, hceq, Bool.and_self, ↓reduceIte]
        have hperm_c : c.Perm (z :: a :: r) := (ins_perm z _).trans ((ins_perm a r).cons z)
        exact mem_keepS hperm_c hc_nd hc_cons (hc_fs.symm ▸ tail) hc_len
      · set c := ins z (ins b r)
        have hc_nd : c.Nodup := ins_nodup (by simp only [mem_ins, not_or]; exact ⟨hz_nb, hz_nr⟩) (ins_nodup hb_nr hnd_r)
        have hc_cons : ∀ x ∈ c, consistent x := by
          intro x hx; simp only [c, mem_ins] at hx
          rcases hx with rfl | rfl | hxr
          · exact hcons_z
          · exact hcb
          · exact hcons_r x hxr
        have hc_fs : c.toFinset = insert z rest := by
          ext x; simp only [c, ins_toFinset, Finset.mem_insert, List.mem_toFinset]
          constructor
          · rintro (rfl | rfl | hx)
            · exact Or.inl rfl
            · exact Or.inr hb_in
            · exact Or.inr (hrest_has_r x hx)
          · rintro (rfl | hx)
            · exact Or.inl rfl
            · rcases hrest_sub x hx with rfl | rfl | hxr
              · exact False.elim (ha_in hx)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr hxr)
        have hc_len : c.length = ws.length := by simp [c, ins_length, hlen_ws]
        have hle : ws.length ≤ k + 1 := by rw [← hc_len, ← List.toFinset_card_of_nodup hc_nd, hc_fs]; exact hcard_tail
        have hcut : Nat.lor (Nat.lor (nsep z) (ncuts r)) (nsep b) = M60 := by
          have hnc := ncuts_of_live (hc_fs.symm ▸ tail)
          rw [show c = ins z (ins b r) from rfl, ncuts_ins, ncuts_ins] at hnc
          rw [← hnc]; simp only [lor_eq]; apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_lor]; cases (nsep z).testBit i <;> cases (nsep b).testBit i <;> cases (ncuts r).testBit i <;> rfl
        apply emit_c c hc_nd hc_cons hc_fs
        have hnt : Nat.beq ws.length (k + 2) = false := by cases h : Nat.beq ws.length (k + 2); rfl; have := Nat.beq_eq.mp h; omega
        simp only [hnt, Bool.false_eq_true, ↓reduceIte, kidsBOne, hzf]
        apply List.mem_append_left; apply List.mem_append_right
        have hble : Nat.ble ws.length (k + 1) = true := Nat.ble_eq.mpr hle
        have hceq : Nat.beq (Nat.lor (Nat.lor (nsep z) (ncuts r)) (nsep b)) M60 = true := Nat.beq_eq.mpr hcut
        simp only [hble, hceq, Bool.and_self, ↓reduceIte]
        have hperm_c : c.Perm (z :: b :: r) := (ins_perm z _).trans ((ins_perm b r).cons z)
        exact mem_keepS hperm_c hc_nd hc_cons (hc_fs.symm ▸ tail) hc_len
      · set c := ins z r
        have hc_nd : c.Nodup := ins_nodup hz_nr hnd_r
        have hc_cons : ∀ x ∈ c, consistent x := by
          intro x hx; simp only [c, mem_ins] at hx
          rcases hx with rfl | hxr
          · exact hcons_z
          · exact hcons_r x hxr
        have hc_fs : c.toFinset = insert z rest := by
          ext x; simp only [c, ins_toFinset, Finset.mem_insert, List.mem_toFinset]
          constructor
          · rintro (rfl | hx)
            · exact Or.inl rfl
            · exact Or.inr (hrest_has_r x hx)
          · rintro (rfl | hx)
            · exact Or.inl rfl
            · rcases hrest_sub x hx with rfl | rfl | hxr
              · exact False.elim (ha_in hx)
              · exact False.elim (hb_in hx)
              · exact Or.inr hxr
        have hc_len : c.length = ws.length - 1 := by simp [c, ins_length, hlen_ws]
        have hle : ws.length - 1 ≤ k + 1 := by rw [← hc_len, ← List.toFinset_card_of_nodup hc_nd, hc_fs]; exact hcard_tail
        have hcut : Nat.lor (nsep z) (ncuts r) = M60 := by
          have hnc := ncuts_of_live (hc_fs.symm ▸ tail)
          rwa [show c = ins z r from rfl, ncuts_ins] at hnc
        have hceq : Nat.beq (Nat.lor (nsep z) (ncuts r)) M60 = true := Nat.beq_eq.mpr hcut
        apply emit_c c hc_nd hc_cons hc_fs
        cases htg : Nat.beq ws.length (k + 2)
        · simp only [Bool.false_eq_true, ↓reduceIte, kidsBOne, hzf]
          apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
          have hble : Nat.ble (Nat.sub ws.length 1) (k + 1) = true := Nat.ble_eq.mpr hle
          simp only [hble, hceq, Bool.and_self, ↓reduceIte]
          exact mem_keepS (ins_perm z r) hc_nd hc_cons (hc_fs.symm ▸ tail) hc_len
        · simp only [↓reduceIte, kidsBOneT, hzf, hceq, Bool.and_self]
          have hweq := Nat.beq_eq.mp htg
          exact mem_keepL (ins_perm z r) hc_nd hc_cons (hc_fs.symm ▸ tail) (fun _ => by rw [hc_len, hweq]; rfl)
    rcases hsplit with hsp1 | hsp2
    · exact hcore a b ha hb hab hz hs hsp1
    · exact hcore b a hb ha hab.symm (bopP_comm a b ▸ hz) (by simpa [Finset.insert_comm] using hs) hsp2

theorem nopt_complete : ∀ (k : ℕ) (ws : List ℕ),
    ws.Nodup → (∀ x ∈ ws, consistent x) → live bopP M60 k ws.toFinset → nopt k ws = true := by
  intro k; induction k with
  | zero => intro ws hn _ h; rw [singleton_list hn h]; simp [nopt, isGoal]
  | succ k ih =>
    cases k with
    | zero => intro ws hn _ h; exact reach1_complete hn h
    | succ k =>
      cases k with
      | zero => intro ws hn _ h; exact reach2_complete hn h
      | succ k =>
        intro ws hn hcons h
        change stepF (k + 2) (nopt (k + 2)) ws = true
        rw [stepF_eq, Bool.or_eq_true]
        by_cases hgoal : ws = [M60]
        · left; simp [hgoal]
        · right
          obtain ⟨c, hc, hnc, hcc, hlc⟩ := step_kidsL hn hcons h hgoal
          exact List.any_eq_true.mpr ⟨c, hc, ih c hnc hcc hlc⟩

def dom (x y : ℕ) : Prop :=
  (∀ p < P, x.testBit p = true → y.testBit p = true) ∧
  (∀ p < P, y.testBit (P + p) = true → x.testBit (P + p) = true)

lemma dom_refl (x : ℕ) : dom x x := ⟨fun _ _ h => h, fun _ _ h => h⟩

lemma dom_trans {x y z : ℕ} (h1 : dom x y) (h2 : dom y z) : dom x z :=
  ⟨fun p hp hx => h2.1 p hp (h1.1 p hp hx), fun p hp hz => h1.2 p hp (h2.2 p hp hz)⟩

lemma dom_and {x1 y1 x2 y2 : ℕ} (h1 : dom x1 y1) (h2 : dom x2 y2) : dom (x1 &&& x2) (y1 &&& y2) := by
  refine ⟨fun p hp hx => ?_, fun p hp hy => ?_⟩
  · rw [Nat.testBit_land, Bool.and_eq_true] at hx ⊢
    exact ⟨h1.1 p hp hx.1, h2.1 p hp hx.2⟩
  · rw [Nat.testBit_land, Bool.and_eq_true] at hy ⊢
    exact ⟨h1.2 p hp hy.1, h2.2 p hp hy.2⟩

lemma dom_or {x1 y1 x2 y2 : ℕ} (h1 : dom x1 y1) (h2 : dom x2 y2) : dom (x1 ||| x2) (y1 ||| y2) := by
  refine ⟨fun p hp hx => ?_, fun p hp hy => ?_⟩
  · rw [Nat.testBit_lor, Bool.or_eq_true] at hx ⊢
    exact hx.imp (h1.1 p hp) (h2.1 p hp)
  · rw [Nat.testBit_lor, Bool.or_eq_true] at hy ⊢
    exact hy.imp (h1.2 p hp) (h2.2 p hp)

lemma dom_zero_of_lo {x : ℕ} (h : x % P60 = 0) : dom x 0 := by
  refine ⟨fun p hp hx => ?_, fun _ _ h0 => by simp at h0⟩
  have := congrArg (fun n => n.testBit p) h
  rw [testBit_mod_P60, Nat.zero_testBit, decide_eq_true hp, Bool.true_and, hx] at this
  exact Bool.noConfusion this

lemma dom_all_of_hi {x : ℕ} (h : x >>> P = M60) : dom x ALL2 := by
  refine ⟨fun p hp _ => by rw [testBit_ALL2]; exact decide_eq_true (by omega), fun p hp _ => ?_⟩
  have := congrArg (fun n => n.testBit p) h
  rw [Nat.testBit_shiftRight, testBit_M60, decide_eq_true hp] at this
  exact this

lemma eq_M60_of_dom {y : ℕ} (hy : y < 2 ^ (2 * P)) (hd : dom M60 y) : y = M60 := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < P
  · rw [testBit_M60, decide_eq_true hi]
    exact hd.1 i hi (by rw [testBit_M60]; exact decide_eq_true hi)
  · by_cases hi2 : i < 2 * P
    · have hp : i - P < P := by omega
      have heq : P + (i - P) = i := by omega
      rw [testBit_M60, decide_eq_false hi]
      cases hyi : y.testBit i
      · rfl
      · have h1 := hd.2 (i - P) hp (heq.symm ▸ hyi)
        rw [heq, testBit_M60, decide_eq_false hi] at h1; exact Bool.noConfusion h1
    · rw [testBit_lt_2P hy (Nat.le_of_not_lt hi2), testBit_M60, decide_eq_false hi]

def holds (av : Finset ℕ) (x : ℕ) : Prop :=
  ∃ y, consistent y ∧ dom x y ∧ (y = 0 ∨ y = ALL2 ∨ y ∈ av)

lemma holds_insert {av : Finset ℕ} {x z : ℕ} (h : holds av x) : holds (insert z av) x := by
  obtain ⟨y, hyc, hd, hm⟩ := h
  exact ⟨y, hyc, hd, hm.imp_right (fun h2 => h2.imp_right (fun hm => Finset.mem_insert_of_mem hm))⟩

def reachable (av : Finset ℕ) (x : ℕ) : Prop :=
  holds av x ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ bopP a b, holds (insert w av) x

lemma and_reach {av : Finset ℕ} {x1 x2 : ℕ} (h1 : holds av x1) (h2 : holds av x2) :
    reachable av (x1 &&& x2) := by
  obtain ⟨a, hac, hda, ha⟩ := h1
  obtain ⟨b, hbc, hdb, hb⟩ := h2
  have hd : dom (x1 &&& x2) (a &&& b) := dom_and hda hdb
  rcases ha with rfl | rfl | ha
  · left; exact ⟨0, consistent_zero, by simpa using hd, Or.inl rfl⟩
  · left; exact ⟨b, hbc, dom_trans hd ⟨fun p hp h => by rw [Nat.testBit_land] at h; exact (Bool.and_eq_true _ _ ▸ h).2,
      fun p hp h => by rw [Nat.testBit_land, testBit_ALL2]; simp [show P + p < 2 * P by omega, h]⟩, hb⟩
  rcases hb with rfl | rfl | hb
  · left; exact ⟨0, consistent_zero, by simpa using hd, Or.inl rfl⟩
  · left; exact ⟨a, hac, dom_trans hd ⟨fun p hp h => by rw [Nat.testBit_land] at h; exact (Bool.and_eq_true _ _ ▸ h).1,
      fun p hp h => by rw [Nat.testBit_land, testBit_ALL2]; simp [show P + p < 2 * P by omega, h]⟩, Or.inr (Or.inr ha)⟩
  by_cases hab : a = b
  · subst hab; left; exact ⟨a, hac, by simpa using hd, Or.inr (Or.inr ha)⟩
  by_cases hzlo : (a &&& b) % P60 = 0
  · left; exact ⟨0, consistent_zero, dom_trans hd (dom_zero_of_lo hzlo), Or.inl rfl⟩
  by_cases hzhi : (a &&& b) >>> P = M60
  · left; exact ⟨ALL2, consistent_ALL2, dom_trans hd (dom_all_of_hi hzhi), Or.inr (Or.inl rfl)⟩
  right; refine ⟨a, ha, b, hb, hab, a &&& b, ?_, ⟨a &&& b, consistent_and hac hbc, hd, Or.inr (Or.inr (Finset.mem_insert_self _ _))⟩⟩
  simp [bopP, hzlo, hzhi]

lemma or_reach {av : Finset ℕ} {x1 x2 : ℕ} (h1 : holds av x1) (h2 : holds av x2) :
    reachable av (x1 ||| x2) := by
  obtain ⟨a, hac, hda, ha⟩ := h1
  obtain ⟨b, hbc, hdb, hb⟩ := h2
  have hd : dom (x1 ||| x2) (a ||| b) := dom_or hda hdb
  rcases ha with rfl | rfl | ha
  · left; exact ⟨b, hbc, by simpa using hd, hb⟩
  · left; exact ⟨ALL2, consistent_ALL2, dom_trans hd ⟨fun p hp _ => by rw [testBit_ALL2]; exact decide_eq_true (by omega),
      fun p hp _ => by rw [Nat.testBit_lor, testBit_ALL2]; simp [show P + p < 2 * P by omega]⟩, Or.inr (Or.inl rfl)⟩
  rcases hb with rfl | rfl | hb
  · left; exact ⟨a, hac, by simpa using hd, Or.inr (Or.inr ha)⟩
  · left; exact ⟨ALL2, consistent_ALL2, dom_trans hd ⟨fun p hp _ => by rw [testBit_ALL2]; exact decide_eq_true (by omega),
      fun p hp _ => by rw [Nat.testBit_lor, testBit_ALL2]; simp [show P + p < 2 * P by omega]⟩, Or.inr (Or.inl rfl)⟩
  by_cases hab : a = b
  · subst hab; left; exact ⟨a, hac, by simpa using hd, Or.inr (Or.inr ha)⟩
  by_cases hzlo : (a ||| b) % P60 = 0
  · left; exact ⟨0, consistent_zero, dom_trans hd (dom_zero_of_lo hzlo), Or.inl rfl⟩
  by_cases hzhi : (a ||| b) >>> P = M60
  · left; exact ⟨ALL2, consistent_ALL2, dom_trans hd (dom_all_of_hi hzhi), Or.inr (Or.inl rfl)⟩
  right; refine ⟨a, ha, b, hb, hab, a ||| b, ?_, ⟨a ||| b, consistent_or hac hbc, hd, Or.inr (Or.inr (Finset.mem_insert_self _ _))⟩⟩
  simp [bopP, hzlo, hzhi]

def stepB (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def actN (w : List ℕ) (g : Gate) : ℕ :=
  match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) ALL2
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

def okGate (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

lemma read_bitN (w : List ℕ) (i j : ℕ) : (w.map (·.testBit j)).getD i false = (w.getD i 0).testBit j := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_gt h)]

lemma actN_spec (w : List ℕ) (g : Gate) (hg : okGate g) (j : ℕ) (hj : j < 2 * P) :
    stepB (w.map (·.testBit j)) g = (w ++ [actN w g]).map (·.testBit j) := by
  obtain ⟨op, args⟩ := g; obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop; change args.length ≤ 2 at hlen
  rcases args with _ | ⟨i, _ | ⟨k, _ | ⟨u, tail⟩⟩⟩ <;> simp at hlen
  all_goals rcases hop with rfl | rfl <;>
    simp only [stepB, actN, GateOp.eval, List.map_cons, List.map_nil, List.map_append,
      List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
      id_eq, Bool.and_true, Bool.or_false, read_bitN, Nat.testBit_land, Nat.testBit_lor,
      Nat.zero_testBit, testBit_ALL2, hj, decide_true]

lemma holds_read {av : Finset ℕ} {w : List ℕ} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact ⟨0, consistent_zero, dom_refl 0, Or.inl rfl⟩

lemma gate_reach (w : List ℕ) (av : Finset ℕ) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : okGate g) : reachable av (actN w g) := by
  obtain ⟨op, args⟩ := g; obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop; change args.length ≤ 2 at hlen
  rcases args with _ | ⟨i, _ | ⟨k, _ | ⟨u, tail⟩⟩⟩ <;> simp at hlen
  all_goals rcases hop with rfl | rfl <;> simp only [actN, List.map_nil, List.map_cons, List.foldr_nil, List.foldr_cons]
  · exact Or.inl ⟨ALL2, consistent_ALL2, dom_refl _, Or.inr (Or.inl rfl)⟩
  · exact Or.inl ⟨0, consistent_zero, dom_refl _, Or.inl rfl⟩
  · exact and_reach (holds_read hw i) ⟨ALL2, consistent_ALL2, dom_refl _, Or.inr (Or.inl rfl)⟩
  · exact or_reach (holds_read hw i) ⟨0, consistent_zero, dom_refl _, Or.inl rfl⟩
  · exact and_reach (holds_read hw i) (by
      have hr := holds_read hw k
      obtain ⟨y, hyc, hd, hm⟩ := hr
      exact ⟨y, hyc, dom_trans ⟨fun p hp h => by rw [Nat.testBit_land] at h; exact (Bool.and_eq_true _ _ ▸ h).1,
        fun p hp h => by rw [Nat.testBit_land, testBit_ALL2, decide_eq_true (by omega), Bool.and_true]; exact h⟩ hd, hm⟩)
  · exact or_reach (holds_read hw i) (by simpa using holds_read hw k)

lemma compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, okGate g)
    (w : List ℕ) (av : Finset ℕ) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ j < 2 * P, (gs.foldl stepB (w.map (·.testBit j))).getD out false = M60.testBit j) :
    build bopP M60 gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hdom : dom M60 (w.getD out 0) := by
      refine ⟨fun p hp _ => ?_, fun p hp h1 => ?_⟩
      · have h := he p (by omega); rw [List.foldl_nil, read_bitN, testBit_M60, decide_eq_true hp] at h; exact h
      · have h := he (P + p) (by omega); rw [List.foldl_nil, read_bitN, h1, testBit_M60, decide_eq_false (by omega)] at h
        exact Bool.noConfusion h
    obtain ⟨y, hyc, hdy, hym⟩ := holds_read hw out
    have hyM : y = M60 := eq_M60_of_dom hyc.1 (dom_trans hdom hdy)
    subst hyM
    rcases hym with h0 | h1 | hmem
    · exfalso; have htb := congrArg (fun n => n.testBit 0) h0
      rw [testBit_M60, decide_eq_true hP_pos.1, Nat.zero_testBit] at htb; exact Bool.noConfusion htb
    · exfalso; have htb := congrArg (fun n => n.testBit P) h1
      rw [testBit_M60, decide_eq_false (by omega), testBit_ALL2, decide_eq_true (by have := hP_pos.1; omega)] at htb
      exact Bool.noConfusion htb
    · exact hmem
  | cons g gs ih =>
    let z := actN w g
    have hnext : ∀ j < 2 * P, (gs.foldl stepB ((w ++ [z]).map (·.testBit j))).getD out false = M60.testBit j := by
      intro j hj
      have hs := actN_spec w g (hg g (by simp)) j hj
      simpa only [List.foldl_cons, hs] using he j hj
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset ℕ) (hA : ∀ u ∈ w, holds A u) (hz : holds A z) :=
      tail A (fun u hu => by rcases List.mem_append.mp hu with h | h; exact hA u h; exact (List.mem_singleton.mp h) ▸ hz) hnext
    change build bopP M60 (gs.length + 1) av
    rcases gate_reach w av hw g (hg g (by simp)) with ex | ⟨a, ha, b, hb, hab, wnew, hwop, hrep⟩
    · exact Or.inl (cont av hw ex)
    · exact Or.inr ⟨a, ha, b, hb, hab, wnew, hwop, cont (insert wnew av) (fun u hu => holds_insert (hw u hu)) hrep⟩

def INP_RAW : List ℕ := [0xffffffffff,0x3030303030303030303030300000000ffffff0000000000,0xc0c0c0c0c0c0c0c0c0c0c0c00ffffff0000000000000000,0xf0f0f0f0f0f0f0f0f0f0f0f0ff0000000000000000000000,0x10101010101010101010101ff0000ff00000000000000ff,0x1010101010101010101010100000ff000000ff000000ff00,0x20202020202020202020202000ff000000ff000000ff0000,0x44444444444444444444444400000000ff000000ff000000,0x8a8a8a8a8a8a8a8a8a8a8a8a00000000000000ff00000000]
def INP : List ℕ := [0xffffffffff,0x10101010101010101010101ff0000ff00000000000000ff,0x3030303030303030303030300000000ffffff0000000000,0xc0c0c0c0c0c0c0c0c0c0c0c00ffffff0000000000000000,0x1010101010101010101010100000ff000000ff000000ff00,0x20202020202020202020202000ff000000ff000000ff0000,0x44444444444444444444444400000000ff000000ff000000,0x8a8a8a8a8a8a8a8a8a8a8a8a00000000000000ff00000000,0xf0f0f0f0f0f0f0f0f0f0f0f0ff0000000000000000000000]

def okCons (w : ℕ) : Bool :=
  Nat.blt w (2 ^ (2 * P)) &&
  (List.range P).all (fun p => w.testBit p == w.testBit ((p / NF) * NF)) &&
  (List.range P).all (fun p => w.testBit (P + p) == w.testBit (P + p % NF))

lemma consistent_of_okCons {w : ℕ} (h : okCons w = true) : consistent w := by
  unfold okCons at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  refine ⟨h.1.1, fun p q hp hq he => ?_, fun p q hp hq he => ?_⟩
  · have h1 := beq_iff_eq.mp (List.all_eq_true.mp h.1.2 p (List.mem_range.mpr hp))
    have h2 := beq_iff_eq.mp (List.all_eq_true.mp h.1.2 q (List.mem_range.mpr hq))
    rw [h1, h2, he]
  · have h1 := beq_iff_eq.mp (List.all_eq_true.mp h.2 p (List.mem_range.mpr hp))
    have h2 := beq_iff_eq.mp (List.all_eq_true.mp h.2 q (List.mem_range.mpr hq))
    rw [h1, h2, he]

set_option maxRecDepth 32000 in
lemma hINP_cons : INP.all okCons = true := by decide +kernel
lemma hINP_nd : INP.Nodup := by decide +kernel
lemma hINP_fs : INP_RAW.toFinset = INP.toFinset := by decide +kernel

lemma hINP_consistent : ∀ w ∈ INP, consistent w := fun w hw =>
  consistent_of_okCons (List.all_eq_true.mp hINP_cons w hw)

set_option maxRecDepth 32000 in
lemma sample_T : (List.range NT).all (fun ti =>
    let c := T_CELLS.getD ti 0
    INP_RAW.map (·.testBit (ti * NF)) ==
      (List.range R).map (fun r => r == c / C) ++ (List.range C).map (fun col => col == c % C)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
lemma sample_F : (List.range NF).all (fun fi =>
    let c := F_CELLS.getD fi 0
    INP_RAW.map (·.testBit (P + fi)) ==
      (List.range R).map (fun r => r == c / C) ++ (List.range C).map (fun col => col == c % C)) = true := by
  decide +kernel

lemma oneEach_eq_range : ∀ (u : Fin 4) (v : Fin 5),
    PEqualNP.Represents.oneEach u v =
      (List.range R).map (fun r => r == u.val) ++ (List.range C).map (fun col => col == v.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
def ROOTS : List (List ℕ) :=
  INP.sublists.filter (fun ws =>
    Nat.ble ws.length (8 + 1) && !ws.isEmpty && Nat.beq (ncuts ws) M60 &&
    (if Nat.ble 4 (8 + 1) then
      if Nat.beq ws.length (8 + 1) then okLca ws
      else if Nat.beq (Nat.succ ws.length) (8 + 1) then okBip ws
      else true
     else true))

lemma hROOTS_cons : ∀ l ∈ ROOTS, ∀ x ∈ l, consistent x := by
  intro l hl x hx
  exact hINP_consistent x ((List.mem_sublists.mp (List.mem_filter.mp hl).1).subset hx)

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma roots_ok : ROOTS.all (fun l => !nopt 8 l) = true := by decide +kernel
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → (∀ x ∈ l, consistent x) → ¬ live bopP M60 8 l.toFinset := by
  intro l hl hnd hcons hlive; have h1 := nopt_complete 8 l hnd hcons hlive
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem main : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (40415 : ℕ).testBit (5 * u.val + v.val)) 8) := by
  rintro ⟨Circ, hmono, hsize, hrep⟩
  have hg : ∀ g ∈ Circ.gates, okGate g := by
    intro g hgm; obtain ⟨hop, hlen⟩ := hmono g hgm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    exact ⟨hop, hlen⟩
  have hraw_cons : ∀ x ∈ INP_RAW, consistent x := fun x hx =>
    hINP_consistent x (List.mem_toFinset.mp (hINP_fs ▸ List.mem_toFinset.mpr hx))
  have he : ∀ j < 2 * P, (Circ.gates.foldl stepB (INP_RAW.map (·.testBit j))).getD Circ.output false = M60.testBit j := by
    intro j hj
    by_cases hjp : j < P
    · rw [testBit_M60, decide_eq_true hjp]
      set ti := j / NF
      have hti : ti < NT := by have := hP_def; have := hP_pos.2.2; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hP_def]; exact hjp)
      have hmap : INP_RAW.map (·.testBit j) = INP_RAW.map (·.testBit (ti * NF)) := by
        apply List.map_congr_left; intro x hx
        have hlt : ti * NF < P := hP_def ▸ Nat.mul_lt_mul_of_pos_right hti hP_pos.2.2
        exact (hraw_cons x hx).2.1 j (ti * NF) hjp hlt (by rw [Nat.mul_div_cancel _ hP_pos.2.2])
      have hc := List.all_eq_true.mp hT_CELLS.2 ti (List.mem_range.mpr hti)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      set c := T_CELLS.getD ti 0
      have hcRC : c < 4 * 5 := hRC_def ▸ hc.1
      let u : Fin 4 := ⟨c / 5, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hcRC)⟩
      let v : Fin 5 := ⟨c % 5, Nat.mod_lt c (by decide)⟩
      have hsamp := beq_iff_eq.mp (List.all_eq_true.mp sample_T ti (List.mem_range.mpr hti))
      have h1e : INP_RAW.map (·.testBit j) = PEqualNP.Represents.oneEach u v := by
        rw [hmap, hsamp, oneEach_eq_range u v]; rfl
      have hidx : 5 * u.val + v.val = c := Nat.div_add_mod c 5
      have hr := hrep u v
      dsimp only at hr
      rw [← h1e, hidx, hc.2] at hr
      exact hr
    · rw [testBit_M60, decide_eq_false hjp]
      set p := j - P
      have hp : p < P := by omega
      have hjp_eq : P + p = j := by omega
      set fi := p % NF
      have hfi : fi < NF := Nat.mod_lt p hP_pos.2.2
      have hmap : INP_RAW.map (·.testBit j) = INP_RAW.map (·.testBit (P + fi)) := by
        apply List.map_congr_left; intro x hx
        have hlt : fi < P := by have := hP_def; have := hP_pos.2.1; nlinarith
        rw [← hjp_eq]
        exact (hraw_cons x hx).2.2 p fi hp hlt (by rw [Nat.mod_eq_of_lt hfi])
      have hc := List.all_eq_true.mp hF_CELLS.2 fi (List.mem_range.mpr hfi)
      simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hc
      set c := F_CELLS.getD fi 0
      have hcRC : c < 4 * 5 := hRC_def ▸ hc.1
      let u : Fin 4 := ⟨c / 5, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hcRC)⟩
      let v : Fin 5 := ⟨c % 5, Nat.mod_lt c (by decide)⟩
      have hsamp := beq_iff_eq.mp (List.all_eq_true.mp sample_F fi (List.mem_range.mpr hfi))
      have h1e : INP_RAW.map (·.testBit j) = PEqualNP.Represents.oneEach u v := by
        rw [hmap, hsamp, oneEach_eq_range u v]; rfl
      have hidx : 5 * u.val + v.val = c := Nat.div_add_mod c 5
      have hr := hrep u v
      dsimp only at hr
      rw [← h1e, hidx, hc.2] at hr
      exact hr
  have hraw_holds : ∀ u ∈ INP_RAW, holds INP.toFinset u := by
    intro u hu
    have huI : u ∈ INP := List.mem_toFinset.mp (hINP_fs ▸ List.mem_toFinset.mpr hu)
    exact ⟨u, hINP_consistent u huI, dom_refl u, Or.inr (Or.inr (List.mem_toFinset.mpr huI))⟩
  have hbuild := build_mono (compile Circ.gates Circ.output hg INP_RAW INP.toFinset hraw_holds he) hsize
  classical
  obtain ⟨s, hs, hlive⟩ := compress hbuild
  let ws := INP.filter (· ∈ s)
  have hws_fs : ws.toFinset = s := by
    ext x; simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hx => List.mem_toFinset.mp (hs hx)
  have hws_nd : ws.Nodup := hINP_nd.filter _
  have hws_cons : ∀ x ∈ ws, consistent x := fun x hx => hINP_consistent x (List.mem_filter.mp hx).1
  have hws_live : live bopP M60 8 ws.toFinset := hws_fs.symm ▸ hlive
  have hws_len : ws.length ≤ 8 + 1 := by
    have := live_card hws_live; rwa [List.toFinset_card_of_nodup hws_nd] at this
  have hws_ne : ws.isEmpty = false := by
    cases hq : ws with
    | nil =>
      have := live_separates (fun _ => True) trivial (fun _ _ _ _ _ => Or.inl trivial) hws_live
      simp [hq] at this
    | cons _ _ => rfl
  have hws_mem : ws ∈ ROOTS := by
    unfold ROOTS; refine List.mem_filter.mpr ⟨List.mem_sublists.mpr (List.filter_sublist), ?_⟩
    have hnc : Nat.beq (ncuts ws) M60 = true := Nat.beq_eq.mpr (ncuts_of_live hws_live)
    have hble := Nat.ble_eq.mpr hws_len
    simp only [hble, hws_ne, hnc, Bool.not_false, Bool.true_and]
    split
    · split
      · rename_i h0
        exact okLca_of_live hws_nd hws_cons hws_live (Nat.beq_eq.mp h0)
      · split
        · rename_i h1
          exact okBip_of_live hws_nd hws_cons hws_live (Nat.succ.inj (Nat.beq_eq.mp h1))
        · rfl
    · rfl
  exact roots_no_live ws hws_mem hws_nd hws_cons hws_live

end FastP

end PEqualNP.Outside.L_meta_169588.Basis18.FromAenkod40415

namespace PEqualNP.Outside.L_meta_169588.Basis18

theorem lower40415 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (40415 : ℕ).testBit (5 * u.val + v.val)) 8) :=
  PEqualNP.Outside.L_meta_169588.Basis18.FromAenkod40415.main

end PEqualNP.Outside.L_meta_169588.Basis18

namespace PEqualNP.Outside.L_meta_169588.Basis18
open PEqualNP.CircuitLowerBounds PEqualNP.Represents

def Table := Fin 4 → Fin 5 → Bool

def table (mask : Nat) : Table := fun u v => mask.testBit (5 * u.val + v.val)

def Agree (A : Table) : Prop :=
  ∀ u v, (u, v) ≠ ((2 : Fin 4), (2 : Fin 5)) → A u v = table 36319 u v

private theorem otherCells :
    ∀ u : Fin 4, ∀ v : Fin 5,
       (u, v) ≠ ((2 : Fin 4), (2 : Fin 5)) → table 36319 u v = table 40415 u v := by
  have hcheck : ∀ (u : Fin 4) (v : Fin 5),
      (if (u, v) = ((2 : Fin 4), (2 : Fin 5)) then true
        else decide (table 36319 u v = table 40415 u v)) = true := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    decide +kernel
  intro u v h
  exact of_decide_eq_true (by simpa only [ite_eq_right h] using hcheck u v)

theorem casesOfAgree (A : Table) (h : Agree A) :
    A = table 36319 ∨ A = table 40415 := by
  cases hbit : A 2 2 with
  | false =>
    left
    funext u v
    by_cases hp : (u, v) = ((2 : Fin 4), (2 : Fin 5))
    · have ⟨hu, hv⟩ := Prod.mk.inj hp
      subst u
      subst v
      exact hbit
    · exact h u v hp
  | true =>
    right
    funext u v
    by_cases hp : (u, v) = ((2 : Fin 4), (2 : Fin 5))
    · have ⟨hu, hv⟩ := Prod.mk.inj hp
      subst u
      subst v
      exact hbit
    · exact (h u v hp).trans (otherCells u v hp)

theorem robust36319 (A : Table) (h : Agree A) : ¬ RepSizeAtMost A 8 := by
  rcases casesOfAgree A h with e | e
  · rw [e]
    exact PEqualNP.Outside.L_meta_169588.Basis18.Pad36319.lower36319
  · rw [e]
    exact PEqualNP.Outside.L_meta_169588.Basis18.lower40415

def candidate40415 : Circuit :=
  ⟨[⟨.and, [1,7]⟩, ⟨.or, [2,3]⟩, ⟨.and, [4,10]⟩,
    ⟨.or, [1,2]⟩, ⟨.or, [5,6]⟩, ⟨.and, [12,13]⟩,
    ⟨.or, [11,14]⟩, ⟨.or, [9,15]⟩, ⟨.or, [0,16]⟩],17⟩

theorem upper40415 : RepSizeAtMost (table 40415) 9 := by
  refine ⟨candidate40415, ?_, by decide, by unfold table; decide +kernel⟩
  intro g hg
  simp only [candidate40415, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169588.Basis18

namespace PEqualNP.Outside.L_meta_169588.Transfer18
open PEqualNP.CircuitLowerBounds

def addInputOr (N k : ℕ) (C : Circuit) : Circuit :=
  ⟨C.gates ++ [⟨.or, [k, C.output]⟩], N + C.gates.length⟩

theorem addInputOr_size (N k : ℕ) (C : Circuit) :
    (addInputOr N k C).size = C.size + 1 := by simp [addInputOr, Circuit.size]

theorem addInputOr_eval (N k : ℕ) (C : Circuit) (x : List Bool)
    (hx : x.length = N) (hk : k < N) :
    (addInputOr N k C).eval x = (x.getD k false || C.eval x) := by
  have hw : (C.wires x).length = N + C.gates.length := by
    unfold Circuit.wires
    suffices ∀ (g : List Gate) (l : List Bool),
      (g.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) l).length =
      l.length + g.length by rw [this, hx]
    intro g
    induction g with
    | nil => simp
    | cons g gs ih =>
      intro l
      rw [List.foldl_cons, ih]
      simp only [List.length_append, List.length_nil, List.length_cons]
      omega
  have hinput : (C.wires x).getD k false = x.getD k false := by
    unfold Circuit.wires
    suffices ∀ (g : List Gate) (l : List Bool), k < l.length →
      (g.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) l).getD k false =
      l.getD k false by exact this _ _ (by omega)
    intro g
    induction g with
    | nil => intro l _; rfl
    | cons g gs ih =>
      intro l hl
      rw [List.foldl_cons, ih _ (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]
  unfold addInputOr Circuit.eval
  change (((C.gates ++ [(⟨.or,[k,C.output]⟩ : Gate)]).foldl
    (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).getD
      (N + C.gates.length) false) = (x.getD k false || (C.wires x).getD C.output false)
  rw [List.foldl_append]
  change ((C.wires x) ++ [GateOp.or.eval [(C.wires x).getD k false,
    (C.wires x).getD C.output false]]).getD (N + C.gates.length) false = _
  rw [← hw]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  simpa [GateOp.eval, List.getD_eq_getElem?_getD] using
    congrArg (fun b => b || (C.wires x).getD C.output false) hinput

def ReadsNot (C : Circuit) (k : ℕ) : Prop :=
  C.output ≠ k ∧ ∀ g ∈ C.gates, k ∉ g.inputs

theorem eval_eq_of_readsNot (C : Circuit) (k : ℕ) (x y : List Bool)
    (hC : ReadsNot C k) (hlen : x.length = y.length)
    (hxy : ∀ i, i ≠ k → x.getD i false = y.getD i false) :
    C.eval x = C.eval y := by
  suffices ∀ (gates : List Gate) (x y : List Bool), x.length = y.length →
      (∀ i, i ≠ k → x.getD i false = y.getD i false) →
      (∀ g ∈ gates, k ∉ g.inputs) → ∀ i, i ≠ k →
        ({gates := gates, output := i} : Circuit).eval x =
          ({gates := gates, output := i} : Circuit).eval y by
    exact this _ _ _ hlen hxy hC.2 _ hC.1
  intro gates
  induction gates with
  | nil => intro x y _ hxy _ i hi; exact hxy i hi
  | cons g gs ih =>
    intro x y hlen hxy hgs i hi
    have hm : g.inputs.map (fun i => x.getD i false) =
              g.inputs.map (fun i => y.getD i false) := by
      apply List.map_congr_left
      intro j hj
      exact hxy j (fun e => hgs g (by simp) (e ▸ hj))
    let v := g.op.eval (g.inputs.map fun i => x.getD i false)
    have hlen' : (x ++ [v]).length = (y ++ [v]).length := by simp [hlen]
    have happ : ∀ i, i ≠ k → (x ++ [v]).getD i false = (y ++ [v]).getD i false := by
      intro i hi
      by_cases hix : i < x.length
      · have hiy : i < y.length := by omega
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left hix,
          List.getElem?_append_left hiy] using hxy i hi
      · have hiy : y.length ≤ i := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : x.length ≤ i),
          List.getElem?_append_right hiy, hlen]
    change ({gates := gs, output := i} : Circuit).eval (x ++ [v]) =
      ({gates := gs, output := i} : Circuit).eval
        (y ++ [g.op.eval (g.inputs.map fun i => y.getD i false)])
    rw [← hm]
    exact ih _ _ hlen' happ (fun g hg => hgs g (by simp [hg])) _ hi

open PEqualNP.Outside.L_meta_169588.Simplifier

def StIgnores (st : List WStatus) (k : ℕ) : Prop :=
  ∀ s ∈ st, s ≠ .wref k ∧ s ≠ .kept k

def GatesIgnore (gs : List Gate) (k : ℕ) : Prop :=
  ∀ g ∈ gs, k ∉ g.inputs

theorem resolveIgnores (N k : ℕ) (Z : ℕ → Bool) (st : List WStatus)
    (hZ : Z k = true) (hs : StIgnores st k) (i : ℕ) :
    resolveWire N Z st i ≠ .vwire k := by
  unfold resolveWire
  split
  · split
    · simp
    · intro he
      have h : i = k := WVal.vwire.inj he
      subst i
      simp_all
  · cases he : st[i-N]? with
    | none => simp
    | some t =>
      have hm : t ∈ st := List.mem_of_getElem? he
      have hn := hs t hm
      cases t <;> simp_all

theorem stepIgnores (N k : ℕ) (Z : ℕ → Bool) (hN : k < N) (hZ : Z k = true)
    (st : List WStatus) (kept : List Gate) (g : Gate)
    (hs : StIgnores st k) (hg : GatesIgnore kept k) :
    StIgnores (simpStep N Z (st,kept) g).1 k ∧ GatesIgnore (simpStep N Z (st,kept) g).2 k := by
  have hIdx : N + kept.length ≠ k := by omega
  have hs' : ∀ (w : Nat), resolveWire N Z st w = .vwire k → False := by
    intro w he
    exact resolveIgnores N k Z st hZ hs w he
  have hW : ∀ w a, resolveWire N Z st w = .vwire a → a ≠ k := by
    intro w a he hk
    subst a
    exact hs' w he
  unfold StIgnores at hs
  unfold GatesIgnore at hg
  obtain ⟨op, ls⟩ := g
  cases ls with
  | nil => cases op <;> simp [simpStep,StIgnores,GatesIgnore] <;> grind
  | cons a ls =>
    cases ls with
    | nil =>
      cases ha : resolveWire N Z st a <;> cases op <;>
        simp [simpStep,ha,StIgnores,GatesIgnore] <;> grind
    | cons b ls =>
      cases ls with
      | nil =>
        cases ha : resolveWire N Z st a <;> cases hb : resolveWire N Z st b <;> cases op <;>
          simp [simpStep,ha,hb,StIgnores,GatesIgnore] <;>
          (try split) <;> (try simp [StIgnores,GatesIgnore]) <;> grind
      | cons _ _ => cases op <;> simp [simpStep,StIgnores,GatesIgnore] <;> grind

theorem simpCircuitReadsNot (N k : ℕ) (Z : ℕ → Bool) (C : Circuit)
    (hN : k < N) (hZ : Z k = true) :
    ReadsNot (simpCircuit N Z C) k := by
  have hh : ∀ gs st kept, StIgnores st k → GatesIgnore kept k →
      let x := (gs : List Gate).foldl (simpStep N Z) (st, kept)
      StIgnores x.1 k ∧ GatesIgnore x.2 k := by
    intro gs
    induction gs with
    | nil => intro st kept hs hg; exact ⟨hs,hg⟩
    | cons g gs ih =>
      intro st kept hs hg
      simp only [List.foldl_cons]
      have h := stepIgnores N k Z hN hZ st kept g hs hg
      exact ih _ _ h.1 h.2
  have hr : StIgnores (simpRes N Z C).1 k ∧ GatesIgnore (simpRes N Z C).2 k :=
    hh C.gates [] [] (by simp [StIgnores]) (by simp [GatesIgnore])
  unfold simpCircuit ReadsNot
  dsimp only
  have hvalid := resolveIgnores N k Z _ hZ hr.1 C.output
  cases he : resolveWire N Z (simpRes N Z C).1 C.output with
  | vfalse => exact ⟨by dsimp; omega, hr.2⟩
  | vtrue =>
    refine ⟨by dsimp; omega, ?_⟩
    intro g hg
    change g ∈ (simpRes N Z C).2 ++ [⟨.and, []⟩] at hg
    simp only [List.mem_append, List.mem_singleton] at hg
    obtain h | rfl := hg
    · exact hr.2 g h
    · simp
  | vwire w =>
    have hw : w ≠ k := fun hk => by subst w; exact hvalid he
    exact ⟨hw,hr.2⟩

end PEqualNP.Outside.L_meta_169588.Transfer18

namespace PEqualNP.Outside.L_meta_169588.Transfer18
open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_169588.Simplifier

theorem stepSize (N k : ℕ) (Z : ℕ → Bool) (st : List WStatus)
    (kept : List Gate) (g : Gate) (hk : k < N) (hz : Z k = true) :
    (simpStep N Z (st, kept) g).2.length ≤ kept.length + (if k ∈ g.inputs then 0 else 1) := by
  have hraw : resolveWire N Z st k = .vfalse := by simp [resolveWire,hk,hz]
  obtain ⟨op, ls⟩ := g
  cases ls with
  | nil => cases op <;> simp [simpStep]
  | cons a ls =>
    cases ls with
    | nil =>
      cases ha : resolveWire N Z st a <;> cases op <;>
        simp [simpStep,ha] <;> split <;> omega
    | cons b ls =>
      cases ls with
      | nil =>
        by_cases ha : k = a
        · subst a
          cases hb : resolveWire N Z st b <;> cases op <;>
            simp [simpStep,hraw,hb]
        · by_cases hb : k = b
          · subst b
            cases hc : resolveWire N Z st a <;> cases op <;>
              simp [simpStep,hraw,hc]
          · cases hc : resolveWire N Z st a <;> cases hd : resolveWire N Z st b <;>
              cases op <;> simp [simpStep,hc,hd,ha,hb] <;> (try split) <;> simp <;> omega
      | cons _ _ => cases op <;> simp [simpStep] <;> split <;> omega

theorem foldSize (N k : ℕ) (Z : ℕ → Bool) (gs : List Gate) (st : List WStatus)
    (kept : List Gate) (hk : k < N) (hz : Z k = true) :
    ((gs.foldl (simpStep N Z) (st,kept)).2).length +
      (if ∃ g ∈ gs, k ∈ g.inputs then 1 else 0) ≤ kept.length + gs.length := by
  classical
  induction gs generalizing st kept with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, List.length_cons]
    let next := simpStep N Z (st,kept) g
    have hs := stepSize N k Z st kept g hk hz
    have ht := ih next.1 next.2
    change next.2.length ≤ kept.length + (if k ∈ g.inputs then 0 else 1) at hs
    change (gs.foldl (simpStep N Z) next).2.length + _ ≤ _ at ht
    change (gs.foldl (simpStep N Z) next).2.length + _ ≤ _
    by_cases hhead : k ∈ g.inputs <;> by_cases htail : ∃ q ∈ gs, k ∈ q.inputs <;>
      simp [hhead,htail] at hs ht ⊢ <;> omega

theorem simpStrict (N k : ℕ) (Z : ℕ → Bool) (C : Circuit)
    (hk : k < N) (hz : Z k = true) (hread : ∃ g ∈ C.gates, k ∈ g.inputs)
    (hout : resolveWire N Z (simpRes N Z C).1 C.output ≠ .vtrue) :
    (simpCircuit N Z C).size < C.size := by
  classical
  have hh := foldSize N k Z C.gates [] [] hk hz
  simp [hread] at hh
  change (simpRes N Z C).2.length + 1 ≤ C.gates.length at hh
  unfold simpCircuit Circuit.size
  dsimp only
  cases h : resolveWire N Z (simpRes N Z C).1 C.output with
  | vfalse | vwire => exact hh
  | vtrue => exact (hout h).elim

theorem notTrueOfFalse (N : ℕ) (Z : ℕ → Bool) (C : Circuit) (x : List Bool)
    (hx : x.length = N) (hf : (simpCircuit N Z C).eval x = false) :
    resolveWire N Z (simpRes N Z C).1 C.output ≠ .vtrue := by
  intro h
  let gs := (simpRes N Z C).2
  let R : Circuit := ⟨gs, 0⟩
  have hw : (R.wires x).length = N + gs.length := by
    unfold Circuit.wires
    suffices ∀ (g : List Gate) (l : List Bool),
      (g.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) l).length =
      l.length + g.length by rw [this, hx]
    intro g
    induction g with
    | nil => simp
    | cons g gs ih =>
      intro l
      rw [List.foldl_cons, ih]
      simp only [List.length_append, List.length_nil, List.length_cons]
      omega
  unfold simpCircuit at hf
  dsimp only at hf
  rw [h] at hf
  change ((gs ++ [(⟨.and, []⟩ : Gate)]).foldl
    (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).getD
      (N + gs.length) false = false at hf
  rw [List.foldl_append] at hf
  change (R.wires x ++ [true]).getD (N + gs.length) false = false at hf
  rw [← hw] at hf
  simp [List.getD_eq_getElem?_getD] at hf

theorem simpStrictOfFalse (N k : ℕ) (Z : ℕ → Bool) (C : Circuit) (x : List Bool)
    (hk : k < N) (hz : Z k = true) (hread : ∃ g ∈ C.gates, k ∈ g.inputs)
    (hx : x.length = N) (hf : (simpCircuit N Z C).eval x = false) :
    (simpCircuit N Z C).size < C.size :=
  simpStrict N k Z C hk hz hread (notTrueOfFalse N Z C x hx hf)

end PEqualNP.Outside.L_meta_169588.Transfer18

namespace PEqualNP.Outside.L_meta_169588.Transfer18

def truth (b hi : Bool) (r : Fin 4) (c : Fin 5) : Bool :=
  (36319 + (if b then 4096 else 0) + (if hi then 512 else 0) : Nat).testBit (5*r.val+c.val)

def row (r : Fin 4) : Fin 4 → Bool := fun i => i == r
def col (c : Fin 5) : Fin 5 → Bool := fun i => i == c
def clear (cs : Fin 5 → Bool) : Fin 5 → Bool := fun i => if i = 4 then false else cs i
def zero : Fin 5 → Bool := fun _ => false
def bad (r : Fin 4) : Fin 5 := if r = 1 then 0 else 3

theorem rowZero (b : Bool) : ∀ c : Fin 5, truth b false 0 c = true := by
  cases b <;> (simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]; decide +kernel)

theorem columnFour (b : Bool) : ∀ r : Fin 4, r ≠ 0 → truth b false r 4 = false := by
  intro r hr
  have h : ∀ q, ∀ r' : Fin 4, (if r' = 0 then true else !truth q false r' 4) = true := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    decide +kernel
  simpa [hr] using h b r

theorem unchanged (b : Bool) : ∀ (r : Fin 4) (c : Fin 5), c ≠ 4 →
    truth b true r c = truth b false r c := by
  intro r c hc
  have h : ∀ q, ∀ (r' : Fin 4) (c' : Fin 5),
      (if c' = 4 then true else truth q true r' c' == truth q false r' c') = true := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    decide +kernel
  simpa [hc] using h b r c

theorem badFalse (b : Bool) : ∀ r : Fin 4, r ≠ 0 → truth b true r (bad r) = false := by
  intro r hr
  have h : ∀ q, ∀ r' : Fin 4, (if r' = 0 then true else !truth q true r' (bad r')) = true := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    decide +kernel
  simpa [hr] using h b r

theorem badNotFour (r : Fin 4) : bad r ≠ 4 := by
  unfold bad
  split <;> decide

theorem clearFourth : clear (col 4) = zero := by
  funext i
  by_cases h : i = 4 <;> simp [clear,col,zero,h]

theorem valueTransfer
    (b : Bool) (F : (Fin 4 → Bool) → (Fin 5 → Bool) → Bool)
    (hmono : ∀ rs cs ds, (∀ j, cs j ≤ ds j) → F rs cs ≤ F rs ds)
    (hignore : ∀ rs cs, F rs cs = F rs (clear cs))
    (hsmall : ∀ r c, r ≠ 0 → c ≠ 4 → F (row r) (col c) = truth b true r c) :
    ∀ r c, ((r == 0) || F (row r) (col c)) = truth b false r c := by
  intro r c
  by_cases hr : r = 0
  · subst r
    simp [rowZero b c]
  by_cases hc : c = 4
  · subst c
    have hb := hsmall r (bad r) hr (badNotFour r)
    rw [badFalse b r hr] at hb
    have hz := hmono (row r) zero (col (bad r)) (fun j => by simp [zero])
    rw [hb] at hz
    have he : F (row r) zero = false := by cases he' : F (row r) zero with
      | false => rfl
      | true => rw [he'] at hz; exact (of_decide_eq_false (show decide (true ≤ false) = false by decide) hz).elim
    rw [hignore (row r) (col 4), clearFourth, he, columnFour b r hr]
    simp [hr]
  · rw [hsmall r c hr hc, unchanged b r c hc]
    simp [hr]
end PEqualNP.Outside.L_meta_169588.Transfer18

namespace PEqualNP.Outside.L_meta_169588.Transfer18
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.L_meta_169588.Simplifier

def fixed (k : Nat) : Nat → Bool := fun i => i == k
def pair (r : Fin 4) (c : Fin 5) : List Bool := oneEach r c
def noCol (r : Fin 4) : List Bool := List.ofFn (fun i : Fin 4 => decide (i = r)) ++ List.replicate 5 false

theorem pairLength (r : Fin 4) (c : Fin 5) : (pair r c).length = 9 := by simp [pair,oneEach]
theorem noColLength (r : Fin 4) : (noCol r).length = 9 := by simp [noCol]

theorem rowBit (r : Fin 4) (c : Fin 5) : (pair r c).getD 0 false = (r == 0) := by
  have hh : ∀ (u : Fin 4) (v : Fin 5), (pair u v).getD 0 false = (u == 0) := by
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    decide +kernel
  exact hh r c

theorem clearRow (r : Fin 4) (c : Fin 5) (hr : r ≠ 0) : (pair r c).getD 0 false = false := by
  rw [rowBit]; simpa using hr

theorem clearCol (r : Fin 4) (c : Fin 5) (hc : c ≠ 4) : (pair r c).getD 8 false = false := by
  have hh : ∀ (u : Fin 4) (v : Fin 5), (if v == 4 then true else !(pair u v).getD 8 false) = true := by
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    decide +kernel
  simpa [hc] using hh r c

theorem fixedAssump (x : List Bool) (k : Nat) (h : x.getD k false = false) :
    ∀ i < 9, fixed k i = true → x.getD i false = false := by
  intro i _ e
  have : i = k := by simpa [fixed] using e
  simpa [this] using h

theorem readRequired (C : Circuit) (hm : Monotone2 C) (x y : List Bool) (k : Nat)
    (hl : x.length = y.length) (ho : C.output ≠ k)
    (hxy : ∀ i < x.length, i ≠ k → x.getD i false = true → y.getD i false = true)
    (hp : C.eval x = true) (hn : C.eval y = false) :
    ∃ g ∈ C.gates, k ∈ g.inputs := by
  classical
  by_cases h : ∃ g ∈ C.gates, k ∈ g.inputs
  · exact h
  · have m := wires_mono_except C hm x y hl (fun i => i = k) hxy (by
      intro j hj hex
      obtain ⟨i,hi,he⟩ := hex
      change i = k at he
      subst i
      exact (h ⟨_,List.getElem_mem hj,hi⟩).elim)
    exact (Bool.false_ne_true (hn.symm.trans (m C.output ho hp))).elim

theorem pos11 (b : Bool) : truth b true 1 1 = true := by cases b <;> decide +kernel
theorem pos04 (b : Bool) : truth b true 0 4 = true := by cases b <;> decide +kernel
theorem neg34 (b : Bool) : truth b true 3 4 = false := by cases b <;> decide +kernel
theorem pos14 (b : Bool) : truth b true 1 4 = true := by cases b <;> decide +kernel
theorem neg10 (b : Bool) : truth b true 1 0 = false := by cases b <;> decide +kernel

theorem monotonePair0 (i : Nat) (h : i < (pair 0 4).length) (he : i ≠ 0) :
    (pair 0 4).getD i false = true → (pair 3 4).getD i false = true := by
  have hi : i < 9 := by simpa [pairLength] using h
  have hh : ∀ j : Fin 9, j.val ≠ 0 → (pair 0 4).getD j.val false = true →
      (pair 3 4).getD j.val false = true := by
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; decide +kernel
  exact hh ⟨i,hi⟩ he

theorem monotonePair8 (i : Nat) (h : i < (pair 1 4).length) (he : i ≠ 8) :
    (pair 1 4).getD i false = true → (pair 1 0).getD i false = true := by
  have hi : i < 9 := by simpa [pairLength] using h
  have hh : ∀ j : Fin 9, j.val ≠ 8 → (pair 1 4).getD j.val false = true →
      (pair 1 0).getD j.val false = true := by
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; decide +kernel
  exact hh ⟨i,hi⟩ he

theorem outputNe (C : Circuit) (k : Nat) (hk : k = 0 ∨ k = 8)
    (hp : C.eval (pair 1 1) = true) : C.output ≠ k := by
  intro e
  have hbit : (pair 1 1).getD k false = false := by rcases hk with rfl | rfl <;> decide +kernel
  unfold Circuit.eval at hp
  rw [e,wires_getD_input C _ k (by rw [pairLength]; omega),hbit] at hp
  cases hp

theorem colCompareCore (r : Fin 4) (c : Fin 5) :
    (∀ i : Fin 9, (noCol r).getD i.val false = true → (pair r c).getD i.val false = true) ∧
    (∀ i : Fin 9, i.val ≠ 8 → (noCol r).getD i.val false = (pair r 4).getD i.val false) := by
  have m : ∀ (i : Fin 9),
      (!(noCol r).getD i.val false || (pair r c).getD i.val false) = true := by
    fin_cases r <;> fin_cases c <;> simp only [Fin.forall_fin_succ,Fin.forall_fin_zero] <;> decide +kernel
  have e : ∀ (i : Fin 9),
      (if i.val == 8 then true else ((noCol r).getD i.val false == (pair r 4).getD i.val false)) = true := by
    fin_cases r <;> simp only [Fin.forall_fin_succ,Fin.forall_fin_zero] <;> decide +kernel
  refine ⟨?_, fun i h => by simpa [h] using e i⟩
  intro i h
  have hm := m i
  rw [h] at hm
  exact hm

theorem colEq (r : Fin 4) (i : Nat) (hi : i ≠ 8) :
    (noCol r).getD i false = (pair r 4).getD i false := by
  by_cases h : i < 9
  · exact (colCompareCore r 4).2 ⟨i,h⟩ hi
  · have h1 : (noCol r).length ≤ i := by rw [noColLength]; omega
    have h2 : (pair r 4).length ≤ i := by rw [pairLength]; omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h1,List.getElem?_eq_none h2]

theorem addInputOr_mono (C : Circuit) (hm : Monotone2 C) : Monotone2 (addInputOr 9 0 C) := by
  intro g hg
  change g ∈ C.gates ++ [⟨.or,[0,C.output]⟩] at hg
  simp only [List.mem_append,List.mem_singleton] at hg
  rcases hg with hg | rfl
  · exact hm g hg
  · simp

theorem highToLow (b : Bool) (s : Nat) (h : RepSizeAtMost (truth b true) (s+1)) :
    RepSizeAtMost (truth b false) s := by
  obtain ⟨C,hC,hs,hrep⟩ := h
  let A := simpCircuit 9 (fixed 0) C
  let B := simpCircuit 9 (fixed 8) A
  have hA : Monotone2 A := simpCircuit_mono _ _ _ hC
  have hB : Monotone2 B := simpCircuit_mono _ _ _ hA
  have ea (r : Fin 4) (c : Fin 5) (hr : r ≠ 0) : A.eval (pair r c) = truth b true r c :=
    (simpCircuit_eval _ _ _ hC _ (pairLength r c) (fixedAssump _ _ (clearRow r c hr))).trans (hrep r c)
  have eb (r : Fin 4) (c : Fin 5) (hr : r ≠ 0) (hc : c ≠ 4) : B.eval (pair r c) = truth b true r c :=
    (simpCircuit_eval _ _ _ hA _ (pairLength r c) (fixedAssump _ _ (clearCol r c hc))).trans (ea r c hr)
  have rd0 := readRequired C hC (pair 0 4) (pair 3 4) 0 (by simp [pairLength])
    (outputNe C 0 (Or.inl rfl) ((hrep 1 1).trans (pos11 b))) monotonePair0
    ((hrep 0 4).trans (pos04 b)) ((hrep 3 4).trans (neg34 b))
  have rd8 := readRequired A hA (pair 1 4) (pair 1 0) 8 (by simp [pairLength])
    (outputNe A 8 (Or.inr rfl) ((ea 1 1 (by decide)).trans (pos11 b))) monotonePair8
    ((ea 1 4 (by decide)).trans (pos14 b)) ((ea 1 0 (by decide)).trans (neg10 b))
  have shA : A.size < C.size := simpStrictOfFalse 9 0 (fixed 0) C (pair 1 0)
    (by decide) (by decide) rd0 (pairLength 1 0) ((ea 1 0 (by decide)).trans (neg10 b))
  have shB : B.size < A.size := simpStrictOfFalse 9 8 (fixed 8) A (pair 1 0)
    (by decide) (by decide) rd8 (pairLength 1 0) ((eb 1 0 (by decide) (by decide)).trans (neg10 b))
  refine ⟨addInputOr 9 0 B, addInputOr_mono B hB, ?_, ?_⟩
  · rw [addInputOr_size]; omega
  · intro r c
    change (addInputOr 9 0 B).eval (pair r c) = _
    rw [addInputOr_eval _ _ _ _ (pairLength r c) (by decide),rowBit]
    by_cases hr : r = 0
    · subst r; simp [rowZero]
    by_cases hc : c = 4
    · subst c
      have hm : B.eval (noCol r) = false := by
        cases hval : B.eval (noCol r) with
        | false => rfl
        | true =>
          have hlen : (noCol r).length = (pair r (bad r)).length := by simp [noColLength,pairLength]
          have hle (i : Nat) (hi : i < (noCol r).length) :=
            (colCompareCore r (bad r)).1 ⟨i,by simpa [noColLength] using hi⟩
          have hp := wires_mono B hB (noCol r) (pair r (bad r)) hlen hle B.output hval
          have hn := (eb r (bad r) hr (badNotFour r)).trans (badFalse b r hr)
          exact (Bool.false_ne_true (hn.symm.trans hp)).elim
      have eq := eval_eq_of_readsNot B 8 (noCol r) (pair r 4)
        (simpCircuitReadsNot 9 8 (fixed 8) A (by decide) (by decide))
        (by simp [noColLength,pairLength]) (colEq r)
      rw [←eq,hm,columnFour b r hr]
      simp [hr]
    · rw [eb r c hr hc, unchanged b r c hc]; simp [hr]

end PEqualNP.Outside.L_meta_169588.Transfer18

namespace PEqualNP.Outside.L_meta_169588.Transfer18
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def high0 : Circuit :=
  ⟨[⟨.or,[7,8]⟩,⟨.or,[6,9]⟩,⟨.or,[5,10]⟩,⟨.or,[3,11]⟩,⟨.or,[2,12]⟩,
    ⟨.or,[1,4]⟩,⟨.and,[14,13]⟩,⟨.and,[2,5]⟩,⟨.or,[16,15]⟩,⟨.or,[0,17]⟩],18⟩
def high1 : Circuit :=
  ⟨[⟨.or,[7,8]⟩,⟨.and,[1,9]⟩,⟨.or,[2,3]⟩,⟨.and,[4,11]⟩,⟨.or,[1,2]⟩,
    ⟨.or,[5,6]⟩,⟨.and,[13,14]⟩,⟨.or,[12,15]⟩,⟨.or,[10,16]⟩,⟨.or,[0,17]⟩],18⟩

theorem lowUpper (b : Bool) : RepSizeAtMost (truth b false) 9 := by
  cases b
  · exact PEqualNP.Outside.L_meta_169588.Basis18.upper36319
  · exact PEqualNP.Outside.L_meta_169588.Basis18.upper40415

theorem lowLower (b : Bool) : ¬ RepSizeAtMost (truth b false) 8 := by
  cases b
  · exact PEqualNP.Outside.L_meta_169588.Basis18.Pad36319.lower36319
  · exact PEqualNP.Outside.L_meta_169588.Basis18.lower40415

theorem highUpper (b : Bool) : RepSizeAtMost (truth b true) 10 := by
  cases b
  · refine ⟨high0, ?_, by decide, by unfold Represents; simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; decide +kernel⟩
    intro g hg
    simp only [high0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · refine ⟨high1, ?_, by decide, by unfold Represents; simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]; decide +kernel⟩
    intro g hg
    simp only [high1, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem highLower (b : Bool) : ¬ RepSizeAtMost (truth b true) 9 :=
  fun h => lowLower b (highToLow b 8 h)

theorem exactFour (b hi : Bool) :
    RepSizeAtMost (truth b hi) (if hi then 10 else 9) ∧
    ¬ RepSizeAtMost (truth b hi) (if hi then 9 else 8) := by
  cases hi
  · exact ⟨lowUpper b,lowLower b⟩
  · exact ⟨highUpper b,highLower b⟩

theorem refute36831 :
    ¬ RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (36831 : Nat).testBit (5*u.val+v.val)) 9 :=
  highLower false

theorem exactEighteen (F : Fin 4 → Fin 5 → Bool)
    (h : ∀ u v, (u,v) ≠ ((1 : Fin 4),(4 : Fin 5)) →
      (u,v) ≠ ((2 : Fin 4),(2 : Fin 5)) → F u v = truth false false u v) :
    RepSizeAtMost F (if F 1 4 then 10 else 9) ∧
    ¬ RepSizeAtMost F (if F 1 4 then 9 else 8) := by
  have atA : ∀ b hi, truth b hi 1 4 = hi := by decide +kernel
  have atB : ∀ b hi, truth b hi 2 2 = b := by decide +kernel
  have hcells (b hi : Bool) (u : Fin 4) (v : Fin 5) :
      (u,v) ≠ ((1 : Fin 4),(4 : Fin 5)) →
      (u,v) ≠ ((2 : Fin 4),(2 : Fin 5)) → truth b hi u v = truth false false u v := by
    have hchk : ∀ (u : Fin 4) (v : Fin 5),
        (if (u,v) = ((1 : Fin 4),(4 : Fin 5)) ∨ (u,v) = ((2 : Fin 4),(2 : Fin 5)) then true
         else decide (truth b hi u v = truth false false u v)) = true := by
      cases b <;> cases hi <;> simp only [Fin.forall_fin_succ,Fin.forall_fin_zero] <;> decide +kernel
    intro h1 h2
    exact of_decide_eq_true (by simpa only [h1,h2,or_false,ite_false] using hchk u v)
  have heq : F = truth (F 2 2) (F 1 4) := by
    funext u v
    by_cases h1 : (u,v) = ((1 : Fin 4),(4 : Fin 5))
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h1
      exact (atA _ _).symm
    by_cases h2 : (u,v) = ((2 : Fin 4),(2 : Fin 5))
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h2
      exact (atB _ _).symm
    exact (h u v h1 h2).trans (hcells _ _ u v h1 h2).symm
  have hh := exactFour (F 2 2) (F 1 4)
  rw [←heq] at hh
  exact hh

end PEqualNP.Outside.L_meta_169588.Transfer18

theorem PEqualNP.Outside.L_meta_169588 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (36831 : ℕ).testBit (5 * u.val + v.val)) 9) :=
  PEqualNP.Outside.L_meta_169588.Transfer18.refute36831
