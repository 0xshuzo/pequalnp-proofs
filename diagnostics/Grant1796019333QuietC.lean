import PEqualNP.Defs

-- The evaluation preliminaries through val_ofFn_lt are from L_meta_3545 (Apache-2.0).
namespace PEqualNP.Outside.L_meta_17679.Local


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def W (gs : List Gate) (w : List Bool) : List Bool := gs.foldl step w

theorem wires_W (C : Circuit) (x : List Bool) : C.wires x = W C.gates x := rfl

theorem eval_W (C : Circuit) (x : List Bool) : C.eval x = (W C.gates x).getD C.output false := rfl

theorem circuitFun_W (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    circuitFun n C x = (W C.gates (List.ofFn x)).getD C.output false := rfl

theorem W_nil (w : List Bool) : W [] w = w := rfl

theorem W_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    W (g :: gs) w = W gs (step w g) := rfl

theorem W_single (g : Gate) (w : List Bool) : W [g] w = step w g := rfl

theorem W_append (a b : List Gate) (w : List Bool) : W (a ++ b) w = W b (W a w) := by
  simp [W, List.foldl_append]

theorem W_snoc (gs : List Gate) (g : Gate) (w : List Bool) : W (gs ++ [g]) w = step (W gs w) g := by
  rw [W_append]; rfl

theorem W_split (gs : List Gate) (w : List Bool) (j : ℕ) :
    W gs w = W (gs.drop j) (W (gs.take j) w) := by
  rw [← W_append, List.take_append_drop]

theorem step_len (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by
  simp [step]

theorem W_length (gs : List Gate) :
    ∀ w : List Bool, (W gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [W]
  | cons g gs ih =>
    intro w
    rw [W_cons, ih, step_len, List.length_cons]
    omega

theorem getD_app_lt (l l2 : List Bool) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i false = l.getD i false := by
  simp [List.getD, List.getElem?_append_left h]

theorem getD_app_len (l : List Bool) (v : Bool) : (l ++ [v]).getD l.length false = v := by
  simp [List.getD]

theorem getD_ge (l : List Bool) (i : ℕ) (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem step_lt (w : List Bool) (g : Gate) (i : ℕ) (h : i < w.length) :
    (step w g).getD i false = w.getD i false := getD_app_lt w _ i h

theorem step_last (w : List Bool) (g : Gate) (k : ℕ) (hk : k = w.length) :
    (step w g).getD k false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  subst hk; exact getD_app_len w _

theorem W_prefix (gs : List Gate) :
    ∀ (w : List Bool) (i : ℕ), i < w.length → (W gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    rw [W_cons, ih (step w g) i (by rw [step_len]; omega)]
    exact getD_app_lt w _ i hi

theorem W_ge (gs : List Gate) (w : List Bool) (i : ℕ) (h : w.length + gs.length ≤ i) :
    (W gs w).getD i false = false := getD_ge _ _ (by rw [W_length]; exact h)

theorem W_snoc_getD (gs : List Gate) (g : Gate) (w : List Bool) (t : ℕ) :
    (W (gs ++ [g]) w).getD t false =
      if t = w.length + gs.length then g.op.eval (g.inputs.map fun i => (W gs w).getD i false)
      else (W gs w).getD t false := by
  rw [W_snoc]
  by_cases ht : t = w.length + gs.length
  · rw [if_pos ht, step_last _ _ _ (by rw [W_length]; exact ht)]
  · rw [if_neg ht]
    by_cases hlt : t < w.length + gs.length
    · exact step_lt _ _ _ (by rw [W_length]; exact hlt)
    · rw [getD_ge _ _ (by rw [step_len, W_length]; omega), getD_ge _ _ (by rw [W_length]; omega)]

theorem W_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (W gs w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (W gs w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [W_cons]
    cases j with
    | zero =>
      have h1 : w.length < (step w g).length := by simp [step]
      rw [Nat.add_zero, W_prefix gs (step w g) w.length h1]
      simp only [List.getElem_cons_zero]
      rw [step_last w g w.length rfl]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [if_pos hi, W_prefix gs (step w g) i (by simp [step]; omega)]
        exact (step_lt w g i hi).symm
      · rw [if_neg hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (step w g) j hj'
      have hl : (step w g).length = w.length + 1 := step_len w g
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

theorem W_gate_pre (gs pre post : List Gate) (g : Gate) (w : List Bool)
    (h : gs = pre ++ g :: post) :
    (W gs w).getD (w.length + pre.length) false =
      g.op.eval (g.inputs.map fun i => (W pre w).getD i false) := by
  subst h
  rw [W_append, W_cons, W_prefix _ _ _ (by rw [step_len, W_length]; omega)]
  exact step_last _ _ _ (by rw [W_length])

theorem ofFn_getD {n : ℕ} (x : Fin n → Bool) (u : ℕ) (hu : u < n) :
    (List.ofFn x).getD u false = x ⟨u, hu⟩ := by
  simp [List.getD_eq_getElem?_getD, hu]

theorem ofFn_getD_ge {n : ℕ} (x : Fin n → Bool) (u : ℕ) (hu : n ≤ u) :
    (List.ofFn x).getD u false = false := getD_ge _ _ (by simpa using hu)

theorem split_gates (gs : List Gate) (j : ℕ) (hj : j < gs.length) :
    ∃ (pre post : List Gate), gs = pre ++ gs[j] :: post ∧ pre.length = j := by
  refine ⟨gs.take j, gs.drop (j + 1), ?_, by simp; omega⟩
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

theorem split2 (gs : List Gate) : ∀ (j : ℕ) (g : Gate), gs[j]? = some g →
    ∃ pre post, pre.length = j ∧ gs = pre ++ g :: post ∧ ∀ g2, gs.set j g2 = pre ++ g2 :: post := by
  induction gs with
  | nil => intro j g h; simp at h
  | cons a gs ih =>
    intro j g h
    cases j with
    | zero =>
      have ha : a = g := by simpa using h
      subst ha
      exact ⟨[], gs, rfl, rfl, fun g2 => rfl⟩
    | succ j =>
      have h2 : gs[j]? = some g := by simpa using h
      obtain ⟨pre, post, hl, e1, e2⟩ := ih j g h2
      refine ⟨a :: pre, post, by rw [List.length_cons, hl], ?_, fun g2 => ?_⟩
      · exact congrArg (List.cons a) e1
      · exact congrArg (List.cons a) (e2 g2)

theorem step_congr (P : List Bool) (g1 g2 : Gate)
    (h : g1.op.eval (g1.inputs.map fun i => P.getD i false)
      = g2.op.eval (g2.inputs.map fun i => P.getD i false)) :
    step P g1 = step P g2 := by
  show P ++ [_] = P ++ [_]
  rw [h]

theorem gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

theorem gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

theorem gateAt_ge {C : Circuit} {j : ℕ} (hj : C.gates.length ≤ j) :
    gateAt C j = ⟨GateOp.or, []⟩ := by
  simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]

theorem getElem?_gateAt {C : Circuit} {j : ℕ} {g : Gate} (h : C.gates[j]? = some g) :
    gateAt C j = g ∧ j < C.gates.length := by
  have hj : j < C.gates.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  refine ⟨?_, hj⟩
  rw [gateAt_eq hj]
  rw [List.getElem?_eq_getElem hj] at h
  exact Option.some.inj h

theorem eval_and_iff (l : List ℕ) (f : ℕ → Bool) :
    GateOp.and.eval (l.map f) = true ↔ ∀ i ∈ l, f i = true := by
  simp [GateOp.eval]

theorem eval_or_iff (l : List ℕ) (f : ℕ → Bool) :
    GateOp.or.eval (l.map f) = true ↔ ∃ i ∈ l, f i = true := by
  simp [GateOp.eval]

theorem eval_and2 (a b : Bool) : GateOp.and.eval [a, b] = (a && b) := by
  cases a <;> cases b <;> rfl

theorem eval_or2 (a b : Bool) : GateOp.or.eval [a, b] = (a || b) := by
  cases a <;> cases b <;> rfl

theorem eval_and1 (a : Bool) : GateOp.and.eval [a] = a := by cases a <;> rfl

theorem eval_or1 (a : Bool) : GateOp.or.eval [a] = a := by cases a <;> rfl


def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false

theorem eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

theorem circuitFun_val (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    circuitFun n C x = val C (List.ofFn x) C.output := rfl

theorem val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := W_prefix _ _ _ (by omega)

theorem val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := W_ge _ _ _ (by omega)

theorem val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact W_gate C.gates x j hj

theorem val_gate_rb {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) (hrb : ∀ i ∈ (gateAt C j).inputs, i < n + j) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => val C x i) := by
  rw [val_gate hx hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [if_pos (hrb i hi)]

theorem val_ofFn {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : Fin n) :
    val C (List.ofFn x) u.val = x u := by
  rw [val_input (n := n) (by simp) u.isLt]
  simp [List.getD_eq_getElem?_getD]

theorem val_ofFn_lt {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : ℕ) (hu : u < n) :
    val C (List.ofFn x) u = x ⟨u, hu⟩ := val_ofFn C x ⟨u, hu⟩

open PEqualNP.TopForm

theorem first_reader {n : Nat} (C : Circuit) (rb : ReadsBack n C) (z : Fin n)
    (X Y : Fin n → Bool) (off : ∀ v : Fin n, v ≠ z → X v = Y v)
    (zero : X z = false) (out : C.output ≠ z.val)
    (diff : circuitFun n C X ≠ circuitFun n C Y)
    (andOnly : ∀ j < C.gates.length, z.val ∈ (gateAt C j).inputs →
      (gateAt C j).op = GateOp.and) :
    ∃ j < C.gates.length, z.val ∈ (gateAt C j).inputs ∧
      ∀ i ∈ (gateAt C j).inputs, i ≠ z.val → val C (List.ofFn X) i = true := by
  classical
  let old := val C (List.ofFn X)
  let new := val C (List.ofFn Y)
  have ex : ∃ w : Nat, w ≠ z.val ∧ old w ≠ new w := ⟨C.output,out,diff⟩
  let w := Nat.find ex
  obtain ⟨wz,wc⟩ : w ≠ z.val ∧ old w ≠ new w := Nat.find_spec ex
  have earlier (i : Nat) (hi : i < w) (iz : i ≠ z.val) : old i = new i := by
    by_contra h
    exact Nat.find_min ex hi ⟨iz,h⟩
  have lo : n ≤ w := by
    by_contra! small
    apply wc
    change val C (List.ofFn X) w = val C (List.ofFn Y) w
    rw [val_ofFn_lt _ _ _ small,val_ofFn_lt _ _ _ small]
    exact off _ (fun e => wz (congrArg Fin.val e))
  have hi : w < n+C.gates.length := by
    by_contra! big
    apply wc
    change val C (List.ofFn X) w = val C (List.ofFn Y) w
    rw [val_ge (by simp) (n:=n) big,val_ge (by simp) (n:=n) big]
  let j := w-n
  have wj : n+j=w := by dsimp only [j]; omega
  have valid : j<C.gates.length := by omega
  have leval : old w = (gateAt C j).op.eval ((gateAt C j).inputs.map old) := by
    rw [←wj]
    exact val_gate_rb (by simp) valid (rb j valid)
  have reval : new w = (gateAt C j).op.eval ((gateAt C j).inputs.map new) := by
    rw [←wj]
    exact val_gate_rb (by simp) valid (rb j valid)
  have before (i) (e : i ∈ (gateAt C j).inputs) : i < w := wj ▸ rb j valid i e
  have reads : z.val ∈ (gateAt C j).inputs := by
    by_contra h
    apply wc
    rw [leval,reval]
    congr 1
    apply List.map_congr_left
    intro i e
    exact earlier i (before i e) (fun eq => h (eq ▸ e))
  have hop := andOnly j valid reads
  have z0 : old z.val = false := (val_ofFn C X z).trans zero
  have low : old w ≠ true := by
    intro yes
    rw [leval,hop,eval_and_iff] at yes
    have h := yes z.val reads
    rw [z0] at h
    contradiction
  have high : new w = true := by
    cases l : old w <;> cases r : new w <;> simp_all
  rw [reval,hop,eval_and_iff] at high
  refine ⟨j,valid,reads,?_⟩
  intro i e iz
  exact (earlier i (before i e) iz).trans (high i e)

end PEqualNP.Outside.L_meta_17679.Local

-- Wire bypass lemmas from the published L_meta_1485.
namespace PEqualNP.Outside.L_meta_17679.Local.Bypass

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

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
      · rw [if_pos hi, foldl_getD_lt gs (stepWire w g) i (by simp [stepWire]; omega)]
        simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [if_neg hi]; exact getD_ge w i (by omega)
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

lemma eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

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

def OpMono (R : Bool → Bool → Prop) : Prop :=
  ∀ (op : GateOp), (op = GateOp.and ∨ op = GateOp.or) → ∀ (l : List ℕ) (f g : ℕ → Bool),
    (∀ i ∈ l, R (f i) (g i)) → R (op.eval (l.map f)) (op.eval (l.map g))

lemma opMono_eq : OpMono Eq := by
  intro op _ l f g h
  rw [List.map_congr_left h]

lemma opMono_imp : OpMono (fun a b => a = true → b = true) := by
  intro op hop l f g h
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    intro h1 i hi; exact h i hi (h1 i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i, hi, h1⟩; exact ⟨i, hi, h i hi h1⟩

lemma val_or {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.or) :
    val C x (n + r) = true ↔ ∃ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases hlt : i < n + r
    · rw [if_pos hlt] at h; exact ⟨i, hi, hlt, h⟩
    · rw [if_neg hlt] at h; cases h
  · rintro ⟨i, hi, hlt, h⟩
    exact ⟨i, hi, by rw [if_pos hlt]; exact h⟩

lemma val_and {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.and) :
    val C x (n + r) = true ↔ ∀ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
  constructor
  · intro h i hi
    have h' := h i hi
    by_cases hlt : i < n + r
    · rw [if_pos hlt] at h'; exact ⟨hlt, h'⟩
    · rw [if_neg hlt] at h'; cases h'
  · intro h i hi
    rw [if_pos (h i hi).1]; exact (h i hi).2

lemma val_prefix {n : ℕ} {C D : Circuit} {x : List Bool} (hx : x.length = n) {m : ℕ}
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
      · rw [if_pos hi, if_pos hi]; exact ih i hi (by omega)
      · rw [if_neg hi, if_neg hi]

def aliasWire (w i u : ℕ) : ℕ := if u = w then i else if w < u then u - 1 else u

def aliasGate (w i : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (aliasWire w i)⟩

def bypass (n : ℕ) (C : Circuit) (r i : ℕ) : Circuit :=
  ⟨(List.range (C.gates.length - 1)).map (fun k =>
      if k < r then gateAt C k else aliasGate (n + r) i (gateAt C (k + 1))),
    aliasWire (n + r) i C.output⟩

lemma bypass_length (n : ℕ) (C : Circuit) (r i : ℕ) :
    (bypass n C r i).gates.length = C.gates.length - 1 := by simp [bypass]

lemma bypass_output (n : ℕ) (C : Circuit) (r i : ℕ) :
    (bypass n C r i).output = aliasWire (n + r) i C.output := rfl

lemma gateAt_bypass {n : ℕ} {C : Circuit} {r i k : ℕ} (hk : k < C.gates.length - 1) :
    gateAt (bypass n C r i) k =
      if k < r then gateAt C k else aliasGate (n + r) i (gateAt C (k + 1)) := by
  have hk' : k < (bypass n C r i).gates.length := by rw [bypass_length]; exact hk
  rw [gateAt_eq hk']
  simp [bypass]

lemma bypass_val_lt {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r i : ℕ}
    (hr : r < C.gates.length) : ∀ u, u < n + r → val (bypass n C r i) x u = val C x u := by
  apply val_prefix hx (by omega) (by rw [bypass_length]; omega)
  intro k hk
  rw [gateAt_bypass (by omega), if_pos hk]

lemma aliasWire_self (w i : ℕ) : aliasWire w i w = i := by simp [aliasWire]

lemma aliasWire_lt_self {w i u : ℕ} (hu : u < w) : aliasWire w i u = u := by
  unfold aliasWire; rw [if_neg (by omega), if_neg (by omega)]

lemma aliasWire_gt_self {w i u : ℕ} (hu : w < u) : aliasWire w i u = u - 1 := by
  unfold aliasWire; rw [if_neg (by omega), if_pos hu]

lemma bypass_rel {R : Bool → Bool → Prop} (hrefl : ∀ b, R b b) (hmono : OpMono R)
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
          gateAt_bypass (by omega), if_neg hkr]
        simp only [aliasGate, List.map_map]
        refine hmono _ (hAO _ hk1) _ _ _ ?_
        intro i' hi'
        simp only [Function.comp_apply]
        by_cases h1 : i' = n + r
        · subst h1
          rw [aliasWire_self, if_pos (by omega)]
          have hgi : (if i < n + k then val (bypass n C r i) x i else false) = val C x i := by
            rcases hi with hi | hi
            · rw [if_pos (by omega), bypass_val_lt hx hr i hi]
            · rw [if_neg (by omega), val_ge hx hi]
          rw [hgi]
          exact hR ⟨k + 1, hk1, hi'⟩
        · by_cases h2 : i' < n + r
          · rw [aliasWire_lt_self h2, if_pos (by omega), if_pos (by omega),
              bypass_val_lt hx hr i' h2]
            exact hrefl _
          · by_cases h3 : i' < n + (k + 1)
            · have key := ih i' h3 h1
              rw [aliasWire_gt_self (by omega)] at key
              rw [aliasWire_gt_self (by omega), if_pos h3, if_pos (by omega)]
              exact key
            · rw [aliasWire_gt_self (by omega), if_neg h3, if_neg (by omega)]
              exact hrefl _

lemma bypass_eval_rel {R : Bool → Bool → Prop} (hrefl : ∀ b, R b b) (hmono : OpMono R)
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

lemma bypass_eval_eq {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n)
    (hAO : ∀ k < C.gates.length,
      (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or)
    {r i : ℕ} (hr : r < C.gates.length) (hi : i < n + r ∨ n + C.gates.length ≤ i)
    (hR : val C x (n + r) = val C x i) :
    (bypass n C r i).eval x = C.eval x :=
  (bypass_eval_rel (R := Eq) (fun _ => rfl) opMono_eq hx hAO hr hi hR).symm

lemma bypass_eval_unread {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n)
    (hAO : ∀ k < C.gates.length,
      (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or)
    {r i : ℕ} (hr : r < C.gates.length) (hi : i < n + r ∨ n + C.gates.length ≤ i)
    (hout : C.output ≠ n + r)
    (hno : ∀ k < C.gates.length, n + r ∉ (gateAt C k).inputs) :
    (bypass n C r i).eval x = C.eval x := by
  rw [eval_eq_val, eval_eq_val, bypass_output]
  exact (bypass_rel (R := Eq) (fun _ => rfl) opMono_eq hx hAO hr hi
    (fun ⟨k, hk, hm⟩ => absurd hm (hno k hk)) _ hout).symm

lemma bypass_AO {n : ℕ} {C : Circuit} {r i : ℕ} (hr : r < C.gates.length)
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

lemma bypass_mem {n : ℕ} {C : Circuit} {r i : ℕ} :
    ∀ g ∈ (bypass n C r i).gates, ∃ g' ∈ C.gates, g.op = g'.op ∧
      g.inputs.length = g'.inputs.length := by
  intro g hg
  simp only [bypass, List.mem_map, List.mem_range] at hg
  obtain ⟨k, hk, rfl⟩ := hg
  split_ifs with h
  · exact ⟨gateAt C k, gateAt_mem (by omega), rfl, rfl⟩
  · exact ⟨gateAt C (k + 1), gateAt_mem (by omega), rfl, by simp [aliasGate]⟩

lemma aliasWire_lt {w i u m : ℕ} (hi : i < w) (hwm : w ≤ m) (hu : u < m + 1) :
    aliasWire w i u < m := by
  unfold aliasWire; split_ifs <;> omega

lemma bypass_readsBack {n : ℕ} {C : Circuit} {r i : ℕ} (hi : i < n + r)
    (hRB : ∀ k < C.gates.length, ∀ u ∈ (gateAt C k).inputs, u < n + k) :
    ∀ k < (bypass n C r i).gates.length,
      ∀ u ∈ (gateAt (bypass n C r i) k).inputs, u < n + k := by
  intro k hk u hu
  rw [bypass_length] at hk
  rw [gateAt_bypass hk] at hu
  split_ifs at hu with h
  · exact hRB k (by omega) u hu
  · simp only [aliasGate, List.mem_map] at hu
    obtain ⟨u', hu', rfl⟩ := hu
    have := hRB (k + 1) (by omega) u' hu'
    exact aliasWire_lt hi (by omega) (by omega)

lemma isAO2_bypass {n : ℕ} {D : Circuit} {r i : ℕ} (hD : PEqualNP.TopForm.IsAO2 n D)
    (hi : i < n + r) : PEqualNP.TopForm.IsAO2 n (bypass n D r i) := by
  refine ⟨?_, bypass_readsBack hi hD.2.1, ?_⟩
  · intro g hg
    obtain ⟨g', hg', hop, _⟩ := bypass_mem g hg
    rw [hop]; exact hD.1 g' hg'
  · intro g hg
    obtain ⟨g', hg', _, hl⟩ := bypass_mem g hg
    rw [hl]; exact hD.2.2 g' hg'

end PEqualNP.Outside.L_meta_17679.Local.Bypass

-- Slice compiler from the published L_meta_18145.
namespace PEqualNP.Outside.L_meta_17679.Local.Slice

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.ReadK

def scan {α : Type} (step : List α → Gate → α) (gs : List Gate) (w : List α) : List α :=
  gs.foldl (fun w g => w ++ [step w g]) w

lemma scan_cons {α : Type} (step : List α → Gate → α) (g : Gate) (gs : List Gate) (w : List α) :
    scan step (g :: gs) w = scan step gs (w ++ [step w g]) := rfl

lemma scan_append {α : Type} (step : List α → Gate → α) (gs hs : List Gate) (w : List α) :
    scan step (gs ++ hs) w = scan step hs (scan step gs w) := by
  simp [scan, List.foldl_append]

lemma scan_length {α : Type} (step : List α → Gate → α) (gs : List Gate) (w : List α) :
    (scan step gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [scan_cons, ih]
    simp
    omega

lemma scan_prefix {α : Type} (step : List α → Gate → α) (gs : List Gate) (w : List α)
    (d : α) (i : ℕ) (hi : i < w.length) :
    (scan step gs w).getD i d = w.getD i d := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [scan_cons, ih _ (by simp; omega)]
    exact List.getD_append _ _ _ _ hi

lemma scan_gate {α : Type} (step : List α → Gate → α) (gs : List Gate) (w : List α)
    (d : α) (j : ℕ) (hj : j < gs.length)
    (hstep : ∀ p p' : List α, (∀ i < w.length + j, p.getD i d = p'.getD i d) →
      step p gs[j] = step p' gs[j]) :
    (scan step gs w).getD (w.length + j) d = step (scan step gs w) gs[j] := by
  let pre := scan step (gs.take j) w
  have hp : pre.length = w.length + j := by
    simp [pre, scan_length, Nat.min_eq_left hj.le]
  have hs : scan step gs w = scan step (gs[j] :: gs.drop (j + 1)) pre := by
    have hsplit := List.take_append_drop j gs
    conv_lhs => rw [← hsplit, scan_append, List.drop_eq_getElem_cons hj]
  have hpre : ∀ i < w.length + j, (scan step gs w).getD i d = pre.getD i d := by
    intro i hi
    rw [hs]
    exact scan_prefix step (gs[j] :: gs.drop (j + 1)) pre d i (by omega)
  have hres : (scan step gs w).getD (w.length + j) d = step pre gs[j] := by
    rw [hs, scan_cons, scan_prefix step (gs.drop (j + 1)) (pre ++ [step pre gs[j]]) d (w.length + j) (by simp [hp])]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    have hsub : w.length + j - pre.length = 0 := by omega
    rw [hsub]
    simp only [List.getD_cons_zero]
  rw [hres]
  exact hstep pre (scan step gs w) (fun i hi => (hpre i hi).symm)

def boolStep (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

def linStep (w : List (Bool × Bool)) (g : Gate) : Bool × Bool :=
  let ins := g.inputs.map fun i => w.getD i (false, false)
  match g.op with
  | GateOp.or => (ins.any (·.1), ins.any (·.2))
  | GateOp.and => ins.foldl (fun (acc : Bool × Bool) p =>
        (acc.1 && p.1, (acc.1 && p.2) || (acc.2 && p.1))) (true, false)
  | _ => (false, false)

lemma wires_eq_scan (C : Circuit) (x : List Bool) :
    C.wires x = scan boolStep C.gates x := rfl

lemma linearParts_eq_scan (C : Circuit) (isLine : ℕ → Bool) (x : List Bool) :
    linearParts C isLine x =
      scan linStep C.gates ((x.zipIdx).map fun (b, i) => if isLine i then (false, b) else (b, false)) := rfl

lemma list_eq_two {l : List ℕ} (hl : l.length = 2) : l = [l.getD 0 0, l.getD 1 0] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp at hl ⊢

lemma gateAt_eq_getElem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] := by
  simp [gateAt, hj]

lemma ao2_gate_props {n : ℕ} {C : Circuit} (hAO2 : IsAO2 n C) {j : ℕ} (hj : j < C.gates.length) :
    ((gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or) ∧
    (gateAt C j).inputs = [opnd C j 0, opnd C j 1] ∧
    opnd C j 0 < n + j ∧ opnd C j 1 < n + j := by
  have hmem : C.gates[j] ∈ C.gates := List.getElem_mem hj
  have hop : (gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or := by
    rw [gateAt_eq_getElem hj]
    exact hAO2.1 C.gates[j] hmem
  have hlen : (gateAt C j).inputs.length = 2 := by
    rw [gateAt_eq_getElem hj]
    exact hAO2.2.2 C.gates[j] hmem
  have hin : (gateAt C j).inputs = [opnd C j 0, opnd C j 1] := by
    simpa [opnd] using list_eq_two hlen
  have hrb := hAO2.2.1 j hj
  have h0 : opnd C j 0 < n + j := hrb (opnd C j 0) (by rw [hin]; simp)
  have h1 : opnd C j 1 < n + j := hrb (opnd C j 1) (by rw [hin]; simp)
  exact ⟨hop, hin, h0, h1⟩

private abbrev W (n : ℕ) (gs : List Gate) (x : Fin n → Bool) : List Bool :=
  scan boolStep gs (List.ofFn x)

private theorem inputAt {n : ℕ} (gs : List Gate) (x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (W n gs x).getD i false = x ⟨i,hi⟩ := by
  rw [scan_prefix boolStep _ _ _ _ (by simpa using hi),List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_ofFn]

private theorem wireAtGate {n : ℕ} (C : Circuit) (h : IsAO2 n C) (j : ℕ)
    (hj : j < C.gates.length) (x : Fin n → Bool) :
    (W n C.gates x).getD (n+j) false = boolStep (W n C.gates x) C.gates[j] := by
  simpa only [List.length_ofFn] using
    (scan_gate boolStep C.gates (List.ofFn x) false j hj (fun r s he => by
      unfold boolStep
      congr 1
      apply List.map_congr_left
      intro i hi
      apply he
      have := h.2.1 j hj i (by rwa [gateAt_eq_getElem hj])
      simpa using this))

private def readOpt (w : List Bool) (ref : Option ℕ) : Bool :=
  (ref.map fun i => w.getD i false).getD false

private def validRef (lim : ℕ) (ref : Option ℕ) : Prop :=
  ∀ i, ref = some i → i < lim

private theorem optPrefix (w : List Bool) (v : Bool) (ref : Option ℕ) (ok : validRef w.length ref) :
    readOpt (w ++ [v]) ref = readOpt w ref := by
  cases ref with
  | none => rfl
  | some i => exact List.getD_append _ _ _ _ (ok i rfl)

private inductive Action where
  | reuse (ref : Option ℕ)
  | add (g : Gate)

private def Action.ref (lim : ℕ) : Action → Option ℕ
  | .reuse r => r
  | .add _ => some lim

private def Action.newGates : Action → List Gate
  | .reuse _ => []
  | .add g => [g]

private def Action.eval (w : List Bool) : Action → Bool
  | .reuse r => readOpt w r
  | .add g => boolStep w g

private def Action.Well (limit : ℕ) : Action → Prop
  | .reuse r => validRef limit r
  | .add g => (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2 ∧
      ∀ i ∈ g.inputs, i < limit

private theorem newGatesSmall (act : Action) : act.newGates.length ≤ 1 := by cases act <;> simp [Action.newGates]

private def pick (op : GateOp) (a b : Option ℕ) : Action :=
  match a, b with
  | some i, some j => .add ⟨op,[i,j]⟩
  | none, v | v, none => .reuse (if op.eval [false,true] then v else none)

private theorem pickSound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (a b : Option ℕ) (w : List Bool) : (pick op a b).eval w =
      op.eval [readOpt w a,readOpt w b] := by
  rcases hop with rfl | rfl <;> cases a <;> cases b <;>
    simp [pick,Action.eval,readOpt,GateOp.eval,boolStep]

private theorem pickWell (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (a b : Option ℕ) (lim : ℕ) (va : validRef lim a) (vb : validRef lim b) :
    (pick op a b).Well lim := by
  rcases hop with rfl | rfl <;> cases a <;> cases b <;>
    simp_all [pick,Action.Well,validRef,GateOp.eval]

private theorem actionApply {n : ℕ} (gs : List Gate) (legal : IsAO2 n (⟨gs,0⟩ : Circuit))
    (act : Action) (well : act.Well (n+gs.length)) :
    IsAO2 n (⟨gs++act.newGates,0⟩ : Circuit) := by
  cases act with
  | reuse r => simpa [Action.newGates] using legal
  | add g =>
    obtain ⟨hop,hlen,back⟩ := well
    refine ⟨?_,?_,?_⟩
    · intro g' hm
      rcases List.mem_append.mp hm with h | h
      · exact legal.1 _ h
      · obtain rfl := List.mem_singleton.mp h
        exact hop
    · intro j hj i hi
      change j < (gs ++ [g]).length at hj
      simp only [List.length_append,List.length_singleton] at hj
      by_cases hlt : j < gs.length
      · have he : gateAt ⟨gs++[g],0⟩ j = gateAt ⟨gs,0⟩ j := by
          rw [gateAt,gateAt,List.getD_append _ _ _ _ hlt]
        exact legal.2.1 j hlt i (he ▸ hi)
      · have heq : j = gs.length := by omega
        subst j
        have he : gateAt ⟨gs++[g],0⟩ gs.length = g := by
          rw [gateAt,List.getD_append_right _ _ _ _ (by simp),Nat.sub_self,List.getD_cons_zero]
        exact back i (he ▸ hi)
    · intro g' hm
      rcases List.mem_append.mp hm with h | h
      · exact legal.2.2 _ h
      · obtain rfl := List.mem_singleton.mp h
        exact hlen

private theorem oldSource (act : Action) (w : List Bool) (ref : Option ℕ)
    (vr : validRef w.length ref) :
    readOpt (scan boolStep act.newGates w) ref = readOpt w ref := by
  cases act with
  | reuse r => rfl
  | add g => exact optPrefix w _ ref vr

private theorem resultSource (act : Action) (w : List Bool) (ok : act.Well w.length) :
    readOpt (scan boolStep act.newGates w) (act.ref w.length) = act.eval w := by
  cases act with
  | reuse r => rfl
  | add g =>
    change (w ++ [boolStep w g]).getD w.length false = boolStep w g
    rw [List.getD_append_right _ _ _ _ (Nat.le_refl _),Nat.sub_self,List.getD_cons_zero]

private theorem refAvailable (act : Action) (lim : ℕ) (hw : act.Well lim) :
    validRef (lim+act.newGates.length) (act.ref lim) := by
  cases act with
  | reuse r => simpa [Action.ref,Action.newGates,Action.Well] using hw
  | add g => simp [Action.ref,Action.newGates,validRef]

private theorem validEnlarge (ref : Option ℕ) {a b : ℕ} (h : a ≤ b) (vr : validRef a ref) : validRef b ref :=
  fun i hi => Nat.lt_of_lt_of_le (vr i hi) h

private abbrev fixed {n : ℕ} (x : Fin n → Bool) (p : Fin n) := Function.update x p false

private structure Prefix (n : ℕ) (C : Circuit) (p : Fin n) (S : Finset ℕ) (j : ℕ) where
  gs : List Gate
  f : ℕ → Option ℕ
  legal : IsAO2 n (⟨gs,0⟩ : Circuit)
  cost : gs.length + (S.filter (· < j)).card ≤ j
  valids : ∀ i < n+j, validRef (n+gs.length) (f i)
  sound : ∀ i < n+j, ∀ x : Fin n → Bool,
    readOpt (W n gs x) (f i) = (W n C.gates (fixed x p)).getD i false

private theorem countFilterStep (S : Finset ℕ) (j : ℕ) :
    (S.filter (· < j+1)).card = (S.filter (· < j)).card + if j ∈ S then 1 else 0 := by
  by_cases hm : j ∈ S
  · have e : S.filter (· < j+1) = insert j (S.filter (· < j)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨hi,hl⟩
        by_cases e : i = j
        · exact Or.inl e
        · exact Or.inr ⟨hi,by omega⟩
      · rintro (rfl | ⟨hi,hl⟩)
        · exact ⟨hm,by omega⟩
        · exact ⟨hi,by omega⟩
    rw [e,Finset.card_insert_of_notMem (by simp),ite_eq_left hm]
  · have e : S.filter (· < j+1) = S.filter (· < j) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi,hl⟩
        exact ⟨hi,by have hn : i ≠ j := fun eq => hm (eq ▸ hi); omega⟩
      · rintro ⟨hi,hl⟩; exact ⟨hi,by omega⟩
    rw [e,ite_eq_right hm,Nat.add_zero]

private def Prefix.step {n : ℕ} {C : Circuit} {p : Fin n} {S : Finset ℕ} {j : ℕ}
    (P : Prefix n C p S j) (act : Action) (hw : act.Well (n+P.gs.length))
    (hshort : act.newGates.length + (if j ∈ S then 1 else 0) ≤ 1)
    (ok : ∀ x : Fin n → Bool, act.eval (W n P.gs x) =
      (W n C.gates (fixed x p)).getD (n+j) false) : Prefix n C p S (j+1) := by
  let new := P.gs ++ act.newGates
  let ff (i : ℕ) := if i = n+j then act.ref (n+P.gs.length) else P.f i
  refine ⟨new,ff,actionApply P.gs P.legal act hw,?_,?_,?_⟩
  · have hc := P.cost
    rw [countFilterStep]
    simp only [new,List.length_append]
    omega
  · intro i hi
    by_cases he : i = n+j
    · simpa [ff,new,he,Nat.add_assoc] using refAvailable act (n+P.gs.length) hw
    · change validRef _ (if i = n+j then _ else P.f i)
      rw [ite_eq_right he]
      exact validEnlarge _ (by simp [new]) (P.valids _ (by omega))
  · intro i hi x
    have len : (W n P.gs x).length = n+P.gs.length := by rw [scan_length,List.length_ofFn]
    rw [show W n new x = scan boolStep act.newGates (W n P.gs x) by exact scan_append boolStep _ _ _]
    by_cases he : i = n+j
    · subst i
      simp only [ff,ite_true]
      rw [← len,resultSource _ _ (by rw [len]; exact hw)]
      exact ok x
    · simp only [ff,he,ite_false]
      rw [oldSource _ _ _ (by rw [len]; exact P.valids _ (by omega))]
      exact P.sound _ (by omega) x

private theorem build {n : ℕ} {C : Circuit} (p : Fin n) (S : Finset ℕ)
    (hC : IsAO2 n C)
    (aliases : ∀ j ∈ S, ∃ i < n+j, ∀ x : Fin n → Bool,
      (W n C.gates (fixed x p)).getD (n+j) false = (W n C.gates (fixed x p)).getD i false)
    (j : ℕ) (bound : j ≤ C.gates.length) : Nonempty (Prefix n C p S j) := by
  induction j with
  | zero =>
    refine ⟨⟨[],fun i => if i = p.val then none else some i,by simp [IsAO2,PEqualNP.EdgeOwnership.AndOrOnly,ReadsBack],by simp,?_,?_⟩⟩
    · intro i hi
      by_cases he : i = p.val
      · simp [he,validRef]
      · simpa [he,validRef] using hi
    · intro i hi x
      have hi' : i < n := by simpa using hi
      rw [inputAt C.gates _ i hi']
      by_cases he : i = p.val
      · have hp : (⟨i,hi'⟩ : Fin n) = p := Fin.ext he
        simp [he,readOpt,fixed]
      · have hp : (⟨i,hi'⟩ : Fin n) ≠ p := fun h => he (congrArg Fin.val h)
        simp only [he,ite_false,readOpt,Option.map_some,Option.getD_some]
        rw [inputAt [] x i hi']
        simp [fixed,Function.update_of_ne hp]
  | succ j ih =>
    obtain ⟨P⟩ := ih (by omega)
    have hj : j < C.gates.length := by omega
    by_cases hm : j ∈ S
    · obtain ⟨i,hi,he⟩ := aliases j hm
      refine ⟨P.step (.reuse (P.f i)) (P.valids i hi) (by simp [Action.newGates,hm]) (fun x => ?_)⟩
      exact (P.sound i hi x).trans (he x).symm
    · obtain ⟨hop,hin,ha,hb⟩ := ao2_gate_props hC hj
      let g := gateAt C j
      let a := opnd C j 0
      let b := opnd C j 1
      let act := pick g.op (P.f a) (P.f b)
      refine ⟨P.step act (pickWell _ hop _ _ _ (P.valids a ha) (P.valids b hb)) ?_ (fun x => ?_)⟩
      · simpa [hm] using newGatesSmall act
      · rw [wireAtGate C hC j hj,← gateAt_eq_getElem hj]
        rw [pickSound g.op hop, P.sound a ha, P.sound b hb]
        change g.op.eval [_ , _] = boolStep _ g
        rw [boolStep,show g.inputs = [a,b] from hin]
        rfl



theorem compile : (∀ (x1 : ℕ) (x2 : PEqualNP.CircuitLowerBounds.Circuit) (x3 : Fin x1) (x4 : Finset ℕ),   PEqualNP.TopForm.IsAO2 x1 x2 →     (∀ x6 ∈ x4,         x6 < x2.size ∧           ∃ x8 < x1 + x6,             ∀ (x9 : Fin x1 → Bool),               have x10 : List Bool := x2.wires (List.ofFn (Function.update x9 x3 Bool.false));               x10.getD (x1 + x6) Bool.false = x10.getD x8 Bool.false) →       (∃ (x7 : Fin x1 → Bool) (x8 : Fin x1 → Bool), x2.eval (List.ofFn (Function.update x7 x3 Bool.false)) ≠ x2.eval (List.ofFn (Function.update x8 x3 Bool.false))) → ∃ (x8 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsAO2 x1 x8 ∧ x8.size + x4.card ≤ x2.size ∧ ∀ (x9 : Fin x1 → Bool), x8.eval (List.ofFn x9) = x2.eval (List.ofFn (Function.update x9 x3 Bool.false))) := by
  open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_17679.Local.Slice in
  intro n C p S hC hAlias nconst
  obtain ⟨P⟩ := build p S hC (fun j hj => (hAlias j hj).2) C.gates.length (Nat.le_refl _)
  have within : C.output < n + C.gates.length := by
    by_contra! h
    obtain ⟨x,y,hn⟩ := nconst
    have zero (z : Fin n → Bool) : C.eval (List.ofFn (fixed z p)) = false := by
      change (W n C.gates (fixed z p)).getD C.output false = false
      apply List.getD_eq_default
      rwa [scan_length,List.length_ofFn]
    exact hn ((zero x).trans (zero y).symm)
  cases he : P.f C.output with
  | none =>
    obtain ⟨x,y,hn⟩ := nconst
    have zero (z : Fin n → Bool) : C.eval (List.ofFn (fixed z p)) = false := by
      have hz := P.sound C.output within z
      rw [he] at hz
      exact hz.symm
    exact False.elim (hn ((zero x).trans (zero y).symm))
  | some o =>
    have hsize := P.cost
    have hs : S.filter (· < C.gates.length) = S := Finset.filter_true_of_mem (fun _ hi => (hAlias _ hi).1)
    rw [hs] at hsize
    refine ⟨⟨P.gs,o⟩,P.legal,hsize,?_⟩
    intro x
    change (W n P.gs x).getD o false = (W n C.gates (fixed x p)).getD C.output false
    simpa only [he,readOpt,Option.map_some,Option.getD_some] using P.sound C.output within x

end PEqualNP.Outside.L_meta_17679.Local.Slice

namespace PEqualNP.Outside.L_meta_17679.Local.Reader

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.TopForm

variable {n : Nat} {C : Circuit}

private abbrev V (C : Circuit) (x : Fin n → Bool) (w : Nat) :=
  (C.wires (List.ofFn x)).getD w false

private theorem vin (x : Fin n → Bool) (p : Fin n) : V C x p.val = x p := by
  change Bypass.val C (List.ofFn x) p.val = x p
  rw [Bypass.val_input (List.length_ofFn) p.isLt, List.getD_eq_getElem _ _ (by simpa using p.isLt)]
  simp

private theorem vgate (hao : IsAO2 n C) (j : Nat) (hj : j < C.gates.length)
    (x : Fin n → Bool) :
    V C x (n+j) = (gateAt C j).op.eval
      [V C x (opnd C j 0), V C x (opnd C j 1)] := by
  obtain ⟨_, hin, ha, hb⟩ := Slice.ao2_gate_props hao hj
  change Bypass.val C _ _ = _
  rw [Bypass.val_gate (List.length_ofFn) hj, hin]
  simp only [List.map_cons, List.map_nil, if_pos ha, if_pos hb]
  rfl

private theorem inputs_pair (hao : IsAO2 n C) {j w : Nat} (hj : j < C.gates.length)
    (hw : w ∈ (gateAt C j).inputs) :
    ∃ t < n+j, (opnd C j 0 = w ∧ opnd C j 1 = t) ∨
      (opnd C j 0 = t ∧ opnd C j 1 = w) := by
  obtain ⟨_, hi, ha, hb⟩ := Slice.ao2_gate_props hao hj
  rw [hi] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with h | h
  · exact ⟨_,hb,Or.inl ⟨h.symm,rfl⟩⟩
  · exact ⟨_,ha,Or.inr ⟨rfl,h.symm⟩⟩


open Finset
private def Zero (C : Circuit) (p : Fin n) (w : Nat) : Prop :=
  ∀ x : Fin n → Bool, x p = false → V C x w = false

private theorem inputZero (p : Fin n) : Zero C p p.val := by
  intro x hx
  simpa only [vin] using hx

private theorem zeroAnd (hao : IsAO2 n C) {p : Fin n} {j w : Nat}
    (hj : j < C.gates.length) (hand : (gateAt C j).op = .and)
    (hw : w ∈ (gateAt C j).inputs) (hz : Zero C p w) : Zero C p (n+j) := by
  obtain ⟨t,_,h | h⟩ := inputs_pair hao hj hw <;> intro x hx <;>
    rw [vgate hao j hj x, hand, h.1, h.2, hz x hx] <;> simp [GateOp.eval]

private theorem aliasOfZeroRead (hao : IsAO2 n C) {p : Fin n} {j w : Nat}
    (hj : j < C.gates.length) (hw : w ∈ (gateAt C j).inputs) (hz : Zero C p w) :
    ∃ i < n+j, ∀ (x : Fin n → Bool), x p = false → V C x (n+j) = V C x i := by
  rcases (Slice.ao2_gate_props hao hj).1 with hand | hor
  · exact ⟨p.val,by have := p.isLt; omega,fun x hx => (zeroAnd hao hj hand hw hz x hx).trans
      (by rw [vin,hx])⟩
  · obtain ⟨t,ht,h | h⟩ := inputs_pair hao hj hw <;> refine ⟨t,ht,?_⟩ <;> intro x hx <;>
      rw [vgate hao j hj x, hor, h.1, h.2, hz x hx] <;> simp [GateOp.eval]

def incidence {n m} (E : Finset (Fin n × Fin m)) (x : Fin (n+m) → Bool) :=
  decide (∃ e∈E,x (Fin.castAdd m e.1)=true ∧ x (Fin.natAdd n e.2)=true)
def marks (gs : List Gate) (p : Nat) : Finset Nat :=
  (range gs.length).filter (fun j => p∈(gs.getD j ⟨.or,[]⟩).inputs)
theorem count_marks (gs : List Gate) (p : Nat) :
    (gs.filter (fun g => decide (p∈g.inputs))).length=(marks gs p).card := by
  classical
  induction gs using List.reverseRecOn with
  | nil => simp [marks]
  | append_singleton gs g ih =>
    let a : Gate := ⟨.or,[]⟩
    have old : ((range gs.length).filter fun j => p∈((gs++[g]).getD j a).inputs)=marks gs p := by
      apply filter_congr
      intro i hi
      rw [List.getD_append _ _ _ _ (mem_range.mp hi)]
    have last : (gs++[g]).getD gs.length a=g := by simp
    have fresh : gs.length ∉ marks gs p := by
      intro h; exact (Nat.lt_irrefl _) (mem_range.mp (mem_filter.mp h).1)
    unfold marks
    simp only [List.length_append,List.length_singleton,Finset.range_add_one,List.filter_append]
    change _ = ((insert gs.length (range gs.length)).filter (fun j => p∈((gs++[g]).getD j a).inputs)).card
    rw [filter_insert]
    by_cases h : p∈g.inputs <;> simp [last,h,old,fresh,ih]
def reduced {n m} (E : Finset (Fin n × Fin m)) (v : Fin (n+m)) :=
  E.filter (fun e => ¬(Fin.castAdd m e.1=v ∨ Fin.natAdd n e.2=v))
theorem delete_val {n m} (E : Finset (Fin n × Fin m)) (p : Fin (n+m)) (x : Fin (n+m) → Bool) :
    incidence E (Function.update x p false)=incidence (reduced E p) x := by
  apply Bool.eq_iff_iff.mpr
  simp only [incidence,decide_eq_true_eq]
  constructor
  · rintro ⟨e,he,ha,hb⟩
    have la : Fin.castAdd m e.1 ≠ p := by intro eq; rw [eq,Function.update_self] at ha; contradiction
    have lb : Fin.natAdd n e.2 ≠ p := by intro eq; rw [eq,Function.update_self] at hb; contradiction
    exact ⟨e,mem_filter.mpr ⟨he,fun h => h.elim la lb⟩,by simpa [Function.update_of_ne la] using ha,
      by simpa [Function.update_of_ne lb] using hb⟩
  · rintro ⟨e,he,ha,hb⟩
    obtain ⟨mem,no⟩ := mem_filter.mp he
    exact ⟨e,mem,by rwa [Function.update_of_ne (fun h => no (Or.inl h))],
      by rwa [Function.update_of_ne (fun h => no (Or.inr h))]⟩
theorem paid_direct {n m} (E : Finset (Fin n × Fin m)) (p : Fin (n+m))
    (C : Circuit) (ao : IsAO2 (n+m) C) (spec : circuitFun (n+m) C=incidence E)
    (ne : (reduced E p).Nonempty) :
    ∃ D : Circuit, IsAO2 (n+m) D ∧ circuitFun (n+m) D=incidence (reduced E p) ∧
      D.size+(C.gates.filter (fun g => decide (p.val∈g.inputs))).length≤C.size := by
  classical
  let R := marks C.gates p.val
  have aliases (g : Nat) (hg : g∈R) : g<C.size ∧ ∃ i<n+m+g,
      ∀ x, V C (Function.update x p false) ((n+m)+g) = V C (Function.update x p false) i := by
    obtain ⟨inside,read⟩ := mem_filter.mp hg
    have lt := mem_range.mp inside
    obtain ⟨i,hi,he⟩ := aliasOfZeroRead ao lt read (inputZero p)
    exact ⟨lt,i,hi,fun x => he _ (by simp)⟩
  have val (x : Fin (n+m) → Bool) : C.eval (List.ofFn (Function.update x p false)) = incidence (reduced E p) x :=
    (congrFun spec _).trans (delete_val E p x)
  have nc : ∃ x y : Fin (n+m) → Bool, C.eval (List.ofFn (Function.update x p false)) ≠
      C.eval (List.ofFn (Function.update y p false)) := by
    refine ⟨fun _ => true,fun _ => false,?_⟩
    rw [val,val]
    have lit : incidence (reduced E p) (fun _ => true)=true := by
      obtain ⟨e,he⟩ := ne; exact decide_eq_true ⟨e,he,rfl,rfl⟩
    rw [lit]; simp [incidence]
  obtain ⟨D,da,ds,ev⟩ := Slice.compile (n+m) C p R ao aliases nc
  exact ⟨D,da,funext (fun x => (ev x).trans (val x)),by rw [count_marks]; exact ds⟩
theorem and_branch {n m} (E : Finset (Fin n × Fin m)) (p : Fin (n+m))
    (C : Circuit) (ao : IsAO2 (n+m) C) (spec : circuitFun (n+m) C=incidence E)
    (least : ∀ D, IsAO2 (n+m) D → circuitFun (n+m) D=incidence E → C.size≤D.size)
    (ne : (reduced E p).Nonempty)
    (hand : ∃ j<C.gates.length, (gateAt C j).op=.and ∧ p.val∈(gateAt C j).inputs) :
    ∃ D : Circuit, Monotone2 D ∧ circuitFun (n+m) D=incidence (reduced E p) ∧ D.size+2≤C.size := by
  classical
  obtain ⟨j,hj,aj,rj⟩ := hand
  have z := zeroAnd ao hj aj rj (inputZero p)
  have val (x : Fin (n+m) → Bool) : C.eval (List.ofFn (Function.update x p false)) = incidence (reduced E p) x :=
    (congrFun spec _).trans (delete_val E p x)
  have lit : incidence (reduced E p) (fun _ => true)=true := by
    obtain ⟨e,he⟩ := ne; exact decide_eq_true ⟨e,he,rfl,rfl⟩
  have nc : ∃ x y : Fin (n+m) → Bool, C.eval (List.ofFn (Function.update x p false)) ≠
      C.eval (List.ofFn (Function.update y p false)) := by
    refine ⟨fun _ => true,fun _ => false,?_⟩; rw [val,val,lit]; simp [incidence]
  have out : C.output≠n+m+j := by
    intro eq
    have zz := z (Function.update (fun _ => true) p false) (by simp)
    have hh := (val (fun _ => true)).trans lit
    change V C (Function.update (fun _ => true) p false) C.output = true at hh
    rw [eq,zz] at hh; contradiction
  have alive : ∃ k<C.gates.length, n+m+j∈(gateAt C k).inputs := by
    by_contra! h
    let D := Bypass.bypass (n+m) C j p.val
    have hp : p.val<n+m+j := by have := p.isLt; omega
    have eq : circuitFun (n+m) D = circuitFun (n+m) C := by
      funext x; exact Bypass.bypass_eval_unread List.length_ofFn
        (fun i hi => (Slice.ao2_gate_props ao hi).1) hj (Or.inl hp) out h
    have hle := least D (Bypass.isAO2_bypass ao hp) (eq.trans spec)
    change C.gates.length ≤ (Bypass.bypass (n+m) C j p.val).gates.length at hle
    rw [Bypass.bypass_length] at hle; omega
  obtain ⟨k,hk,rk⟩ := alive
  have before := ao.2.1 k hk _ rk
  have jk : j≠k := by omega
  let S : Finset Nat := {j,k}
  have aliasesHere (g : Nat) (hg : g∈S) : g<C.size ∧ ∃ i<n+m+g,
      ∀ x, V C (Function.update x p false) ((n+m)+g) = V C (Function.update x p false) i := by
    rcases mem_insert.mp hg with rfl|hh
    · obtain ⟨i,hi,he⟩ := aliasOfZeroRead ao hj rj (inputZero p)
      exact ⟨hj,i,hi,fun x => he _ (by simp)⟩
    · obtain rfl := mem_singleton.mp hh
      obtain ⟨i,hi,he⟩ := aliasOfZeroRead ao hk rk z
      exact ⟨hk,i,hi,fun x => he _ (by simp)⟩
  obtain ⟨D,da,ds,ev⟩ := Slice.compile (n+m) C p S ao aliasesHere nc
  have cc : S.card=2 := by simp [S,jk]
  rw [cc] at ds
  exact ⟨D,fun g hg => ⟨da.1 g hg,(da.2.2 g hg).le⟩,funext (fun x => (ev x).trans (val x)),ds⟩

theorem high_branch : (∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (D : PEqualNP.CircuitLowerBounds.Circuit) (v : Fin (x1 + x2)), let x5 : Fin (x1 + x2) → Fin x1 × Fin x2 → Prop := fun (x5 : Fin (x1 + x2)) (x6 : Fin x1 × Fin x2) => Fin.castAdd x2 x6.1 = x5 ∨ Fin.natAdd x1 x6.2 = x5; have x6 : Finset (Fin x1 × Fin x2) → (Fin (x1 + x2) → Bool) → Bool := fun (x6 : Finset (Fin x1 × Fin x2)) (x7 : Fin (x1 + x2) → Bool) => Decidable.decide (∃ x8 ∈ x6, x7 (Fin.castAdd x2 x8.1) = Bool.true ∧ x7 (Fin.natAdd x1 x8.2) = Bool.true); PEqualNP.TopForm.IsAO2 (x1 + x2) D → PEqualNP.MetaComplexity.circuitFun (x1 + x2) D = x6 x3 → (∀ E : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.TopForm.IsAO2 (x1 + x2) E → PEqualNP.MetaComplexity.circuitFun (x1 + x2) E = x6 x3 → D.size ≤ E.size) → (Finset.filter (x5 v) x3).card = (1 : ℕ) → {x13 ∈ x3 | ¬x5 v x13}.Nonempty → (2 : ℕ) ≤ (D.gates.filter (fun g => decide (v.val ∈ g.inputs))).length → ∃ (x15 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x15 ∧ PEqualNP.MetaComplexity.circuitFun (x1 + x2) x15 = x6 ({x16 ∈ x3 | ¬x5 v x16}) ∧ x15.size + (2 : ℕ) ≤ D.size) := by
  intro n m E C p
  dsimp only
  intro ao spec least leaf ne multi
  obtain ⟨D,da,ds,price⟩ := paid_direct E p C ao spec ne
  exact ⟨D,fun g hg => ⟨da.1 g hg,(da.2.2 g hg).le⟩,ds,by omega⟩
end PEqualNP.Outside.L_meta_17679.Local.Reader

namespace PEqualNP.Outside.L_meta_17679
open PEqualNP.MetaComplexity.NestedCover
open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

def Good (base : ℕ) (gs : List Gate) := ∀ j (hj : j<gs.length),
  (gs[j].op = .and ∨ gs[j].op = .or) ∧ gs[j].inputs.length = 2 ∧ ∀ i ∈ gs[j].inputs, i < base+j
theorem good_iff (n) (C : Circuit) : Good n C.gates ↔ IsAO2 n C := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro g hg; obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg; exact (h j hj).1
    · intro j hj k hk
      have eq : gateAt C j = C.gates[j] := by simp [gateAt,List.getD,hj]
      exact (h j hj).2.2 k (eq ▸ hk)
    · intro g hg; obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg; exact (h j hj).2.1
  · rintro ⟨hm,hb,ha⟩ j hj
    have eq : gateAt C j = C.gates[j] := by simp [gateAt,List.getD,hj]
    exact ⟨hm _ (List.getElem_mem hj),ha _ (List.getElem_mem hj),fun k hk => hb j hj k (eq ▸ hk)⟩


theorem relabel_ok {n m} (π : Fin n → Fin m) (C : Circuit) (ok : IsAO2 n C) :
    IsAO2 m (relabel n m π C) := by
  apply (good_iff ..).mp
  intro j hj
  have hj' : j<C.gates.length := by simpa [relabel] using hj
  obtain ⟨ho,hl,hi⟩ := (good_iff n C).mpr ok j hj'
  simp only [relabel,List.getElem_map,relGate,List.length_map]
  refine ⟨ho,hl,?_⟩
  intro x hx
  obtain ⟨i,hh,rfl⟩ := List.mem_map.mp hx
  have h := hi i hh
  unfold wmap
  split
  next hj => have := (π ⟨i,hj⟩).isLt; omega
  next => omega
theorem relabel_mono {n m} (π : Fin n → Fin m) (C : Circuit) (ok : Monotone2 C) :
    Monotone2 (relabel n m π C) := by
  intro g hg
  obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp hg
  exact ⟨(ok g0 hg0).1,by simpa [relGate] using (ok g0 hg0).2⟩
theorem eval_rel {n m} (π : Fin n → Fin m) (C : Circuit) (x : Fin m → Bool) :
    circuitFun m (relabel n m π C) x = circuitFun n C (x ∘ π) :=
  (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
@[simp] theorem rel_size {n m} (π : Fin n → Fin m) (C : Circuit) :
    (relabel n m π C).size = C.size := by simp [relabel,Circuit.size]
abbrev Graph (n m : ℕ) := Finset (Fin n × Fin m)
abbrev inc {n m} (u : Fin (n+m)) (e : Fin n × Fin m) :=
  Fin.castAdd m e.1 = u ∨ Fin.natAdd n e.2 = u
def flags {n m} (E : Graph n m) (x : Fin (n+m) → Bool) :=
  decide (∃ e ∈ E, x (Fin.castAdd m e.1) = true ∧ x (Fin.natAdd n e.2) = true)
abbrev lin {n m} (E : Graph n m) := ∀ (a b : Fin n) (i j : Fin m), a≠b → i≠j →
  ¬ ((a,i)∈E ∧ (a,j)∈E ∧ (b,i)∈E ∧ (b,j)∈E)
abbrev star {n m} (E : Graph n m) (u : Fin (n+m)) := E.filter (inc u)
abbrev off {n m} (E : Graph n m) (u : Fin (n+m)) := E.filter (fun e => ¬inc u e)
abbrev leaf {n m} (E : Graph n m) := ∃ u, (star E u).card=1
abbrev high {n m} (E : Graph n m) := ∀ u v, u≠v → (star E u).card=1 →
  (∃ e∈E, inc u e ∧ inc v e) → 3≤(star E v).card
abbrev remnant {n m} (E : Graph n m) := ∀ u, (off E u).Nonempty
abbrev paid {n m} (E : Graph n m) (C : Circuit) := ∃ u, (star E u).Nonempty ∧
  ∃ D : Circuit, Monotone2 D ∧ circuitFun (n+m) D = flags (off E u) ∧
    D.size + (star E u).card + 1 ≤ C.size
def bump {n m} (e : Fin n × Fin m) : Fin (n+1) × Fin m := (e.1.succ,e.2)
def pad {n m} (E : Graph n m) : Graph (n+1) m := E.image bump
theorem bump_inj {n m} : Function.Injective (bump (n:=n) (m:=m)) := by
  intro a b h
  exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst h)) (congrArg (fun z : Fin (n+1) × Fin m => z.2) h)
theorem pad_card {n m} (E : Graph n m) : (pad E).card=E.card :=
  Finset.card_image_of_injective _ bump_inj
def put {n m : Nat} (u : Fin (n+m)) : Fin ((n+1)+m) := ⟨u.val+1,by omega⟩
theorem put_inj {n m} : Function.Injective (put (n:=n) (m:=m)) := by
  intro a b h; apply Fin.ext; have eq := congrArg Fin.val h
  change a.val+1=b.val+1 at eq; omega
@[simp] theorem put_left {n m} (a : Fin n) : put (Fin.castAdd m a) = Fin.castAdd m a.succ := by
  apply Fin.ext; rfl
@[simp] theorem put_right {n m} (i : Fin m) : put (Fin.natAdd n i) = Fin.natAdd (n+1) i := by
  apply Fin.ext; change (n+i.val)+1=n+1+i.val; omega
theorem touch {n m} (u : Fin (n+m)) (e : Fin n × Fin m) : inc (put u) (bump e) ↔ inc u e := by
  change (Fin.castAdd m e.1.succ = put u ∨ Fin.natAdd (n+1) e.2 = put u) ↔ _
  rw [← put_left,← put_right]
  exact or_congr put_inj.eq_iff put_inj.eq_iff
theorem find_old {n m} {w : Fin ((n+1)+m)} {e : Fin n × Fin m} (ht : inc w (bump e)) :
    ∃ u : Fin (n+m), put u=w := by
  rcases ht with h|h
  · exact ⟨Fin.castAdd m e.1,(put_left _).trans h⟩
  · exact ⟨Fin.natAdd n e.2,(put_right _).trans h⟩
theorem star_eq {n m} (E : Graph n m) (u : Fin (n+m)) : star (pad E) (put u) = pad (star E u) := by
  ext e
  constructor
  · intro h
    obtain ⟨he,ht⟩ := mem_filter.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,(touch u a).mp ht⟩)
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp ha).1,(touch u a).mpr (mem_filter.mp ha).2⟩
theorem off_eq {n m} (E : Graph n m) (u : Fin (n+m)) : off (pad E) (put u) = pad (off E u) := by
  ext e
  constructor
  · intro h
    obtain ⟨he,ht⟩ := mem_filter.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,fun no => ht ((touch u a).mpr no)⟩)
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp ha).1,fun no => (mem_filter.mp ha).2 ((touch u a).mp no)⟩
theorem votes {n m} (E : Graph n m) (x : Fin ((n+1)+m) → Bool) :
    flags (pad E) x=flags E (x ∘ put) := by
  apply Bool.eq_iff_iff.mpr
  simp only [flags,decide_eq_true_eq]
  constructor
  · rintro ⟨_,he,hl,hr⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact ⟨a,ha,by simpa [Function.comp_def,bump] using hl,by simpa [Function.comp_def,bump] using hr⟩
  · rintro ⟨a,ha,hl,hr⟩
    exact ⟨bump a,mem_image_of_mem _ ha,by simpa [Function.comp_def,bump] using hl,by simpa [Function.comp_def,bump] using hr⟩
lemma pad_mem {n m} (E : Graph n m) (a : Fin n) (i : Fin m) : (a.succ,i)∈pad E ↔ (a,i)∈E := by
  constructor
  · intro h; obtain ⟨e,he,eq⟩ := mem_image.mp h
    have z : e=(a,i) := bump_inj eq
    simpa [z] using he
  · exact fun h => mem_image_of_mem (bump (n:=n) (m:=m)) h
lemma row0 {n m} (E : Graph n m) (i : Fin m) : (0,i)∉pad E := by
  intro h; obtain ⟨e,_,eq⟩ := mem_image.mp h
  exact Fin.succ_ne_zero _ (congrArg Prod.fst eq)
theorem pad_linear {n m} (E : Graph n m) (h : lin E) : lin (pad E) := by
  intro a b i j ab ij all
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    first | exact row0 E _ all.1 | exact row0 E _ all.2.2.1 |
      exact h _ _ _ _ (fun eq => ab (congrArg _ eq)) ij
        ⟨(pad_mem ..).mp all.1,(pad_mem ..).mp all.2.1,(pad_mem ..).mp all.2.2.1,(pad_mem ..).mp all.2.2.2⟩
theorem pad_leaf {n m} (E : Graph n m) (h : leaf E) : leaf (pad E) := by
  obtain ⟨u,h⟩ := h
  exact ⟨put u,by rw [star_eq,pad_card,h]⟩
theorem pad_high {n m} (E : Graph n m) (h : high E) : high (pad E) := by
  intro w v wv one hh
  obtain ⟨_,he,hw,hv⟩ := hh
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨u,rfl⟩ := find_old hw
  obtain ⟨z,rfl⟩ := find_old hv
  rw [star_eq,pad_card] at one ⊢
  exact h u z (fun eq => wv (congrArg put eq)) one ⟨a,ha,(touch u a).mp hw,(touch z a).mp hv⟩
theorem pad_rem {n m} (E : Graph n m) (ne : E.Nonempty) (h : remnant E) : remnant (pad E) := by
  intro w
  by_cases old : ∃ u : Fin (n+m), put u=w
  · obtain ⟨u,rfl⟩ := old; rw [off_eq]
    obtain ⟨a,ha⟩ := h u
    exact ⟨bump a,mem_image_of_mem _ ha⟩
  · obtain ⟨a,ha⟩ := ne
    exact ⟨bump a,mem_filter.mpr ⟨mem_image_of_mem _ ha,fun t => old (find_old t)⟩⟩
noncomputable def back {n m} (p : Fin (n+m)) (w : Fin ((n+1)+m)) : Fin (n+m) :=
  if h : ∃ u : Fin (n+m), put u=w then Classical.choose h else p
lemma back_put {n m} (p u : Fin (n+m)) : back p (put u) = u := by
  classical
  unfold back
  rw [dif_pos (show ∃ z : Fin (n+m), put z=put u from ⟨u,rfl⟩)]
  apply put_inj
  exact Classical.choose_spec (show ∃ z : Fin (n+m), put (n:=n) (m:=m) z=put u from ⟨u,rfl⟩)
theorem lower_back {n m} (E : Graph n m) (C : Circuit) (h : paid (pad E) (relabel (n+m) ((n+1)+m) (put (n:=n) (m:=m)) C)) :
    paid E C := by
  classical
  obtain ⟨w,⟨_,he⟩,D,dm,ds,dp⟩ := h
  obtain ⟨he,hw⟩ := mem_filter.mp he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨u,rfl⟩ := find_old hw
  rw [off_eq] at ds
  rw [star_eq,pad_card,rel_size] at dp
  refine ⟨u,⟨a,mem_filter.mpr ⟨ha,(touch u a).mp hw⟩⟩,relabel _ _ (back (n:=n) (m:=m) u) D,
    relabel_mono _ _ dm,?_,by simpa only [rel_size] using dp⟩
  funext x
  rw [eval_rel,ds,votes]
  have eq : (x ∘ back (n:=n) (m:=m) u) ∘ (put (n:=n) (m:=m)) = x := by
    funext j; simp only [Function.comp_apply,back_put]
  rw [eq]
abbrev Step (n m : ℕ) := ∀ (E : Graph n m) (C : Circuit), lin E → IsAO2 (n+m) C →
    circuitFun (n+m) C = flags E → leaf E → high E → remnant E → paid E C
theorem descend {n m} (h : Step (n+1) m) : Step n m := by
  intro E C linE ao hC hl hh hm
  have ne : E.Nonempty := by
    obtain ⟨u,hu⟩ := hl
    have nonempty : (star E u).Nonempty := card_pos.mp (by omega)
    obtain ⟨e,he⟩ := nonempty
    exact ⟨e,(mem_filter.mp he).1⟩
  have spec : circuitFun ((n+1)+m) (relabel (n+m) ((n+1)+m) (put (n:=n) (m:=m)) C) = flags (pad E) := by
    funext x
    rw [eval_rel,hC,votes]
  exact lower_back E C (h _ _ (pad_linear E linE) (relabel_ok _ _ ao) spec (pad_leaf E hl)
    (pad_high E hh) (pad_rem E ne hm))

abbrev PostedEven : Prop := ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit),   let x5 : Fin (x1 + x2) → Fin x1 × Fin x2 → Prop := fun (x5 : Fin (x1 + x2)) (x6 : Fin x1 × Fin x2) => Fin.castAdd x2 x6.1 = x5 ∨ Fin.natAdd x1 x6.2 = x5;   have x6 : Finset (Fin x1 × Fin x2) → (Fin (x1 + x2) → Bool) → Bool := fun (x6 : Finset (Fin x1 × Fin x2)) (x7 : Fin (x1 + x2) → Bool) => Decidable.decide (∃ x8 ∈ x6, x7 (Fin.castAdd x2 x8.1) = Bool.true ∧ x7 (Fin.natAdd x1 x8.2) = Bool.true);   (∀ (x7 x8 : Fin x1) (x9 x10 : Fin x2), x7 ≠ x8 → x9 ≠ x10 → ¬((x7, x9) ∈ x3 ∧ (x7, x10) ∈ x3 ∧ (x8, x9) ∈ x3 ∧ (x8, x10) ∈ x3)) → PEqualNP.TopForm.IsAO2 (x1 + x2) x4 → PEqualNP.MetaComplexity.circuitFun (x1 + x2) x4 = x6 x3 → (∃ (x10 : Fin (x1 + x2)), (Finset.filter (x5 x10) x3).card = (1 : ℕ)) → (∀ (x11 x12 : Fin (x1 + x2)), x11 ≠ x12 → (Finset.filter (x5 x11) x3).card = (1 : ℕ) → (∃ x15 ∈ x3, x5 x11 x15 ∧ x5 x12 x15) → (3 : ℕ) ≤ (Finset.filter (x5 x12) x3).card) → (∀ (x12 : Fin (x1 + x2)), {x13 ∈ x3 | ¬x5 x12 x13}.Nonempty) → x1 % (2 : ℕ) = (0 : ℕ) → ∃ (x14 : Fin (x1 + x2)), (Finset.filter (x5 x14) x3).Nonempty ∧ ∃ (x15 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x15 ∧ PEqualNP.MetaComplexity.circuitFun (x1 + x2) x15 = x6 ({x16 ∈ x3 | ¬x5 x14 x16}) ∧ x15.size + (Finset.filter (x5 x14) x3).card + (1 : ℕ) ≤ x4.size
theorem equivalent_unrestricted : PostedEven ↔ ∀ n m, Step n m := by
  constructor
  · intro H n m
    have even (a : ℕ) (h : a%2=0) : Step a m := by
      intro E C line ao ev leafE highE remain
      exact H a m E C line ao ev leafE highE remain h
    by_cases b : n%2=0
    · exact even n b
    · exact descend (even (n+1) (by omega))
  · intro H n m E C
    dsimp only
    intro h1 h2 h3 h4 h5 h6 _
    exact H n m E C h1 h2 h3 h4 h5 h6
end PEqualNP.Outside.L_meta_17679

namespace PEqualNP.Outside.L_meta_17679


private theorem registered
    (hLeafFanoutGe2 : ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (D : PEqualNP.CircuitLowerBounds.Circuit) (v : Fin (x1 + x2)), let x5 : Fin (x1 + x2) → Fin x1 × Fin x2 → Prop := fun (x5 : Fin (x1 + x2)) (x6 : Fin x1 × Fin x2) => Fin.castAdd x2 x6.1 = x5 ∨ Fin.natAdd x1 x6.2 = x5; have x6 : Finset (Fin x1 × Fin x2) → (Fin (x1 + x2) → Bool) → Bool := fun (x6 : Finset (Fin x1 × Fin x2)) (x7 : Fin (x1 + x2) → Bool) => Decidable.decide (∃ x8 ∈ x6, x7 (Fin.castAdd x2 x8.1) = Bool.true ∧ x7 (Fin.natAdd x1 x8.2) = Bool.true); PEqualNP.TopForm.IsAO2 (x1 + x2) D → PEqualNP.MetaComplexity.circuitFun (x1 + x2) D = x6 x3 → (∀ E : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.TopForm.IsAO2 (x1 + x2) E → PEqualNP.MetaComplexity.circuitFun (x1 + x2) E = x6 x3 → D.size ≤ E.size) → (Finset.filter (x5 v) x3).card = (1 : ℕ) → {x13 ∈ x3 | ¬x5 v x13}.Nonempty → (2 : ℕ) ≤ (D.gates.filter (fun g => decide (v.val ∈ g.inputs))).length → ∃ (x15 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x15 ∧ PEqualNP.MetaComplexity.circuitFun (x1 + x2) x15 = x6 ({x16 ∈ x3 | ¬x5 v x16}) ∧ x15.size + (2 : ℕ) ≤ D.size)
    (hLeafFanoutLe1 : ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (D : PEqualNP.CircuitLowerBounds.Circuit), let x5 : Fin (x1 + x2) → Fin x1 × Fin x2 → Prop := fun (x5 : Fin (x1 + x2)) (x6 : Fin x1 × Fin x2) => Fin.castAdd x2 x6.1 = x5 ∨ Fin.natAdd x1 x6.2 = x5; have x6 : Finset (Fin x1 × Fin x2) → (Fin (x1 + x2) → Bool) → Bool := fun (x6 : Finset (Fin x1 × Fin x2)) (x7 : Fin (x1 + x2) → Bool) => Decidable.decide (∃ x8 ∈ x6, x7 (Fin.castAdd x2 x8.1) = Bool.true ∧ x7 (Fin.natAdd x1 x8.2) = Bool.true); (∀ (x7 x8 : Fin x1) (x9 x10 : Fin x2), x7 ≠ x8 → x9 ≠ x10 → ¬((x7, x9) ∈ x3 ∧ (x7, x10) ∈ x3 ∧ (x8, x9) ∈ x3 ∧ (x8, x10) ∈ x3)) → PEqualNP.TopForm.IsAO2 (x1 + x2) D → PEqualNP.MetaComplexity.circuitFun (x1 + x2) D = x6 x3 → (∀ E : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.TopForm.IsAO2 (x1 + x2) E → PEqualNP.MetaComplexity.circuitFun (x1 + x2) E = x6 x3 → D.size ≤ E.size) → (∃ (x10 : Fin (x1 + x2)), (Finset.filter (x5 x10) x3).card = (1 : ℕ)) → (∀ (x11 x12 : Fin (x1 + x2)), x11 ≠ x12 → (Finset.filter (x5 x11) x3).card = (1 : ℕ) → (∃ x15 ∈ x3, x5 x11 x15 ∧ x5 x12 x15) → (3 : ℕ) ≤ (Finset.filter (x5 x12) x3).card) → (∀ (x12 : Fin (x1 + x2)), {x13 ∈ x3 | ¬x5 x12 x13}.Nonempty) → (∀ v : Fin (x1 + x2), (Finset.filter (x5 v) x3).card = (1 : ℕ) → (D.gates.filter (fun g => decide (v.val ∈ g.inputs))).length ≤ (1 : ℕ)) → ∃ (x14 : Fin (x1 + x2)), (Finset.filter (x5 x14) x3).Nonempty ∧ ∃ (x15 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x15 ∧ PEqualNP.MetaComplexity.circuitFun (x1 + x2) x15 = x6 ({x16 ∈ x3 | ¬x5 x14 x16}) ∧ x15.size + (Finset.filter (x5 x14) x3).card + (1 : ℕ) ≤ D.size) :
    (∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit),   let x5 : Fin (x1 + x2) → Fin x1 × Fin x2 → Prop := fun (x5 : Fin (x1 + x2)) (x6 : Fin x1 × Fin x2) => Fin.castAdd x2 x6.1 = x5 ∨ Fin.natAdd x1 x6.2 = x5;   have x6 : Finset (Fin x1 × Fin x2) → (Fin (x1 + x2) → Bool) → Bool := fun (x6 : Finset (Fin x1 × Fin x2)) (x7 : Fin (x1 + x2) → Bool) => Decidable.decide (∃ x8 ∈ x6, x7 (Fin.castAdd x2 x8.1) = Bool.true ∧ x7 (Fin.natAdd x1 x8.2) = Bool.true);   (∀ (x7 x8 : Fin x1) (x9 x10 : Fin x2), x7 ≠ x8 → x9 ≠ x10 → ¬((x7, x9) ∈ x3 ∧ (x7, x10) ∈ x3 ∧ (x8, x9) ∈ x3 ∧ (x8, x10) ∈ x3)) → PEqualNP.TopForm.IsAO2 (x1 + x2) x4 → PEqualNP.MetaComplexity.circuitFun (x1 + x2) x4 = x6 x3 → (∃ (x10 : Fin (x1 + x2)), (Finset.filter (x5 x10) x3).card = (1 : ℕ)) → (∀ (x11 x12 : Fin (x1 + x2)), x11 ≠ x12 → (Finset.filter (x5 x11) x3).card = (1 : ℕ) → (∃ x15 ∈ x3, x5 x11 x15 ∧ x5 x12 x15) → (3 : ℕ) ≤ (Finset.filter (x5 x12) x3).card) → (∀ (x12 : Fin (x1 + x2)), {x13 ∈ x3 | ¬x5 x12 x13}.Nonempty) → x1 % (2 : ℕ) = (0 : ℕ) → ∃ (x14 : Fin (x1 + x2)), (Finset.filter (x5 x14) x3).Nonempty ∧ ∃ (x15 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x15 ∧ PEqualNP.MetaComplexity.circuitFun (x1 + x2) x15 = x6 ({x16 ∈ x3 | ¬x5 x14 x16}) ∧ x15.size + (Finset.filter (x5 x14) x3).card + (1 : ℕ) ≤ x4.size) := by
  classical
  intro x1 x2 x3 x4 x5 x6 hC4 hAO hFun hLeaf hNbr3 hDelNE _
  have hex : ∃ s : ℕ, ∃ D : PEqualNP.CircuitLowerBounds.Circuit, D.size = s ∧ PEqualNP.TopForm.IsAO2 (x1 + x2) D ∧ PEqualNP.MetaComplexity.circuitFun (x1 + x2) D = x6 x3 :=
    ⟨x4.size, x4, rfl, hAO, hFun⟩
  obtain ⟨D, hDs, hDAO, hDFun⟩ := Nat.find_spec hex
  have hDle : D.size ≤ x4.size := hDs ▸ Nat.find_min' hex ⟨x4, rfl, hAO, hFun⟩
  have hDmin : ∀ E : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.TopForm.IsAO2 (x1 + x2) E → PEqualNP.MetaComplexity.circuitFun (x1 + x2) E = x6 x3 → D.size ≤ E.size :=
    fun E hEAO hEFun => hDs ▸ Nat.find_min' hex ⟨E, rfl, hEAO, hEFun⟩
  by_cases hFan : ∃ v : Fin (x1 + x2), (Finset.filter (x5 v) x3).card = (1 : ℕ) ∧ (2 : ℕ) ≤ (D.gates.filter (fun g => decide (v.val ∈ g.inputs))).length
  · obtain ⟨v, hv1, hv2⟩ := hFan
    obtain ⟨E, hEM, hEFun, hESz⟩ := hLeafFanoutGe2 x1 x2 x3 D v hDAO hDFun hDmin hv1 (hDelNE v) hv2
    refine ⟨v, Finset.card_pos.mp (by omega), E, hEM, hEFun, ?_⟩
    omega
  · have hLe1 : ∀ v : Fin (x1 + x2), (Finset.filter (x5 v) x3).card = (1 : ℕ) → (D.gates.filter (fun g => decide (v.val ∈ g.inputs))).length ≤ (1 : ℕ) := by
      intro v hv1
      by_contra hgt
      exact hFan ⟨v, hv1, by omega⟩
    obtain ⟨v, hvNE, E, hEM, hEFun, hESz⟩ := hLeafFanoutLe1 x1 x2 x3 D hC4 hDAO hDFun hDmin hLeaf hNbr3 hDelNE hLe1
    exact ⟨v, hvNE, E, hEM, hEFun, Nat.le_trans hESz hDle⟩
abbrev LowBranch : Prop := ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (D : PEqualNP.CircuitLowerBounds.Circuit), let x5 : Fin (x1 + x2) → Fin x1 × Fin x2 → Prop := fun (x5 : Fin (x1 + x2)) (x6 : Fin x1 × Fin x2) => Fin.castAdd x2 x6.1 = x5 ∨ Fin.natAdd x1 x6.2 = x5; have x6 : Finset (Fin x1 × Fin x2) → (Fin (x1 + x2) → Bool) → Bool := fun (x6 : Finset (Fin x1 × Fin x2)) (x7 : Fin (x1 + x2) → Bool) => Decidable.decide (∃ x8 ∈ x6, x7 (Fin.castAdd x2 x8.1) = Bool.true ∧ x7 (Fin.natAdd x1 x8.2) = Bool.true); (∀ (x7 x8 : Fin x1) (x9 x10 : Fin x2), x7 ≠ x8 → x9 ≠ x10 → ¬((x7, x9) ∈ x3 ∧ (x7, x10) ∈ x3 ∧ (x8, x9) ∈ x3 ∧ (x8, x10) ∈ x3)) → PEqualNP.TopForm.IsAO2 (x1 + x2) D → PEqualNP.MetaComplexity.circuitFun (x1 + x2) D = x6 x3 → (∀ E : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.TopForm.IsAO2 (x1 + x2) E → PEqualNP.MetaComplexity.circuitFun (x1 + x2) E = x6 x3 → D.size ≤ E.size) → (∃ (x10 : Fin (x1 + x2)), (Finset.filter (x5 x10) x3).card = (1 : ℕ)) → (∀ (x11 x12 : Fin (x1 + x2)), x11 ≠ x12 → (Finset.filter (x5 x11) x3).card = (1 : ℕ) → (∃ x15 ∈ x3, x5 x11 x15 ∧ x5 x12 x15) → (3 : ℕ) ≤ (Finset.filter (x5 x12) x3).card) → (∀ (x12 : Fin (x1 + x2)), {x13 ∈ x3 | ¬x5 x12 x13}.Nonempty) → (∀ v : Fin (x1 + x2), (Finset.filter (x5 v) x3).card = (1 : ℕ) → (D.gates.filter (fun g => decide (v.val ∈ g.inputs))).length ≤ (1 : ℕ)) → ∃ (x14 : Fin (x1 + x2)), (Finset.filter (x5 x14) x3).Nonempty ∧ ∃ (x15 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x15 ∧ PEqualNP.MetaComplexity.circuitFun (x1 + x2) x15 = x6 ({x16 ∈ x3 | ¬x5 x14 x16}) ∧ x15.size + (Finset.filter (x5 x14) x3).card + (1 : ℕ) ≤ D.size
theorem exactly_low_branch : PostedEven ↔ LowBranch := by
  constructor
  · intro h n m E C
    dsimp only
    intro lin ao eval least leaf high remain single
    exact equivalent_unrestricted.mp h n m E C lin ao eval leaf high remain
  · exact fun h => registered Local.Reader.high_branch h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
abbrev OnlyOr : Prop := ∀ n m (E : Graph n m) (C : Circuit), lin E → IsAO2 (n+m) C →
  circuitFun (n+m) C = flags E →
  (∀ D, IsAO2 (n+m) D → circuitFun (n+m) D=flags E → C.size≤D.size) →
  leaf E → high E → remnant E →
  (∀ p, (star E p).card=1 → (C.gates.filter (fun g => decide (p.val∈g.inputs))).length≤1 ∧
    ∀ j<C.gates.length, p.val∈(gateAt C j).inputs → (gateAt C j).op=.or) → paid E C
theorem exactly_quiet : PostedEven ↔ OnlyOr := by
  constructor
  · intro H n m E C h ao spec _ l hi re _
    exact equivalent_unrestricted.mp H n m E C h ao spec l hi re
  · intro H
    apply exactly_low_branch.mpr
    intro n m E C
    dsimp only
    intro line ao spec least l hi re few
    change paid E C
    by_cases bad : ∃ p : Fin (n+m), (star E p).card=1 ∧
        ∃ j<C.gates.length, (gateAt C j).op=.and ∧ p.val∈(gateAt C j).inputs
    · obtain ⟨p,hp,w⟩ := bad
      obtain ⟨D,dm,ds,dp⟩ := Local.Reader.and_branch E p C ao spec least (re p) w
      exact ⟨p,Finset.card_pos.mp (by omega),D,dm,ds,by omega⟩
    · apply H n m E C line ao spec least l hi re
      intro p hp
      refine ⟨few p hp,?_⟩
      intro j hj rj
      rcases (Local.Slice.ao2_gate_props ao hj).1 with ha|ho
      · exact (bad ⟨p,hp,j,hj,ha,rj⟩).elim
      · exact ho
end PEqualNP.Outside.L_meta_17679
