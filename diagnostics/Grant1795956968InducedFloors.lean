import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19158.Crown.CrownUpper

-- FRAGMENT fold    DEPENDS: (none)
-- Wire list as a fold over the gate list. C.wires x = W C.gates x (rfl), C.eval x = (W C.gates x).getD C.output false.
-- Exports:
--   def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
--   def W (gs : List Gate) (w : List Bool) := gs.foldl step w
--   wires_W C x : C.wires x = W C.gates x
--   eval_W C x : C.eval x = (W C.gates x).getD C.output false
--   circuitFun_W n C x : circuitFun n C x = (W C.gates (List.ofFn x)).getD C.output false
--   W_nil, W_cons : W (g :: gs) w = W gs (step w g), W_single : W [g] w = step w g
--   W_append : W (a ++ b) w = W b (W a w),  W_snoc : W (gs ++ [g]) w = step (W gs w) g
--   W_split j : W gs w = W (gs.drop j) (W (gs.take j) w)
--   step_len : (step w g).length = w.length + 1,  W_length : (W gs w).length = w.length + gs.length
--   getD_app_lt (i < l.length) : (l ++ l2).getD i false = l.getD i false
--   getD_app_len : (l ++ [v]).getD l.length false = v
--   getD_ge (l.length <= i) : l.getD i false = false
--   step_lt (i < w.length) : (step w g).getD i false = w.getD i false
--   step_last (k = w.length) : (step w g).getD k false = g.op.eval (g.inputs.map fun i => w.getD i false)
--   W_prefix (i < w.length) : (W gs w).getD i false = w.getD i false
--   W_ge (w.length + gs.length <= i) : (W gs w).getD i false = false
--   W_snoc_getD : (W (gs ++ [g]) w).getD t false = if t = w.length + gs.length then (eval of g on W gs w) else (W gs w).getD t false
--   W_gate (j < gs.length) : (W gs w).getD (w.length + j) false
--        = gs[j].op.eval (gs[j].inputs.map fun i => if i < w.length + j then (W gs w).getD i false else false)
--   W_gate_pre (gs = pre ++ g :: post) : (W gs w).getD (w.length + pre.length) false = g.op.eval (g.inputs.map fun i => (W pre w).getD i false)
--   ofFn_getD (u < n) : (List.ofFn x).getD u false = x u
--   ofFn_getD_ge (n <= u) : (List.ofFn x).getD u false = false
--   split_gates (j < gs.length) : exists pre post, gs = pre ++ gs[j] :: post and pre.length = j
--   split2 (gs[j]? = some g) : exists pre post, pre.length = j, gs = pre ++ g :: post, and for all g2, gs.set j g2 = pre ++ g2 :: post
--   step_congr : same gate value on P gives same step
--   gateAt_eq (j < C.gates.length) : gateAt C j = C.gates[j],  gateAt_mem : gateAt C j in C.gates
--   gateAt_ge (C.gates.length <= j) : gateAt C j = (OR of nothing)
--   getElem?_gateAt : C.gates[j]? = some g -> gateAt C j = g and j < C.gates.length
--   eval_and_iff : GateOp.and.eval (l.map f) = true iff all i in l, f i = true
--   eval_or_iff : GateOp.or.eval (l.map f) = true iff exists i in l, f i = true
--   eval_and2 / eval_or2 : GateOp.and.eval [a, b] = (a and b) / GateOp.or.eval [a, b] = (a or b);  eval_or1 / eval_and1 : one operand copies it
-- Use: rewrite C.wires/eval/circuitFun into W, split the gate list at the changed gate with split2,
-- then compare W post (step P g1) with W post (step P g2) (W_prefix for wires below, W_gate for gate wires).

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

def pt (n a b : ℕ) : Fin (n + n) → Bool := fun k => decide (k.val = a) || decide (k.val = b)

theorem oneEach_pt (n : ℕ) (u v : Fin n) :
    PEqualNP.Represents.oneEach u v = List.ofFn (pt n u.val (n + v.val)) := by
  rw [List.ofFn_add]
  unfold PEqualNP.Represents.oneEach
  have hu := u.isLt
  have hv := v.isLt
  congr 1
  · congr 1
    funext k
    have hk := k.isLt
    rw [Bool.eq_iff_iff]
    simp only [pt, decide_eq_true_eq, Bool.or_eq_true, Fin.ext_iff, Fin.val_castAdd, Fin.coe_castLE]
    omega
  · congr 1
    funext k
    have hk := k.isLt
    rw [Bool.eq_iff_iff]
    simp only [pt, decide_eq_true_eq, Bool.or_eq_true, Fin.ext_iff, Fin.coe_natAdd]
    omega

theorem oe_len (n : ℕ) (u v : Fin n) : (PEqualNP.Represents.oneEach u v).length = n + n := by
  rw [oneEach_pt, List.length_ofFn]

theorem oe_getD (n : ℕ) (u v : Fin n) (k : ℕ) :
    (PEqualNP.Represents.oneEach u v).getD k false = true ↔ (k = u.val ∨ k = n + v.val) := by
  rw [oneEach_pt]
  have hu := u.isLt
  have hv := v.isLt
  by_cases hk : k < n + n
  · rw [ofFn_getD _ k hk]
    simp [pt]
  · rw [ofFn_getD_ge _ k (by omega)]
    simp only [Bool.false_eq_true, false_iff]
    omega

def gt (n j : ℕ) : Gate :=
  if j < n then ⟨GateOp.or, [j, n + j]⟩
  else if j = n then ⟨GateOp.or, [2 * n, 2 * n + 1]⟩
  else if j = n + 1 then ⟨GateOp.and, [2*n, 2*n+1]⟩
  else if (j - (n + 2)) % 3 = 0 then ⟨GateOp.and, [if (j - (n + 2)) / 3 = 0 then 3 * n else 2 * n + j - 1, 2 * n + ((j - (n + 2)) / 3 + 2)]⟩
  else if (j - (n + 2)) % 3 = 1 then ⟨GateOp.or, [if (j - (n + 2)) / 3 = 0 then 3 * n + 1 else 2 * n + j - 3, 2 * n + j - 1]⟩
  else ⟨GateOp.or, [if (j - (n + 2)) / 3 = 0 then 3 * n else 2 * n + j - 3, 2 * n + ((j - (n + 2)) / 3 + 2)]⟩

def gl (n : ℕ) : List Gate := (List.range (4 * n - 5)).map (gt n)

def spec (n u v j : ℕ) : Bool :=
  if j < n then decide (u = j ∨ v = j)
  else if j = n then decide (u ≤ 1 ∨ v ≤ 1)
  else if j = n + 1 then decide ((u = 1 ∨ v = 1) ∧ (u = 0 ∨ v = 0))
  else if (j - (n + 2)) % 3 = 0 then decide ((u + 1 ≤ ((j - (n + 2)) / 3 + 2) ∨ v + 1 ≤ ((j - (n + 2)) / 3 + 2)) ∧ (u = ((j - (n + 2)) / 3 + 2) ∨ v = ((j - (n + 2)) / 3 + 2)))
  else if (j - (n + 2)) % 3 = 1 then decide (u ≠ v ∧ u ≤ ((j - (n + 2)) / 3 + 2) ∧ v ≤ ((j - (n + 2)) / 3 + 2))
  else decide (u ≤ ((j - (n + 2)) / 3 + 2) ∨ v ≤ ((j - (n + 2)) / 3 + 2))

def rv (n u v i : ℕ) : Bool :=
  if i < 2 * n then decide (i = u ∨ i = n + v) else spec n u v (i - 2 * n)

theorem step_in (n j : ℕ) (hn : 3 ≤ n) (hj : j < 4 * n - 5) :
    ∀ i ∈ (gt n j).inputs, i < 2 * n + j := by
  intro i hi
  have hc : j < n ∨ j = n ∨ j = n + 1 ∨ j = n + 2 ∨ j = n + 3 ∨ j = n + 4 ∨ (n + 5 ≤ j ∧ (j - (n + 2)) % 3 = 0) ∨ (n + 5 ≤ j ∧ (j - (n + 2)) % 3 = 1) ∨ (n + 5 ≤ j ∧ (j - (n + 2)) % 3 = 2) := by omega
  rcases hc with h | h | h | h | h | h | h | h | h <;>
    (unfold gt at hi
     simp (disch := omega) only [if_pos, if_neg] at hi) <;>
    (try split_ifs at hi) <;> simp at hi <;> omega

theorem gt_shape (n j : ℕ) (hn : 3 ≤ n) (hj : j < 4 * n - 5) :
    ((gt n j).op = GateOp.and ∨ (gt n j).op = GateOp.or) ∧ (gt n j).inputs.length = 2 := by
  have hc : j < n ∨ j = n ∨ j = n + 1 ∨ j = n + 2 ∨ j = n + 3 ∨ j = n + 4 ∨ (n + 5 ≤ j ∧ (j - (n + 2)) % 3 = 0) ∨ (n + 5 ≤ j ∧ (j - (n + 2)) % 3 = 1) ∨ (n + 5 ≤ j ∧ (j - (n + 2)) % 3 = 2) := by omega
  rcases hc with h | h | h | h | h | h | h | h | h <;>
    (unfold gt
     simp (disch := omega) only [if_pos, if_neg]) <;> simp

set_option maxHeartbeats 4000000 in
theorem step_ok (n u v j : ℕ) (hn : 3 ≤ n) (hu : u < n) (hv : v < n) (hj : j < 4 * n - 5) :
    (gt n j).op.eval ((gt n j).inputs.map (rv n u v)) = spec n u v j := by
  have hc : j < n ∨ j = n ∨ j = n + 1 ∨ j = n + 2 ∨ j = n + 3 ∨ j = n + 4 ∨ (n + 5 ≤ j ∧ (j - (n + 2)) % 3 = 0) ∨ (n + 5 ≤ j ∧ (j - (n + 2)) % 3 = 1) ∨ (n + 5 ≤ j ∧ (j - (n + 2)) % 3 = 2) := by omega
  rcases hc with h | h | h | h | h | h | h | h | h <;>
    (unfold gt spec
     simp (disch := omega) only [List.map_cons, List.map_nil, eval_or2, eval_and2, rv, spec,
      if_pos, if_neg]) <;>
    (try split_ifs) <;>
    (try rw [Bool.eq_iff_iff]) <;> (try simp) <;> omega

theorem wires_ok (n u v : ℕ) (hn : 3 ≤ n) (hu : u < n) (hv : v < n) (w : List Bool)
    (hw : w.length = 2 * n) (hX : ∀ i, i < 2 * n → w.getD i false = decide (i = u ∨ i = n + v)) :
    ∀ j, j < 4 * n - 5 → (W (gl n) w).getD (2 * n + j) false = spec n u v j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hlen : j < (gl n).length := by
      simp only [gl, List.length_map, List.length_range]
      omega
    have h := W_gate (gl n) w j hlen
    rw [hw] at h
    rw [h]
    have hg : (gl n)[j] = gt n j := by simp [gl]
    rw [hg, ← step_ok n u v j hn hu hv hj]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi1 := step_in n j hn hj i hi
    rw [if_pos hi1]
    unfold rv
    split_ifs with hi3
    · rw [W_prefix _ _ _ (by omega), hX i hi3]
    · have h2 := ih (i - 2 * n) (by omega) (by omega)
      rw [show 2 * n + (i - 2 * n) = i by omega] at h2
      exact h2

theorem spec_last (n u v : ℕ) (hn : 3 ≤ n) (hu : u < n) (hv : v < n) :
    spec n u v (4 * n - 6) = decide (u ≠ v) := by
  unfold spec
  simp (disch := omega) only [if_neg, if_pos]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  omega

theorem main_aux : ∀ (n : ℕ), 3 ≤ n → PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u.val ≠ v.val)) (4 * n - 5) := by
  intro n hn
  unfold PEqualNP.Represents.RepSizeAtMost
  refine ⟨⟨gl n, 2 * n + (4 * n - 6)⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [gl, List.mem_map, List.mem_range] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    have hs := gt_shape n j hn hj
    exact ⟨by rcases hs.1 with h | h <;> rw [h] <;> simp, by rw [hs.2]⟩
  · show (gl n).length ≤ 4 * n - 5
    simp only [gl, List.length_map, List.length_range]
    omega
  · intro u v
    have hu := u.isLt
    have hv := v.isLt
    have hw : (PEqualNP.Represents.oneEach u v).length = 2 * n := by
      rw [oe_len]
      omega
    have h := wires_ok n u.val v.val hn hu hv _ hw (fun i _ => by
      rw [Bool.eq_iff_iff, oe_getD]
      simp) (4 * n - 6) (by omega)
    show (W (gl n) (PEqualNP.Represents.oneEach u v)).getD (2 * n + (4 * n - 6)) false = _
    rw [h, spec_last n u.val v.val hn hu hv]

end PEqualNP.Outside.L_meta_19158.Crown.CrownUpper



namespace PEqualNP.Outside.L_meta_19158.Crown.H25770

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private abbrev W := ℕ → Bool
private abbrev F := W → Bool

private def Tracks (f : F) (S : Finset ℕ) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

private def Apart (i : ℕ) (x y : W) : Prop := ∀ j, j ≠ i → x j = y j

private theorem Apart.symm {i x y} (h : Apart i x y) : Apart i y x :=
  fun j hj => (h j hj).symm

private def Essential (f : F) (i : ℕ) : Prop :=
  ∃ x y, Apart i x y ∧ f x ≠ f y

private def Dir (p : Bool) (a b : Bool) : Prop := if p then a ≤ b else b ≤ a

private def Signed (f : F) (i : ℕ) (p : Bool) : Prop :=
  ∀ x y, Apart i x y → Dir p (x i) (y i) → f x ≤ f y

private def Unate (f : F) (i : ℕ) : Prop := ∃ p, Signed f i p

private def AllUnate (f : F) : Prop := ∀ i, Unate f i

private def Good (f : F) : Prop := AllUnate f ∨ ∃ i, Unate f i ∧ Essential f i

private theorem Tracks.eq_of_off {f : F} {S : Finset ℕ} (h : Tracks f S) {i x y}
    (hi : i ∉ S) (ha : Apart i x y) : f x = f y :=
  h x y fun j hj => ha j (fun e => hi (e ▸ hj))

private theorem Tracks.unate_off {f : F} {S : Finset ℕ} (h : Tracks f S) {i}
    (hi : i ∉ S) : Unate f i :=
  ⟨true, fun _ _ ha _ => le_of_eq (h.eq_of_off hi ha)⟩

private theorem Tracks.essential_mem {f : F} {S : Finset ℕ} (h : Tracks f S) {i}
    (hi : Essential f i) : i ∈ S := by
  by_contra hnot
  obtain ⟨x, y, ha, hne⟩ := hi
  exact hne (h.eq_of_off hnot ha)

private theorem Tracks.insert_irrel {f : F} {S : Finset ℕ} {i : ℕ}
    (h : Tracks f (insert i S)) (hi : ¬ Essential f i) : Tracks f S := by
  intro x y he
  let z := Function.update x i (y i)
  have h₁ : f x = f z := by
    by_contra hn
    exact hi ⟨x, z, fun j hj => by simp [z, Function.update_of_ne hj], hn⟩
  refine h₁.trans (h z y fun j hj => ?_)
  by_cases hj' : j = i
  · subst j; simp [z]
  · exact (Function.update_of_ne hj' _ _).trans (he j (by simpa [hj'] using hj))

private theorem Tracks.restrict {f : F} {S T : Finset ℕ} (h : Tracks f S)
    (hi : ∀ i ∈ S, i ∉ T → ¬ Essential f i) : Tracks f T := by
  have aux : ∀ U : Finset ℕ, Tracks f (U ∪ T) →
      (∀ i ∈ U, i ∉ T → ¬ Essential f i) → Tracks f T := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a U _ ih =>
      intro hut hu
      rw [Finset.insert_union] at hut
      apply ih _ (fun i hiU => hu i (Finset.mem_insert_of_mem hiU))
      by_cases ha : a ∈ T
      · rwa [Finset.insert_eq_of_mem (Finset.mem_union_right U ha)] at hut
      · exact hut.insert_irrel (hu a (Finset.mem_insert_self _ _) ha)
  exact aux S (fun x y he => h x y fun i hiS => he i (Finset.mem_union_left T hiS)) hi

private theorem singleton_unate {f : F} {k : ℕ} (h : Tracks f {k}) : AllUnate f := by
  intro i
  by_cases hi : i = k
  · subst i
    let z : W := fun _ => false
    let o : W := fun _ => true
    have hz (x : W) (hx : x k = false) : f x = f z := h x z (by simpa [z])
    have ho (x : W) (hx : x k = true) : f x = f o := h x o (by simpa [o])
    by_cases hp : f z ≤ f o
    · refine ⟨true, fun x y _ hxy => ?_⟩
      rcases hxb : x k <;> rcases hyb : y k <;> simp_all [Dir]
      exact False.elim ((by decide : ¬ true ≤ false) hxy)
    · refine ⟨false, fun x y _ hxy => ?_⟩
      have hp' : f o ≤ f z := le_of_not_ge hp
      rcases hxb : x k <;> rcases hyb : y k <;> simp_all [Dir]
      exact False.elim ((by decide : ¬ true ≤ false) hxy)
  · exact h.unate_off (by simpa using hi)

private theorem one_exception_good {f : F} {S : Finset ℕ} {k : ℕ} (h : Tracks f S)
    (hu : ∀ i, i ≠ k → Unate f i) : Good f := by
  by_cases he : ∃ i, i ≠ k ∧ Essential f i
  · obtain ⟨i, hi, he⟩ := he
    exact Or.inr ⟨i, hu i hi, he⟩
  · exact Or.inl (singleton_unate (h.restrict fun i _ hi hess =>
      he ⟨i, fun e => hi (Finset.mem_singleton.mpr e), hess⟩))

private def subst (f q : F) (t : ℕ) (x : W) : Bool := f (Function.update x t (q x))

private theorem subst_tracks {f q : F} {R S : Finset ℕ} (hf : Tracks f R)
    (hq : Tracks q S) (t : ℕ) : Tracks (subst f q t) (R.erase t ∪ S) := by
  intro x y hxy
  have hq' := hq x y (fun i hi => hxy i (Finset.mem_union_right _ hi))
  apply hf
  intro i hi
  by_cases hit : i = t
  · subst i; simpa using hq'
  · simpa [Function.update_of_ne hit] using
      hxy i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hit, hi⟩))

private theorem subst_unate_off {f q : F} {S : Finset ℕ} {t i : ℕ}
    (hq : Tracks q S) (hi : i ∉ S) (hu : Unate f i) :
    Unate (subst f q t) i := by
  obtain ⟨p, hp⟩ := hu
  refine ⟨p, fun x y ha hd => ?_⟩
  have hqq := hq.eq_of_off hi ha
  apply hp
  · intro j hj
    by_cases hjt : j = t
    · subst j; simpa using hqq
    · simp [Function.update_of_ne hjt, ha j hj]
  · by_cases hit : i = t
    · subst i; simp [hqq, Dir]
    · simpa [Function.update_of_ne hit] using hd

private theorem subst_unate_fresh {f q : F} {R : Finset ℕ} {t i : ℕ}
    (hf : Tracks f R) (hi : i ∉ R.erase t) (hut : Unate f t) (huq : Unate q i) :
    Unate (subst f q t) i := by
  obtain ⟨p, hp⟩ := hut
  obtain ⟨r, hr⟩ := huq
  let z (x : W) : W := Function.update (Function.update x i false) t (q x)
  have hz (x : W) : subst f q t x = f (z x) := by
    apply hf
    intro j hj
    by_cases hjt : j = t
    · subst j; simp [z]
    · have hji : j ≠ i := fun e => hi (e ▸ Finset.mem_erase.mpr ⟨hjt, hj⟩)
      simp [z, Function.update_of_ne hjt, Function.update_of_ne hji]
  refine ⟨!(p ^^ r), fun x y ha hd => ?_⟩
  rw [hz, hz]
  apply hp
  · intro j hj
    by_cases hji : j = i
    · subst j; simp [z, Function.update_of_ne hj]
    · simp [z, Function.update_of_ne hj, Function.update_of_ne hji, ha j hji]
  · have e₁ : z x t = q x := by simp [z]
    have e₂ : z y t = q y := by simp [z]
    rw [e₁, e₂]
    cases p <;> cases r <;> simp [Dir] at hd ⊢
    · exact hr y x ha.symm hd
    · exact hr y x ha.symm hd
    · exact hr x y ha hd
    · exact hr x y ha hd

private theorem subst_unate_except_overlap {f q : F} {R S : Finset ℕ} {t i : ℕ}
    (hf : Tracks f R) (hq : Tracks q S) (hu : Unate f t) (hi : Unate f i)
    (huq : Unate q i) (hn : i ∉ R.erase t ∩ S) : Unate (subst f q t) i := by
  by_cases hs : i ∈ S
  · exact subst_unate_fresh hf (fun h => hn (Finset.mem_inter.mpr ⟨h, hs⟩)) hu huq
  · exact subst_unate_off hq hs hi

private theorem subst_all_unate {f q : F} {R S : Finset ℕ} {t : ℕ}
    (hf : Tracks f R) (hq : Tracks q S) (hu : AllUnate f) (huq : AllUnate q)
    (hd : Disjoint (R.erase t) S) : AllUnate (subst f q t) := by
  intro i
  exact subst_unate_except_overlap hf hq (hu t) (hu i) (huq i)
    (by rw [Finset.disjoint_iff_inter_eq_empty.mp hd]; simp)

private def overlay (S : Finset ℕ) (x u : W) : W := fun i => if i ∈ S then u i else x i

private theorem subst_overlay {f q : F} {R S : Finset ℕ} {t : ℕ}
    (hf : Tracks f R) (hq : Tracks q S) (hd : Disjoint (R.erase t) S)
    {x u y : W} (hxy : ∀ i ∈ R.erase t, x i = y i) (hu : q u = y t) :
    subst f q t (overlay S x u) = f y := by
  have hqu : q (overlay S x u) = q u := hq _ _ (fun i hi => by simp [overlay, hi])
  apply hf
  intro i hi
  by_cases hit : i = t
  · subst i; simpa using hqu.trans hu
  · have he := Finset.mem_erase.mpr ⟨hit, hi⟩
    have hs : i ∉ S := fun h => Finset.disjoint_left.mp hd he h
    simpa [Function.update_of_ne hit, overlay, hs] using hxy i he

private theorem bool_swap {a b c d : Bool} (hab : a ≠ b) (hcd : c ≠ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem subst_good_fresh {f q : F} {R S : Finset ℕ} {t : ℕ}
    (hf : Tracks f R) (hq : Tracks q S) (huq : AllUnate q)
    (hd : Disjoint (R.erase t) S) (hne : S.Nonempty)
    (hess : ∀ i ∈ S, Essential q i) (hg : Good f) : Good (subst f q t) := by
  rcases hg with hu | ⟨i, hi, he⟩
  · exact Or.inl (subst_all_unate hf hq hu huq hd)
  obtain ⟨x, y, ha, hxy⟩ := he
  obtain ⟨j, hj⟩ := hne
  obtain ⟨u, v, huv, hquv⟩ := hess j hj
  have ha' (k : ℕ) (hk : k ∈ R.erase t) (h : i = t) : x k = y k :=
    ha k (by simpa [h] using (Finset.mem_erase.mp hk).1)
  have eq_sub (a b : W) (ha : ∀ k ∈ R.erase t, a k = b k)
      (w : W) (hw : q w = b t) : subst f q t (overlay S a w) = f b :=
    subst_overlay hf hq hd ha hw
  by_cases hit : i = t
  · have hn : x t ≠ y t := by
      intro ht
      apply hxy
      congr 1
      funext k
      by_cases hk : k = t
      · simpa [hk] using ht
      · exact ha k (by simpa [hit] using hk)
    have out (a b : W) (hab : Apart j a b) (haq : q a = x t) (hbq : q b = y t) :
        Good (subst f q t) := by
      right
      refine ⟨j, subst_unate_fresh hf (fun h => Finset.disjoint_left.mp hd h hj)
        (hit ▸ hi) (huq j), overlay S x a, overlay S x b, ?_, ?_⟩
      · intro k hk; simp [overlay, hab k hk]
      · rwa [eq_sub x x (fun _ _ => rfl) a haq, eq_sub x y (fun k hk => ha' k hk hit) b hbq]
    rcases bool_swap hquv hn with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact out u v huv hu hv
    · exact out v u huv.symm hv hu
  · have hir : i ∈ R.erase t :=
      Finset.mem_erase.mpr ⟨hit, hf.essential_mem ⟨x, y, ha, hxy⟩⟩
    have hiS : i ∉ S := fun h => Finset.disjoint_left.mp hd hir h
    have hty : x t = y t := ha t (Ne.symm hit)
    obtain ⟨a, haq⟩ : ∃ a, q a = x t := by
      cases hx : x t <;> cases hu : q u <;> cases hv : q v <;>
        simp_all <;> first | exact ⟨u, hu⟩ | exact ⟨v, hv⟩
    right
    refine ⟨i, subst_unate_off hq hiS hi, overlay S x a, overlay S y a, ?_, ?_⟩
    · intro k hk; simp [overlay, ha k hk]
    · rwa [eq_sub x x (fun _ _ => rfl) a haq, eq_sub y y (fun _ _ => rfl) a (haq.trans hty)]

private def isNot : GateOp → Bool
  | .not => true
  | _ => false

private def loss (g : Gate) : ℕ := if isNot g.op then 1 else 0

private def readWire (t a : ℕ) (x : W) : Bool := if a < t then x a else false

private def readSet (t a : ℕ) : Finset ℕ := if a < t then {a} else ∅

private def gateFun (t : ℕ) (g : Gate) (x : W) : Bool :=
  g.op.eval (g.inputs.map (fun a => readWire t a x))

private def Profile (t c : ℕ) (q : F) (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, i < t) ∧ S.card ≤ c ∧ Tracks q S ∧ AllUnate q ∧
    (S.card = c → S.Nonempty ∧ ∀ i ∈ S, Essential q i)

private theorem readSet_lt {t a i : ℕ} (hi : i ∈ readSet t a) : i < t := by
  by_cases h : a < t <;> simp [readSet, h] at hi
  simpa [hi] using h

private theorem readSet_card (t a : ℕ) : (readSet t a).card ≤ 1 := by
  by_cases h : a < t <;> simp [readSet, h]

private theorem read_tracks (t a : ℕ) : Tracks (readWire t a) (readSet t a) := by
  intro x y hxy
  by_cases h : a < t
  · simpa [readWire, h] using hxy a (by simp [readSet, h])
  · simp [readWire, h]

private theorem read_signed (t a i : ℕ) : Signed (readWire t a) i true := by
  intro x y ha hd
  by_cases h : a < t
  · by_cases hai : a = i
    · subst a; simpa [readWire, h, Dir] using hd
    · simp [readWire, h, ha a hai]
  · simp [readWire, h]

private theorem constant_profile (t c : ℕ) (b : Bool) (hc : 0 < c) :
    Profile t c (fun _ => b) ∅ := by
  refine ⟨by simp, by simp, fun _ _ _ => rfl, fun _ => ⟨true, fun _ _ _ _ => le_rfl⟩, ?_⟩
  simpa using hc.ne

private theorem read_profile (t a : ℕ) : Profile t 2 (readWire t a) (readSet t a) :=
  ⟨fun _ => readSet_lt, (readSet_card t a).trans (by decide), read_tracks t a,
    fun i => ⟨true, read_signed t a i⟩, fun e => by have := readSet_card t a; omega⟩

private theorem not_le_not' : ∀ a b : Bool, a ≤ b → (!b) ≤ (!a) := by decide

private theorem not_profile (t a : ℕ) : Profile t 1 (fun x => !(readWire t a x)) (readSet t a) := by
  refine ⟨fun _ => readSet_lt, readSet_card t a, ?_, ?_, ?_⟩
  · intro x y h; exact congrArg Bool.not (read_tracks t a x y h)
  · intro i
    exact ⟨false, fun x y ha hd => not_le_not' _ _ (read_signed t a i y x ha.symm hd)⟩
  · intro hs
    have ht : a < t := by by_contra h; simp [readSet, h] at hs
    simp only [readSet, ht, ite_true]
    refine ⟨Finset.singleton_nonempty _, fun i hi => ?_⟩
    have e : i = a := Finset.mem_singleton.mp hi
    subst i
    refine ⟨fun _ => false, fun j => decide (j = a), ?_, by simp [readWire, ht]⟩
    intro j hj
    simp [hj]

private def bop (p a b : Bool) : Bool := if p then a && b else a || b

private theorem bop_mono : ∀ p a b a' b' : Bool, a ≤ a' → b ≤ b' →
    bop p a b ≤ bop p a' b' := by decide

private theorem bop_comm : ∀ p a b : Bool, bop p a b = bop p b a := by decide

private theorem bop_essential {t a b : ℕ} (ha : a < t) (hb : b < t) (hab : a ≠ b) (p : Bool) :
    Essential (fun x => bop p (readWire t a x) (readWire t b x)) a := by
  refine ⟨fun _ => p, fun j => if j = a then !p else p, ?_, ?_⟩
  · intro j hj; simp [hj]
  · cases p <;> simp [bop, readWire, ha, hb, Ne.symm hab]

private theorem bop_profile (p : Bool) (t a b : ℕ) :
    Profile t 2 (fun x => bop p (readWire t a x) (readWire t b x))
      (readSet t a ∪ readSet t b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rcases Finset.mem_union.mp hi with h | h <;> exact readSet_lt h
  · have hc := Finset.card_union_le (readSet t a) (readSet t b)
    have ha := readSet_card t a
    have hb := readSet_card t b
    omega
  · intro x y h
    dsimp only
    rw [read_tracks t a x y (fun i hi => h i (Finset.mem_union_left _ hi)),
        read_tracks t b x y (fun i hi => h i (Finset.mem_union_right _ hi))]
  · intro i
    exact ⟨true, fun x y ha hd => bop_mono _ _ _ _ _
      (read_signed t a i x y ha hd) (read_signed t b i x y ha hd)⟩
  · intro h
    have ha : a < t := by
      by_contra hn
      have hc := readSet_card t b
      rw [show readSet t a = ∅ by simp [readSet, hn], Finset.empty_union] at h
      omega
    have hb : b < t := by
      by_contra hn
      have hc := readSet_card t a
      rw [show readSet t b = ∅ by simp [readSet, hn], Finset.union_empty] at h
      omega
    have hab : a ≠ b := by
      rintro rfl
      simp [readSet, ha] at h
    simp only [readSet, ha, hb, ite_true]
    refine ⟨⟨a, by simp⟩, fun i hi => ?_⟩
    simp only [Finset.mem_union, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact bop_essential ha hb hab p
    · have e : (fun x => bop p (readWire t a x) (readWire t i x)) =
          (fun x => bop p (readWire t i x) (readWire t a x)) := funext (fun _ => bop_comm _ _ _)
      rw [e]
      exact bop_essential hb ha (Ne.symm hab) p

private theorem gate_profile (t : ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h2 : g.inputs.length ≤ 2) :
    ∃ S, Profile t (2 - loss g) (gateFun t g) S := by
  rcases g with ⟨o, l⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · exact ⟨∅, constant_profile t 2 true (by decide)⟩
    · have e : gateFun t ⟨GateOp.and, [a]⟩ = readWire t a := by
        funext x; simp [gateFun, GateOp.eval]
      exact ⟨_, by rw [e]; exact read_profile t a⟩
    · have e : gateFun t ⟨GateOp.and, [a, b]⟩ =
          (fun x => bop true (readWire t a x) (readWire t b x)) := by
        funext x; simp [gateFun, GateOp.eval, bop]
      exact ⟨_, by rw [e]; exact bop_profile true t a b⟩
    · simp at h2
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · exact ⟨∅, constant_profile t 2 false (by decide)⟩
    · have e : gateFun t ⟨GateOp.or, [a]⟩ = readWire t a := by
        funext x; simp [gateFun, GateOp.eval]
      exact ⟨_, by rw [e]; exact read_profile t a⟩
    · have e : gateFun t ⟨GateOp.or, [a, b]⟩ =
          (fun x => bop false (readWire t a x) (readWire t b x)) := by
        funext x; simp [gateFun, GateOp.eval, bop]
      exact ⟨_, by rw [e]; exact bop_profile false t a b⟩
    · simp at h2
  · rcases l with _ | ⟨a, l⟩
    · exact ⟨∅, constant_profile t 1 true (by decide)⟩
    · exact ⟨_, not_profile t a⟩

private def Budget (used limit : ℕ) (f f' : F) : Prop :=
  used ≤ limit ∧
    (used = limit → AllUnate f → AllUnate f') ∧
    (used = limit → Good f → Good f') ∧
    (limit ≤ used + 1 → AllUnate f → Good f')

private theorem Budget.combine {a b c k l z : ℕ} {f f₁ f₂ : F}
    (h : Budget (b + k) (a + 1) f f₁) (h' : Budget (c + l) (b + z) f₁ f₂) :
    Budget (c + (l + k)) (a + (z + 1)) f f₂ := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h
  obtain ⟨h₀', h₁', h₂', h₃'⟩ := h'
  refine ⟨by omega, fun he hu => h₁' (by omega) (h₁ (by omega) hu),
    fun he hu => h₂' (by omega) (h₂ (by omega) hu), fun he hu => ?_⟩
  by_cases ht : b + k = a + 1
  · exact h₃' (by omega) (h₁ ht hu)
  · exact h₂' (by omega) (h₃ (by omega) hu)

-- A full step has no overlap. One unit of spare budget allows at most one overlapping wire.
private theorem eliminate_gate (t : ℕ) (g : Gate) (f : F) (R : Finset ℕ)
    (hR : ∀ i ∈ R, i < t + 1) (hf : Tracks f R)
    (hgate : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h2 : g.inputs.length ≤ 2) :
    ∃ R₀ f₀, (∀ i ∈ R₀, i < t) ∧ Tracks f₀ R₀ ∧
      Budget (R₀.card + loss g) (R.card + 1) f f₀ ∧
      ∀ x, f (Function.update x t (gateFun t g x)) = f₀ x := by
  have hl : loss g ≤ 1 := by unfold loss; split <;> decide
  by_cases ht : t ∈ R
  · obtain ⟨S, hb, hc, hq, huq, hs⟩ := gate_profile t g hgate h2
    let T := R.erase t ∪ S
    let D := R.erase t ∩ S
    have he := Finset.card_erase_of_mem ht
    have hpos : 0 < R.card := Finset.card_pos.mpr ⟨t, ht⟩
    have hcards : T.card + D.card = (R.erase t).card + S.card :=
      Finset.card_union_add_card_inter _ _
    have hd0 (h : T.card + loss g = R.card + 1) : Disjoint (R.erase t) S :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (show D.card = 0 by omega))
    have hT := subst_tracks hf hq t
    refine ⟨T, subst f (gateFun t g) t, ?_, hT, ?_, fun _ => rfl⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with h | h
      · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h
        have := hR i hmem
        omega
      · exact hb i h
    · refine ⟨by omega, ?_, ?_, ?_⟩
      · exact fun h hu => subst_all_unate hf hq hu huq (hd0 h)
      · intro h hu
        obtain ⟨hne, hess⟩ := hs (by omega)
        exact subst_good_fresh hf hq huq (hd0 h) hne hess hu
      · intro h hu
        have hD : D.card ≤ 1 := by omega
        by_cases hz : D.Nonempty
        · obtain ⟨k, hk⟩ := hz
          exact one_exception_good hT fun i hik =>
            subst_unate_except_overlap hf hq (hu t) (hu i) (huq i)
              (fun hi => hik (Finset.card_le_one.mp hD i hi k hk))
        · have hd : Disjoint (R.erase t) S :=
            Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hz)
          exact Or.inl (subst_all_unate hf hq hu huq hd)
  · refine ⟨R, f, ?_, hf, ⟨by omega, fun _ h => h, fun _ h => h, fun _ h => Or.inl h⟩, ?_⟩
    · intro i hi
      have := hR i hi
      have : i ≠ t := fun e => ht (e ▸ hi)
      omega
    · intro x
      apply hf
      intro i hi
      have hne : i ≠ t := fun e => ht (e ▸ hi)
      exact Function.update_of_ne hne _ _

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def vals (gs : List Gate) (x : List Bool) : List Bool := gs.foldl step x

private def env (x : List Bool) : W := fun i => x.getD i false

private theorem vals_length (gs : List Gate) (x : List Bool) :
    (vals gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [vals]
  | append_singleton gs g ih =>
    simp only [vals, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (step (vals gs x) g).length = x.length + (gs ++ [g]).length
    simp [step, ih, Nat.add_assoc]

private theorem env_ge (w : List Bool) (i : ℕ) (h : w.length ≤ i) : env w i = false := by
  simp [env, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

private theorem env_append (w : List Bool) (b : Bool) :
    env (w ++ [b]) = Function.update (env w) w.length b := by
  funext i
  by_cases hi : i < w.length
  · have hne := hi.ne
    simp [env, List.getD_eq_getElem?_getD, List.getElem?_append_left hi, Function.update_of_ne hne]
  · by_cases he : i = w.length
    · subst i; simp [env]
    · rw [env_ge _ _ (by simp; omega), Function.update_of_ne he, env_ge _ _ (by omega)]

private theorem env_vals_append (N : ℕ) (gs : List Gate) (g : Gate) (x : List Bool)
    (hx : x.length = N) :
    env (vals (gs ++ [g]) x) = Function.update (env (vals gs x)) (N + gs.length)
      (gateFun (N + gs.length) g (env (vals gs x))) := by
  have hlen : (vals gs x).length = N + gs.length := (vals_length gs x).trans (by rw [hx])
  have he : gateFun (N + gs.length) g (env (vals gs x)) =
      g.op.eval (g.inputs.map fun i => (vals gs x).getD i false) := by
    unfold gateFun
    congr 1
    apply List.map_congr_left
    intro i _
    rw [← hlen]
    by_cases hi : i < (vals gs x).length
    · simp [readWire, env, hi]
    · change readWire (vals gs x).length i (env (vals gs x)) = env (vals gs x) i
      rw [env_ge _ _ (by omega)]
      simp [readWire, hi]
  conv_lhs => simp only [vals, List.foldl_append, List.foldl_cons, List.foldl_nil, step]
  change env (vals gs x ++ _) = _
  rw [env_append, hlen]
  exact congrArg (Function.update (env (vals gs x)) (N + gs.length)) he.symm

private def nots (gs : List Gate) : ℕ := (gs.map loss).sum

private theorem loss_le_nots {gs : List Gate} {g : Gate} (h : g ∈ gs) : loss g ≤ nots gs := by
  induction gs with
  | nil => simp at h
  | cons d ds ih =>
    simp only [nots, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with e | e
    · subst d; omega
    · have := ih e
      unfold nots at this
      omega

private theorem reduce_gates (N : ℕ) (gs : List Gate) (fg : FanInTwo ⟨gs, 0⟩)
    (R : Finset ℕ) (f : F) (hR : ∀ i ∈ R, i < N + gs.length) (hf : Tracks f R) :
    ∃ S q, (∀ i ∈ S, i < N) ∧ Tracks q S ∧
      Budget (S.card + nots gs) (R.card + gs.length) f q ∧
      ∀ x : List Bool, x.length = N → f (env (vals gs x)) = q (env x) := by
  induction gs using List.reverseRecOn generalizing R f with
  | nil =>
    exact ⟨R, f, by simpa using hR, hf,
      ⟨by simp [nots], fun _ h => h, fun _ h => h, fun _ h => Or.inl h⟩, fun _ _ => rfl⟩
  | append_singleton gs g ih =>
    have hgate := fg g (by simp)
    have hf' : FanInTwo ⟨gs, 0⟩ := fun d hd => fg d (by simp [hd])
    have hR' : ∀ i ∈ R, i < (N + gs.length) + 1 := by
      intro i hi
      have hh := hR i hi
      simp only [List.length_append, List.length_singleton] at hh
      omega
    obtain ⟨R₀, f₀, hb, ht, hc, he⟩ :=
      eliminate_gate (N + gs.length) g f R hR' hf hgate.1 hgate.2
    obtain ⟨S, q, hbs, hts, hcs, hes⟩ := ih hf' R₀ f₀ hb ht
    refine ⟨S, q, hbs, hts, ?_, ?_⟩
    · simpa [nots, List.map_append, List.sum_append] using hc.combine hcs
    · intro x hx
      rw [env_vals_append N gs g x hx, he, hes x hx]

private def pick (a b : ℕ) : W := fun i => decide (i = a ∨ i = b)

private theorem oneEach_true {n m : ℕ} (u : Fin n) (v : Fin m) (i : ℕ) :
    (oneEach u v).getD i false = true ↔ (i = u.val ∨ i = n + v.val) := by
  simp only [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_ofFn,
    List.getElem?_ofFn]
  split_ifs <;> simp [Fin.ext_iff] <;> omega

private theorem env_oneEach {n m : ℕ} (u : Fin n) (v : Fin m) :
    env (oneEach u v) = pick u.val (n + v.val) := by
  funext i
  exact Bool.eq_iff_iff.mpr ((oneEach_true u v i).trans (by simp [pick]))

-- If a wire is omitted, changing from that vertex to another vertex flips just one
-- tracked bit. The two directions of separation rule out both signs on that bit.
private theorem missing_nonunate {n m : ℕ} (p : Fin n → ℕ) (r : Fin m → ℕ)
    (hpr : ∀ u v, p u ≠ r v)
    (A : Fin n → Fin m → Bool)
    (hsep : ∀ u u', u ≠ u' → ∃ v, A u v = true ∧ A u' v = false)
    {f : F} {S : Finset ℕ} (ht : Tracks f S)
    (hrep : ∀ u v, f (pick (p u) (r v)) = A u v)
    {u₀ u : Fin n} (hmiss : p u₀ ∉ S) (hu : u ≠ u₀) : ¬ Unate f (p u) := by
  let z (v : Fin m) : W := fun i => decide (i = r v)
  have hz (v : Fin m) : f (z v) = A u₀ v := by
    rw [← hrep u₀ v]
    apply ht
    intro i hi
    have hne : i ≠ p u₀ := fun e => hmiss (e ▸ hi)
    simp [z, pick, hne]
  have ha (v : Fin m) : Apart (p u) (z v) (pick (p u) (r v)) := by
    intro i hi; simp [z, pick, hi]
  intro ⟨sgn, h⟩
  apply (by decide : ¬ (true : Bool) ≤ false)
  cases sgn
  · obtain ⟨v, hv, hv₀⟩ := hsep u u₀ hu
    have hh := h (pick (p u) (r v)) (z v) (ha v).symm
      (by simp [Dir, z, pick, hpr])
    rwa [hrep u v, hz v, hv, hv₀] at hh
  · obtain ⟨v, hv₀, hv⟩ := hsep u₀ u (Ne.symm hu)
    have hh := h (z v) (pick (p u) (r v)) (ha v)
      (by simp [Dir, z, pick, hpr])
    rwa [hrep u v, hz v, hv, hv₀] at hh

private theorem other {n : ℕ} (hn : 2 ≤ n) (u : Fin n) : ∃ v : Fin n, v ≠ u := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  by_cases h : a = u
  · exact ⟨b, fun e => by have he := congrArg Fin.val (e.trans h.symm); simp [a, b] at he⟩
  · exact ⟨a, h⟩

private theorem missing_card {n : ℕ} {p : Fin n → ℕ} {S : Finset ℕ} {f : F}
    (ht : Tracks f S)
    (h : ∀ {u₀ u : Fin n}, p u₀ ∉ S → u ≠ u₀ → ¬ Unate f (p u)) :
    (Finset.univ.filter (fun u => p u ∉ S)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun u hu v hv => ?_
  by_contra hne
  have hu' := (Finset.mem_filter.mp hu).2
  have hv' := (Finset.mem_filter.mp hv).2
  exact h hv' hne (ht.unate_off hu')

private theorem support_count (n m : ℕ) (S : Finset ℕ) :
    n + m ≤ S.card + (Finset.univ.filter (fun u : Fin n => u.val ∉ S)).card +
      (Finset.univ.filter (fun v : Fin m => n + v.val ∉ S)).card := by
  have h₁ := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun u : Fin n => u.val ∈ S)
  have h₂ := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun v : Fin m => n + v.val ∈ S)
  rw [Finset.card_univ, Fintype.card_fin] at h₁ h₂
  have h₃ : (Finset.univ.filter (fun u : Fin n => u.val ∈ S)).card ≤ (S.filter (· < n)).card := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, u.isLt⟩
  have h₄ : (Finset.univ.filter (fun v : Fin m => n + v.val ∈ S)).card ≤
      (S.filter (¬ · < n)).card := by
    have hinj : Function.Injective (fun v : Fin m => n + v.val) :=
      fun _ _ e => Fin.ext (Nat.add_left_cancel e)
    rw [← Finset.card_image_of_injective _ hinj]
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, by omega⟩
  have h₅ := Finset.card_filter_add_card_filter_not (s := S) (· < n)
  omega

private theorem prove (n m : ℕ) (A : Fin n → Fin m → Bool) (C : Circuit)
    (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hrow : ∀ u u' : Fin n, u ≠ u' → ∃ v, A u v = true ∧ A u' v = false)
    (hcol : ∀ v v' : Fin m, v ≠ v' → ∃ u, A u v = true ∧ A u v' = false)
    (hfan : FanInTwo C) (hrep : Represents A C)
    (hno : ¬ RepSizeAtMost A (n + m - 1)) : n + m ≤ C.size := by
  by_contra hsmall
  change ¬ n + m ≤ C.gates.length at hsmall
  have hsize : C.gates.length ≤ n + m - 1 := by omega
  have hpos : 0 < nots C.gates := by
    by_contra hnp
    have hz : nots C.gates = 0 := by omega
    apply hno
    refine ⟨C, ?_, hsize, hrep⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    refine ⟨?_, hlen⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have hl := loss_le_nots hg
      simp [loss, h, isNot, hz] at hl
  have hout : C.output < n + m + C.gates.length := by
    by_contra hb
    let u : Fin n := ⟨0, by omega⟩
    obtain ⟨u', hu'⟩ := other hn u
    obtain ⟨v, hv, _⟩ := hrow u u' (Ne.symm hu')
    have he : C.eval (oneEach u v) = false := by
      apply env_ge
      change (vals C.gates (oneEach u v)).length ≤ C.output
      simpa [vals_length, oneEach] using Nat.le_of_not_gt hb
    rw [hrep u v, hv] at he
    contradiction
  let f : F := fun x => x C.output
  have hfu : AllUnate f := by
    intro i
    refine ⟨true, fun x y ha hd => ?_⟩
    by_cases hi : C.output = i
    · simpa [f, Dir, hi] using hd
    · exact le_of_eq (ha _ hi)
  obtain ⟨S, q, hS, htrack, hBudget, hq⟩ := reduce_gates (n + m) C.gates
    (fun g hg => hfan g hg) {C.output} f (by simpa) (by intro x y h; exact h _ (by simp))
  have hrepr (u : Fin n) (v : Fin m) : q (pick u.val (n + v.val)) = A u v := by
    rw [← env_oneEach u v, ← hq _ (by simp [oneEach])]
    exact hrep u v
  have hdisj (u : Fin n) (v : Fin m) : u.val ≠ n + v.val := by
    have := u.isLt
    omega
  let Mr := Finset.univ.filter (fun u : Fin n => u.val ∉ S)
  let Mc := Finset.univ.filter (fun v : Fin m => n + v.val ∉ S)
  have hru {u₀ u : Fin n} (hmiss : u₀.val ∉ S) (hu : u ≠ u₀) : ¬ Unate q u.val :=
    missing_nonunate Fin.val (fun v => n + v.val) hdisj A hrow
      htrack hrepr hmiss hu
  have hcu {v₀ v : Fin m} (hmiss : n + v₀.val ∉ S) (hv : v ≠ v₀) :
      ¬ Unate q (n + v.val) :=
    missing_nonunate (fun v => n + v.val) Fin.val
      (fun v u => Ne.symm (hdisj u v)) (fun v u => A u v) hcol htrack
      (fun v u => by
        have he : pick (n + v.val) u.val = pick u.val (n + v.val) := by
          funext i; simp only [pick, or_comm]
        rw [he]
        exact hrepr u v)
      hmiss hv
  have hr₁ : Mr.card ≤ 1 := missing_card htrack (fun hm hu => hru hm hu)
  have hc₁ : Mc.card ≤ 1 := missing_card htrack (fun hm hv => hcu hm hv)
  have hcount : n + m ≤ S.card + Mr.card + Mc.card := support_count n m S
  rw [Finset.card_singleton] at hBudget
  obtain ⟨hb, hall, _, hnear⟩ := hBudget
  have hun : ¬ AllUnate q := by
    intro h
    have hp : 0 < Mr.card ∨ 0 < Mc.card := by omega
    rcases hp with hp | hp
    · obtain ⟨r, hr⟩ := Finset.card_pos.mp hp
      obtain ⟨u, hu⟩ := other hn r
      exact hru (Finset.mem_filter.mp hr).2 hu (h u.val)
    · obtain ⟨c, hc⟩ := Finset.card_pos.mp hp
      obtain ⟨v, hv⟩ := other hm c
      exact hcu (Finset.mem_filter.mp hc).2 hv (h (n + v.val))
  have htight : S.card + nots C.gates ≠ 1 + C.gates.length := fun h => hun (hall h hfu)
  have hgood := hnear (by omega) hfu
  have hboth : Mr.card = 1 ∧ Mc.card = 1 := by omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < Mr.card)
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < Mc.card)
  rcases hgood with h | ⟨i, hi, hei⟩
  · exact hun h
  · have him : i ∈ S := htrack.essential_mem hei
    have hib := hS i him
    by_cases hin : i < n
    · let u : Fin n := ⟨i, hin⟩
      have hne : u ≠ r := by
        intro e
        apply (Finset.mem_filter.mp hr).2
        exact (congrArg Fin.val e) ▸ him
      exact hru (Finset.mem_filter.mp hr).2 hne hi
    · let v : Fin m := ⟨i - n, by omega⟩
      have heq : n + v.val = i := by change n + (i - n) = i; omega
      have hne : v ≠ c := by
        intro e
        apply (Finset.mem_filter.mp hc).2
        rw [← e, heq]
        exact him
      exact hcu (Finset.mem_filter.mp hc).2 hne (heq.symm ▸ hi)

end PEqualNP.Outside.L_meta_19158.Crown.H25770

theorem PEqualNP.Outside.L_meta_19158.Crown.D25770 :
    ∀ (n m : ℕ) (A : Fin n → Fin m → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ n → 2 ≤ m → (∀ u u' : Fin n, u ≠ u' → ∃ v, A u v = true ∧ A u' v = false) → (∀ v v' : Fin m, v ≠ v' → ∃ u, A u v = true ∧ A u v' = false) → PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents A C → ¬ PEqualNP.Represents.RepSizeAtMost A (n + m - 1) → n + m ≤ C.size := by
  exact PEqualNP.Outside.L_meta_19158.Crown.H25770.prove

namespace PEqualNP.Outside.L_meta_19158.Crown.D7626

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem run_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    run (gs ++ [g]) x = run gs x ++ [g.op.eval (g.inputs.map fun i => (run gs x).getD i false)] := by
  simp [run, List.foldl_append]

theorem run_length (gs : List Gate) (x : List Bool) : (run gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => rw [run_snoc]; simp [ih]; omega

theorem getD_lt (l : List Bool) (b : Bool) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t false = l.getD t false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_at (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ltz {α : Type} (z : α) (l : List α) (b : α) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t z = l.getD t z := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_at' {α : Type} (z : α) (l : List α) (b : α) : (l ++ [b]).getD l.length z = b := by
  simp [List.getD_eq_getElem?_getD]

theorem run_prefix (gs hs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length + gs.length) :
    (run (gs ++ hs) x).getD i false = (run gs x).getD i false := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    rw [← List.append_assoc, run_snoc, getD_ltz false _ _ _ (by
      rw [run_length, List.length_append]; omega), ih]

theorem run_input (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (run gs x).getD i false = x.getD i false := by
  have := run_prefix [] gs x i (by simpa using hi)
  simpa [run] using this

theorem run_gate (gs : List Gate) (x : List Bool) : ∀ (j : ℕ) (hj : j < gs.length),
    (run gs x).getD (x.length + j) false = gs[j].op.eval (gs[j].inputs.map fun i =>
      if i < x.length + j then (run gs x).getD i false else false) := by
  induction gs using List.reverseRecOn with
  | nil => intro j hj; simp at hj
  | append_singleton gs g ih =>
    intro j hj
    have hlen : (run gs x).length = x.length + gs.length := run_length gs x
    have same : ∀ (k : ℕ), k ≤ gs.length → ∀ l : List ℕ,
        (l.map fun i => if i < x.length + k then (run (gs ++ [g]) x).getD i false else false) =
        l.map fun i => if i < x.length + k then (run gs x).getD i false else false := by
      intro k hk l
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · exact run_prefix gs [g] x i (by omega)
      · rfl
    rcases Nat.lt_or_ge j gs.length with h | h
    · rw [List.getElem_append_left h, same j (by omega), run_prefix gs [g] x _ (by omega)]
      exact ih j h
    · have hjj : j = gs.length := by simp at hj; omega
      subst hjj
      have hg : (gs ++ [g])[gs.length] = g := by simp
      rw [hg, same _ le_rfl, run_snoc, ← hlen, getD_at']
      congr 1
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · rfl
      · exact List.getD_eq_default _ _ (by omega)



theorem mono (gs : List Gate) (x y : List Bool) (hl : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true)
    (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ i, (run gs x).getD i false = true → (run gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => intro i hi; exact h i hi
  | append_singleton gs g ih =>
    intro i hi
    have ih' := ih (fun g hg' => hg g (by simp [hg']))
    have l1 := run_length gs x
    have l2 := run_length gs y
    rw [run_snoc] at hi ⊢
    rcases Nat.lt_trichotomy i (x.length + gs.length) with hlt | heq | hgt
    · rw [getD_lt _ _ _ (by omega)] at hi ⊢; exact ih' i hi
    · have e1 : i = (run gs x).length := by omega
      have e2 : i = (run gs y).length := by omega
      have hi' : g.op.eval (g.inputs.map fun i => (run gs x).getD i false) = true := by
        rw [← getD_at (run gs x) (g.op.eval (g.inputs.map fun i => (run gs x).getD i false)), ← e1]
        exact hi
      rw [e2, getD_at]
      rcases hg g (by simp) with ho | ho
      · rw [ho] at hi' ⊢
        simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id] at hi' ⊢
        exact fun q hq => ih' q (hi' q hq)
      · rw [ho] at hi' ⊢
        simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id] at hi' ⊢
        obtain ⟨q, h1, h2⟩ := hi'
        exact ⟨q, h1, ih' q h2⟩
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi; cases hi

theorem det : ∀ (gs : List Gate) (N : ℕ), (∀ g ∈ gs, g.inputs.length ≤ 2) → ∀ S : Finset ℕ, ∃ S' : Finset ℕ, S'.card ≤ S.card + gs.length ∧
    ∀ x y : List Bool, x.length = N → y.length = N → (∀ w ∈ S', x.getD w false = y.getD w false) → ∀ w ∈ S, (run gs x).getD w false = (run gs y).getD w false := by
  intro gs
  induction gs with
  | nil => intro N _ S; exact ⟨S, by simp, fun x y _ _ h => h⟩
  | cons g gs ih =>
    intro N hg S
    obtain ⟨T, hT, hd⟩ := ih (N + 1) (fun g' h' => hg g' (List.mem_cons_of_mem _ h')) S
    have step : ∀ x y : List Bool, x.length = N → y.length = N → (∀ w ∈ T, w ≠ N → x.getD w false = y.getD w false) →
        (N ∈ T → ∀ w ∈ g.inputs, x.getD w false = y.getD w false) → ∀ w ∈ S, (run (g :: gs) x).getD w false = (run (g :: gs) y).getD w false := by
      intro x y hx hy h1 h2
      refine hd (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) (y ++ [g.op.eval (g.inputs.map fun i => y.getD i false)]) (by simp [hx]) (by simp [hy]) ?_
      intro w hw
      rcases Nat.lt_trichotomy w N with h | h | h
      · rw [getD_lt _ _ _ (by omega), getD_lt _ _ _ (by omega)]
        exact h1 w hw (by omega)
      · subst h
        have e1 : (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]).getD w false = g.op.eval (g.inputs.map fun i => x.getD i false) := by
          rw [← hx]; exact getD_at _ _
        have e2 : (y ++ [g.op.eval (g.inputs.map fun i => y.getD i false)]).getD w false = g.op.eval (g.inputs.map fun i => y.getD i false) := by
          rw [← hy]; exact getD_at _ _
        rw [e1, e2, List.map_congr_left fun i hi => h2 hw i hi]
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    by_cases hN : N ∈ T
    · refine ⟨T.erase N ∪ g.inputs.toFinset, ?_, fun x y hx hy h => step x y hx hy (fun w hw hne => h w ?_) (fun _ w hw => h w ?_)⟩
      · have e1 := Finset.card_union_le (T.erase N) g.inputs.toFinset
        have e2 := Finset.card_erase_add_one hN
        have e3 := List.toFinset_card_le g.inputs
        have e4 := hg g List.mem_cons_self
        simp only [List.length_cons]
        omega
      · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hw⟩)
      · exact Finset.mem_union_right _ (List.mem_toFinset.2 hw)
    · refine ⟨T, by simp only [List.length_cons]; omega, fun x y hx hy h => step x y hx hy (fun w hw _ => h w hw) (fun h' => absurd h' hN)⟩




def rv (w : List Bool) : Bool ⊕ ℕ → Bool
  | .inl b => b
  | .inr t => w.getD t false

def fok (g : Gate) : Prop := (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

theorem rv_ext (hs e : List Gate) (y : List Bool) (r : Bool ⊕ ℕ) (h : ∀ t, r = .inr t → t < y.length + hs.length) :
    rv (run (hs ++ e) y) r = rv (run hs y) r := by
  rcases r with b | t
  · rfl
  · exact run_prefix _ _ _ _ (h t rfl)

theorem emit (N : ℕ) (hs : List Gate) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (rs : List (Bool ⊕ ℕ)) (hl : rs.length ≤ 2) (hv : ∀ r ∈ rs, ∀ t, r = .inr t → t < N + hs.length) :
    ∃ (r : Bool ⊕ ℕ) (e : List Gate), e.length ≤ 1 ∧ (∀ g ∈ e, fok g) ∧ (∀ t, r = .inr t → t < N + hs.length + e.length) ∧
      ∀ y : List Bool, y.length = N → rv (run (hs ++ e) y) r = op.eval (rs.map (rv (run hs y))) := by
  have keep : ∀ r : Bool ⊕ ℕ, (∀ t, r = .inr t → t < N + hs.length) → (∀ y : List Bool, y.length = N → rv (run hs y) r = op.eval (rs.map (rv (run hs y)))) →
      ∃ (r : Bool ⊕ ℕ) (e : List Gate), e.length ≤ 1 ∧ (∀ g ∈ e, fok g) ∧ (∀ t, r = .inr t → t < N + hs.length + e.length) ∧
        ∀ y : List Bool, y.length = N → rv (run (hs ++ e) y) r = op.eval (rs.map (rv (run hs y))) := by
    intro r h1 h2
    exact ⟨r, [], by simp, by simp, by simpa using h1, fun y hy => by rw [List.append_nil]; exact h2 y hy⟩
  have add : ∀ g : Gate, fok g → (∀ y : List Bool, y.length = N → g.op.eval (g.inputs.map fun i => (run hs y).getD i false) = op.eval (rs.map (rv (run hs y)))) →
      ∃ (r : Bool ⊕ ℕ) (e : List Gate), e.length ≤ 1 ∧ (∀ g ∈ e, fok g) ∧ (∀ t, r = .inr t → t < N + hs.length + e.length) ∧
        ∀ y : List Bool, y.length = N → rv (run (hs ++ e) y) r = op.eval (rs.map (rv (run hs y))) := by
    intro g h1 h2
    refine ⟨.inr (N + hs.length), [g], by simp, by simpa using h1, ?_, fun y hy => ?_⟩
    · intro t ht
      cases ht
      simp
    · have : N + hs.length = (run hs y).length := by rw [run_length, hy]
      simp only [rv]
      rw [run_snoc, this, getD_at]
      exact h2 y hy
  rcases rs with _ | ⟨r, _ | ⟨s, _ | ⟨u, rs⟩⟩⟩
  · rcases hop with rfl | rfl
    · exact keep (.inl true) (by simp) (by intro y _; rfl)
    · exact keep (.inl false) (by simp) (by intro y _; rfl)
  · have hr := hv r (by simp)
    rcases hop with rfl | rfl
    · exact keep r hr (by intro y _; simp [GateOp.eval])
    · exact keep r hr (by intro y _; simp [GateOp.eval])
  · have hr := hv r (by simp)
    have hs' := hv s (by simp)
    rcases hop with rfl | rfl
    · rcases r with b | t
      · cases b
        · exact keep (.inl false) (by simp) (by intro y _; simp [GateOp.eval, rv])
        · exact keep s hs' (by intro y _; simp [GateOp.eval, rv])
      · rcases s with b | q
        · cases b
          · exact keep (.inl false) (by simp) (by intro y _; simp [GateOp.eval, rv])
          · exact keep (.inr t) hr (by intro y _; simp [GateOp.eval, rv])
        · exact add ⟨GateOp.and, [t, q]⟩ ⟨by simp, by simp⟩ (by intro y _; simp [GateOp.eval, rv])
    · rcases r with b | t
      · cases b
        · exact keep s hs' (by intro y _; simp [GateOp.eval, rv])
        · exact keep (.inl true) (by simp) (by intro y _; simp [GateOp.eval, rv])
      · rcases s with b | q
        · cases b
          · exact keep (.inr t) hr (by intro y _; simp [GateOp.eval, rv])
          · exact keep (.inl true) (by simp) (by intro y _; simp [GateOp.eval, rv])
        · exact add ⟨GateOp.or, [t, q]⟩ ⟨by simp, by simp⟩ (by intro y _; simp [GateOp.eval, rv])
  · simp at hl


theorem engine3 {X : Type} (n M : ℕ) (C : Circuit) (src tgt : X → List Bool) (hsrc : ∀ x, (src x).length = n) (htgt : ∀ x, (tgt x).length = M) (F : Finset ℕ)
    (hC : PEqualNP.MetaComplexity.Monotone2 C)
    (h0 : ∀ w < n, (∃ b, ∀ x, (src x).getD w false = b) ∨ ∃ t, t < M ∧ ∀ x, (src x).getD w false = (tgt x).getD t false)
    (hne : ¬∃ b, ∀ x, C.eval (src x) = b)
    (hF : ∀ j ∈ F, j < C.gates.length ∧ ((∃ b, ∀ x, (run C.gates (src x)).getD (n + j) false = b) ∨
      ∃ w < n + j, ∀ x, (run C.gates (src x)).getD (n + j) false = (run C.gates (src x)).getD w false)) :
    ∃ D : Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧ D.size + F.card ≤ C.size ∧ ∀ x, D.eval (tgt x) = C.eval (src x) := by
  classical
  have key : ∀ k, k ≤ C.gates.length → ∃ (hs : List Gate) (m : ℕ → Bool ⊕ ℕ), (∀ g ∈ hs, fok g) ∧ hs.length + (F.filter fun j => j < k).card ≤ k ∧
      (∀ w t, w < n + k → m w = .inr t → t < M + hs.length) ∧
      ∀ x : X, ∀ w < n + k, (run C.gates (src x)).getD w false = rv (run hs (tgt x)) (m w) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], fun w => if h : ∃ t, t < M ∧ ∀ x, (src x).getD w false = (tgt x).getD t false then .inr h.choose else if hb : ∃ b, ∀ x, (src x).getD w false = b then .inl hb.choose else .inl false, by simp, by simp, ?_, ?_⟩
      · intro w t hw ht
        beta_reduce at ht
        split_ifs at ht with h1 h2
        cases ht
        simpa using h1.choose_spec.1
      · intro x w hw
        simp only [Nat.add_zero] at hw
        rw [run_input _ _ _ (by rw [hsrc]; exact hw)]
        beta_reduce
        split_ifs with h1 h2
        · exact h1.choose_spec.2 x
        · exact h2.choose_spec x
        · rcases h0 w hw with h | h
          · exact absurd h h2
          · exact absurd h h1
    | succ k ih =>
      intro hk
      obtain ⟨hs, m, h1, h2, h3, h4⟩ := ih (by omega)
      have hk' : k < C.gates.length := by omega
      -- extend with a value for wire `n + k`
      have fin : ∀ (r : Bool ⊕ ℕ) (e : List Gate), (∀ g ∈ e, fok g) → (∀ t, r = .inr t → t < M + hs.length + e.length) → e.length + (if k ∈ F then 1 else 0) ≤ 1 →
          (∀ x : X, (run C.gates (src x)).getD (n + k) false = rv (run (hs ++ e) (tgt x)) r) →
          ∃ (hs : List Gate) (m : ℕ → Bool ⊕ ℕ), (∀ g ∈ hs, fok g) ∧ hs.length + (F.filter fun j => j < k + 1).card ≤ k + 1 ∧
      (∀ w t, w < n + (k + 1) → m w = .inr t → t < M + hs.length) ∧
      ∀ x : X, ∀ w < n + (k + 1), (run C.gates (src x)).getD w false = rv (run hs (tgt x)) (m w) := by
        intro r e he hr hlen hval
        refine ⟨hs ++ e, Function.update m (n + k) r, ?_, ?_, ?_, ?_⟩
        · intro g hg
          rcases List.mem_append.1 hg with hg | hg
          · exact h1 g hg
          · exact he g hg
        · have e1 : (F.filter fun j => j < k + 1) ⊆ (F.filter fun j => j < k) ∪ (if k ∈ F then {k} else ∅) := by
            intro j hj
            rw [Finset.mem_filter] at hj
            rcases Nat.lt_or_ge j k with h | h
            · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj.1, h⟩)
            · have : j = k := by omega
              subst this
              rw [if_pos hj.1]; simp
          have e2 := (Finset.card_le_card e1).trans (Finset.card_union_le _ _)
          rw [List.length_append]
          by_cases hkF : k ∈ F
          · rw [if_pos hkF] at e2 hlen
            rw [Finset.card_singleton] at e2
            omega
          · rw [if_neg hkF] at e2 hlen
            rw [Finset.card_empty] at e2
            omega
        · intro w t hw ht
          rw [List.length_append]
          by_cases hwe : w = n + k
          · subst hwe; rw [Function.update_self] at ht
            have := hr t ht; omega
          · rw [Function.update_of_ne hwe] at ht
            have := h3 w t (by omega) ht; omega
        · intro x w hw
          by_cases hwe : w = n + k
          · subst hwe; rw [Function.update_self]; exact hval x
          · rw [Function.update_of_ne hwe, h4 x w (by omega)]
            refine (rv_ext hs e (tgt x) (m w) fun t ht => ?_).symm
            have := h3 w t (by omega) ht
            rw [htgt]; exact this
      by_cases hkF : k ∈ F
      · rcases (hF k hkF).2 with ⟨b, hb⟩ | ⟨w, hw, hb⟩
        · exact fin (.inl b) [] (by simp) (by simp) (by simp [hkF]) (fun x => hb x)
        · refine fin (m w) [] (by simp) (fun t ht => by simpa using h3 w t hw ht) (by simp [hkF]) (fun x => ?_)
          rw [List.append_nil, ← h4 x w hw]
          exact hb x
      · have hg := hC _ (List.getElem_mem hk')
        have hop : C.gates[k].op = GateOp.and ∨ C.gates[k].op = GateOp.or := by simpa using hg.1
        let m' : ℕ → Bool ⊕ ℕ := fun i => if i < n + k then m i else .inl false
        obtain ⟨r, e, e1, e2, e3, e4⟩ := emit M hs C.gates[k].op hop (C.gates[k].inputs.map m') (by rw [List.length_map]; exact hg.2) (by
          intro r hr t ht
          obtain ⟨i, _, rfl⟩ := List.mem_map.1 hr
          simp only [m'] at ht
          split_ifs at ht with h
          exact h3 i t h ht)
        refine fin r e e2 e3 (by simp [hkF]; exact e1) (fun x => ?_)
        rw [e4 _ (htgt x)]
        have rg := run_gate C.gates (src x) k hk'
        rw [hsrc] at rg
        rw [rg, List.map_map]
        congr 1
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp, m']
        split_ifs with h
        · exact h4 x i h
        · rfl
  obtain ⟨hs, m, h1, h2, h3, h4⟩ := key C.gates.length le_rfl
  have hFc : (F.filter fun j => j < C.gates.length) = F := Finset.filter_true_of_mem fun j hj => (hF j hj).1
  rw [hFc] at h2
  have hout : C.output < n + C.gates.length := by
    by_contra h
    refine hne ⟨false, fun x => ?_⟩
    change (run C.gates (src x)).getD C.output false = false
    rw [List.getD_eq_default _ _ (by rw [run_length, hsrc]; omega)]
  have hev : ∀ x, C.eval (src x) = rv (run hs (tgt x)) (m C.output) := fun x => h4 x _ hout
  rcases hm : m C.output with b | t
  · exact absurd ⟨b, fun x => by rw [hev, hm]; rfl⟩ hne
  · refine ⟨⟨hs, t⟩, ?_, h2, fun x => ?_⟩
    · intro g hg
      exact ⟨by simpa using (h1 g hg).1, (h1 g hg).2⟩
    · have := hev x
      rw [hm] at this
      exact this.symm


def rd (A B : ℕ → ℕ) (k w : ℕ) : Prop := A k = w ∨ B k = w

def pt (n u v : ℕ) : ℕ → Bool := fun k => decide (k = u ∨ k = n + v)

def Tg (n m : ℕ) (A B : ℕ → ℕ) (An : ℕ → Bool) (i j : ℕ) : Prop :=
  i < n ∧ j < m ∧ An j = false ∧ ((A j = i ∧ B j = n + i) ∨ (A j = n + i ∧ B j = i)) ∧
    ∀ k < m, (rd A B k i ∨ rd A B k (n + i)) → k = j

def Kill (n : ℕ) (V : (ℕ → Bool) → ℕ → Bool) (i j : ℕ) : Prop :=
  (∃ b, ∀ u v, u < n → v < n → u ≠ i → v ≠ i → V (pt n u v) (n + n + j) = b) ∨
    ∃ w < n + n + j, ∀ u v, u < n → v < n → u ≠ i → v ≠ i → V (pt n u v) (n + n + j) = V (pt n u v) w

theorem core (n : ℕ) (hn : 3 ≤ n) (m : ℕ) (A B : ℕ → ℕ) (An : ℕ → Bool) (V : (ℕ → Bool) → ℕ → Bool) (o : ℕ)
    (hA : ∀ j < m, A j < n + n + j) (hB : ∀ j < m, B j < n + n + j) (hAB : ∀ j < m, A j ≠ B j)
    (v0 : ∀ P k, k < n + n → V P k = P k)
    (v1 : ∀ P j, j < m → V P (n + n + j) = if An j = true then V P (A j) && V P (B j) else V P (A j) || V P (B j))
    (ho : o < n + n + m)
    (hf : ∀ u v, u < n → v < n → V (pt n u v) o = decide (u ≠ v))
    (irr : ∀ j < m, ∀ w < n + n + j, ¬∀ u v, u < n → v < n → V (pt n u v) (n + n + j) = V (pt n u v) w) :
    ∃ i < n, ∃ a b c, a < m ∧ b < m ∧ c < m ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Kill n V i a ∧ Kill n V i b ∧ Kill n V i c := by
  classical
  -- monotonicity
  have mono : ∀ (P Q : ℕ → Bool), (∀ k, P k = true → Q k = true) → ∀ w < n + n + m, V P w = true → V Q w = true := by
    intro P Q hPQ w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hw h
      by_cases hwn : w < n + n
      · rw [v0 _ _ hwn] at h ⊢; exact hPQ _ h
      · obtain ⟨j, rfl⟩ : ∃ j, w = n + n + j := ⟨w - (n + n), by omega⟩
        have hj : j < m := by omega
        have a1 := hA j hj
        have b1 := hB j hj
        rw [v1 _ _ hj] at h ⊢
        split_ifs at h ⊢ with hAn
        · rw [Bool.and_eq_true] at h ⊢
          exact ⟨ih _ a1 (by omega) h.1, ih _ b1 (by omega) h.2⟩
        · rw [Bool.or_eq_true] at h ⊢
          exact h.imp (ih _ a1 (by omega)) (ih _ b1 (by omega))
  -- replacement
  have rep : ∀ (Hd : ℕ → Prop) (P Q : ℕ → Bool), (∀ k < n + n, ¬Hd k → P k = Q k) →
      (∀ j < m, ¬Hd (n + n + j) → (Hd (A j) ∨ Hd (B j)) → V P (n + n + j) = V Q (n + n + j)) →
      ∀ w < n + n + m, ¬Hd w → V P w = V Q w := by
    intro Hd P Q h1 h2 w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hw hH
      by_cases hwn : w < n + n
      · rw [v0 _ _ hwn, v0 _ _ hwn]; exact h1 _ hwn hH
      · obtain ⟨j, rfl⟩ : ∃ j, w = n + n + j := ⟨w - (n + n), by omega⟩
        have hj : j < m := by omega
        have a1 := hA j hj
        have b1 := hB j hj
        by_cases hr : Hd (A j) ∨ Hd (B j)
        · exact h2 j hj hH hr
        · rw [not_or] at hr
          rw [v1 _ _ hj, v1 _ _ hj, ih _ a1 (by omega) hr.1, ih _ b1 (by omega) hr.2]
  -- single inputs give false
  have row1 : ∀ u < n, V (fun k => decide (k = u)) o = false := by
    intro u hu
    by_contra h
    have h1 := mono (fun k => decide (k = u)) (pt n u u) (by
      intro k hk
      have : k = u := by simpa using hk
      simp [pt, this]) o ho (by simpa using h)
    rw [hf u u hu hu] at h1
    simp at h1
  have col1 : ∀ v < n, V (fun k => decide (k = n + v)) o = false := by
    intro v hv
    by_contra h
    have h1 := mono (fun k => decide (k = n + v)) (pt n v v) (by
      intro k hk
      have : k = n + v := by simpa using hk
      simp [pt, this]) o ho (by simpa using h)
    rw [hf v v hv hv] at h1
    simp at h1
  -- the output is a gate, and it is false at equal points
  obtain ⟨jo, hjo, rfl⟩ : ∃ jo, jo < m ∧ o = n + n + jo := by
    by_cases h : o < n + n
    · exfalso
      by_cases h2 : o < n
      · have := hf o o h2 h2
        rw [v0 _ _ h] at this
        simp [pt] at this
      · have := hf (o - n) (o - n) (by omega) (by omega)
        rw [v0 _ _ h] at this
        have e : o = n + (o - n) := by omega
        simp only [pt, ← e] at this
        simp at this
    · exact ⟨o - (n + n), by omega, by omega⟩
  -- zero wires on the smaller domain
  let Z : ℕ → ℕ → Prop := fun i w => ∀ u v, u < n → v < n → u ≠ i → v ≠ i → V (pt n u v) w = false
  have zr : ∀ i < n, Z i i := by
    intro i hi u v hu hv hui hvi
    rw [v0 _ _ (by omega)]
    simp only [pt, decide_eq_false_iff_not, not_or]
    omega
  have zc : ∀ i < n, Z i (n + i) := by
    intro i hi u v hu hv hui hvi
    rw [v0 _ _ (by omega)]
    simp only [pt, decide_eq_false_iff_not, not_or]
    omega
  have kr : ∀ i j w, j < m → rd A B j w → Z i w → Kill n V i j := by
    intro i j w hj hr hz
    have a1 := hA j hj
    have b1 := hB j hj
    by_cases hAn : An j = true
    · left
      refine ⟨false, fun u v hu hv hui hvi => ?_⟩
      rw [v1 _ _ hj, if_pos hAn]
      rcases hr with rfl | rfl
      · rw [hz u v hu hv hui hvi]; rfl
      · rw [hz u v hu hv hui hvi, Bool.and_false]
    · right
      rcases hr with rfl | rfl
      · refine ⟨B j, b1, fun u v hu hv hui hvi => ?_⟩
        rw [v1 _ _ hj, if_neg hAn, hz u v hu hv hui hvi, Bool.false_or]
      · refine ⟨A j, a1, fun u v hu hv hui hvi => ?_⟩
        rw [v1 _ _ hj, if_neg hAn, hz u v hu hv hui hvi, Bool.or_false]
  have zor : ∀ i j, j < m → An j = false → Z i (A j) → Z i (B j) → Z i (n + n + j) := by
    intro i j hj hAn h1 h2 u v hu hv hui hvi
    rw [v1 _ _ hj, if_neg (by simp [hAn]), h1 u v hu hv hui hvi, h2 u v hu hv hui hvi]; rfl
  -- a pair gate OR(r_i, c_i) is true at (i, i), so it is not the output
  have orii : ∀ i j, i < n → j < m → An j = false → (rd A B j i ∨ rd A B j (n + i)) → V (pt n i i) (n + n + j) = true := by
    intro i j hi hj hAn hr
    have p1 : V (pt n i i) i = true := by rw [v0 _ _ (by omega)]; simp [pt]
    have p2 : V (pt n i i) (n + i) = true := by rw [v0 _ _ (by omega)]; simp [pt]
    rw [v1 _ _ hj, if_neg (by simp [hAn]), Bool.or_eq_true]
    rcases hr with (h | h) | (h | h)
    · exact Or.inl (by rw [h]; exact p1)
    · exact Or.inr (by rw [h]; exact p1)
    · exact Or.inl (by rw [h]; exact p2)
    · exact Or.inr (by rw [h]; exact p2)
  have notout : ∀ i j, i < n → j < m → An j = false → (rd A B j i ∨ rd A B j (n + i)) → j ≠ jo := by
    rintro i j hi hj hAn hr rfl
    have h1 := orii i j hi hj hAn hr
    rw [hf i i hi hi] at h1
    simp at h1
  -- each input is seen with its partner off
  have seesC : ∀ i < n, ∃ P Q : ℕ → Bool, (∀ k, k ≠ n + i → P k = Q k) ∧ P i = false ∧ Q i = false ∧ V P (n + n + jo) ≠ V Q (n + n + jo) := by
    intro i hi
    obtain ⟨u, hu, hui⟩ : ∃ u < n, u ≠ i := by
      by_cases h : i = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    refine ⟨pt n u i, fun k => decide (k = u), ?_, ?_, ?_, ?_⟩
    · intro k hk; simp [pt, hk]
    · simp only [pt, decide_eq_false_iff_not, not_or]; omega
    · simp only [decide_eq_false_iff_not]; omega
    · rw [hf u i hu hi, row1 u hu]; simp [hui]
  have seesR : ∀ i < n, ∃ P Q : ℕ → Bool, (∀ k, k ≠ i → P k = Q k) ∧ P (n + i) = false ∧ Q (n + i) = false ∧ V P (n + n + jo) ≠ V Q (n + n + jo) := by
    intro i hi
    obtain ⟨v, hv, hvi⟩ : ∃ v < n, v ≠ i := by
      by_cases h : i = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    refine ⟨pt n i v, fun k => decide (k = n + v), ?_, ?_, ?_, ?_⟩
    · intro k hk; simp [pt, hk]
    · simp only [pt, decide_eq_false_iff_not, not_or]; omega
    · simp only [decide_eq_false_iff_not]; omega
    · rw [hf i v hi hv, col1 v hv]; simp [Ne.symm hvi]
  -- two readers of a raw input of the first gate outside the pair gates
  have raw : ∀ (i x y h g : ℕ), i < n → ((x = i ∧ y = n + i) ∨ (x = n + i ∧ y = i)) → h < m → g < m → h ≠ g → rd A B h x → rd A B g x →
      (∀ a, rd A B h a → a < n + n ∨ ∃ i' j, a = n + n + j ∧ Tg n m A B An i' j) →
      (∃ P Q : ℕ → Bool, (∀ k, k ≠ y → P k = Q k) ∧ P x = false ∧ Q x = false ∧ V P (n + n + jo) ≠ V Q (n + n + jo)) →
      ∃ i < n, ∃ a b c, a < m ∧ b < m ∧ c < m ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Kill n V i a ∧ Kill n V i b ∧ Kill n V i c := by
    intro i x y h g hi hxy hh hg hhg rhx rgx hat hsee
    have zx : Z i x := by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact zr _ hi; exact zc _ hi]
    have zy : Z i y := by rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact zc _ hi; exact zr _ hi]
    have hxN : x < n + n := by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hyN : y < n + n := by rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    have hne : x ≠ y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    by_cases h3 : ∃ k < m, (rd A B k x ∨ rd A B k y) ∧ k ≠ h ∧ k ≠ g
    · obtain ⟨k, hk, hr, k1, k2⟩ := h3
      refine ⟨i, hi, h, g, k, hh, hg, hk, hhg, Ne.symm k1, Ne.symm k2, kr i h x hh rhx zx, kr i g x hg rgx zx, ?_⟩
      exact hr.elim (fun r => kr i k x hk r zx) (fun r => kr i k y hk r zy)
    push Not at h3
    have only : ∀ k < m, (rd A B k x ∨ rd A B k y) → k = h ∨ k = g := by
      intro k hk hr
      by_contra hc
      rw [not_or] at hc
      exact hc.2 (h3 k hk hr hc.1)
    obtain ⟨P, Q, pq, px, qx, hdiff⟩ := hsee
    -- operands of a gate reading both
    have both : ∀ k < m, rd A B k x → rd A B k y → (A k = x ∧ B k = y) ∨ (A k = y ∧ B k = x) := by
      intro k _ h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.symm.trans h2) hne
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact absurd (h1.symm.trans h2) hne
    have andv : ∀ k < m, An k = true → rd A B k x → ∀ W : ℕ → Bool, W x = false → V W (n + n + k) = false := by
      intro k hk hAn hr W hW
      rw [v1 _ _ hk, if_pos hAn]
      rcases hr with hr | hr
      · rw [hr, v0 _ _ hxN, hW]; rfl
      · rw [hr, v0 _ _ hxN, hW, Bool.and_false]
    have orxy : ∀ k < m, An k = false → (rd A B k x ∧ rd A B k y) → k ≠ jo := by
      intro k hk hAn hr
      refine notout i k hi hk hAn ?_
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hr.1
      · exact Or.inl hr.2
    have zgate : ∀ k < m, An k = false → rd A B k x → rd A B k y → Z i (n + n + k) := by
      intro k hk hAn r1 r2
      rcases both k hk r1 r2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact zor i k hk hAn (by rw [e1]; exact zx) (by rw [e2]; exact zy)
      · exact zor i k hk hAn (by rw [e1]; exact zy) (by rw [e2]; exact zx)
    by_cases rhy : rd A B h y
    · by_cases rgy : rd A B g y
      · -- both read both
        have hops : An h ≠ An g := by
          intro e
          have same : ∀ W, V W (n + n + h) = V W (n + n + g) := by
            intro W
            rw [v1 _ _ hh, v1 _ _ hg, e]
            rcases both h hh rhx rhy with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases both g hg rgx rgy with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;> rw [e1, e2, e3, e4] <;>
              cases V W x <;> cases V W y <;> cases An g <;> rfl
          rcases Nat.lt_or_gt_of_ne hhg with hlt | hlt
          · exact irr g hg (n + n + h) (by omega) fun u v _ _ => (same _).symm
          · exact irr h hh (n + n + g) (by omega) fun u v _ _ => same _
        obtain ⟨p, q, hp, hq, hpq, pAn, qAn, rpx, rpy, rqx, rqy, hset⟩ : ∃ p q, p < m ∧ q < m ∧ p ≠ q ∧ An p = false ∧ An q = true ∧ rd A B p x ∧ rd A B p y ∧ rd A B q x ∧ rd A B q y ∧ (∀ k, k = h ∨ k = g → k = p ∨ k = q) := by
          cases e1 : An h with
          | false =>
            have e2 : An g = true := by
              cases e2 : An g with
              | true => rfl
              | false => exact absurd (e1.trans e2.symm) hops
            exact ⟨h, g, hh, hg, hhg, e1, e2, rhx, rhy, rgx, rgy, fun k hk => hk⟩
          | true =>
            have e2 : An g = false := by
              cases e2 : An g with
              | false => rfl
              | true => exact absurd (e1.trans e2.symm) hops
            exact ⟨g, h, hg, hh, Ne.symm hhg, e2, e1, rgx, rgy, rhx, rhy, fun k hk => hk.symm⟩
        have hrd : ∃ k < m, rd A B k (n + n + p) := by
          by_contra hno
          push Not at hno
          refine hdiff (rep (fun w => w = y ∨ w = n + n + p) P Q (fun k _ hk => pq k fun e => hk (Or.inl e)) ?_ _ (by omega) ?_)
          · intro j hj hjH hr
            have hjp : j ≠ p := fun e => hjH (Or.inr (by rw [e]))
            have : rd A B j y := by
              rcases hr with (e | e) | (e | e)
              · exact Or.inl e
              · exact absurd (Or.inl e) (hno j hj)
              · exact Or.inr e
              · exact absurd (Or.inr e) (hno j hj)
            have hjq : j = q := by
              rcases hset j (only j hj (Or.inr this)) with e | e
              · exact absurd e hjp
              · exact e
            subst hjq
            rw [andv j hj qAn rqx P px, andv j hj qAn rqx Q qx]
          · rintro (e | e)
            · omega
            · exact orxy p hp pAn ⟨rpx, rpy⟩ (by omega)
        obtain ⟨k, hk, hr⟩ := hrd
        have ar : ∀ c < m, rd A B c x → rd A B c y → ¬rd A B c (n + n + p) := by
          intro c hc c1 c2 c3
          rcases both c hc c1 c2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases c3 with e3 | e3 <;> omega
        refine ⟨i, hi, p, q, k, hp, hq, hk, hpq, ?_, ?_, kr i p x hp rpx zx, kr i q x hq rqx zx, kr i k _ hk hr (zgate p hp pAn rpx rpy)⟩
        · rintro rfl; exact ar _ hp rpx rpy hr
        · rintro rfl; exact ar _ hq rqx rqy hr
      · -- y is read only by h
        have oy : ∀ k < m, rd A B k y → k = h := by
          intro k hk r
          rcases only k hk (Or.inr r) with e | e
          · exact e
          · subst e; exact absurd r rgy
        cases hAn : An h with
        | true =>
          exfalso
          refine hdiff (rep (fun w => w = y) P Q (fun k _ hk => pq k hk) ?_ _ (by omega) (by omega))
          intro j hj _ hr
          have : j = h := oy j hj hr
          subst this
          rw [andv j hj hAn rhx P px, andv j hj hAn rhx Q qx]
        | false =>
          have hrd : ∃ k < m, rd A B k (n + n + h) := by
            by_contra hno
            push Not at hno
            refine hdiff (rep (fun w => w = y ∨ w = n + n + h) P Q (fun k _ hk => pq k fun e => hk (Or.inl e)) ?_ _ (by omega) ?_)
            · intro j hj hjH hr
              exfalso
              have : rd A B j y := by
                rcases hr with (e | e) | (e | e)
                · exact Or.inl e
                · exact absurd (Or.inl e) (hno j hj)
                · exact Or.inr e
                · exact absurd (Or.inr e) (hno j hj)
              exact hjH (Or.inr (by rw [oy j hj this]))
            · rintro (e | e)
              · omega
              · exact orxy h hh hAn ⟨rhx, rhy⟩ (by omega)
          by_cases hother : ∃ k < m, rd A B k (n + n + h) ∧ k ≠ g
          · obtain ⟨k, hk, hr, hkg⟩ := hother
            refine ⟨i, hi, h, g, k, hh, hg, hk, hhg, ?_, Ne.symm hkg, kr i h x hh rhx zx, kr i g x hg rgx zx, kr i k _ hk hr (zgate h hh hAn rhx rhy)⟩
            rintro rfl
            have a1 := hA h hh
            have b1 := hB h hh
            rcases hr with e | e <;> omega
          · exfalso
            push Not at hother
            obtain ⟨k, hk, hr⟩ := hrd
            have hkg := hother k hk hr
            subst hkg
            have hhk : h < k := by
              have a1 := hA k hk
              have b1 := hB k hk
              rcases hr with e | e <;> omega
            have ops : (A k = x ∧ B k = n + n + h) ∨ (A k = n + n + h ∧ B k = x) := by
              rcases rgx with e1 | e1 <;> rcases hr with e2 | e2
              · omega
              · exact Or.inl ⟨e1, e2⟩
              · exact Or.inr ⟨e2, e1⟩
              · omega
            have hhv : ∀ W, V W (n + n + h) = (V W x || V W y) := by
              intro W
              rw [v1 _ _ hh, if_neg (by simp [hAn])]
              rcases both h hh rhx rhy with ⟨e1, e2⟩ | ⟨e1, e2⟩
              · rw [e1, e2]
              · rw [e1, e2, Bool.or_comm]
            cases hAk : An k with
            | true =>
              refine irr k hk x (by omega) fun u v _ _ => ?_
              rw [v1 _ _ hk, if_pos hAk]
              rcases ops with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, hhv] <;> cases V (pt n u v) x <;> cases V (pt n u v) y <;> rfl
            | false =>
              refine irr k hk (n + n + h) (by omega) fun u v _ _ => ?_
              rw [v1 _ _ hk, if_neg (by simp [hAk])]
              rcases ops with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, hhv] <;> cases V (pt n u v) x <;> cases V (pt n u v) y <;> rfl
    · -- y is not read by h
      have oy : ∀ k < m, rd A B k y → k = g := by
        intro k hk r
        rcases only k hk (Or.inr r) with e | e
        · subst e; exact absurd r rhy
        · exact e
      have rgy : rd A B g y := by
        by_contra hno
        refine hdiff (rep (fun w => w = y) P Q (fun k _ hk => pq k hk) ?_ _ (by omega) (by omega))
        intro j hj _ hr
        exfalso
        have := oy j hj hr
        subst this
        exact hno hr
      cases hAn : An g with
      | true =>
        exfalso
        refine hdiff (rep (fun w => w = y) P Q (fun k _ hk => pq k hk) ?_ _ (by omega) (by omega))
        intro j hj _ hr
        have : j = g := oy j hj hr
        subst this
        rw [andv j hj hAn rgx P px, andv j hj hAn rgx Q qx]
      | false =>
        have hrd : ∃ k < m, rd A B k (n + n + g) := by
          by_contra hno
          push Not at hno
          refine hdiff (rep (fun w => w = y ∨ w = n + n + g) P Q (fun k _ hk => pq k fun e => hk (Or.inl e)) ?_ _ (by omega) ?_)
          · intro j hj hjH hr
            exfalso
            have : rd A B j y := by
              rcases hr with (e | e) | (e | e)
              · exact Or.inl e
              · exact absurd (Or.inl e) (hno j hj)
              · exact Or.inr e
              · exact absurd (Or.inr e) (hno j hj)
            exact hjH (Or.inr (by rw [oy j hj this]))
          · rintro (e | e)
            · omega
            · exact orxy g hg hAn ⟨rgx, rgy⟩ (by omega)
        obtain ⟨k, hk, hr⟩ := hrd
        refine ⟨i, hi, h, g, k, hh, hg, hk, hhg, ?_, ?_, kr i h x hh rhx zx, kr i g x hg rgx zx, kr i k _ hk hr (zgate g hg hAn rgx rgy)⟩
        · rintro rfl
          rcases hat _ hr with e | ⟨i', j, e, hT⟩
          · omega
          · have hjg : j = g := by omega
            subst hjg
            obtain ⟨_, _, _, hops, hex⟩ := hT
            have hx' : x = i' ∨ x = n + i' := by
              rcases hops with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases rgx with e3 | e3 <;> omega
            have : h = j := by
              refine hex h hh ?_
              rcases hx' with rfl | rfl
              · exact Or.inl rhx
              · exact Or.inr rhx
            exact hhg this
        · rintro rfl
          have a1 := hA g hg
          have b1 := hB g hg
          rcases hr with e | e <;> omega
  by_contra hG
  have hexT : ∃ j, j < m ∧ ¬∃ i, Tg n m A B An i j := by
    refine ⟨jo, hjo, ?_⟩
    rintro ⟨i, hi, hj, hAn, hops, _⟩
    refine notout i jo hi hj hAn ?_ rfl
    rcases hops with ⟨e, _⟩ | ⟨_, e⟩
    · exact Or.inl (Or.inl e)
    · exact Or.inl (Or.inr e)
  obtain ⟨hh, hhT⟩ := Nat.find_spec hexT
  have hmin : ∀ j, j < Nat.find hexT → ∃ i, Tg n m A B An i j := by
    intro j hj
    by_contra hc
    exact Nat.find_min hexT hj ⟨by omega, hc⟩
  generalize Nat.find hexT = h at hh hhT hmin
  clear hexT
  have hAh := hA h hh
  have hBh := hB h hh
  have hat : ∀ a, rd A B h a → a < n + n ∨ ∃ i' j, a = n + n + j ∧ Tg n m A B An i' j := by
    intro a ha
    by_cases h1 : a < n + n
    · exact Or.inl h1
    · right
      have : a < n + n + h := by rcases ha with e | e <;> omega
      obtain ⟨i, hi⟩ := hmin (a - (n + n)) (by omega)
      exact ⟨i, a - (n + n), by omega, hi⟩
  have Tne : ∀ i j, Tg n m A B An i j → j ≠ h := by
    rintro i j hT rfl
    exact hhT ⟨i, hT⟩
  have Tno : ∀ i j, Tg n m A B An i j → j ≠ jo := by
    rintro i j ⟨hi, hj, hAn, hops, _⟩
    refine notout i j hi hj hAn ?_
    rcases hops with ⟨e, _⟩ | ⟨_, e⟩
    · exact Or.inl (Or.inl e)
    · exact Or.inl (Or.inr e)
  have VT : ∀ i j, Tg n m A B An i j → ∀ W : ℕ → Bool, V W (n + n + j) = (W i || W (n + i)) := by
    rintro i j ⟨hi, hj, hAn, hops, _⟩ W
    rw [v1 _ _ hj, if_neg (by simp [hAn])]
    rcases hops with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2, v0 _ _ (by omega), v0 _ _ (by omega)]
    · rw [e1, e2, v0 _ _ (by omega), v0 _ _ (by omega), Bool.or_comm]
  have sole : ∀ a, rd A B h a → ∀ k < m, rd A B k a → k = h := by
    intro a ha k hk hr
    by_contra hkh
    apply hG
    rcases hat a ha with h1 | ⟨i, j, rfl, hT⟩
    · by_cases h2 : a < n
      · exact raw a a (n + a) h k h2 (Or.inl ⟨rfl, rfl⟩) hh hk (Ne.symm hkh) ha hr hat (seesC a h2)
      · have e : a = n + (a - n) := by omega
        exact raw (a - n) a (a - n) h k (by omega) (Or.inr ⟨e, rfl⟩) hh hk (Ne.symm hkh) ha hr hat (by
          have := seesR (a - n) (by omega)
          rwa [← e] at this)
    · obtain ⟨hi, hj, hAn, hops, hex⟩ := hT
      have zA : Z i (A j) := by rcases hops with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> [exact zr i hi; exact zc i hi]
      have zB : Z i (B j) := by rcases hops with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> [exact zc i hi; exact zr i hi]
      have zj := zor i j hj hAn zA zB
      refine ⟨i, hi, j, h, k, hj, hh, hk, Tne i j ⟨hi, hj, hAn, hops, hex⟩, ?_, Ne.symm hkh, kr i j _ hj (Or.inl rfl) zA, kr i h _ hh ha zj, kr i k _ hk hr zj⟩
      rintro rfl
      have a1 := hA j hj
      have b1 := hB j hj
      rcases hr with e | e <;> omega
  have fin : ∀ (Hd : ℕ → Prop) (P Q : ℕ → Bool), (∀ k < n + n, ¬Hd k → P k = Q k) →
      (∀ j < m, ¬Hd (n + n + j) → (Hd (A j) ∨ Hd (B j)) → j = h) → V P (n + n + h) = V Q (n + n + h) → ¬Hd (n + n + jo) →
      V P (n + n + jo) = V Q (n + n + jo) := by
    intro Hd P Q h1 h2 h3 h4
    refine rep Hd P Q h1 (fun j hj hjH hr => ?_) _ (by omega) h4
    rw [h2 j hj hjH hr]; exact h3
  have hVh : ∀ W, V W (n + n + h) = if An h = true then V W (A h) && V W (B h) else V W (A h) || V W (B h) := fun W => v1 W h hh
  have ra : rd A B h (A h) := Or.inl rfl
  have rb : rd A B h (B h) := Or.inr rfl
  have sa := sole _ ra
  have sb := sole _ rb
  have hab := hAB h hh
  have atom : ∀ a, rd A B h a → (∃ i < n, a = i) ∨ (∃ i < n, a = n + i) ∨ ∃ i j, a = n + n + j ∧ Tg n m A B An i j := by
    intro a ha
    rcases hat a ha with h1 | h1
    · by_cases h2 : a < n
      · exact Or.inl ⟨a, h2, rfl⟩
      · exact Or.inr (Or.inl ⟨a - n, by omega, by omega⟩)
    · exact Or.inr (Or.inr h1)
  have third : ∀ i j, i < n → j < n → ∃ v < n, v ≠ i ∧ v ≠ j := by
    intro i j _ _
    by_cases h0 : 0 ≠ i ∧ 0 ≠ j
    · exact ⟨0, by omega, h0.1, h0.2⟩
    · by_cases h1 : 1 ≠ i ∧ 1 ≠ j
      · exact ⟨1, by omega, h1.1, h1.2⟩
      · refine ⟨2, by omega, ?_, ?_⟩ <;> omega
  rcases atom _ ra with ⟨i, hi, ea⟩ | ⟨i, hi, ea⟩ | ⟨i, ja, ea, hTa⟩
  · rcases atom _ rb with ⟨j, hj, eb⟩ | ⟨j, hj, eb⟩ | ⟨j, jb, eb, hTb⟩
    · by_cases hij : i = j
      · subst hij
        exact hab (ea.trans eb.symm)
      · obtain ⟨v, hv, hvi, hvj⟩ := third i j hi hj
        cases hAn : An h with
        | true =>
          let P : ℕ → Bool := fun k => decide (k = i ∨ k = n + v)
          let Q : ℕ → Bool := fun k => decide (k = n + v)
          have va : V P (i) = true := by rw [v0 _ _ (by omega)]; exact (show P (i) = true from by show decide ((i) = i ∨ (i) = n + v) = true; rw [decide_eq_true_eq] <;> omega)
          have vb : V P (j) = false := by rw [v0 _ _ (by omega)]; exact (show P (j) = false from by show decide ((j) = i ∨ (j) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)
          have ua : V Q (i) = false := by rw [v0 _ _ (by omega)]; exact (show Q (i) = false from by show decide ((i) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)
          have ub : V Q (j) = false := by rw [v0 _ _ (by omega)]; exact (show Q (j) = false from by show decide ((j) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)
          have hfin := fin (fun w => w = i) P Q ?_ ?_ ?_ ?_
          · have f1 : V P (n + n + jo) = true := (hf i v hi hv).trans (by simp <;> omega)
            have f2 : V Q (n + n + jo) = false := col1 v hv
            rw [f1, f2] at hfin
            cases hfin
          · intro k hk hH
            show decide (k = i ∨ k = n + v) = decide (k = n + v)
            have hH2 : ¬(k = i) := hH
            rw [decide_eq_decide]
            omega
          · intro k hk hkH hr
            have hkH2 : ¬(n + n + k = i) := hkH
            have hr2 : ∃ w, rd A B k w ∧ (w = i) := hr.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
            obtain ⟨w, hw, hw2⟩ := hr2
            rcases hw2 with rfl
            · exact sa k hk (by rw [ea]; exact hw)
          · rw [hVh, hVh, ea, eb, va, vb, ua, ub]
            simp [hAn]
          · intro hH
            have hH2 : n + n + jo = i := hH
            omega
        | false =>
          let P : ℕ → Bool := fun k => decide (k = i ∨ k = n + i)
          let Q : ℕ → Bool := fun k => decide (k = j ∨ k = n + i)
          have va : V P (i) = true := by rw [v0 _ _ (by omega)]; exact (show P (i) = true from by show decide ((i) = i ∨ (i) = n + i) = true; rw [decide_eq_true_eq] <;> omega)
          have vb : V P (j) = false := by rw [v0 _ _ (by omega)]; exact (show P (j) = false from by show decide ((j) = i ∨ (j) = n + i) = false; rw [decide_eq_false_iff_not] <;> omega)
          have ua : V Q (i) = false := by rw [v0 _ _ (by omega)]; exact (show Q (i) = false from by show decide ((i) = j ∨ (i) = n + i) = false; rw [decide_eq_false_iff_not] <;> omega)
          have ub : V Q (j) = true := by rw [v0 _ _ (by omega)]; exact (show Q (j) = true from by show decide ((j) = j ∨ (j) = n + i) = true; rw [decide_eq_true_eq] <;> omega)
          have hfin := fin (fun w => w = i ∨ w = j) P Q ?_ ?_ ?_ ?_
          · have f1 : V P (n + n + jo) = false := (hf i i hi hi).trans (by simp)
            have f2 : V Q (n + n + jo) = true := (hf j i hj hi).trans (by simp <;> omega)
            rw [f1, f2] at hfin
            cases hfin
          · intro k hk hH
            show decide (k = i ∨ k = n + i) = decide (k = j ∨ k = n + i)
            have hH2 : ¬(k = i ∨ k = j) := hH
            rw [decide_eq_decide]
            omega
          · intro k hk hkH hr
            have hkH2 : ¬(n + n + k = i ∨ n + n + k = j) := hkH
            have hr2 : ∃ w, rd A B k w ∧ (w = i ∨ w = j) := hr.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
            obtain ⟨w, hw, hw2⟩ := hr2
            rcases hw2 with rfl | rfl
            · exact sa k hk (by rw [ea]; exact hw)
            · exact sb k hk (by rw [eb]; exact hw)
          · rw [hVh, hVh, ea, eb, va, vb, ua, ub]
            simp [hAn]
          · intro hH
            have hH2 : n + n + jo = i ∨ n + n + jo = j := hH
            omega
    · by_cases hij : i = j
      · subst hij
        cases hAn : An h with
        | false =>
          refine hhT ⟨i, hi, hh, hAn, Or.inl ⟨ea, eb⟩, fun k hk hr => ?_⟩
          rcases hr with hr | hr
          · exact sa k hk (by rw [ea]; exact hr)
          · exact sb k hk (by rw [eb]; exact hr)
        | true =>
          obtain ⟨P, Q, pq, px, qx, hdiff⟩ := seesC i hi
          refine hdiff (fin (fun w => w = n + i) P Q (fun k _ hk => pq k hk) ?_ ?_ (by omega))
          · intro k hk _ hr
            exact sb k hk (by rw [eb]; exact hr)
          · rw [hVh, hVh, if_pos hAn, if_pos hAn, ea, eb, v0 _ i (by omega), v0 _ i (by omega), px, qx]
            simp
      · obtain ⟨v, hv, hvi, hvj⟩ := third i j hi hj
        cases hAn : An h with
        | true =>
          let P : ℕ → Bool := fun k => decide (k = i ∨ k = n + v)
          let Q : ℕ → Bool := fun k => decide (k = n + v)
          have va : V P (i) = true := by rw [v0 _ _ (by omega)]; exact (show P (i) = true from by show decide ((i) = i ∨ (i) = n + v) = true; rw [decide_eq_true_eq] <;> omega)
          have vb : V P (n + j) = false := by rw [v0 _ _ (by omega)]; exact (show P (n + j) = false from by show decide ((n + j) = i ∨ (n + j) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)
          have ua : V Q (i) = false := by rw [v0 _ _ (by omega)]; exact (show Q (i) = false from by show decide ((i) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)
          have ub : V Q (n + j) = false := by rw [v0 _ _ (by omega)]; exact (show Q (n + j) = false from by show decide ((n + j) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)
          have hfin := fin (fun w => w = i) P Q ?_ ?_ ?_ ?_
          · have f1 : V P (n + n + jo) = true := (hf i v hi hv).trans (by simp <;> omega)
            have f2 : V Q (n + n + jo) = false := col1 v hv
            rw [f1, f2] at hfin
            cases hfin
          · intro k hk hH
            show decide (k = i ∨ k = n + v) = decide (k = n + v)
            have hH2 : ¬(k = i) := hH
            rw [decide_eq_decide]
            omega
          · intro k hk hkH hr
            have hkH2 : ¬(n + n + k = i) := hkH
            have hr2 : ∃ w, rd A B k w ∧ (w = i) := hr.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
            obtain ⟨w, hw, hw2⟩ := hr2
            rcases hw2 with rfl
            · exact sa k hk (by rw [ea]; exact hw)
          · rw [hVh, hVh, ea, eb, va, vb, ua, ub]
            simp [hAn]
          · intro hH
            have hH2 : n + n + jo = i := hH
            omega
        | false =>
          let P : ℕ → Bool := fun k => decide (k = i ∨ k = n + j)
          let Q : ℕ → Bool := fun k => decide (k = i)
          have va : V P (i) = true := by rw [v0 _ _ (by omega)]; exact (show P (i) = true from by show decide ((i) = i ∨ (i) = n + j) = true; rw [decide_eq_true_eq] <;> omega)
          have vb : V P (n + j) = true := by rw [v0 _ _ (by omega)]; exact (show P (n + j) = true from by show decide ((n + j) = i ∨ (n + j) = n + j) = true; rw [decide_eq_true_eq] <;> omega)
          have ua : V Q (i) = true := by rw [v0 _ _ (by omega)]; exact (show Q (i) = true from by show decide ((i) = i) = true; rw [decide_eq_true_eq] <;> omega)
          have ub : V Q (n + j) = false := by rw [v0 _ _ (by omega)]; exact (show Q (n + j) = false from by show decide ((n + j) = i) = false; rw [decide_eq_false_iff_not] <;> omega)
          have hfin := fin (fun w => w = i ∨ w = n + j) P Q ?_ ?_ ?_ ?_
          · have f1 : V P (n + n + jo) = true := (hf i j hi hj).trans (by simp <;> omega)
            have f2 : V Q (n + n + jo) = false := row1 i hi
            rw [f1, f2] at hfin
            cases hfin
          · intro k hk hH
            show decide (k = i ∨ k = n + j) = decide (k = i)
            have hH2 : ¬(k = i ∨ k = n + j) := hH
            rw [decide_eq_decide]
            omega
          · intro k hk hkH hr
            have hkH2 : ¬(n + n + k = i ∨ n + n + k = n + j) := hkH
            have hr2 : ∃ w, rd A B k w ∧ (w = i ∨ w = n + j) := hr.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
            obtain ⟨w, hw, hw2⟩ := hr2
            rcases hw2 with rfl | rfl
            · exact sa k hk (by rw [ea]; exact hw)
            · exact sb k hk (by rw [eb]; exact hw)
          · rw [hVh, hVh, ea, eb, va, vb, ua, ub]
            simp [hAn]
          · intro hH
            have hH2 : n + n + jo = i ∨ n + n + jo = n + j := hH
            omega
    · have hj := hTb.1
      have xb := hTb.2.2.2.2
      by_cases hij : i = j
      · subst hij
        exact Tne i jb hTb (xb h hh (Or.inl (by rw [← ea]; exact ra))).symm
      · obtain ⟨v, hv, hvi, hvj⟩ := third i j hi hj
        cases hAn : An h with
        | true =>
          let P : ℕ → Bool := fun k => decide (k = i ∨ k = n + v)
          let Q : ℕ → Bool := fun k => decide (k = n + v)
          have va : V P (i) = true := by rw [v0 _ _ (by omega)]; exact (show P (i) = true from by show decide ((i) = i ∨ (i) = n + v) = true; rw [decide_eq_true_eq] <;> omega)
          have vb : V P (n + n + jb) = false := by rw [VT j jb hTb P, (show P (j) = false from by show decide ((j) = i ∨ (j) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega), (show P (n + j) = false from by show decide ((n + j) = i ∨ (n + j) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have ua : V Q (i) = false := by rw [v0 _ _ (by omega)]; exact (show Q (i) = false from by show decide ((i) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)
          have ub : V Q (n + n + jb) = false := by rw [VT j jb hTb Q, (show Q (j) = false from by show decide ((j) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega), (show Q (n + j) = false from by show decide ((n + j) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have hfin := fin (fun w => w = i) P Q ?_ ?_ ?_ ?_
          · have f1 : V P (n + n + jo) = true := (hf i v hi hv).trans (by simp <;> omega)
            have f2 : V Q (n + n + jo) = false := col1 v hv
            rw [f1, f2] at hfin
            cases hfin
          · intro k hk hH
            show decide (k = i ∨ k = n + v) = decide (k = n + v)
            have hH2 : ¬(k = i) := hH
            rw [decide_eq_decide]
            omega
          · intro k hk hkH hr
            have hkH2 : ¬(n + n + k = i) := hkH
            have hr2 : ∃ w, rd A B k w ∧ (w = i) := hr.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
            obtain ⟨w, hw, hw2⟩ := hr2
            rcases hw2 with rfl
            · exact sa k hk (by rw [ea]; exact hw)
          · rw [hVh, hVh, ea, eb, va, vb, ua, ub]
            simp [hAn]
          · intro hH
            have hH2 : n + n + jo = i := hH
            omega
        | false =>
          let P : ℕ → Bool := fun k => decide (k = i ∨ k = n + j)
          let Q : ℕ → Bool := fun k => decide (k = i)
          have va : V P (i) = true := by rw [v0 _ _ (by omega)]; exact (show P (i) = true from by show decide ((i) = i ∨ (i) = n + j) = true; rw [decide_eq_true_eq] <;> omega)
          have vb : V P (n + n + jb) = true := by rw [VT j jb hTb P, (show P (j) = false from by show decide ((j) = i ∨ (j) = n + j) = false; rw [decide_eq_false_iff_not] <;> omega), (show P (n + j) = true from by show decide ((n + j) = i ∨ (n + j) = n + j) = true; rw [decide_eq_true_eq] <;> omega)]; rfl
          have ua : V Q (i) = true := by rw [v0 _ _ (by omega)]; exact (show Q (i) = true from by show decide ((i) = i) = true; rw [decide_eq_true_eq] <;> omega)
          have ub : V Q (n + n + jb) = false := by rw [VT j jb hTb Q, (show Q (j) = false from by show decide ((j) = i) = false; rw [decide_eq_false_iff_not] <;> omega), (show Q (n + j) = false from by show decide ((n + j) = i) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have hfin := fin (fun w => w = i ∨ (w = j ∨ w = n + j ∨ w = n + n + jb)) P Q ?_ ?_ ?_ ?_
          · have f1 : V P (n + n + jo) = true := (hf i j hi hj).trans (by simp <;> omega)
            have f2 : V Q (n + n + jo) = false := row1 i hi
            rw [f1, f2] at hfin
            cases hfin
          · intro k hk hH
            show decide (k = i ∨ k = n + j) = decide (k = i)
            have hH2 : ¬(k = i ∨ (k = j ∨ k = n + j ∨ k = n + n + jb)) := hH
            rw [decide_eq_decide]
            omega
          · intro k hk hkH hr
            have hkH2 : ¬(n + n + k = i ∨ (n + n + k = j ∨ n + n + k = n + j ∨ n + n + k = n + n + jb)) := hkH
            have hr2 : ∃ w, rd A B k w ∧ (w = i ∨ (w = j ∨ w = n + j ∨ w = n + n + jb)) := hr.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
            obtain ⟨w, hw, hw2⟩ := hr2
            rcases hw2 with rfl | (rfl | rfl | rfl)
            · exact sa k hk (by rw [ea]; exact hw)
            · exfalso; have := xb k hk (Or.inl hw); omega
            · exfalso; have := xb k hk (Or.inr hw); omega
            · exact sb k hk (by rw [eb]; exact hw)
          · rw [hVh, hVh, ea, eb, va, vb, ua, ub]
            simp [hAn]
          · intro hH
            have hH2 : n + n + jo = i ∨ (n + n + jo = j ∨ n + n + jo = n + j ∨ n + n + jo = n + n + jb) := hH
            have := Tno j jb hTb
            omega
  · rcases atom _ rb with ⟨j, hj, eb⟩ | ⟨j, hj, eb⟩ | ⟨j, jb, eb, hTb⟩
    · by_cases hij : i = j
      · subst hij
        cases hAn : An h with
        | false =>
          refine hhT ⟨i, hi, hh, hAn, Or.inr ⟨ea, eb⟩, fun k hk hr => ?_⟩
          rcases hr with hr | hr
          · exact sb k hk (by rw [eb]; exact hr)
          · exact sa k hk (by rw [ea]; exact hr)
        | true =>
          obtain ⟨P, Q, pq, px, qx, hdiff⟩ := seesC i hi
          refine hdiff (fin (fun w => w = n + i) P Q (fun k _ hk => pq k hk) ?_ ?_ (by omega))
          · intro k hk _ hr
            exact sa k hk (by rw [ea]; exact hr)
          · rw [hVh, hVh, if_pos hAn, if_pos hAn, ea, eb, v0 _ i (by omega), v0 _ i (by omega), px, qx]
            simp
      · obtain ⟨v, hv, hvi, hvj⟩ := third i j hi hj
        cases hAn : An h with
        | true =>
          let P : ℕ → Bool := fun k => decide (k = v ∨ k = n + i)
          let Q : ℕ → Bool := fun k => decide (k = v)
          have va : V P (n + i) = true := by rw [v0 _ _ (by omega)]; exact (show P (n + i) = true from by show decide ((n + i) = v ∨ (n + i) = n + i) = true; rw [decide_eq_true_eq] <;> omega)
          have vb : V P (j) = false := by rw [v0 _ _ (by omega)]; exact (show P (j) = false from by show decide ((j) = v ∨ (j) = n + i) = false; rw [decide_eq_false_iff_not] <;> omega)
          have ua : V Q (n + i) = false := by rw [v0 _ _ (by omega)]; exact (show Q (n + i) = false from by show decide ((n + i) = v) = false; rw [decide_eq_false_iff_not] <;> omega)
          have ub : V Q (j) = false := by rw [v0 _ _ (by omega)]; exact (show Q (j) = false from by show decide ((j) = v) = false; rw [decide_eq_false_iff_not] <;> omega)
          have hfin := fin (fun w => w = n + i) P Q ?_ ?_ ?_ ?_
          · have f1 : V P (n + n + jo) = true := (hf v i hv hi).trans (by simp <;> omega)
            have f2 : V Q (n + n + jo) = false := row1 v hv
            rw [f1, f2] at hfin
            cases hfin
          · intro k hk hH
            show decide (k = v ∨ k = n + i) = decide (k = v)
            have hH2 : ¬(k = n + i) := hH
            rw [decide_eq_decide]
            omega
          · intro k hk hkH hr
            have hkH2 : ¬(n + n + k = n + i) := hkH
            have hr2 : ∃ w, rd A B k w ∧ (w = n + i) := hr.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
            obtain ⟨w, hw, hw2⟩ := hr2
            rcases hw2 with rfl
            · exact sa k hk (by rw [ea]; exact hw)
          · rw [hVh, hVh, ea, eb, va, vb, ua, ub]
            simp [hAn]
          · intro hH
            have hH2 : n + n + jo = n + i := hH
            omega
        | false =>
          let P : ℕ → Bool := fun k => decide (k = j ∨ k = n + i)
          let Q : ℕ → Bool := fun k => decide (k = j)
          have va : V P (n + i) = true := by rw [v0 _ _ (by omega)]; exact (show P (n + i) = true from by show decide ((n + i) = j ∨ (n + i) = n + i) = true; rw [decide_eq_true_eq] <;> omega)
          have vb : V P (j) = true := by rw [v0 _ _ (by omega)]; exact (show P (j) = true from by show decide ((j) = j ∨ (j) = n + i) = true; rw [decide_eq_true_eq] <;> omega)
          have ua : V Q (n + i) = false := by rw [v0 _ _ (by omega)]; exact (show Q (n + i) = false from by show decide ((n + i) = j) = false; rw [decide_eq_false_iff_not] <;> omega)
          have ub : V Q (j) = true := by rw [v0 _ _ (by omega)]; exact (show Q (j) = true from by show decide ((j) = j) = true; rw [decide_eq_true_eq] <;> omega)
          have hfin := fin (fun w => w = n + i ∨ w = j) P Q ?_ ?_ ?_ ?_
          · have f1 : V P (n + n + jo) = true := (hf j i hj hi).trans (by simp <;> omega)
            have f2 : V Q (n + n + jo) = false := row1 j hj
            rw [f1, f2] at hfin
            cases hfin
          · intro k hk hH
            show decide (k = j ∨ k = n + i) = decide (k = j)
            have hH2 : ¬(k = n + i ∨ k = j) := hH
            rw [decide_eq_decide]
            omega
          · intro k hk hkH hr
            have hkH2 : ¬(n + n + k = n + i ∨ n + n + k = j) := hkH
            have hr2 : ∃ w, rd A B k w ∧ (w = n + i ∨ w = j) := hr.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
            obtain ⟨w, hw, hw2⟩ := hr2
            rcases hw2 with rfl | rfl
            · exact sa k hk (by rw [ea]; exact hw)
            · exact sb k hk (by rw [eb]; exact hw)
          · rw [hVh, hVh, ea, eb, va, vb, ua, ub]
            simp [hAn]
          · intro hH
            have hH2 : n + n + jo = n + i ∨ n + n + jo = j := hH
            omega
    · by_cases hij : i = j
      · subst hij
        exact hab (ea.trans eb.symm)
      · obtain ⟨v, hv, hvi, hvj⟩ := third i j hi hj
        cases hAn : An h with
        | true =>
          let P : ℕ → Bool := fun k => decide (k = v ∨ k = n + i)
          let Q : ℕ → Bool := fun k => decide (k = v)
          have va : V P (n + i) = true := by rw [v0 _ _ (by omega)]; exact (show P (n + i) = true from by show decide ((n + i) = v ∨ (n + i) = n + i) = true; rw [decide_eq_true_eq] <;> omega)
          have vb : V P (n + j) = false := by rw [v0 _ _ (by omega)]; exact (show P (n + j) = false from by show decide ((n + j) = v ∨ (n + j) = n + i) = false; rw [decide_eq_false_iff_not] <;> omega)
          have ua : V Q (n + i) = false := by rw [v0 _ _ (by omega)]; exact (show Q (n + i) = false from by show decide ((n + i) = v) = false; rw [decide_eq_false_iff_not] <;> omega)
          have ub : V Q (n + j) = false := by rw [v0 _ _ (by omega)]; exact (show Q (n + j) = false from by show decide ((n + j) = v) = false; rw [decide_eq_false_iff_not] <;> omega)
          have hfin := fin (fun w => w = n + i) P Q ?_ ?_ ?_ ?_
          · have f1 : V P (n + n + jo) = true := (hf v i hv hi).trans (by simp <;> omega)
            have f2 : V Q (n + n + jo) = false := row1 v hv
            rw [f1, f2] at hfin
            cases hfin
          · intro k hk hH
            show decide (k = v ∨ k = n + i) = decide (k = v)
            have hH2 : ¬(k = n + i) := hH
            rw [decide_eq_decide]
            omega
          · intro k hk hkH hr
            have hkH2 : ¬(n + n + k = n + i) := hkH
            have hr2 : ∃ w, rd A B k w ∧ (w = n + i) := hr.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
            obtain ⟨w, hw, hw2⟩ := hr2
            rcases hw2 with rfl
            · exact sa k hk (by rw [ea]; exact hw)
          · rw [hVh, hVh, ea, eb, va, vb, ua, ub]
            simp [hAn]
          · intro hH
            have hH2 : n + n + jo = n + i := hH
            omega
        | false =>
          let P : ℕ → Bool := fun k => decide (k = i ∨ k = n + i)
          let Q : ℕ → Bool := fun k => decide (k = i ∨ k = n + j)
          have va : V P (n + i) = true := by rw [v0 _ _ (by omega)]; exact (show P (n + i) = true from by show decide ((n + i) = i ∨ (n + i) = n + i) = true; rw [decide_eq_true_eq] <;> omega)
          have vb : V P (n + j) = false := by rw [v0 _ _ (by omega)]; exact (show P (n + j) = false from by show decide ((n + j) = i ∨ (n + j) = n + i) = false; rw [decide_eq_false_iff_not] <;> omega)
          have ua : V Q (n + i) = false := by rw [v0 _ _ (by omega)]; exact (show Q (n + i) = false from by show decide ((n + i) = i ∨ (n + i) = n + j) = false; rw [decide_eq_false_iff_not] <;> omega)
          have ub : V Q (n + j) = true := by rw [v0 _ _ (by omega)]; exact (show Q (n + j) = true from by show decide ((n + j) = i ∨ (n + j) = n + j) = true; rw [decide_eq_true_eq] <;> omega)
          have hfin := fin (fun w => w = n + i ∨ w = n + j) P Q ?_ ?_ ?_ ?_
          · have f1 : V P (n + n + jo) = false := (hf i i hi hi).trans (by simp)
            have f2 : V Q (n + n + jo) = true := (hf i j hi hj).trans (by simp <;> omega)
            rw [f1, f2] at hfin
            cases hfin
          · intro k hk hH
            show decide (k = i ∨ k = n + i) = decide (k = i ∨ k = n + j)
            have hH2 : ¬(k = n + i ∨ k = n + j) := hH
            rw [decide_eq_decide]
            omega
          · intro k hk hkH hr
            have hkH2 : ¬(n + n + k = n + i ∨ n + n + k = n + j) := hkH
            have hr2 : ∃ w, rd A B k w ∧ (w = n + i ∨ w = n + j) := hr.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
            obtain ⟨w, hw, hw2⟩ := hr2
            rcases hw2 with rfl | rfl
            · exact sa k hk (by rw [ea]; exact hw)
            · exact sb k hk (by rw [eb]; exact hw)
          · rw [hVh, hVh, ea, eb, va, vb, ua, ub]
            simp [hAn]
          · intro hH
            have hH2 : n + n + jo = n + i ∨ n + n + jo = n + j := hH
            omega
    · have hj := hTb.1
      have xb := hTb.2.2.2.2
      by_cases hij : i = j
      · subst hij
        exact Tne i jb hTb (xb h hh (Or.inr (by rw [← ea]; exact ra))).symm
      · obtain ⟨v, hv, hvi, hvj⟩ := third i j hi hj
        cases hAn : An h with
        | true =>
          let P : ℕ → Bool := fun k => decide (k = v ∨ k = n + i)
          let Q : ℕ → Bool := fun k => decide (k = v)
          have va : V P (n + i) = true := by rw [v0 _ _ (by omega)]; exact (show P (n + i) = true from by show decide ((n + i) = v ∨ (n + i) = n + i) = true; rw [decide_eq_true_eq] <;> omega)
          have vb : V P (n + n + jb) = false := by rw [VT j jb hTb P, (show P (j) = false from by show decide ((j) = v ∨ (j) = n + i) = false; rw [decide_eq_false_iff_not] <;> omega), (show P (n + j) = false from by show decide ((n + j) = v ∨ (n + j) = n + i) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have ua : V Q (n + i) = false := by rw [v0 _ _ (by omega)]; exact (show Q (n + i) = false from by show decide ((n + i) = v) = false; rw [decide_eq_false_iff_not] <;> omega)
          have ub : V Q (n + n + jb) = false := by rw [VT j jb hTb Q, (show Q (j) = false from by show decide ((j) = v) = false; rw [decide_eq_false_iff_not] <;> omega), (show Q (n + j) = false from by show decide ((n + j) = v) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have hfin := fin (fun w => w = n + i) P Q ?_ ?_ ?_ ?_
          · have f1 : V P (n + n + jo) = true := (hf v i hv hi).trans (by simp <;> omega)
            have f2 : V Q (n + n + jo) = false := row1 v hv
            rw [f1, f2] at hfin
            cases hfin
          · intro k hk hH
            show decide (k = v ∨ k = n + i) = decide (k = v)
            have hH2 : ¬(k = n + i) := hH
            rw [decide_eq_decide]
            omega
          · intro k hk hkH hr
            have hkH2 : ¬(n + n + k = n + i) := hkH
            have hr2 : ∃ w, rd A B k w ∧ (w = n + i) := hr.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
            obtain ⟨w, hw, hw2⟩ := hr2
            rcases hw2 with rfl
            · exact sa k hk (by rw [ea]; exact hw)
          · rw [hVh, hVh, ea, eb, va, vb, ua, ub]
            simp [hAn]
          · intro hH
            have hH2 : n + n + jo = n + i := hH
            omega
        | false =>
          let P : ℕ → Bool := fun k => decide (k = j ∨ k = n + i)
          let Q : ℕ → Bool := fun k => decide (k = n + i)
          have va : V P (n + i) = true := by rw [v0 _ _ (by omega)]; exact (show P (n + i) = true from by show decide ((n + i) = j ∨ (n + i) = n + i) = true; rw [decide_eq_true_eq] <;> omega)
          have vb : V P (n + n + jb) = true := by rw [VT j jb hTb P, (show P (j) = true from by show decide ((j) = j ∨ (j) = n + i) = true; rw [decide_eq_true_eq] <;> omega), (show P (n + j) = false from by show decide ((n + j) = j ∨ (n + j) = n + i) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have ua : V Q (n + i) = true := by rw [v0 _ _ (by omega)]; exact (show Q (n + i) = true from by show decide ((n + i) = n + i) = true; rw [decide_eq_true_eq] <;> omega)
          have ub : V Q (n + n + jb) = false := by rw [VT j jb hTb Q, (show Q (j) = false from by show decide ((j) = n + i) = false; rw [decide_eq_false_iff_not] <;> omega), (show Q (n + j) = false from by show decide ((n + j) = n + i) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have hfin := fin (fun w => w = n + i ∨ (w = j ∨ w = n + j ∨ w = n + n + jb)) P Q ?_ ?_ ?_ ?_
          · have f1 : V P (n + n + jo) = true := (hf j i hj hi).trans (by simp <;> omega)
            have f2 : V Q (n + n + jo) = false := col1 i hi
            rw [f1, f2] at hfin
            cases hfin
          · intro k hk hH
            show decide (k = j ∨ k = n + i) = decide (k = n + i)
            have hH2 : ¬(k = n + i ∨ (k = j ∨ k = n + j ∨ k = n + n + jb)) := hH
            rw [decide_eq_decide]
            omega
          · intro k hk hkH hr
            have hkH2 : ¬(n + n + k = n + i ∨ (n + n + k = j ∨ n + n + k = n + j ∨ n + n + k = n + n + jb)) := hkH
            have hr2 : ∃ w, rd A B k w ∧ (w = n + i ∨ (w = j ∨ w = n + j ∨ w = n + n + jb)) := hr.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
            obtain ⟨w, hw, hw2⟩ := hr2
            rcases hw2 with rfl | (rfl | rfl | rfl)
            · exact sa k hk (by rw [ea]; exact hw)
            · exfalso; have := xb k hk (Or.inl hw); omega
            · exfalso; have := xb k hk (Or.inr hw); omega
            · exact sb k hk (by rw [eb]; exact hw)
          · rw [hVh, hVh, ea, eb, va, vb, ua, ub]
            simp [hAn]
          · intro hH
            have hH2 : n + n + jo = n + i ∨ (n + n + jo = j ∨ n + n + jo = n + j ∨ n + n + jo = n + n + jb) := hH
            have := Tno j jb hTb
            omega
  · rcases atom _ rb with ⟨j, hj, eb⟩ | ⟨j, hj, eb⟩ | ⟨j, jb, eb, hTb⟩
    · have hi := hTa.1
      have xa := hTa.2.2.2.2
      by_cases hij : i = j
      · subst hij
        exact Tne i ja hTa (xa h hh (Or.inl (by rw [← eb]; exact rb))).symm
      · obtain ⟨v, hv, hvi, hvj⟩ := third i j hi hj
        cases hAn : An h with
        | true =>
          let P : ℕ → Bool := fun k => decide (k = i ∨ k = n + v)
          let Q : ℕ → Bool := fun k => decide (k = n + v)
          have va : V P (n + n + ja) = true := by rw [VT i ja hTa P, (show P (i) = true from by show decide ((i) = i ∨ (i) = n + v) = true; rw [decide_eq_true_eq] <;> omega), (show P (n + i) = false from by show decide ((n + i) = i ∨ (n + i) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have vb : V P (j) = false := by rw [v0 _ _ (by omega)]; exact (show P (j) = false from by show decide ((j) = i ∨ (j) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)
          have ua : V Q (n + n + ja) = false := by rw [VT i ja hTa Q, (show Q (i) = false from by show decide ((i) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega), (show Q (n + i) = false from by show decide ((n + i) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have ub : V Q (j) = false := by rw [v0 _ _ (by omega)]; exact (show Q (j) = false from by show decide ((j) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)
          have hfin := fin (fun w => (w = i ∨ w = n + i ∨ w = n + n + ja)) P Q ?_ ?_ ?_ ?_
          · have f1 : V P (n + n + jo) = true := (hf i v hi hv).trans (by simp <;> omega)
            have f2 : V Q (n + n + jo) = false := col1 v hv
            rw [f1, f2] at hfin
            cases hfin
          · intro k hk hH
            show decide (k = i ∨ k = n + v) = decide (k = n + v)
            have hH2 : ¬((k = i ∨ k = n + i ∨ k = n + n + ja)) := hH
            rw [decide_eq_decide]
            omega
          · intro k hk hkH hr
            have hkH2 : ¬((n + n + k = i ∨ n + n + k = n + i ∨ n + n + k = n + n + ja)) := hkH
            have hr2 : ∃ w, rd A B k w ∧ ((w = i ∨ w = n + i ∨ w = n + n + ja)) := hr.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
            obtain ⟨w, hw, hw2⟩ := hr2
            rcases hw2 with (rfl | rfl | rfl)
            · exfalso; have := xa k hk (Or.inl hw); omega
            · exfalso; have := xa k hk (Or.inr hw); omega
            · exact sa k hk (by rw [ea]; exact hw)
          · rw [hVh, hVh, ea, eb, va, vb, ua, ub]
            simp [hAn]
          · intro hH
            have hH2 : (n + n + jo = i ∨ n + n + jo = n + i ∨ n + n + jo = n + n + ja) := hH
            have := Tno i ja hTa
            omega
        | false =>
          let P : ℕ → Bool := fun k => decide (k = j ∨ k = n + i)
          let Q : ℕ → Bool := fun k => decide (k = j)
          have va : V P (n + n + ja) = true := by rw [VT i ja hTa P, (show P (i) = false from by show decide ((i) = j ∨ (i) = n + i) = false; rw [decide_eq_false_iff_not] <;> omega), (show P (n + i) = true from by show decide ((n + i) = j ∨ (n + i) = n + i) = true; rw [decide_eq_true_eq] <;> omega)]; rfl
          have vb : V P (j) = true := by rw [v0 _ _ (by omega)]; exact (show P (j) = true from by show decide ((j) = j ∨ (j) = n + i) = true; rw [decide_eq_true_eq] <;> omega)
          have ua : V Q (n + n + ja) = false := by rw [VT i ja hTa Q, (show Q (i) = false from by show decide ((i) = j) = false; rw [decide_eq_false_iff_not] <;> omega), (show Q (n + i) = false from by show decide ((n + i) = j) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have ub : V Q (j) = true := by rw [v0 _ _ (by omega)]; exact (show Q (j) = true from by show decide ((j) = j) = true; rw [decide_eq_true_eq] <;> omega)
          have hfin := fin (fun w => (w = i ∨ w = n + i ∨ w = n + n + ja) ∨ w = j) P Q ?_ ?_ ?_ ?_
          · have f1 : V P (n + n + jo) = true := (hf j i hj hi).trans (by simp <;> omega)
            have f2 : V Q (n + n + jo) = false := row1 j hj
            rw [f1, f2] at hfin
            cases hfin
          · intro k hk hH
            show decide (k = j ∨ k = n + i) = decide (k = j)
            have hH2 : ¬((k = i ∨ k = n + i ∨ k = n + n + ja) ∨ k = j) := hH
            rw [decide_eq_decide]
            omega
          · intro k hk hkH hr
            have hkH2 : ¬((n + n + k = i ∨ n + n + k = n + i ∨ n + n + k = n + n + ja) ∨ n + n + k = j) := hkH
            have hr2 : ∃ w, rd A B k w ∧ ((w = i ∨ w = n + i ∨ w = n + n + ja) ∨ w = j) := hr.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
            obtain ⟨w, hw, hw2⟩ := hr2
            rcases hw2 with (rfl | rfl | rfl) | rfl
            · exfalso; have := xa k hk (Or.inl hw); omega
            · exfalso; have := xa k hk (Or.inr hw); omega
            · exact sa k hk (by rw [ea]; exact hw)
            · exact sb k hk (by rw [eb]; exact hw)
          · rw [hVh, hVh, ea, eb, va, vb, ua, ub]
            simp [hAn]
          · intro hH
            have hH2 : (n + n + jo = i ∨ n + n + jo = n + i ∨ n + n + jo = n + n + ja) ∨ n + n + jo = j := hH
            have := Tno i ja hTa
            omega
    · have hi := hTa.1
      have xa := hTa.2.2.2.2
      by_cases hij : i = j
      · subst hij
        exact Tne i ja hTa (xa h hh (Or.inr (by rw [← eb]; exact rb))).symm
      · obtain ⟨v, hv, hvi, hvj⟩ := third i j hi hj
        cases hAn : An h with
        | true =>
          let P : ℕ → Bool := fun k => decide (k = i ∨ k = n + v)
          let Q : ℕ → Bool := fun k => decide (k = n + v)
          have va : V P (n + n + ja) = true := by rw [VT i ja hTa P, (show P (i) = true from by show decide ((i) = i ∨ (i) = n + v) = true; rw [decide_eq_true_eq] <;> omega), (show P (n + i) = false from by show decide ((n + i) = i ∨ (n + i) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have vb : V P (n + j) = false := by rw [v0 _ _ (by omega)]; exact (show P (n + j) = false from by show decide ((n + j) = i ∨ (n + j) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)
          have ua : V Q (n + n + ja) = false := by rw [VT i ja hTa Q, (show Q (i) = false from by show decide ((i) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega), (show Q (n + i) = false from by show decide ((n + i) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have ub : V Q (n + j) = false := by rw [v0 _ _ (by omega)]; exact (show Q (n + j) = false from by show decide ((n + j) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)
          have hfin := fin (fun w => (w = i ∨ w = n + i ∨ w = n + n + ja)) P Q ?_ ?_ ?_ ?_
          · have f1 : V P (n + n + jo) = true := (hf i v hi hv).trans (by simp <;> omega)
            have f2 : V Q (n + n + jo) = false := col1 v hv
            rw [f1, f2] at hfin
            cases hfin
          · intro k hk hH
            show decide (k = i ∨ k = n + v) = decide (k = n + v)
            have hH2 : ¬((k = i ∨ k = n + i ∨ k = n + n + ja)) := hH
            rw [decide_eq_decide]
            omega
          · intro k hk hkH hr
            have hkH2 : ¬((n + n + k = i ∨ n + n + k = n + i ∨ n + n + k = n + n + ja)) := hkH
            have hr2 : ∃ w, rd A B k w ∧ ((w = i ∨ w = n + i ∨ w = n + n + ja)) := hr.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
            obtain ⟨w, hw, hw2⟩ := hr2
            rcases hw2 with (rfl | rfl | rfl)
            · exfalso; have := xa k hk (Or.inl hw); omega
            · exfalso; have := xa k hk (Or.inr hw); omega
            · exact sa k hk (by rw [ea]; exact hw)
          · rw [hVh, hVh, ea, eb, va, vb, ua, ub]
            simp [hAn]
          · intro hH
            have hH2 : (n + n + jo = i ∨ n + n + jo = n + i ∨ n + n + jo = n + n + ja) := hH
            have := Tno i ja hTa
            omega
        | false =>
          let P : ℕ → Bool := fun k => decide (k = i ∨ k = n + j)
          let Q : ℕ → Bool := fun k => decide (k = n + j)
          have va : V P (n + n + ja) = true := by rw [VT i ja hTa P, (show P (i) = true from by show decide ((i) = i ∨ (i) = n + j) = true; rw [decide_eq_true_eq] <;> omega), (show P (n + i) = false from by show decide ((n + i) = i ∨ (n + i) = n + j) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have vb : V P (n + j) = true := by rw [v0 _ _ (by omega)]; exact (show P (n + j) = true from by show decide ((n + j) = i ∨ (n + j) = n + j) = true; rw [decide_eq_true_eq] <;> omega)
          have ua : V Q (n + n + ja) = false := by rw [VT i ja hTa Q, (show Q (i) = false from by show decide ((i) = n + j) = false; rw [decide_eq_false_iff_not] <;> omega), (show Q (n + i) = false from by show decide ((n + i) = n + j) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have ub : V Q (n + j) = true := by rw [v0 _ _ (by omega)]; exact (show Q (n + j) = true from by show decide ((n + j) = n + j) = true; rw [decide_eq_true_eq] <;> omega)
          have hfin := fin (fun w => (w = i ∨ w = n + i ∨ w = n + n + ja) ∨ w = n + j) P Q ?_ ?_ ?_ ?_
          · have f1 : V P (n + n + jo) = true := (hf i j hi hj).trans (by simp <;> omega)
            have f2 : V Q (n + n + jo) = false := col1 j hj
            rw [f1, f2] at hfin
            cases hfin
          · intro k hk hH
            show decide (k = i ∨ k = n + j) = decide (k = n + j)
            have hH2 : ¬((k = i ∨ k = n + i ∨ k = n + n + ja) ∨ k = n + j) := hH
            rw [decide_eq_decide]
            omega
          · intro k hk hkH hr
            have hkH2 : ¬((n + n + k = i ∨ n + n + k = n + i ∨ n + n + k = n + n + ja) ∨ n + n + k = n + j) := hkH
            have hr2 : ∃ w, rd A B k w ∧ ((w = i ∨ w = n + i ∨ w = n + n + ja) ∨ w = n + j) := hr.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
            obtain ⟨w, hw, hw2⟩ := hr2
            rcases hw2 with (rfl | rfl | rfl) | rfl
            · exfalso; have := xa k hk (Or.inl hw); omega
            · exfalso; have := xa k hk (Or.inr hw); omega
            · exact sa k hk (by rw [ea]; exact hw)
            · exact sb k hk (by rw [eb]; exact hw)
          · rw [hVh, hVh, ea, eb, va, vb, ua, ub]
            simp [hAn]
          · intro hH
            have hH2 : (n + n + jo = i ∨ n + n + jo = n + i ∨ n + n + jo = n + n + ja) ∨ n + n + jo = n + j := hH
            have := Tno i ja hTa
            omega
    · have hi := hTa.1
      have hj := hTb.1
      have xa := hTa.2.2.2.2
      have xb := hTb.2.2.2.2
      by_cases hij : i = j
      · subst hij
        exfalso
        have e1 : ja = jb := by
          refine xb ja hTa.2.1 ?_
          rcases hTa.2.2.2.1 with ⟨e, _⟩ | ⟨_, e⟩
          · exact Or.inl (Or.inl e)
          · exact Or.inl (Or.inr e)
        exact hab (by rw [ea, eb, e1])
      · obtain ⟨v, hv, hvi, hvj⟩ := third i j hi hj
        cases hAn : An h with
        | true =>
          let P : ℕ → Bool := fun k => decide (k = i ∨ k = n + v)
          let Q : ℕ → Bool := fun k => decide (k = n + v)
          have va : V P (n + n + ja) = true := by rw [VT i ja hTa P, (show P (i) = true from by show decide ((i) = i ∨ (i) = n + v) = true; rw [decide_eq_true_eq] <;> omega), (show P (n + i) = false from by show decide ((n + i) = i ∨ (n + i) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have vb : V P (n + n + jb) = false := by rw [VT j jb hTb P, (show P (j) = false from by show decide ((j) = i ∨ (j) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega), (show P (n + j) = false from by show decide ((n + j) = i ∨ (n + j) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have ua : V Q (n + n + ja) = false := by rw [VT i ja hTa Q, (show Q (i) = false from by show decide ((i) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega), (show Q (n + i) = false from by show decide ((n + i) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have ub : V Q (n + n + jb) = false := by rw [VT j jb hTb Q, (show Q (j) = false from by show decide ((j) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega), (show Q (n + j) = false from by show decide ((n + j) = n + v) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have hfin := fin (fun w => (w = i ∨ w = n + i ∨ w = n + n + ja)) P Q ?_ ?_ ?_ ?_
          · have f1 : V P (n + n + jo) = true := (hf i v hi hv).trans (by simp <;> omega)
            have f2 : V Q (n + n + jo) = false := col1 v hv
            rw [f1, f2] at hfin
            cases hfin
          · intro k hk hH
            show decide (k = i ∨ k = n + v) = decide (k = n + v)
            have hH2 : ¬((k = i ∨ k = n + i ∨ k = n + n + ja)) := hH
            rw [decide_eq_decide]
            omega
          · intro k hk hkH hr
            have hkH2 : ¬((n + n + k = i ∨ n + n + k = n + i ∨ n + n + k = n + n + ja)) := hkH
            have hr2 : ∃ w, rd A B k w ∧ ((w = i ∨ w = n + i ∨ w = n + n + ja)) := hr.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
            obtain ⟨w, hw, hw2⟩ := hr2
            rcases hw2 with (rfl | rfl | rfl)
            · exfalso; have := xa k hk (Or.inl hw); omega
            · exfalso; have := xa k hk (Or.inr hw); omega
            · exact sa k hk (by rw [ea]; exact hw)
          · rw [hVh, hVh, ea, eb, va, vb, ua, ub]
            simp [hAn]
          · intro hH
            have hH2 : (n + n + jo = i ∨ n + n + jo = n + i ∨ n + n + jo = n + n + ja) := hH
            have := Tno i ja hTa
            omega
        | false =>
          let P : ℕ → Bool := fun k => decide (k = i ∨ k = n + j)
          let Q : ℕ → Bool := fun k => decide (k = i)
          have va : V P (n + n + ja) = true := by rw [VT i ja hTa P, (show P (i) = true from by show decide ((i) = i ∨ (i) = n + j) = true; rw [decide_eq_true_eq] <;> omega), (show P (n + i) = false from by show decide ((n + i) = i ∨ (n + i) = n + j) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have vb : V P (n + n + jb) = true := by rw [VT j jb hTb P, (show P (j) = false from by show decide ((j) = i ∨ (j) = n + j) = false; rw [decide_eq_false_iff_not] <;> omega), (show P (n + j) = true from by show decide ((n + j) = i ∨ (n + j) = n + j) = true; rw [decide_eq_true_eq] <;> omega)]; rfl
          have ua : V Q (n + n + ja) = true := by rw [VT i ja hTa Q, (show Q (i) = true from by show decide ((i) = i) = true; rw [decide_eq_true_eq] <;> omega), (show Q (n + i) = false from by show decide ((n + i) = i) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have ub : V Q (n + n + jb) = false := by rw [VT j jb hTb Q, (show Q (j) = false from by show decide ((j) = i) = false; rw [decide_eq_false_iff_not] <;> omega), (show Q (n + j) = false from by show decide ((n + j) = i) = false; rw [decide_eq_false_iff_not] <;> omega)]; rfl
          have hfin := fin (fun w => (w = i ∨ w = n + i ∨ w = n + n + ja) ∨ (w = j ∨ w = n + j ∨ w = n + n + jb)) P Q ?_ ?_ ?_ ?_
          · have f1 : V P (n + n + jo) = true := (hf i j hi hj).trans (by simp <;> omega)
            have f2 : V Q (n + n + jo) = false := row1 i hi
            rw [f1, f2] at hfin
            cases hfin
          · intro k hk hH
            show decide (k = i ∨ k = n + j) = decide (k = i)
            have hH2 : ¬((k = i ∨ k = n + i ∨ k = n + n + ja) ∨ (k = j ∨ k = n + j ∨ k = n + n + jb)) := hH
            rw [decide_eq_decide]
            omega
          · intro k hk hkH hr
            have hkH2 : ¬((n + n + k = i ∨ n + n + k = n + i ∨ n + n + k = n + n + ja) ∨ (n + n + k = j ∨ n + n + k = n + j ∨ n + n + k = n + n + jb)) := hkH
            have hr2 : ∃ w, rd A B k w ∧ ((w = i ∨ w = n + i ∨ w = n + n + ja) ∨ (w = j ∨ w = n + j ∨ w = n + n + jb)) := hr.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
            obtain ⟨w, hw, hw2⟩ := hr2
            rcases hw2 with (rfl | rfl | rfl) | (rfl | rfl | rfl)
            · exfalso; have := xa k hk (Or.inl hw); omega
            · exfalso; have := xa k hk (Or.inr hw); omega
            · exact sa k hk (by rw [ea]; exact hw)
            · exfalso; have := xb k hk (Or.inl hw); omega
            · exfalso; have := xb k hk (Or.inr hw); omega
            · exact sb k hk (by rw [eb]; exact hw)
          · rw [hVh, hVh, ea, eb, va, vb, ua, ub]
            simp [hAn]
          · intro hH
            have hH2 : (n + n + jo = i ∨ n + n + jo = n + i ∨ n + n + jo = n + n + ja) ∨ (n + n + jo = j ∨ n + n + jo = n + j ∨ n + n + jo = n + n + jb) := hH
            have := Tno i ja hTa
            have := Tno j jb hTb
            omega

def onl (n : ℕ) (Q : ℕ → Bool) : List Bool := (List.range (n + n)).map Q

theorem onl_len (n : ℕ) (Q : ℕ → Bool) : (onl n Q).length = n + n := by simp [onl]

theorem onl_get (n : ℕ) (Q : ℕ → Bool) (k : ℕ) (hk : k < n + n) : (onl n Q).getD k false = Q k := by
  simp [onl, List.getD_eq_getElem?_getD, List.getElem?_range hk]

theorem one_onl (n : ℕ) (u v : Fin n) : PEqualNP.Represents.oneEach u v = onl n (pt n u v) := by
  refine List.ext_getElem (by simp [PEqualNP.Represents.oneEach, onl]) fun k h1 h2 => ?_
  have hk : k < n + n := by simpa [onl] using h2
  simp only [PEqualNP.Represents.oneEach, onl, List.getElem_map, List.getElem_range, pt]
  by_cases h : k < n
  · rw [List.getElem_append_left (by simpa using h)]
    simp only [List.getElem_ofFn, Fin.ext_iff]
    rw [decide_eq_decide]
    have := v.isLt
    omega
  · rw [List.getElem_append_right (by simpa using h)]
    simp only [List.getElem_ofFn, List.length_ofFn, Fin.ext_iff]
    rw [decide_eq_decide]
    have := u.isLt
    omega

theorem vmono (n : ℕ) (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) (Q R : ℕ → Bool) (h : ∀ k, Q k = true → R k = true) (w : ℕ)
    (hw : (run C.gates (onl n Q)).getD w false = true) : (run C.gates (onl n R)).getD w false = true := by
  refine mono C.gates (onl n Q) (onl n R) (by simp [onl]) ?_ (fun g hg => by simpa using (hC g hg).1) w hw
  intro i hi
  by_cases hin : i < n + n
  · rw [onl_get n _ i hin] at hi ⊢; exact h i hi
  · rw [List.getD_eq_default _ _ (by rw [onl_len]; omega)] at hi; cases hi

/-- two indices: every input is seen, so at least three gates -/
theorem two (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C)
    (hf : ∀ u v : Fin 2, C.eval (PEqualNP.Represents.oneEach u v) = decide (u ≠ v)) : 3 ≤ C.size := by
  classical
  obtain ⟨S, hS, hdet⟩ := det C.gates 4 (fun g hg => (hC g hg).2) {C.output}
  have hv : ∀ u v : Fin 2, (run C.gates (onl 2 (pt 2 u v))).getD C.output false = decide (u ≠ v) := by
    intro u v
    rw [← one_onl]; exact hf u v
  have row : ∀ u : Fin 2, (run C.gates (onl 2 fun k => decide (k = (u : ℕ)))).getD C.output false = false := by
    intro u
    by_contra h
    have h1 := vmono 2 C hC (fun k => decide (k = (u : ℕ))) (pt 2 u u) (by
      intro k hk
      have : k = (u : ℕ) := by simpa using hk
      simp [pt, this]) C.output (by simpa using h)
    rw [hv u u] at h1
    simp at h1
  have col : ∀ u : Fin 2, (run C.gates (onl 2 fun k => decide (k = 2 + (u : ℕ)))).getD C.output false = false := by
    intro u
    by_contra h
    have h1 := vmono 2 C hC (fun k => decide (k = 2 + (u : ℕ))) (pt 2 u u) (by
      intro k hk
      have : k = 2 + (u : ℕ) := by simpa using hk
      simp [pt, this]) C.output (by simpa using h)
    rw [hv u u] at h1
    simp at h1
  have see : ∀ (w : ℕ) (Q R : ℕ → Bool), (∀ k, k ≠ w → Q k = R k) → (run C.gates (onl 2 Q)).getD C.output false ≠ (run C.gates (onl 2 R)).getD C.output false → w ∈ S := by
    intro w Q R hQR hne
    by_contra hw
    refine hne (hdet (onl 2 Q) (onl 2 R) (by simp [onl]) (by simp [onl]) (fun i hi => ?_) C.output (by simp))
    by_cases hin : i < 2 + 2
    · rw [onl_get 2 _ i hin, onl_get 2 _ i hin]
      exact hQR i fun e => hw (e ▸ hi)
    · rw [List.getD_eq_default _ _ (by rw [onl_len]; omega), List.getD_eq_default _ _ (by rw [onl_len]; omega)]
  have h0 : 0 ∈ S := see 0 (pt 2 (0 : Fin 2) (1 : Fin 2)) (fun k => decide (k = 2 + ((1 : Fin 2) : ℕ))) (by intro k hk; simp [pt, hk]) (by rw [hv, col]; decide)
  have h1 : 1 ∈ S := see 1 (pt 2 (1 : Fin 2) (0 : Fin 2)) (fun k => decide (k = 2 + ((0 : Fin 2) : ℕ))) (by intro k hk; simp [pt, hk]) (by rw [hv, col]; decide)
  have h2 : 2 ∈ S := see 2 (pt 2 (1 : Fin 2) (0 : Fin 2)) (fun k => decide (k = ((1 : Fin 2) : ℕ))) (by intro k hk; simp [pt, hk]) (by rw [hv, row]; decide)
  have h3 : 3 ∈ S := see 3 (pt 2 (0 : Fin 2) (1 : Fin 2)) (fun k => decide (k = ((0 : Fin 2) : ℕ))) (by intro k hk; simp [pt, hk]) (by rw [hv, row]; decide)
  have hsub : ({0, 1, 2, 3} : Finset ℕ) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have hc := Finset.card_le_card hsub
  have e : ({0, 1, 2, 3} : Finset ℕ).card = 4 := by decide
  rw [e] at hc
  rw [Finset.card_singleton] at hS
  have : C.size = C.gates.length := rfl
  omega

theorem main : ∀ (n : ℕ) (C : Circuit), PEqualNP.MetaComplexity.Monotone2 C → (∀ u v : Fin n, C.eval (PEqualNP.Represents.oneEach u v) = decide (u ≠ v)) → 3 * n ≤ C.size + 3 := by
  intro n
  induction n with
  | zero => intro C _ _; omega
  | succ k ih =>
    intro C0 hC0 hf0
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k
      · omega
      · have := two C0 hC0 hf0
        omega
    classical
    -- a least circuit
    have hex : ∃ s, ∃ C : Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size = s ∧ ∀ u v : Fin (k + 1), C.eval (PEqualNP.Represents.oneEach u v) = decide (u ≠ v) := ⟨_, C0, hC0, rfl, hf0⟩
    obtain ⟨C, hC, hCs, hf⟩ := Nat.find_spec hex
    have hmin : ∀ D : Circuit, PEqualNP.MetaComplexity.Monotone2 D → (∀ u v : Fin (k + 1), D.eval (PEqualNP.Represents.oneEach u v) = decide (u ≠ v)) → C.size ≤ D.size := by
      intro D h1 h2
      rw [hCs]
      exact Nat.find_min' hex ⟨D, h1, rfl, h2⟩
    have hle : C.size ≤ C0.size := hmin C0 hC0 hf0
    suffices hs : 3 * (k + 1) ≤ C.size + 3 by omega
    set n := k + 1 with hn
    have hn3 : 3 ≤ n := by omega
    let V : (ℕ → Bool) → ℕ → Bool := fun Q w => (run C.gates (onl n Q)).getD w false
    have hm : C.size = C.gates.length := rfl
    have hV : ∀ u v : Fin n, ∀ w, V (pt n u v) w = (run C.gates (PEqualNP.Represents.oneEach u v)).getD w false := by
      intro u v w
      rw [one_onl]
    have hlen1 : ∀ u v : Fin n, (PEqualNP.Represents.oneEach u v).length = n + n := fun u v => by
      simp only [PEqualNP.Represents.oneEach, List.length_append, List.length_ofFn]
    have nonc : ¬∃ b, ∀ p : Fin n × Fin n, C.eval (PEqualNP.Represents.oneEach p.1 p.2) = b := by
      rintro ⟨b, hb⟩
      have h1 := hb (⟨0, by omega⟩, ⟨0, by omega⟩)
      have h2 := hb (⟨0, by omega⟩, ⟨1, by omega⟩)
      rw [hf] at h1 h2
      rw [← h1] at h2
      simp at h2
    -- no gate is constant or a copy on the points
    have irr0 : ∀ j < C.gates.length, ¬((∃ b, ∀ p : Fin n × Fin n, (run C.gates (PEqualNP.Represents.oneEach p.1 p.2)).getD (n + n + j) false = b) ∨
        ∃ w < n + n + j, ∀ p : Fin n × Fin n, (run C.gates (PEqualNP.Represents.oneEach p.1 p.2)).getD (n + n + j) false = (run C.gates (PEqualNP.Represents.oneEach p.1 p.2)).getD w false) := by
      intro j hj hbad
      obtain ⟨D, d1, d2, d3⟩ := engine3 (n + n) (n + n) C (fun p : Fin n × Fin n => PEqualNP.Represents.oneEach p.1 p.2) (fun p => PEqualNP.Represents.oneEach p.1 p.2)
        (fun p => hlen1 _ _) (fun p => hlen1 _ _) {j} hC (fun w hw => Or.inr ⟨w, hw, fun _ => rfl⟩) nonc (by
          intro i hi
          have : i = j := by simpa using hi
          subst this
          exact ⟨hj, hbad⟩)
      have := hmin D d1 fun u v => (d3 (u, v)).trans (hf u v)
      rw [Finset.card_singleton] at d2
      omega
    have shape : ∀ j, j < C.gates.length → ∃ a b : ℕ, ∃ c : Bool, a < n + n + j ∧ b < n + n + j ∧ a ≠ b ∧
        ∀ Q, V Q (n + n + j) = if c = true then V Q a && V Q b else V Q a || V Q b := by
      intro j hj
      obtain ⟨hop, hl⟩ := hC _ (List.getElem_mem hj)
      have hop' : C.gates[j].op = GateOp.and ∨ C.gates[j].op = GateOp.or := by simpa using hop
      have rg0 : ∀ l : List Bool, l.length = n + n → (run C.gates l).getD (n + n + j) false = C.gates[j].op.eval (C.gates[j].inputs.map fun i => if i < n + n + j then (run C.gates l).getD i false else false) := by
        intro l hll
        have := run_gate C.gates l j hj
        rw [hll] at this
        exact this
      have bad := irr0 j hj
      generalize hin : C.gates[j].inputs = l at hl rg0
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
      · exact absurd (Or.inl ⟨C.gates[j].op.eval [], fun p => by rw [rg0 _ (hlen1 _ _)]; rfl⟩) bad
      · by_cases ha : a < n + n + j
        · refine absurd (Or.inr ⟨a, ha, fun p => ?_⟩) bad
          rw [rg0 _ (hlen1 _ _)]
          rcases hop' with e | e <;> simp [e, GateOp.eval, ha]
        · refine absurd (Or.inl ⟨false, fun p => ?_⟩) bad
          rw [rg0 _ (hlen1 _ _)]
          rcases hop' with e | e <;> simp [e, GateOp.eval, ha]
      · by_cases ha : a < n + n + j
        · by_cases hb : b < n + n + j
          · by_cases hab : a = b
            · refine absurd (Or.inr ⟨a, ha, fun p => ?_⟩) bad
              rw [rg0 _ (hlen1 _ _), ← hab]
              rcases hop' with e | e <;> simp [e, GateOp.eval, ha]
            · rcases hop' with e | e
              · refine ⟨a, b, true, ha, hb, hab, fun Q => ?_⟩
                have := rg0 (onl n Q) (onl_len n Q)
                rw [e] at this
                simp only [List.map_cons, List.map_nil, if_pos ha, if_pos hb, GateOp.eval, List.all_cons, List.all_nil, id, Bool.and_true] at this
                simpa [V] using this
              · refine ⟨a, b, false, ha, hb, hab, fun Q => ?_⟩
                have := rg0 (onl n Q) (onl_len n Q)
                rw [e] at this
                simp only [List.map_cons, List.map_nil, if_pos ha, if_pos hb, GateOp.eval, List.any_cons, List.any_nil, id, Bool.or_false] at this
                simpa [V] using this
          · rcases hop' with e | e
            · refine absurd (Or.inl ⟨false, fun p => ?_⟩) bad
              rw [rg0 _ (hlen1 _ _)]
              simp [e, GateOp.eval, hb]
            · refine absurd (Or.inr ⟨a, ha, fun p => ?_⟩) bad
              rw [rg0 _ (hlen1 _ _)]
              simp [e, GateOp.eval, ha, hb]
        · rcases hop' with e | e
          · refine absurd (Or.inl ⟨false, fun p => ?_⟩) bad
            rw [rg0 _ (hlen1 _ _)]
            simp [e, GateOp.eval, ha]
          · by_cases hb : b < n + n + j
            · refine absurd (Or.inr ⟨b, hb, fun p => ?_⟩) bad
              rw [rg0 _ (hlen1 _ _)]
              simp [e, GateOp.eval, ha, hb]
            · refine absurd (Or.inl ⟨false, fun p => ?_⟩) bad
              rw [rg0 _ (hlen1 _ _)]
              simp [e, GateOp.eval, ha, hb]
      · simp at hl
    choose! A B An hA hB hAB hv1 using shape
    have hout : C.output < n + n + C.gates.length := by
      by_contra h
      refine nonc ⟨false, fun p => ?_⟩
      change (run C.gates (PEqualNP.Represents.oneEach p.1 p.2)).getD C.output false = false
      exact List.getD_eq_default _ _ (by rw [run_length, hlen1]; omega)
    obtain ⟨i, hi, a, b, c, ha, hb, hc, hab, hac, hbc, ka, kb, kc⟩ := core n hn3 C.gates.length A B An V C.output hA hB hAB
      (fun Q w hw => by
        simp only [V]
        rw [run_input _ _ _ (by rw [onl_len]; exact hw), onl_get n Q w hw])
      (fun Q j hj => hv1 j hj Q) hout
      (fun u v hu hv => by
        have := hf ⟨u, hu⟩ ⟨v, hv⟩
        rw [one_onl] at this
        change (run C.gates (onl n (pt n u v))).getD C.output false = _ at this
        simp only [V]
        rw [this]
        simp [Fin.ext_iff])
      (fun j hj w hw hall => irr0 j hj (Or.inr ⟨w, hw, fun p => by rw [← hV, ← hV]; exact hall _ _ p.1.isLt p.2.isLt⟩))
    -- remove index `i`
    let ii : Fin (k + 1) := ⟨i, hi⟩
    have hsa : ∀ u : Fin k, ((ii.succAbove u : Fin (k + 1)) : ℕ) ≠ i := fun u h => Fin.succAbove_ne ii u (Fin.ext h)
    have hlen2 : ∀ u v : Fin k, (PEqualNP.Represents.oneEach u v).length = k + k := by intro u v; simp [PEqualNP.Represents.oneEach]
    have kf : ∀ j, Kill n V i j → (∃ b, ∀ p : Fin k × Fin k, (run C.gates (PEqualNP.Represents.oneEach (ii.succAbove p.1) (ii.succAbove p.2))).getD (n + n + j) false = b) ∨
        ∃ w < n + n + j, ∀ p : Fin k × Fin k, (run C.gates (PEqualNP.Represents.oneEach (ii.succAbove p.1) (ii.succAbove p.2))).getD (n + n + j) false = (run C.gates (PEqualNP.Represents.oneEach (ii.succAbove p.1) (ii.succAbove p.2))).getD w false := by
      rintro j (⟨b, h⟩ | ⟨w, hw, h⟩)
      · exact Or.inl ⟨b, fun p => by rw [← hV]; exact h _ _ (Fin.isLt _) (Fin.isLt _) (hsa _) (hsa _)⟩
      · exact Or.inr ⟨w, hw, fun p => by rw [← hV, ← hV]; exact h _ _ (Fin.isLt _) (Fin.isLt _) (hsa _) (hsa _)⟩
    obtain ⟨D, d1, d2, d3⟩ := engine3 (n + n) (k + k) C (fun p : Fin k × Fin k => PEqualNP.Represents.oneEach (ii.succAbove p.1) (ii.succAbove p.2)) (fun p => PEqualNP.Represents.oneEach p.1 p.2)
      (fun p => hlen1 _ _) (fun p => hlen2 _ _) {a, b, c} hC (by
        intro w hw
        by_cases h : w < n
        · by_cases hwi : w = i
          · left
            refine ⟨false, fun p => ?_⟩
            rw [one_onl, onl_get n _ w hw, pt, decide_eq_false_iff_not]
            have := hsa p.1
            omega
          · right
            obtain ⟨u', hu'⟩ := Fin.exists_succAbove_eq (x := (⟨w, h⟩ : Fin (k + 1))) (y := ii) (fun e => hwi (congrArg Fin.val e))
            refine ⟨u', by have := u'.isLt; omega, fun p => ?_⟩
            rw [one_onl, one_onl, onl_get n _ w hw, onl_get k _ _ (by have := u'.isLt; omega)]
            simp only [pt]
            rw [decide_eq_decide]
            have e1 : w = ((ii.succAbove p.1 : Fin (k + 1)) : ℕ) ↔ (u' : ℕ) = p.1 := by
              rw [← show ((ii.succAbove u' : Fin (k + 1)) : ℕ) = w from congrArg Fin.val hu', ← Fin.ext_iff, ← Fin.ext_iff, (Fin.succAbove_right_injective).eq_iff]
            have := u'.isLt
            constructor
            · rintro (e | e)
              · exact Or.inl (e1.1 e)
              · omega
            · rintro (e | e)
              · exact Or.inl (e1.2 e)
              · omega
        · by_cases hwi : w = n + i
          · left
            refine ⟨false, fun p => ?_⟩
            rw [one_onl, onl_get n _ w hw, pt, decide_eq_false_iff_not]
            have := hsa p.2
            have := (ii.succAbove p.1).isLt
            omega
          · right
            obtain ⟨u', hu'⟩ := Fin.exists_succAbove_eq (x := (⟨w - n, by omega⟩ : Fin (k + 1))) (y := ii) (fun e => hwi (by have := congrArg Fin.val e; simp only [ii] at this; omega))
            refine ⟨k + u', by have := u'.isLt; omega, fun p => ?_⟩
            rw [one_onl, one_onl, onl_get n _ w hw, onl_get k _ _ (by have := u'.isLt; omega)]
            simp only [pt]
            rw [decide_eq_decide]
            have e0 : ((ii.succAbove u' : Fin (k + 1)) : ℕ) = w - n := congrArg Fin.val hu'
            have e1 : w - n = ((ii.succAbove p.2 : Fin (k + 1)) : ℕ) ↔ (u' : ℕ) = p.2 := by
              rw [← e0, ← Fin.ext_iff, ← Fin.ext_iff, (Fin.succAbove_right_injective).eq_iff]
            have h1 := u'.isLt
            have h2 := p.1.isLt
            have h3 := (ii.succAbove p.1).isLt
            constructor
            · rintro (e | e)
              · omega
              · have := e1.1 (by omega); omega
            · rintro (e | e)
              · omega
              · have := e1.2 (by omega); omega)
      (by
        rintro ⟨b, hb⟩
        have h1 := hb (⟨0, by omega⟩, ⟨0, by omega⟩)
        have h2 := hb (⟨0, by omega⟩, ⟨1, by omega⟩)
        simp only [hf] at h1 h2
        rw [← h1] at h2
        simp [(Fin.succAbove_right_injective).eq_iff] at h2)
      (by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact ⟨ha, kf _ ka⟩
        · exact ⟨hb, kf _ kb⟩
        · exact ⟨hc, kf _ kc⟩)
    have hD := ih D d1 fun u v => by
      rw [d3 (u, v), hf]
      simp only [ne_eq, (Fin.succAbove_right_injective).eq_iff]
    have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    rw [hcard] at d2
    omega

theorem aux : True := trivial

end PEqualNP.Outside.L_meta_19158.Crown.D7626

theorem PEqualNP.Outside.L_meta_19158.Crown.D7626 : ∀ n s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s → 3 * n ≤ s + 3 := by
  rintro n s ⟨C, hC, hs, hf⟩
  have := PEqualNP.Outside.L_meta_19158.Crown.D7626.main n C hC hf
  omega
namespace PEqualNP.Outside.L_meta_19158.Crown
open PEqualNP.Represents PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

theorem signedCrownFloor {n : ℕ} (hn : 3 ≤ n) (C : Circuit) (hf : FanInTwo C)
    (hr : Represents (fun u v : Fin n => decide (u ≠ v)) C) : 2*n ≤ C.size := by
  have lo := D25770 n n (fun u v : Fin n => decide (u ≠ v)) (C := C)
    (by omega) (by omega)
    (fun i j h => ⟨j, by simp [h], by simp⟩)
    (fun i j h => ⟨j, by simp [Ne.symm h], by simp⟩)
    hf hr (fun h => by have p := D7626 n (n+n-1) h; omega)
  omega

theorem crownComparison {n s : ℕ} (hn : 3 ≤ n) (C : Circuit) (hf : FanInTwo C)
    (hs : C.size ≤ s) (hr : Represents (fun u v : Fin n => decide (u ≠ v)) C) :
    RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) (s+(2*n-5)) := by
  have lo := signedCrownFloor hn C hf hr
  obtain ⟨M,hm,hlen,hrep⟩ := CrownUpper.main_aux n hn
  refine ⟨M,hm,hlen.trans (by omega),?_⟩
  intro u v
  simpa only [ne_eq, Fin.val_inj] using hrep u v

end PEqualNP.Outside.L_meta_19158.Crown

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_19158.Border

private theorem wires_append (gs hs : List Gate) (out : ℕ) (x : List Bool) :
    (⟨gs ++ hs, out⟩ : Circuit).wires x =
      hs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        ((⟨gs, 0⟩ : Circuit).wires x) := by
  simp [Circuit.wires, List.foldl_append]

private theorem wires_length (gs : List Gate) (out : ℕ) (x : List Bool) :
    ((⟨gs, out⟩ : Circuit).wires x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    simp [Circuit.wires, List.foldl_append] at ih ⊢
    omega

private theorem wires_getD_prefix (gs hs : List Gate) (x : List Bool) (i : ℕ)
    (hi : i < x.length + gs.length) :
    ((⟨gs ++ hs, 0⟩ : Circuit).wires x).getD i false =
      ((⟨gs, 0⟩ : Circuit).wires x).getD i false := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    have hlen : i < ((⟨gs ++ hs, 0⟩ : Circuit).wires x).length := by
      rw [wires_length, List.length_append]; omega
    rw [← List.append_assoc, wires_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]
    exact ih

private theorem oneEach_length {r c : ℕ} (u : Fin r) (v : Fin c) :
    (oneEach u v).length = r + c := by
  simp [oneEach]

private theorem oneEach_getD_left {r c : ℕ} (u : Fin r) (v : Fin c) (i : ℕ) (hi : i < r) :
    (oneEach u v).getD i false = decide (u.val = i) := by
  simp [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi, Fin.ext_iff, eq_comm]

private theorem oneEach_getD_right {r c : ℕ} (u : Fin r) (v : Fin c) (j : ℕ) (hj : j < c) :
    (oneEach u v).getD (r + j) false = decide (v.val = j) := by
  simp [oneEach, List.getD_eq_getElem?_getD, hj, Fin.ext_iff, eq_comm]

private theorem list_any_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem map_gates_sim (L1 M : ℕ) (ρ : ℕ → ℕ) (gs : List Gate) (x W2 : List Bool)
    (hxlen : x.length = L1)
    (hM : W2.length + gs.length ≤ M)
    (hρ_in : ∀ i < L1, (ρ i < W2.length ∧ W2.getD (ρ i) false = x.getD i false) ∨
                       (M ≤ ρ i ∧ x.getD i false = false))
    (hρ_ge : ∀ i, L1 ≤ i → ρ i = i - L1 + W2.length) :
    ∀ (i : ℕ),
      ((⟨gs.map (fun g => ⟨g.op, g.inputs.map ρ⟩), 0⟩ : Circuit).wires W2).getD (ρ i) false =
        ((⟨gs, 0⟩ : Circuit).wires x).getD i false := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro i
    simp only [List.map_nil, Circuit.wires, List.foldl_nil]
    by_cases hi : i < L1
    · rcases hρ_in i hi with ⟨_, heq⟩ | ⟨hge, hfalse⟩
      · exact heq
      · have : W2.length ≤ ρ i := by simp at hM; omega
        rw [hfalse, List.getD_eq_getElem?_getD, List.getElem?_eq_none this]; rfl
    · have h1 : L1 ≤ i := by omega
      have h2 : W2.length ≤ ρ i := by rw [hρ_ge i h1]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : x.length ≤ i),
        List.getElem?_eq_none h2]
  | append_singleton gs g ih =>
    intro i
    have hM' : W2.length + gs.length ≤ M := by simp at hM; omega
    have ih' := ih hM'
    set gs' : List Gate := gs.map (fun g => ⟨g.op, g.inputs.map ρ⟩)
    set g' : Gate := ⟨g.op, g.inputs.map ρ⟩
    have hmap : (gs ++ [g]).map (fun g => ⟨g.op, g.inputs.map ρ⟩) = gs' ++ [g'] := by
      simp [gs', g']
    rw [hmap, wires_append, wires_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set W1 := (⟨gs, 0⟩ : Circuit).wires x
    set W2' := (⟨gs', 0⟩ : Circuit).wires W2
    have hW1len : W1.length = L1 + gs.length := by rw [wires_length, hxlen]
    have hW2'len : W2'.length = W2.length + gs.length := by
      rw [wires_length]; simp [gs']
    have hval_eq : g'.op.eval (g'.inputs.map fun k => W2'.getD k false) =
        g.op.eval (g.inputs.map fun k => W1.getD k false) := by
      simp only [g', List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      exact ih' k
    rw [hval_eq]
    by_cases hi_lt : i < L1 + gs.length
    · by_cases h1 : i < L1
      · rcases hρ_in i h1 with ⟨hρlt, _⟩ | ⟨hρge, hfalse⟩
        · have hL : ∀ (l : List Bool) (a : Bool) (k : ℕ), k < l.length →
              (l ++ [a]).getD k false = l.getD k false := by
            intro l a k hk
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]
          rw [hL W2' _ (ρ i) (by omega), hL W1 _ i (by omega)]
          exact ih' i
        · have hW2_ge : (W2' ++ [g.op.eval (g.inputs.map fun k => W1.getD k false)]).length ≤ ρ i := by
            simp only [List.length_append, List.length_singleton, hW2'len]
            simp at hM; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hW2_ge]
          simp only [Option.getD_none]
          have hW1_get : (W1 ++ [g.op.eval (g.inputs.map fun k => W1.getD k false)]).getD i false = x.getD i false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < W1.length),
              ← List.getD_eq_getElem?_getD]
            have hpre := wires_getD_prefix [] gs x i (by simpa [hxlen] using h1)
            simpa [W1, Circuit.wires] using hpre
          rw [hW1_get, hfalse]
      · have hρi_lt : ρ i < W2'.length := by rw [hρ_ge i (by omega)]; omega
        have hL : ∀ (l : List Bool) (a : Bool) (k : ℕ), k < l.length →
            (l ++ [a]).getD k false = l.getD k false := by
          intro l a k hk
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]
        rw [hL W2' _ (ρ i) hρi_lt, hL W1 _ i (by omega)]
        exact ih' i
    · by_cases hi_eq : i = L1 + gs.length
      · subst hi_eq
        have hρi_eq : ρ (L1 + gs.length) = W2'.length := by
          rw [hρ_ge _ (by omega)]; omega
        rw [hρi_eq, ← hW1len]
        simp [List.getD_eq_getElem?_getD]
      · have hρi_gt : W2'.length + 1 ≤ ρ i := by
          rw [hρ_ge i (by omega)]; omega
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp [hW1len]; omega : (W1 ++ [_]).length ≤ i),
          List.getElem?_eq_none (by simp [hW2'len]; omega : (W2' ++ [_]).length ≤ ρ i)]


def Signed {r c : Nat} (A : Fin r → Fin c → Bool) (s : Nat) : Prop :=
  ∃ C : Circuit,FanInTwo C ∧ C.size≤s ∧ Represents A C

theorem restrict {n m n0 m0 s : Nat} (A : Fin n → Fin m → Bool)
    (fi : Fin n0 → Fin n) (gi : Fin m0 → Fin m) (hfi : Function.Injective fi) (hgi : Function.Injective gi)
    (hc : Signed A s) : Signed (fun u v => A (fi u) (gi v)) s := by
    classical
    obtain ⟨C,hfanC,hsizeC,hrepC⟩ := hc
    let bad := n0 + m0 + C.gates.length
    let σ : ℕ → ℕ := fun i =>
      if h1 : i < n then
        if h2 : ∃ u0 : Fin n0, (fi u0).val = i then (Classical.choose h2).val else bad
      else if h3 : i < n + m then
        if h4 : ∃ v0 : Fin m0, (gi v0).val = i - n then n0 + (Classical.choose h4).val else bad
      else i - (n + m) + (n0 + m0)
    let gs' : List Gate := C.gates.map (fun gt => ⟨gt.op, gt.inputs.map σ⟩)
    refine ⟨(⟨gs', σ C.output⟩ : Circuit), ?_, ?_, ?_⟩
    · intro gt hgt
      simp only [gs', List.mem_map] at hgt
      rcases hgt with ⟨gt0, hgt0, rfl⟩
      have ⟨hop, hlen⟩ := hfanC gt0 hgt0
      exact ⟨hop, by simpa using hlen⟩
    · simp only [Circuit.size, gs', List.length_map]
      exact hsizeC
    · intro u0 v0
      simp only [Circuit.eval]
      have hsim := map_gates_sim (n + m) bad σ C.gates (oneEach (fi u0) (gi v0)) (oneEach u0 v0)
        (oneEach_length (fi u0) (gi v0)) (by rw [oneEach_length])
        (fun i hi => by
          by_cases h1 : i < n
          · by_cases h2 : ∃ u' : Fin n0, (fi u').val = i
            · left
              have hσ : σ i = (Classical.choose h2).val := by simp [σ, h1, h2]
              rw [hσ]
              set u' := Classical.choose h2
              have hu' : (fi u').val = i := Classical.choose_spec h2
              refine ⟨by rw [oneEach_length]; omega, ?_⟩
              rw [oneEach_getD_left u0 v0 u'.val u'.isLt, oneEach_getD_left (fi u0) (gi v0) i h1]
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq]
              constructor
              · intro heq; have h0 : u0 = u' := Fin.ext heq; subst h0; exact hu'
              · intro heq
                have hfi_eq : fi u0 = fi u' := Fin.ext (heq.trans hu'.symm)
                exact congrArg Fin.val (hfi hfi_eq)
            · right
              have hσ : σ i = bad := by simp [σ, h1, h2]
              rw [hσ, oneEach_getD_left (fi u0) (gi v0) i h1]
              refine ⟨le_rfl, ?_⟩
              simp only [decide_eq_false_iff_not]
              intro heq; exact h2 ⟨u0, heq⟩
          · have h3 : i < n + m := hi
            by_cases h4 : ∃ v' : Fin m0, (gi v').val = i - n
            · left
              have hσ : σ i = n0 + (Classical.choose h4).val := by simp [σ, h1, h3, h4]
              rw [hσ]
              set v' := Classical.choose h4
              have hv' : (gi v').val = i - n := Classical.choose_spec h4
              refine ⟨by rw [oneEach_length]; omega, ?_⟩
              have hsub : n + (i - n) = i := by omega
              rw [oneEach_getD_right u0 v0 v'.val v'.isLt, ← hsub,
                  oneEach_getD_right (fi u0) (gi v0) (i - n) (by omega)]
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq]
              constructor
              · intro heq; have h0 : v0 = v' := Fin.ext heq; subst h0; exact hv'
              · intro heq
                have hgi_eq : gi v0 = gi v' := Fin.ext (heq.trans hv'.symm)
                exact congrArg Fin.val (hgi hgi_eq)
            · right
              have hσ : σ i = bad := by simp [σ, h1, h3, h4]
              have hsub : n + (i - n) = i := by omega
              rw [hσ, ← hsub, oneEach_getD_right (fi u0) (gi v0) (i - n) (by omega)]
              refine ⟨le_rfl, ?_⟩
              simp only [decide_eq_false_iff_not]
              intro heq; exact h4 ⟨v0, heq⟩)
        (fun i hi => by
          have h1 : ¬ i < n := by omega
          have h3 : ¬ i < n + m := by omega
          simp [σ, h1, h3, oneEach_length])
      have hres := hsim C.output
      change ((⟨gs', σ C.output⟩ : Circuit).wires (oneEach u0 v0)).getD (σ C.output) false =
        C.eval (oneEach (fi u0) (gi v0)) at hres
      rw [hres, hrepC (fi u0) (gi v0)]

def flip (N : Nat) (C : Circuit) : Circuit :=
  ⟨C.gates ++ [⟨.not,[C.output]⟩],N+C.gates.length⟩

theorem flip_eval (N : Nat) (C : Circuit) (x : List Bool) (hx : x.length=N) :
    (flip N C).eval x = !(C.eval x) := by
  let W:=C.wires x
  have wl : W.length=N+C.gates.length := (wires_length C.gates C.output x).trans (by rw [hx])
  have nw : (flip N C).wires x = W ++ [!(W.getD C.output false)] :=
    wires_append C.gates [⟨.not,[C.output]⟩] _ x
  change ((flip N C).wires x).getD (N+C.gates.length) false = !(W.getD C.output false)
  rw [nw,←wl]
  simp

theorem flip_fan (N : Nat) (C : Circuit) (hf : FanInTwo C) : FanInTwo (flip N C) := by
  intro g hg
  rcases List.mem_append.mp hg with h|h
  · exact hf g h
  · simp only [List.mem_singleton] at h
    subst g
    simp

theorem inducedCoMatchingFloor {n m k s : Nat} (hk : 3≤k)
    (A : Fin n → Fin m → Bool) (fi : Fin k → Fin n) (gi : Fin k → Fin m)
    (hi : Function.Injective fi) (hj : Function.Injective gi) (hc : Signed A s)
    (h : ∀ u v, A (fi u) (gi v)=decide (u≠v)) : 2*k ≤ s := by
  obtain ⟨D,hD,hsize,rep⟩ := restrict A fi gi hi hj hc
  exact (PEqualNP.Outside.L_meta_19158.Crown.signedCrownFloor hk D hD
    (fun u v => (rep u v).trans (h u v))).trans hsize

theorem inducedMatchingFloor {n m k s : Nat} (hk : 3≤k)
    (A : Fin n → Fin m → Bool) (fi : Fin k → Fin n) (gi : Fin k → Fin m)
    (hi : Function.Injective fi) (hj : Function.Injective gi) (hc : Signed A s)
    (h : ∀ u v, A (fi u) (gi v)=decide (u=v)) : 2*k ≤ s+1 := by
  obtain ⟨D,hD,hsize,rep⟩ := restrict A fi gi hi hj hc
  have hr : Represents (fun u v : Fin k => decide (u≠v)) (flip (k+k) D) := by
    intro u v
    rw [flip_eval _ _ _ (oneEach_length u v),rep u v]
    change !(A (fi u) (gi v)) = decide (u≠v)
    rw [h]
    by_cases eq : u=v <;> simp [eq]
  have lo := PEqualNP.Outside.L_meta_19158.Crown.signedCrownFloor hk (flip (k+k) D)
    (flip_fan _ D hD) hr
  have sz : (flip (k+k) D).size=D.size+1 := by simp [flip,Circuit.size]
  omega

end PEqualNP.Outside.L_meta_19158.Border
