import PEqualNP.Defs

namespace PEqualNP.Outside.AuxSmall7971

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (Monotone2)
open PEqualNP.MetaComplexity.NestedCover (gateAt ReadsBack)
open PEqualNP.EdgeOwnership (InCone cones coneStep)
open PEqualNP.GenericRejection (incidenceInput)

def appendStep {α : Type} (next : List α → Gate → α) (xs : List α) (g : Gate) :
    List α := xs ++ [next xs g]

lemma fold_length {α : Type} (next : List α → Gate → α) (gs : List Gate) (xs : List α) :
    (gs.foldl (appendStep next) xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, appendStep, List.length_append, List.length_cons,
      List.length_nil]
    omega

lemma fold_getD_lt {α : Type} (next : List α → Gate → α) (gs : List Gate)
    (xs : List α) (i : ℕ) (d : α) (hi : i < xs.length) :
    (gs.foldl (appendStep next) xs).getD i d = xs.getD i d := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by simp [appendStep]; omega)]
    exact List.getD_append _ _ _ _ hi

lemma fold_prefix {α : Type} (next : List α → Gate → α) (gs : List Gate)
    (xs : List α) (j i : ℕ) (d : α)
    (hi : i < ((gs.take j).foldl (appendStep next) xs).length) :
    (gs.foldl (appendStep next) xs).getD i d =
      ((gs.take j).foldl (appendStep next) xs).getD i d := by
  calc
    _ = ((gs.take j ++ gs.drop j).foldl (appendStep next) xs).getD i d := by
      rw [List.take_append_drop]
    _ = _ := by rw [List.foldl_append, fold_getD_lt next _ _ i d hi]

lemma fold_at {α : Type} (next : List α → Gate → α) (gs : List Gate)
    (xs : List α) (j : ℕ) (hj : j < gs.length) (d : α) :
    (gs.foldl (appendStep next) xs).getD (xs.length + j) d =
      next ((gs.take j).foldl (appendStep next) xs) gs[j] := by
  let pre := (gs.take j).foldl (appendStep next) xs
  have hlen : pre.length = xs.length + j := by
    simp [pre, fold_length, Nat.min_eq_left (Nat.le_of_lt hj)]
  calc
    _ = ((gs.take j ++ gs.drop j).foldl (appendStep next) xs).getD (xs.length + j) d := by
      rw [List.take_append_drop]
    _ = _ := by
      rw [List.foldl_append, List.drop_eq_getElem_cons hj, List.foldl_cons]
      change ((gs.drop (j + 1)).foldl (appendStep next)
        (appendStep next pre gs[j])).getD (xs.length + j) d = _
      rw [← hlen, fold_getD_lt next _ _ _ _ (by simp [appendStep])]
      simp only [appendStep, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl pre.length),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rfl

def wireNext (xs : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => xs.getD i false)

def coneNext (cs : List (List ℕ)) (g : Gate) : List ℕ :=
  (g.inputs.filter (fun w => decide (26 ≤ w ∧ w < 26 + cs.length))).flatMap
    (fun w => (w - 26) :: cs.getD (w - 26) [])

def value (C : Circuit) (S : Finset (Fin 13 ⊕ Fin 13)) (w : ℕ) : Bool :=
  (C.wires (incidenceInput S.toLeft S.toRight)).getD w false

lemma gateAt_eq (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

lemma gate_spec (C : Circuit) (hm : Monotone2 C) (j : ℕ) (hj : j < C.gates.length) :
    ((gateAt C j).op = .and ∨ (gateAt C j).op = .or) ∧
      (gateAt C j).inputs.length ≤ 2 := by
  rw [gateAt_eq C j hj]
  simpa using hm C.gates[j] (List.getElem_mem hj)

lemma input_length (S : Finset (Fin 13 ⊕ Fin 13)) :
    (incidenceInput S.toLeft S.toRight).length = 26 := by
  simp [incidenceInput]

def inputVertex (w : ℕ) (hw : w < 26) : Fin 13 ⊕ Fin 13 :=
  if hl : w < 13 then Sum.inl ⟨w, hl⟩ else Sum.inr ⟨w - 13, by omega⟩

lemma value_input (C : Circuit) (S : Finset (Fin 13 ⊕ Fin 13)) (w : ℕ) (hw : w < 26) :
    value C S w = true ↔ inputVertex w hw ∈ S := by
  let x := incidenceInput S.toLeft S.toRight
  change (C.gates.foldl (appendStep wireNext) x).getD w false = true ↔ _
  rw [fold_getD_lt wireNext _ x w false (by simpa [x, input_length] using hw)]
  simp only [x, incidenceInput, List.getD_eq_getElem?_getD]
  by_cases hl : w < 13
  · rw [List.getElem?_append_left (by simpa using hl)]
    simp only [List.getElem?_ofFn, hl, ↓reduceDIte, Option.getD_some,
      decide_eq_true_eq, inputVertex, Finset.mem_toLeft]
  · have hr : w - 13 < 13 := by omega
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hl)]
    simp only [List.length_ofFn, List.getElem?_ofFn, hr, ↓reduceDIte, Option.getD_some,
      decide_eq_true_eq, inputVertex, hl, Finset.mem_toRight]

lemma value_oob (C : Circuit) (S : Finset (Fin 13 ⊕ Fin 13)) (w : ℕ)
    (hw : 26 + C.gates.length ≤ w) : value C S w = false := by
  change (C.gates.foldl (appendStep wireNext) (incidenceInput S.toLeft S.toRight)).getD w false = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · simpa only [fold_length, input_length] using hw

lemma value_gate (C : Circuit) (hb : ReadsBack 26 C) (S : Finset (Fin 13 ⊕ Fin 13))
    (j : ℕ) (hj : j < C.gates.length) :
    value C S (26 + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map (value C S)) := by
  let x := incidenceInput S.toLeft S.toRight
  have hx : x.length = 26 := input_length S
  change (C.gates.foldl (appendStep wireNext) x).getD (26 + j) false = _
  rw [← hx, fold_at wireNext _ x j hj false, gateAt_eq C j hj]
  unfold wireNext
  congr 1
  apply List.map_congr_left
  intro i hi
  have hlt := hb j hj i (by simpa only [gateAt_eq C j hj] using hi)
  exact (fold_prefix wireNext C.gates x j i false
    (by simpa [fold_length, hx, Nat.min_eq_left (Nat.le_of_lt hj)] using hlt)).symm

lemma cone_of_read (C : Circuit) (j w i : ℕ) (hj : j < C.gates.length)
    (hw : w ∈ (gateAt C j).inputs) (hn : 26 ≤ w) (hlt : w < 26 + j)
    (hi : i = w - 26 ∨ InCone 26 C i (w - 26)) : InCone 26 C i j := by
  change i ∈ (C.gates.foldl (appendStep coneNext) []).getD j []
  have h := fold_at coneNext C.gates [] j hj []
  simp only [List.length_nil, Nat.zero_add] at h
  rw [h]
  refine List.mem_flatMap.mpr ⟨w, List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · simpa only [gateAt_eq C j hj] using hw
  · simpa [fold_length, Nat.min_eq_left (Nat.le_of_lt hj)] using And.intro hn hlt
  · apply List.mem_cons.mpr
    rcases hi with rfl | hi
    · exact Or.inl rfl
    · right
      change i ∈ (C.gates.foldl (appendStep coneNext) []).getD (w - 26) [] at hi
      rw [fold_prefix coneNext C.gates [] j (w - 26) [] (by
        simp only [fold_length, List.length_nil, Nat.zero_add, List.length_take,
          Nat.min_eq_left (Nat.le_of_lt hj)]
        omega)] at hi
      exact hi

lemma and_value (C : Circuit) (hb : ReadsBack 26 C) (S : Finset (Fin 13 ⊕ Fin 13))
    (j : ℕ) (hj : j < C.gates.length) (ho : (gateAt C j).op = .and) :
    value C S (26 + j) = true ↔ ∀ w ∈ (gateAt C j).inputs, value C S w = true := by
  rw [value_gate C hb S j hj, ho]
  simp [GateOp.eval, List.all_eq_true]

lemma or_value (C : Circuit) (hb : ReadsBack 26 C) (S : Finset (Fin 13 ⊕ Fin 13))
    (j : ℕ) (hj : j < C.gates.length) (ho : (gateAt C j).op = .or) :
    value C S (26 + j) = true ↔ ∃ w ∈ (gateAt C j).inputs, value C S w = true := by
  rw [value_gate C hb S j hj, ho]
  simp [GateOp.eval, List.any_eq_true]

lemma value_mono (C : Circuit) (hm : Monotone2 C) (hb : ReadsBack 26 C)
    {S T : Finset (Fin 13 ⊕ Fin 13)} (hST : S ⊆ T) (w : ℕ) :
    value C S w = true → value C T w = true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hin : w < 26
    · rw [value_input C S w hin, value_input C T w hin]
      exact fun h => hST h
    by_cases hout : 26 + C.gates.length ≤ w
    · simp [value_oob C S w hout]
    let j := w - 26
    have hj : j < C.gates.length := by omega
    have hw : w = 26 + j := by omega
    rcases (gate_spec C hm j hj).1 with ha | ho
    · rw [hw, and_value C hb S j hj ha, and_value C hb T j hj ha]
      exact fun h i hi => ih i (by rw [hw]; exact hb j hj i hi) (h i hi)
    · rw [hw, or_value C hb S j hj ho, or_value C hb T j hj ho]
      rintro ⟨i, hi, ht⟩
      exact ⟨i, hi, ih i (by rw [hw]; exact hb j hj i hi) ht⟩

def AndFree (C : Circuit) (w : ℕ) : Prop :=
  26 ≤ w → (gateAt C (w - 26)).op ≠ .and ∧
    ∀ i, InCone 26 C i (w - 26) → (gateAt C i).op ≠ .and

lemma read_andFree (C : Circuit) (hb : ReadsBack 26 C) (j w : ℕ)
    (hj : j < C.gates.length) (hw : w ∈ (gateAt C j).inputs)
    (hfree : ∀ i, InCone 26 C i j → (gateAt C i).op ≠ .and) : AndFree C w := by
  intro hn
  have hlt := hb j hj w hw
  exact ⟨hfree _ (cone_of_read C j w _ hj hw hn hlt (Or.inl rfl)),
    fun i hi => hfree i (cone_of_read C j w i hj hw hn hlt (Or.inr hi))⟩

lemma collect_witnesses (C : Circuit) (hm : Monotone2 C) (hb : ReadsBack 26 C)
    (S : Finset (Fin 13 ⊕ Fin 13)) (ws : List ℕ)
    (h : ∀ w ∈ ws, ∃ T ⊆ S, T.card ≤ 1 ∧ value C T w = true) :
    ∃ T ⊆ S, T.card ≤ ws.length ∧ ∀ w ∈ ws, value C T w = true := by
  induction ws with
  | nil => exact ⟨∅, Finset.empty_subset _, by simp⟩
  | cons w ws ih =>
    obtain ⟨U, hUS, hU, hu⟩ := h w (List.mem_cons_self ..)
    obtain ⟨V, hVS, hV, hv⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    refine ⟨U ∪ V, Finset.union_subset hUS hVS, ?_, ?_⟩
    · have hcard := Finset.card_union_le U V
      simp only [List.length_cons]
      omega
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact value_mono C hm hb Finset.subset_union_left _ hu
      · exact value_mono C hm hb Finset.subset_union_right _ (hv i hi)

lemma small_witness (C : Circuit) (hm : Monotone2 C) (hb : ReadsBack 26 C)
    (hnest : ¬ ∃ i j, (gateAt C i).op = .and ∧ (gateAt C j).op = .and ∧ InCone 26 C i j)
    (S : Finset (Fin 13 ⊕ Fin 13)) (w : ℕ) :
    ∀ k : ℕ, 1 ≤ k → (k < 2 → AndFree C w) → value C S w = true →
      ∃ T ⊆ S, T.card ≤ k ∧ value C T w = true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro k hk hfree htrue
    by_cases hin : w < 26
    · refine ⟨{inputVertex w hin}, Finset.singleton_subset_iff.mpr
        ((value_input C S w hin).mp htrue), by simpa using hk, ?_⟩
      exact (value_input C _ w hin).mpr (Finset.mem_singleton_self _)
    by_cases hout : 26 + C.gates.length ≤ w
    · simp [value_oob C S w hout] at htrue
    let j := w - 26
    have hj : j < C.gates.length := by omega
    have hw : w = 26 + j := by omega
    have hlt (i : ℕ) (hi : i ∈ (gateAt C j).inputs) : i < w := by
      rw [hw]
      exact hb j hj i hi
    rcases gate_spec C hm j hj with ⟨ha | ho, hlen⟩
    · have hk2 : 2 ≤ k := by
        by_contra! hk2
        exact ((hfree hk2) (by omega)).1 ha
      have hbelow (i : ℕ) (hi : InCone 26 C i j) : (gateAt C i).op ≠ .and :=
        fun hai => hnest ⟨i, j, hai, ha, hi⟩
      rw [hw, and_value C hb S j hj ha] at htrue
      obtain ⟨T, hTS, hT, ht⟩ := collect_witnesses C hm hb S (gateAt C j).inputs
        (fun i hi => ih i (hlt i hi) 1 (by decide)
          (fun _ => read_andFree C hb j i hj hi hbelow) (htrue i hi))
      exact ⟨T, hTS, hT.trans (hlen.trans hk2), by
        rw [hw, and_value C hb T j hj ha]
        exact ht⟩
    · rw [hw, or_value C hb S j hj ho] at htrue
      obtain ⟨i, hi, ht⟩ := htrue
      obtain ⟨T, hTS, hT, ht⟩ := ih i (hlt i hi) k hk
        (fun hk2 => read_andFree C hb j i hj hi ((hfree hk2) (by omega)).2) ht
      exact ⟨T, hTS, hT, by
        rw [hw, or_value C hb T j hj ho]
        exact ⟨i, hi, ht⟩⟩

end PEqualNP.Outside.AuxSmall7971

namespace PEqualNP.Outside.AuxReach7971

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

-- FRAGMENT mono    DEPENDS: fold
-- Wire values val, gate-by-gate value equations, monotonicity of AND/OR circuits, Monotone2 / IsAO2 facts,
-- minimal true points.
-- Exports:
--   def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false     (val C x u = (W C.gates x).getD u false by rfl)
--   eval_eq_val : C.eval x = val C x C.output ;  circuitFun_val : circuitFun n C x = val C (List.ofFn x) C.output
--   val_input (hx : x.length = n) (hu : u < n) : val C x u = x.getD u false
--   val_ofFn (u : Fin n) : val C (List.ofFn x) u.val = x u ;  val_ofFn_lt (hu : u < n) : val C (List.ofFn x) u = x (u, hu)
--   val_ge (hx : x.length = n) (hu : n + C.gates.length <= u) : val C x u = false
--   val_gate (hx : x.length = n) (hj : j < C.gates.length) :
--       val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => if i < n + j then val C x i else false)
--   val_gate_rb : same, without the if, when every input i of gate j has i < n + j (ReadsBack)
--   val_or  (op = or)  : val C x (n + r) = true iff exists i in inputs, i < n + r and val C x i = true
--   val_and (op = and) : val C x (n + r) = true iff all i in inputs, i < n + r and val C x i = true
--   and_val (IsAO2, op = and) : val C x (n + j) = (val of input 0 && val of input 1)  (inputs.getD 0 0 / getD 1 0)
--   or_val  (IsAO2, op = or)  : val C x (n + j) = (val of input 0 || val of input 1)
--   def OpMono R : AND and OR are monotone for relation R on Bool ;  opMono_eq : OpMono Eq ;  opMono_imp : OpMono (a = true -> b = true)
--   andOrOnly_of_monotone2 : Monotone2 C -> AndOrOnly C ;  andOrOnly_of_isAO2 : IsAO2 n C -> AndOrOnly C
--   mono (AndOrOnly C) (x <= y pointwise) : for all w, val C (ofFn x) w = true -> val C (ofFn y) w = true
--   circuitFun_mono (AndOrOnly C) (x <= y) : circuitFun n C x = true -> circuitFun n C y = true
--   monotone2_len : Monotone2 C -> g in C.gates -> g.inputs.length <= 2 ;  isAO2_len : IsAO2 n C -> g in C.gates -> g.inputs.length = 2
--   isAO2_rb : IsAO2 n C -> j < C.gates.length -> i in (gateAt C j).inputs -> i < n + j
--   def tr y : Finset of true coordinates ;  tr_lt : z < y strictly -> (tr z).card < (tr y).card
--   exists_min F x (F x = true) : exists y <= x, F y = true and every z < y (z <= y, z ne y) has F z = false
-- Use: induction on the wire index w (Nat.strong_induction_on) with val_input / val_ge / val_gate to compare two runs.

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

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

def OpMono (R : Bool → Bool → Prop) : Prop :=
  ∀ (op : GateOp), (op = GateOp.and ∨ op = GateOp.or) → ∀ (l : List ℕ) (f g : ℕ → Bool),
    (∀ i ∈ l, R (f i) (g i)) → R (op.eval (l.map f)) (op.eval (l.map g))

theorem opMono_eq : OpMono Eq := by
  intro op _ l f g h
  rw [List.map_congr_left h]

theorem opMono_imp : OpMono (fun a b => a = true → b = true) := by
  intro op hop l f g h
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    intro h1 i hi; exact h i hi (h1 i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i, hi, h1⟩; exact ⟨i, hi, h i hi h1⟩

theorem val_or {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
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

theorem val_and {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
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

theorem andOrOnly_of_monotone2 {C : Circuit} (h : Monotone2 C) :
    PEqualNP.EdgeOwnership.AndOrOnly C := by
  intro g hg
  have h1 := (h g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
  exact h1

theorem andOrOnly_of_isAO2 {n : ℕ} {C : Circuit} (h : PEqualNP.TopForm.IsAO2 n C) :
    PEqualNP.EdgeOwnership.AndOrOnly C := h.1

theorem monotone2_len {C : Circuit} (h : Monotone2 C) {g : Gate} (hg : g ∈ C.gates) :
    g.inputs.length ≤ 2 := (h g hg).2

theorem isAO2_len {n : ℕ} {C : Circuit} (h : PEqualNP.TopForm.IsAO2 n C) {g : Gate} (hg : g ∈ C.gates) :
    g.inputs.length = 2 := h.2.2 g hg

theorem isAO2_rb {n : ℕ} {C : Circuit} (h : PEqualNP.TopForm.IsAO2 n C) {j : ℕ}
    (hj : j < C.gates.length) {i : ℕ} (hi : i ∈ (gateAt C j).inputs) : i < n + j :=
  h.2.1 j hj i hi

theorem mono (n : ℕ) (C : Circuit) (hAO : PEqualNP.EdgeOwnership.AndOrOnly C)
    (x y : Fin n → Bool) (hxy : ∀ i : Fin n, x i = true → y i = true) :
    ∀ w : ℕ, val C (List.ofFn x) w = true → val C (List.ofFn y) w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hv
    by_cases hw : w < n
    · have e1 : val C (List.ofFn x) w = x ⟨w, hw⟩ := val_ofFn C x ⟨w, hw⟩
      have e2 : val C (List.ofFn y) w = y ⟨w, hw⟩ := val_ofFn C y ⟨w, hw⟩
      rw [e2]
      rw [e1] at hv
      exact hxy _ hv
    · by_cases hlen : n + C.gates.length ≤ w
      · rw [val_ge (n := n) (by simp) hlen] at hv
        cases hv
      · obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
        have hk : k < C.gates.length := by omega
        rw [val_gate (n := n) (by simp) hk] at hv ⊢
        have h : ∀ i ∈ (gateAt C k).inputs,
            ((if i < n + k then val C (List.ofFn x) i else false) = true →
              (if i < n + k then val C (List.ofFn y) i else false) = true) := by
          intro i _
          by_cases hi : i < n + k
          · rw [if_pos hi, if_pos hi]
            exact ih i hi
          · rw [if_neg hi, if_neg hi]
            exact id
        exact opMono_imp (gateAt C k).op (hAO _ (gateAt_mem hk)) (gateAt C k).inputs
          (fun i => if i < n + k then val C (List.ofFn x) i else false)
          (fun i => if i < n + k then val C (List.ofFn y) i else false) h hv

theorem circuitFun_mono (n : ℕ) (C : Circuit) (hAO : PEqualNP.EdgeOwnership.AndOrOnly C)
    (x y : Fin n → Bool) (hxy : ∀ i : Fin n, x i = true → y i = true)
    (h : circuitFun n C x = true) : circuitFun n C y = true :=
  mono n C hAO x y hxy C.output h

theorem and_val (n : ℕ) (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 n C) (x : List Bool)
    (hx : x.length = n) (j : ℕ) (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.and) :
    val C x (n + j) = (val C x ((gateAt C j).inputs.getD 0 0) &&
      val C x ((gateAt C j).inputs.getD 1 0)) := by
  obtain ⟨_, hRB, h2⟩ := hC
  have hlen : (gateAt C j).inputs.length = 2 := h2 _ (gateAt_mem hj)
  have hrb : ∀ i ∈ (gateAt C j).inputs, i < n + j := hRB j hj
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  rw [val_gate hx hj, hop]
  rw [hab] at hrb ⊢
  have ha : a < n + j := hrb a (by simp)
  have hb : b < n + j := hrb b (by simp)
  simp [GateOp.eval, ha, hb]

theorem or_val (n : ℕ) (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 n C) (x : List Bool)
    (hx : x.length = n) (j : ℕ) (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.or) :
    val C x (n + j) = (val C x ((gateAt C j).inputs.getD 0 0) ||
      val C x ((gateAt C j).inputs.getD 1 0)) := by
  obtain ⟨_, hRB, h2⟩ := hC
  have hlen : (gateAt C j).inputs.length = 2 := h2 _ (gateAt_mem hj)
  have hrb : ∀ i ∈ (gateAt C j).inputs, i < n + j := hRB j hj
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  rw [val_gate hx hj, hop]
  rw [hab] at hrb ⊢
  have ha : a < n + j := hrb a (by simp)
  have hb : b < n + j := hrb b (by simp)
  simp [GateOp.eval, ha, hb]

def tr {n : ℕ} (y : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter (fun i => y i = true)

theorem tr_lt {n : ℕ} (z y : Fin n → Bool) (hzy : ∀ i, z i = true → y i = true) (hne : z ≠ y) :
    (tr z).card < (tr y).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [tr, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hzy i hi
  · intro heq
    apply hne
    funext i
    have h : i ∈ tr z ↔ i ∈ tr y := by rw [heq]
    simp only [tr, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact Bool.eq_iff_iff.mpr h

theorem exists_min {n : ℕ} (F : (Fin n → Bool) → Bool) (x : Fin n → Bool) (hx : F x = true) :
    ∃ y : Fin n → Bool, (∀ i, y i = true → x i = true) ∧ F y = true ∧
      ∀ z : Fin n → Bool, (∀ i, z i = true → y i = true) → z ≠ y → F z = false := by
  let S : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun y => F y = true ∧ ∀ i, y i = true → x i = true)
  have hS : S.Nonempty := ⟨x, by simp [S, hx]⟩
  obtain ⟨y, hyS, hmin⟩ := Finset.exists_min_image S (fun y => (tr y).card) hS
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hyS
  refine ⟨y, hyS.2, hyS.1, ?_⟩
  intro z hzy hne
  cases hz : F z
  · rfl
  · exfalso
    have hzS : z ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hz, fun i hi => hyS.2 i (hzy i hi)⟩
    have h1 := hmin z hzS
    have h2 := tr_lt z y hzy hne
    omega

-- FRAGMENT orreach    DEPENDS: fold mono
-- OR closures (PEqualNP.CleanedNonEdge.orStep / orSets / OrReaches), PEqualNP.TopForm.orIn, and the
-- value facts: a true gate makes every wire OR-reaching it true.
-- Exports (CNE = PEqualNP.CleanedNonEdge, TF = PEqualNP.TopForm):
--   wireVal_eq_val : CNE.wireVal n C w x = val C (List.ofFn x) w   (rfl)
--   gateVal_eq_val : PEqualNP.EdgeOwnership.gateVal n C j x = val C (List.ofFn x) (n + j)   (rfl)
--   readVal_eq : CNE.readVal n C a w x = if w < n + a then val C (List.ofFn x) w else false   (rfl)
--   orSets_len gs cs : (gs.foldl (CNE.orStep n) cs).length = cs.length + gs.length
--   orSets_length : (CNE.orSets n C).length = C.gates.length
--   orSets_char gs : i in (gs.foldl (orStep n) []).getD j [] iff j < gs.length and (i = j or
--       (gs.getD j (OR of nothing)).op = or and exists w in its inputs, n <= w, w < n + j, i in (fold).getD (w - n) [])
--   orSets_mem_iff (hk : k < C.gates.length) : x in (orSets n C).getD k [] iff x = k or
--       ((gateAt C k).op = or and exists w in (gateAt C k).inputs, n <= w and w < n + k and x in (orSets n C).getD (w - n) [])
--   orReaches_iff : CNE.OrReaches n C (n + k) g iff k < C.gates.length and (g = k or
--       ((gateAt C k).op = or and exists i in (gateAt C k).inputs, i < n + k and OrReaches n C i g))
--   orReaches_self (hj : j < C.gates.length) : OrReaches n C (n + j) j
--   orReaches_step (j an OR gate, i in its inputs, i < n + j, OrReaches n C i g) : OrReaches n C (n + j) g
--   orReaches_bound : OrReaches n C w g -> n + g <= w and w < n + C.gates.length
--   orReaches_trans : OrReaches n C w (k) -> OrReaches n C (n + k) g -> OrReaches n C w g
--   reach_up (hx : x.length = n) (val C x (n + j) = true) : for all b, OrReaches n C b j -> val C x b = true
--   reach_up_wire : CNE.wireVal n C (n + j) x = true -> OrReaches n C b j -> CNE.wireVal n C b x = true
--   orIn_mem_filter : membership in Finset.filter with an arbitrary decidability proof
--   mem_orIn : i in TF.orIn n C w iff (i = w or exists k < C.gates.length, OrReaches n C w k and
--       (gateAt C k).op = or and i in (gateAt C k).inputs)
--   orIn_self (i : Fin n) : i in TF.orIn n C i
--   orIn_up (j an OR gate, i in its inputs, i < n + j) : a in orIn n C i -> a in orIn n C (n + j)
--   orIn_reach : OrReaches n C b k -> a in orIn n C (n + k) -> a in orIn n C b
--   orIn_val (hx : x.length = n) : a in orIn n C b -> val C x a = true -> val C x b = true
-- Use: orReaches_iff to unfold one level, reach_up / orIn_val to push truth up OR chains.

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

theorem wireVal_eq_val (n : ℕ) (C : Circuit) (w : ℕ) (x : Fin n → Bool) :
    PEqualNP.CleanedNonEdge.wireVal n C w x = val C (List.ofFn x) w := rfl

theorem gateVal_eq_val (n : ℕ) (C : Circuit) (j : ℕ) (x : Fin n → Bool) :
    PEqualNP.EdgeOwnership.gateVal n C j x = val C (List.ofFn x) (n + j) := rfl

theorem readVal_eq (n : ℕ) (C : Circuit) (a w : ℕ) (x : Fin n → Bool) :
    PEqualNP.CleanedNonEdge.readVal n C a w x =
      if w < n + a then val C (List.ofFn x) w else false := rfl

theorem orSets_len (n : ℕ) (gs : List Gate) (cs : List (List ℕ)) :
    (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) cs).length = cs.length + gs.length := by
  induction gs generalizing cs with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [PEqualNP.CleanedNonEdge.orStep]
    omega

theorem orSets_length (n : ℕ) (C : Circuit) :
    (PEqualNP.CleanedNonEdge.orSets n C).length = C.gates.length := by
  unfold PEqualNP.CleanedNonEdge.orSets
  rw [orSets_len]; simp

theorem orSets_char (n : ℕ) (gs : List Gate) :
    ∀ i j, i ∈ (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) []).getD j [] ↔
      j < gs.length ∧ (i = j ∨ ((gs.getD j ⟨GateOp.or, []⟩).op = GateOp.or ∧
        ∃ w ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, n ≤ w ∧ w < n + j ∧
          i ∈ (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) []).getD (w - n) [])) := by
  induction gs using List.reverseRecOn with
  | nil => intro i j; simp
  | append_singleton gs g ih =>
    intro i j
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlen : (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) []).length = gs.length := by
      rw [orSets_len]; simp
    have key : ∀ k, k < gs.length →
        (PEqualNP.CleanedNonEdge.orStep n (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) []) g).getD k [] =
          (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) []).getD k [] := by
      intro k hk
      simp only [PEqualNP.CleanedNonEdge.orStep, List.getD_eq_getElem?_getD]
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
      · have e2 : (PEqualNP.CleanedNonEdge.orStep n
            (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) []) g).getD gs.length [] =
            gs.length :: (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + gs.length))).flatMap
              (fun w => (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) []).getD (w - n) []) := by
          simp only [PEqualNP.CleanedNonEdge.orStep, List.getD_eq_getElem?_getD]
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
      · have e2 : (PEqualNP.CleanedNonEdge.orStep n
            (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) []) g).getD gs.length [] = [gs.length] := by
          simp only [PEqualNP.CleanedNonEdge.orStep, List.getD_eq_getElem?_getD]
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
    · have e0 : (PEqualNP.CleanedNonEdge.orStep n
          (gs.foldl (PEqualNP.CleanedNonEdge.orStep n) []) g).getD j [] = [] := by
        simp only [PEqualNP.CleanedNonEdge.orStep, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl
      rw [e0]
      constructor
      · intro h0; simp at h0
      · rintro ⟨h0, _⟩
        simp at h0
        omega

theorem orSets_mem_iff (n : ℕ) (C : Circuit) (k x : ℕ) (hk : k < C.gates.length) :
    x ∈ (PEqualNP.CleanedNonEdge.orSets n C).getD k [] ↔ x = k ∨ ((gateAt C k).op = GateOp.or ∧
      ∃ w ∈ (gateAt C k).inputs, n ≤ w ∧ w < n + k ∧
        x ∈ (PEqualNP.CleanedNonEdge.orSets n C).getD (w - n) []) := by
  have h := orSets_char n C.gates x k
  unfold PEqualNP.CleanedNonEdge.orSets gateAt
  rw [h]
  constructor
  · rintro ⟨_, h3⟩; exact h3
  · intro h3; exact ⟨hk, h3⟩

theorem orReaches_iff (n : ℕ) (C : Circuit) (k g : ℕ) :
    PEqualNP.CleanedNonEdge.OrReaches n C (n + k) g ↔ k < C.gates.length ∧
      (g = k ∨ ((gateAt C k).op = GateOp.or ∧
        ∃ i ∈ (gateAt C k).inputs, i < n + k ∧ PEqualNP.CleanedNonEdge.OrReaches n C i g)) := by
  have h := orSets_char n C.gates g k
  unfold PEqualNP.CleanedNonEdge.OrReaches PEqualNP.CleanedNonEdge.orSets gateAt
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

theorem orReaches_self (n : ℕ) (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    PEqualNP.CleanedNonEdge.OrReaches n C (n + j) j :=
  (orReaches_iff n C j j).mpr ⟨hj, Or.inl rfl⟩

theorem orReaches_step (n : ℕ) (C : Circuit) (j i g : ℕ) (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.or) (hi : i ∈ (gateAt C j).inputs) (hlt : i < n + j)
    (h : PEqualNP.CleanedNonEdge.OrReaches n C i g) :
    PEqualNP.CleanedNonEdge.OrReaches n C (n + j) g :=
  (orReaches_iff n C j g).mpr ⟨hj, Or.inr ⟨hop, i, hi, hlt, h⟩⟩

theorem orReaches_bound (n : ℕ) (C : Circuit) (g : ℕ) :
    ∀ w : ℕ, PEqualNP.CleanedNonEdge.OrReaches n C w g → n + g ≤ w ∧ w < n + C.gates.length := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hr
    have hnw : n ≤ w := hr.1
    obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
    obtain ⟨hk, h3⟩ := (orReaches_iff n C k g).mp hr
    rcases h3 with h3 | ⟨_, i, _, hlt, hri⟩
    · omega
    · have := ih i hlt hri
      omega

theorem orReaches_trans (n : ℕ) (C : Circuit) (k g : ℕ) (hkg : PEqualNP.CleanedNonEdge.OrReaches n C (n + k) g) :
    ∀ w : ℕ, PEqualNP.CleanedNonEdge.OrReaches n C w k → PEqualNP.CleanedNonEdge.OrReaches n C w g := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hr
    have hnw : n ≤ w := hr.1
    obtain ⟨m, rfl⟩ : ∃ m, w = n + m := ⟨w - n, by omega⟩
    obtain ⟨hm, h3⟩ := (orReaches_iff n C m k).mp hr
    rcases h3 with h3 | ⟨hop, i, hi, hlt, hri⟩
    · rw [← h3]; exact hkg
    · exact orReaches_step n C m i g hm hop hi hlt (ih i hlt hri)

theorem reach_up (n : ℕ) (C : Circuit) (x : List Bool) (hx : x.length = n) (j : ℕ)
    (hv : val C x (n + j) = true) :
    ∀ b : ℕ, PEqualNP.CleanedNonEdge.OrReaches n C b j → val C x b = true := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hr
    have hnb : n ≤ b := hr.1
    obtain ⟨k, rfl⟩ : ∃ k, b = n + k := ⟨b - n, by omega⟩
    obtain ⟨hk, h3⟩ := (orReaches_iff n C k j).mp hr
    rcases h3 with h3 | ⟨hop, i, hi, hlt, hri⟩
    · rw [← h3]
      exact hv
    · exact (val_or hx hk hop).mpr ⟨i, hi, hlt, ih i hlt hri⟩


end PEqualNP.Outside.AuxReach7971

namespace Shared7971
open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.HeptadCover PEqualNP.GenericRejection
open PEqualNP.Outside.AuxSmall7971
abbrev I := Fin 13
abbrev V := I ⊕ I
abbrev Board := incidences singerLines3
def generic (U : Finset V) : Prop :=
  IsFree Board U ∧ U.toRight.card ≤ 3 ∧
  (∀ l, (U.toLeft ∩ singerLines3 l).card ≤ 2) ∧
  ∀ p, (U.toRight.filter fun l => p ∈ singerLines3 l).card ≤ 2
def cross (C : Circuit) (a b : Nat) : Prop :=
  ∀ A B : Finset V, A.card ≤ 2 → B.card ≤ 2 → generic (A ∪ B) →
    (value C A a && value C B b) = false
def flat (C : Circuit) : Prop :=
  ¬ ∃ i j, (gateAt C i).op = .and ∧ (gateAt C j).op = .and ∧ EdgeOwnership.InCone 26 C i j
def flag (e : I × I) : Finset V := {Sum.inl e.1, Sum.inr e.2}

theorem smallGeneric {T : Finset V} (hc : T.card ≤ 2) (hf : IsFree Board T) : generic T := by
  have hsum : T.toLeft.card + T.toRight.card = T.card := Finset.card_toLeft_add_card_toRight
  have hl : T.toLeft.card ≤ 2 := by omega
  have hr : T.toRight.card ≤ 2 := by omega
  exact ⟨hf, by omega, fun _ => (Finset.card_le_card Finset.inter_subset_left).trans hl,
    fun _ => (Finset.card_le_card (Finset.filter_subset _ _)).trans hr⟩

theorem flag_card (e : I × I) : (flag e).card = 2 := by simp [flag]
theorem flag_sub (e : I × I) (U : Finset V) : flag e ⊆ U ↔ PairIn U e := by
  simp [flag, PairIn, Finset.insert_subset_iff]

theorem reachTrue {C : Circuit} {j w : Nat} (h : CleanedNonEdge.OrReaches 26 C w j)
    (S : Finset V) (hs : value C S (26+j) = true) : value C S w = true :=
  PEqualNP.Outside.AuxReach7971.reach_up 26 C _ (input_length S) j hs w h

theorem commonEdge {C : Circuit} {a b j : Nat}
    (hm : Monotone2 C) (hb : ReadsBack 26 C) (hn : flat C) (hx : cross C a b)
    (ha : CleanedNonEdge.OrReaches 26 C a j) (hz : CleanedNonEdge.OrReaches 26 C b j)
    (S : Finset V) :
    value C S (26+j) = true ↔
    ∃ e ∈ Board, PairIn S e ∧ value C (flag e) (26+j) = true := by
  constructor
  · intro h
    obtain ⟨T, hTS, htwo, hT⟩ := small_witness C hm hb hn S (26+j) 2 (by decide)
      (fun h => (by omega : False).elim) h
    have hbad : ¬IsFree Board T := by
      intro hfree
      have hc := hx T T htwo htwo (by simpa using smallGeneric htwo hfree)
      rw [reachTrue ha T hT, reachTrue hz T hT] at hc
      contradiction
    unfold IsFree at hbad
    push_neg at hbad
    obtain ⟨e, he, hmem⟩ := hbad
    have hsub := (flag_sub e T).mpr hmem
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [flag_card]; exact htwo)
    exact ⟨e, he, (flag_sub _ _).mp (hsub.trans hTS), by simpa only [heq] using hT⟩
  · rintro ⟨e, _, he, hval⟩
    exact value_mono C hm hb ((flag_sub _ _).mpr he) _ hval
end Shared7971
namespace Shared7971
open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.HeptadCover PEqualNP.GenericRejection
open PEqualNP.Outside.AuxSmall7971

theorem arm_union {C : Circuit} {j i : Nat}
    (hm : Monotone2 C) (hb : ReadsBack 26 C) (hn : flat C) (hj : j < C.gates.length)
    (hand : (gateAt C j).op = .and) (hi : i ∈ (gateAt C j).inputs)
    (A B : Finset V) (ht : value C (A ∪ B) i = true) :
    value C A i = true ∨ value C B i = true := by
  have hfree := read_andFree C hb j i hj hi
    (fun k h hi => hn ⟨k,j,hi,hand,h⟩)
  obtain ⟨T, hsub, hc, hv⟩ := small_witness C hm hb hn (A ∪ B) i 1 (by decide)
    (fun _ => hfree) ht
  by_cases h : T ⊆ A
  · exact Or.inl (value_mono C hm hb h _ hv)
  · change ¬ (∀ ⦃t⦄, t ∈ T → t ∈ A) at h
    push_neg at h
    obtain ⟨t, htT, htA⟩ := h
    have htB := (Finset.mem_union.mp (hsub htT)).resolve_left htA
    have hTB : T ⊆ B := by
      intro u hu
      rw [Finset.card_le_one.mp hc u hu t htT]
      exact htB
    exact Or.inr (value_mono C hm hb hTB _ hv)

theorem triple {C : Circuit} {j : Nat}
    (hm : Monotone2 C) (hb : ReadsBack 26 C) (hn : flat C) (hj : j < C.gates.length)
    (hand : (gateAt C j).op = .and) (A B D : Finset V)
    (hAB : value C (A ∪ B) (26+j) = true)
    (hBD : value C (B ∪ D) (26+j) = true)
    (hAD : value C (A ∪ D) (26+j) = true) :
    value C A (26+j) = true ∨ value C B (26+j) = true ∨ value C D (26+j) = true := by
  classical
  by_contra h
  simp only [not_or] at h
  have miss (U : Finset V) (hu : ¬value C U (26+j) = true) :
      ∃ w ∈ (gateAt C j).inputs, value C U w = false := by
    by_contra! allw
    exact hu ((and_value C hb U j hj hand).mpr (fun w hw => by simpa using allw w hw))
  obtain ⟨u,hu,hu0⟩ := miss A h.1
  obtain ⟨v,hv,hv0⟩ := miss B h.2.1
  obtain ⟨w,hw,hw0⟩ := miss D h.2.2
  have dif (X Y : Finset V) (s t : Nat) (hs : s ∈ (gateAt C j).inputs)
      (hxy : value C (X ∪ Y) (26+j) = true)
      (hx : value C X s = false) (hy : value C Y t = false) : s ≠ t := by
    rintro rfl
    have step := arm_union hm hb hn hj hand hs X Y ((and_value C hb _ j hj hand).mp hxy s hs)
    simp [hx,hy] at step
  have huv := dif _ _ _ _ hu hAB hu0 hv0
  have hvw := dif _ _ _ _ hv hBD hv0 hw0
  have huw := dif _ _ _ _ hu hAD hu0 hw0
  have sub : ({u,v,w} : Finset Nat) ⊆ (gateAt C j).inputs.toFinset := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simpa
  have card := Finset.card_le_card sub
  have le2 := (List.toFinset_card_le (gateAt C j).inputs).trans (gate_spec C hm j hj).2
  simp [huv,hvw,huw] at card
  omega
end Shared7971

namespace PEqualNP.Outside.L_meta_17675.Panel
open PEqualNP.HeptadCover
abbrev I := Fin 13
abbrev V := I ⊕ I
abbrev E := I × I
def dyad (e : E) : Finset V := {Sum.inl e.1, Sum.inr e.2}
abbrev Clear (U : Finset V) := ∀ p ∈ U.toLeft, ∀ l ∈ U.toRight, p ∉ singerLines3 l
abbrev Good (U : Finset V) := Clear U ∧ U.toRight.card ≤ 3 ∧
  (∀ l : I, (U.toLeft ∩ singerLines3 l).card ≤ 2) ∧
   ∀ p : I, (U.toRight.filter (fun l => p ∈ singerLines3 l)).card ≤ 2
def overlaps (a b : E) : Prop := a.1 ∈ singerLines3 b.2 ∨ b.1 ∈ singerLines3 a.2
instance (a b : E) : Decidable (overlaps a b) := by unfold overlaps; infer_instance
def vs (x : V) : Fin 26 := x.elim (Fin.castAdd 13) (Fin.natAdd 13)
def panel : Fin 30 → E × E × E := ![((0,1), (1,2), (2,8)), ((0,3), (4,2), (10,4)), ((3,5), (9,7), (12,0)), ((4,10), (6,12), (11,6)), ((3,8), (8,1), (9,12)), ((5,3), (7,5), (10,4)), ((4,2), (7,1), (10,8)), ((0,6), (1,10), (10,12)), ((2,10), (6,4), (11,3)), ((0,5), (5,7), (8,3)), ((2,9), (5,10), (8,2)), ((0,1), (4,5), (11,4)), ((1,2), (2,11), (12,5)), ((0,3), (3,1), (7,0)), ((0,2), (5,8), (11,3)), ((0,3), (4,11), (6,8)), ((0,7), (3,8), (6,0)), ((1,2), (3,4), (8,0)), ((1,2), (6,1), (10,11)), ((1,7), (7,9), (12,0)), ((2,9), (10,2), (11,12)), ((0,1), (9,10), (11,12)), ((0,9), (9,11), (12,4)), ((3,4), (4,5), (5,11)), ((2,8), (8,1), (10,6)), ((4,5), (5,0), (8,2)), ((3,9), (7,3), (9,11)), ((5,6), (6,7), (8,4)), ((1,3), (4,7), (7,0)), ((0,3), (1,10), (2,0))]
def choose : Fin 26 → Fin 26 → Fin 30 := ![![0, 14, 15, 24, 12, 24, 0, 0, 18, 9, 12, 9, 6, 0, 9, 6, 0, 0, 6, 9, 0, 0, 0, 0, 9, 0], ![14, 1, 8, 3, 3, 7, 20, 10, 1, 8, 14, 27, 27, 0, 0, 1, 7, 8, 0, 1, 3, 7, 3, 10, 0, 3], ![15, 8, 2, 22, 2, 15, 16, 29, 8, 9, 5, 19, 2, 5, 0, 0, 5, 2, 2, 0, 8, 5, 8, 2, 9, 0], ![24, 3, 22, 3, 7, 4, 4, 21, 22, 23, 23, 11, 24, 0, 4, 0, 0, 4, 11, 7, 0, 7, 3, 4, 4, 3], ![12, 3, 2, 7, 2, 3, 20, 20, 10, 12, 25, 19, 25, 3, 0, 7, 0, 0, 2, 7, 3, 0, 3, 2, 10, 3], ![24, 7, 15, 4, 3, 3, 16, 4, 13, 21, 15, 28, 16, 3, 4, 0, 7, 0, 0, 7, 3, 7, 0, 4, 4, 3], ![0, 20, 16, 4, 20, 16, 0, 6, 22, 18, 17, 19, 0, 6, 4, 6, 0, 4, 0, 0, 0, 0, 0, 0, 4, 6], ![0, 10, 29, 21, 20, 4, 6, 0, 10, 21, 14, 13, 6, 6, 4, 6, 0, 0, 6, 0, 0, 0, 0, 4, 0, 6], ![18, 1, 8, 22, 10, 13, 22, 10, 1, 18, 1, 13, 17, 8, 13, 1, 10, 8, 0, 1, 0, 0, 8, 10, 1, 0], ![9, 8, 9, 23, 12, 21, 18, 21, 18, 1, 1, 5, 11, 0, 9, 1, 5, 8, 1, 0, 8, 0, 0, 12, 1, 5], ![12, 14, 5, 23, 25, 15, 17, 14, 1, 1, 1, 5, 17, 5, 0, 1, 5, 12, 1, 1, 0, 5, 0, 0, 1, 5], ![9, 27, 19, 11, 19, 28, 19, 13, 13, 5, 5, 2, 2, 5, 2, 0, 5, 2, 2, 9, 11, 0, 11, 0, 0, 5], ![6, 27, 2, 24, 25, 16, 0, 6, 17, 11, 17, 2, 0, 6, 2, 6, 0, 2, 2, 11, 0, 0, 0, 2, 0, 0], ![0, 0, 5, 0, 3, 3, 6, 6, 8, 0, 5, 5, 6, 3, 27, 6, 5, 24, 20, 25, 3, 5, 8, 10, 10, 6], ![9, 0, 0, 4, 0, 4, 4, 4, 13, 9, 0, 2, 2, 27, 2, 22, 9, 2, 21, 9, 14, 16, 13, 4, 4, 26], ![6, 1, 0, 0, 7, 0, 6, 6, 1, 1, 1, 0, 6, 6, 22, 1, 7, 18, 6, 1, 22, 19, 15, 19, 1, 28], ![0, 7, 5, 0, 0, 7, 0, 0, 10, 5, 5, 5, 0, 5, 9, 7, 0, 20, 20, 14, 21, 7, 0, 10, 9, 5], ![0, 8, 2, 4, 0, 0, 4, 0, 8, 8, 12, 2, 2, 24, 2, 18, 20, 2, 2, 17, 8, 12, 8, 12, 4, 18], ![6, 0, 2, 11, 2, 0, 0, 6, 0, 1, 1, 2, 2, 20, 21, 6, 20, 2, 1, 11, 11, 13, 13, 2, 1, 26], ![9, 1, 0, 7, 7, 7, 0, 0, 1, 0, 1, 9, 11, 25, 9, 1, 14, 17, 11, 1, 14, 7, 11, 17, 25, 23], ![0, 3, 8, 0, 3, 3, 0, 0, 0, 8, 0, 11, 0, 3, 14, 22, 21, 8, 11, 14, 0, 0, 15, 12, 15, 3], ![0, 7, 5, 7, 0, 7, 0, 0, 0, 0, 5, 0, 0, 5, 16, 19, 7, 12, 13, 7, 0, 0, 0, 19, 16, 18], ![0, 3, 8, 3, 3, 0, 0, 0, 8, 0, 0, 11, 0, 8, 13, 15, 0, 8, 13, 11, 15, 0, 0, 17, 16, 3], ![0, 10, 2, 4, 2, 4, 0, 4, 10, 12, 0, 0, 2, 10, 4, 19, 10, 12, 2, 17, 12, 19, 17, 2, 23, 26], ![9, 0, 9, 4, 10, 4, 4, 0, 1, 1, 1, 0, 0, 10, 4, 1, 9, 4, 1, 25, 15, 16, 16, 23, 1, 23], ![0, 3, 0, 3, 3, 3, 6, 6, 0, 5, 5, 5, 0, 6, 26, 28, 5, 18, 26, 23, 3, 18, 3, 26, 23, 3]]

abbrev Pass (u v : V) := let tr := panel (choose (vs u) (vs v))
  (Clear {u,v} → Good (dyad tr.1 ∪ {u,v}) ∧ Good (dyad tr.2.1 ∪ {u,v}) ∧ Good (dyad tr.2.2 ∪ {u,v}))
abbrev Linked (t : E × E × E) := overlaps t.1 t.2.1 ∧ overlaps t.2.1 t.2.2 ∧ overlaps t.1 t.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem linked : ∀ i, Linked (panel i) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_0_inl : ∀ j : I, Pass (Sum.inl 0) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_0_inr : ∀ j : I, Pass (Sum.inl 0) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_1_inl : ∀ j : I, Pass (Sum.inl 1) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_1_inr : ∀ j : I, Pass (Sum.inl 1) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_2_inl : ∀ j : I, Pass (Sum.inl 2) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_2_inr : ∀ j : I, Pass (Sum.inl 2) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_3_inl : ∀ j : I, Pass (Sum.inl 3) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_3_inr : ∀ j : I, Pass (Sum.inl 3) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_4_inl : ∀ j : I, Pass (Sum.inl 4) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_4_inr : ∀ j : I, Pass (Sum.inl 4) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_5_inl : ∀ j : I, Pass (Sum.inl 5) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_5_inr : ∀ j : I, Pass (Sum.inl 5) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_6_inl : ∀ j : I, Pass (Sum.inl 6) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_6_inr : ∀ j : I, Pass (Sum.inl 6) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_7_inl : ∀ j : I, Pass (Sum.inl 7) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_7_inr : ∀ j : I, Pass (Sum.inl 7) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_8_inl : ∀ j : I, Pass (Sum.inl 8) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_8_inr : ∀ j : I, Pass (Sum.inl 8) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_9_inl : ∀ j : I, Pass (Sum.inl 9) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_9_inr : ∀ j : I, Pass (Sum.inl 9) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_10_inl : ∀ j : I, Pass (Sum.inl 10) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_10_inr : ∀ j : I, Pass (Sum.inl 10) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_11_inl : ∀ j : I, Pass (Sum.inl 11) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_11_inr : ∀ j : I, Pass (Sum.inl 11) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_12_inl : ∀ j : I, Pass (Sum.inl 12) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_12_inr : ∀ j : I, Pass (Sum.inl 12) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_0_inl : ∀ j : I, Pass (Sum.inr 0) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_0_inr : ∀ j : I, Pass (Sum.inr 0) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_1_inl : ∀ j : I, Pass (Sum.inr 1) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_1_inr : ∀ j : I, Pass (Sum.inr 1) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_2_inl : ∀ j : I, Pass (Sum.inr 2) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_2_inr : ∀ j : I, Pass (Sum.inr 2) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_3_inl : ∀ j : I, Pass (Sum.inr 3) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_3_inr : ∀ j : I, Pass (Sum.inr 3) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_4_inl : ∀ j : I, Pass (Sum.inr 4) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_4_inr : ∀ j : I, Pass (Sum.inr 4) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_5_inl : ∀ j : I, Pass (Sum.inr 5) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_5_inr : ∀ j : I, Pass (Sum.inr 5) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_6_inl : ∀ j : I, Pass (Sum.inr 6) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_6_inr : ∀ j : I, Pass (Sum.inr 6) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_7_inl : ∀ j : I, Pass (Sum.inr 7) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_7_inr : ∀ j : I, Pass (Sum.inr 7) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_8_inl : ∀ j : I, Pass (Sum.inr 8) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_8_inr : ∀ j : I, Pass (Sum.inr 8) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_9_inl : ∀ j : I, Pass (Sum.inr 9) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_9_inr : ∀ j : I, Pass (Sum.inr 9) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_10_inl : ∀ j : I, Pass (Sum.inr 10) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_10_inr : ∀ j : I, Pass (Sum.inr 10) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_11_inl : ∀ j : I, Pass (Sum.inr 11) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_11_inr : ∀ j : I, Pass (Sum.inr 11) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_12_inl : ∀ j : I, Pass (Sum.inr 12) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_12_inr : ∀ j : I, Pass (Sum.inr 12) (Sum.inr j) := by decide +kernel
theorem all_inl_inl : ∀ i j : I, Pass (Sum.inl i) (Sum.inl j) := by
  intro i
  fin_cases i
  · exact row_inl_0_inl
  · exact row_inl_1_inl
  · exact row_inl_2_inl
  · exact row_inl_3_inl
  · exact row_inl_4_inl
  · exact row_inl_5_inl
  · exact row_inl_6_inl
  · exact row_inl_7_inl
  · exact row_inl_8_inl
  · exact row_inl_9_inl
  · exact row_inl_10_inl
  · exact row_inl_11_inl
  · exact row_inl_12_inl
theorem all_inl_inr : ∀ i j : I, Pass (Sum.inl i) (Sum.inr j) := by
  intro i
  fin_cases i
  · exact row_inl_0_inr
  · exact row_inl_1_inr
  · exact row_inl_2_inr
  · exact row_inl_3_inr
  · exact row_inl_4_inr
  · exact row_inl_5_inr
  · exact row_inl_6_inr
  · exact row_inl_7_inr
  · exact row_inl_8_inr
  · exact row_inl_9_inr
  · exact row_inl_10_inr
  · exact row_inl_11_inr
  · exact row_inl_12_inr
theorem all_inr_inl : ∀ i j : I, Pass (Sum.inr i) (Sum.inl j) := by
  intro i
  fin_cases i
  · exact row_inr_0_inl
  · exact row_inr_1_inl
  · exact row_inr_2_inl
  · exact row_inr_3_inl
  · exact row_inr_4_inl
  · exact row_inr_5_inl
  · exact row_inr_6_inl
  · exact row_inr_7_inl
  · exact row_inr_8_inl
  · exact row_inr_9_inl
  · exact row_inr_10_inl
  · exact row_inr_11_inl
  · exact row_inr_12_inl
theorem all_inr_inr : ∀ i j : I, Pass (Sum.inr i) (Sum.inr j) := by
  intro i
  fin_cases i
  · exact row_inr_0_inr
  · exact row_inr_1_inr
  · exact row_inr_2_inr
  · exact row_inr_3_inr
  · exact row_inr_4_inr
  · exact row_inr_5_inr
  · exact row_inr_6_inr
  · exact row_inr_7_inr
  · exact row_inr_8_inr
  · exact row_inr_9_inr
  · exact row_inr_10_inr
  · exact row_inr_11_inr
  · exact row_inr_12_inr

theorem allPass : ∀ u v : V, Pass u v := by
  rintro (u|u) (v|v)
  · exact all_inl_inl u v
  · exact all_inl_inr u v
  · exact all_inr_inl u v
  · exact all_inr_inr u v
end PEqualNP.Outside.L_meta_17675.Panel
namespace PEqualNP.Outside.L_meta_17675.Physical
open PEqualNP PEqualNP.HeptadCover PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open Shared7971 PEqualNP.Outside.AuxSmall7971

theorem clear_iff (S : Finset V) : PEqualNP.Outside.L_meta_17675.Panel.Clear S ↔ IsFree Board S := by
  constructor
  · intro clear e he both
    exact clear e.1 (by simpa using both.1) e.2 (by simpa using both.2) (by simpa [Board,incidences] using he)
  · intro free p hp l hl inc
    apply free (p,l) (by simpa [Board,incidences] using inc)
    exact ⟨by simpa using hp,by simpa using hl⟩

theorem good_generic {S : Finset V} (h : PEqualNP.Outside.L_meta_17675.Panel.Good S) : generic S :=
  ⟨(clear_iff S).1 h.1,h.2⟩

def hits (C : Circuit) (w : Nat) := ∀ e ∈ Board, value C (flag e) w = true
theorem twoHit {C : Circuit} {w : Nat} (hm : Monotone2 C) (hb : ReadsBack 26 C)
    (hw : hits C w) {e f : PEqualNP.Outside.L_meta_17675.Panel.E} (h : PEqualNP.Outside.L_meta_17675.Panel.overlaps e f) :
    value C (PEqualNP.Outside.L_meta_17675.Panel.dyad e ∪ PEqualNP.Outside.L_meta_17675.Panel.dyad f) w = true := by
  have step (x y : PEqualNP.Outside.L_meta_17675.Panel.E) (hi : x.1 ∈ singerLines3 y.2) :
      value C (PEqualNP.Outside.L_meta_17675.Panel.dyad x ∪ PEqualNP.Outside.L_meta_17675.Panel.dyad y) w = true := by
    apply value_mono C hm hb (S := flag (x.1,y.2))
    · apply (flag_sub _ _).2
      constructor
      · exact Finset.mem_union_left _ (by simp [PEqualNP.Outside.L_meta_17675.Panel.dyad])
      · exact Finset.mem_union_right _ (by simp [PEqualNP.Outside.L_meta_17675.Panel.dyad])
    · exact hw _ (by simpa [Board,incidences] using hi)
  rcases h with h|h
  · exact step e f h
  · simpa only [Finset.union_comm] using step f e h

theorem pairPrivate {C : Circuit} {w : Nat} (hm : Monotone2 C) (hb : ReadsBack 26 C)
    (hp : ∃ T : Finset V, T.card ≤ 2 ∧ generic T ∧ value C T w = true) :
    ∃ u v : V, PEqualNP.Outside.L_meta_17675.Panel.Clear {u,v} ∧ value C {u,v} w = true := by
  obtain ⟨T,ht,hg,hv⟩ := hp
  by_cases h0 : T.card = 0
  · have eq := Finset.card_eq_zero.mp h0
    subst T
    refine ⟨Sum.inl 0,Sum.inl 0,?_,value_mono C hm hb (Finset.empty_subset _) w hv⟩
    simp [PEqualNP.Outside.L_meta_17675.Panel.Clear]
  by_cases h1 : T.card = 1
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨a,a,?_,?_⟩
    · simpa using (clear_iff _).2 hg.1
    · simpa using hv
  obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp (show T.card = 2 by omega)
  exact ⟨a,b,(clear_iff _).2 hg.1,hv⟩

theorem andTapImpossible {C : Circuit} {j w : Nat} (hm : Monotone2 C) (hb : ReadsBack 26 C)
    (hn : flat C) (hj : j < C.gates.length) (hand : (gateAt C j).op = .and)
    (pos : hits C (26+j)) (hx : cross C (26+j) w)
    (priv : ∃ T : Finset V, T.card ≤ 2 ∧ generic T ∧ value C T w = true) : False := by
  obtain ⟨u,v,hfree,htrue⟩ := pairPrivate hm hb priv
  let i := PEqualNP.Outside.L_meta_17675.Panel.choose (PEqualNP.Outside.L_meta_17675.Panel.vs u) (PEqualNP.Outside.L_meta_17675.Panel.vs v)
  let tr := PEqualNP.Outside.L_meta_17675.Panel.panel i
  have good := PEqualNP.Outside.L_meta_17675.Panel.allPass u v hfree
  have edges := PEqualNP.Outside.L_meta_17675.Panel.linked i
  have hab := twoHit hm hb pos edges.1
  have hbd := twoHit hm hb pos edges.2.1
  have had := twoHit hm hb pos edges.2.2
  have clash (e : PEqualNP.Outside.L_meta_17675.Panel.E) (ok : PEqualNP.Outside.L_meta_17675.Panel.Good (PEqualNP.Outside.L_meta_17675.Panel.dyad e ∪ {u,v}))
      (hit : value C (PEqualNP.Outside.L_meta_17675.Panel.dyad e) (26+j) = true) : False := by
    have h := hx (PEqualNP.Outside.L_meta_17675.Panel.dyad e) {u,v} (flag_card e).le Finset.card_le_two (good_generic ok)
    simp [hit,htrue] at h
  rcases triple hm hb hn hj hand _ _ _ hab hbd had with ha|hd|he
  · exact clash _ good.1 ha
  · exact clash _ good.2.1 hd
  · exact clash _ good.2.2 he

end PEqualNP.Outside.L_meta_17675.Physical

namespace PEqualNP.Outside.L_meta_17675.Physical
open PEqualNP PEqualNP.HeptadCover PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open Shared7971 PEqualNP.Outside.AuxSmall7971
theorem privateCap (C : Circuit) (j : Nat) (hm : Monotone2 C) (rb : ReadsBack 26 C)
    (noAA : flat C) (hj : j<C.size) (hAnd : (gateAt C j).op=.and)
    (S : Finset V) (small : S.card≤2) (clean : generic S)
    (pos : hits C (26+j)) (reject : ∀ T : Finset V, T.card ≤ 2 → generic (T∪S) →
       value C T (26+j) = false) : False := by
  obtain ⟨u,v,clear,contains⟩ : ∃ u v : V, PEqualNP.Outside.L_meta_17675.Panel.Clear {u,v} ∧ S⊆{u,v} := by
    by_cases z : S.card=0
    · have e := Finset.card_eq_zero.mp z
      subst S
      exact ⟨Sum.inl 0,Sum.inl 0,by simp [PEqualNP.Outside.L_meta_17675.Panel.Clear],Finset.empty_subset _⟩
    by_cases one : S.card=1
    · obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp one
      exact ⟨u,u,by simpa using (clear_iff _).2 clean.1,by simp⟩
    obtain ⟨u,v,_,rfl⟩ := Finset.card_eq_two.mp (show S.card=2 by omega)
    exact ⟨u,v,(clear_iff _).2 clean.1,Finset.Subset.rfl⟩
  let i := PEqualNP.Outside.L_meta_17675.Panel.choose (PEqualNP.Outside.L_meta_17675.Panel.vs u) (PEqualNP.Outside.L_meta_17675.Panel.vs v)
  have good := PEqualNP.Outside.L_meta_17675.Panel.allPass u v clear
  have edges := PEqualNP.Outside.L_meta_17675.Panel.linked i
  have hab := twoHit hm rb pos edges.1
  have hbd := twoHit hm rb pos edges.2.1
  have had := twoHit hm rb pos edges.2.2
  have clash (e : PEqualNP.Outside.L_meta_17675.Panel.E) (ok : PEqualNP.Outside.L_meta_17675.Panel.Good (PEqualNP.Outside.L_meta_17675.Panel.dyad e ∪ {u,v}))
      (hit : value C (PEqualNP.Outside.L_meta_17675.Panel.dyad e) (26+j) = true) : False := by
    let T := PEqualNP.Outside.L_meta_17675.Panel.dyad e
    have sub : T∪S ⊆ T∪{u,v} := Finset.union_subset (Finset.subset_union_left) (contains.trans Finset.subset_union_right)
    have left : (T∪S).toLeft ⊆ (T∪{u,v}).toLeft := by intro p hp; simpa using sub (show Sum.inl p∈T∪S by simpa using hp)
    have right : (T∪S).toRight ⊆ (T∪{u,v}).toRight := by intro l hl; simpa using sub (show Sum.inr l∈T∪S by simpa using hl)
    have genericUS : generic (T∪S) := by
      refine good_generic (S:=T∪S) ⟨?_,?_,?_,?_⟩
      · exact fun p hp l hl => ok.1 p (left hp) l (right hl)
      · exact (Finset.card_le_card right).trans ok.2.1
      · exact fun l => (Finset.card_le_card (fun z hz => Finset.mem_inter.mpr ⟨left (Finset.mem_inter.mp hz).1,(Finset.mem_inter.mp hz).2⟩)).trans (ok.2.2.1 l)
      · exact fun p => (Finset.card_le_card (Finset.filter_subset_filter _ right)).trans (ok.2.2.2 p)
    have no := reject T (flag_card e).le genericUS
    exact Bool.noConfusion (hit.symm.trans no)
  rcases triple hm rb noAA hj hAnd _ _ _ hab hbd had with h|h|h
  · exact clash _ good.1 h
  · exact clash _ good.2.1 h
  · exact clash _ good.2.2 h
end PEqualNP.Outside.L_meta_17675.Physical

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.EdgeOwnership PEqualNP.GenericRejection PEqualNP.HeptadCover

theorem PEqualNP.Outside.L_meta_17675.trim
    (hLastOr :
      have x1 : Fin (13 : ℕ) → Finset (Fin (13 : ℕ)) := PEqualNP.HeptadCover.singerLines3; have x2 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ)) → Prop := fun (x2 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))) => PEqualNP.HeptadCover.IsFree (PEqualNP.HeptadCover.incidences x1) x2 ∧ x2.toRight.card ≤ (3 : ℕ) ∧ (∀ (x3 : Fin (13 : ℕ)), (x2.toLeft ∩ x1 x3).card ≤ (2 : ℕ)) ∧ ∀ (x3 : Fin (13 : ℕ)), {x4 ∈ x2.toRight | x3 ∈ x1 x4}.card ≤ (2 : ℕ); have x3 : PEqualNP.CircuitLowerBounds.Circuit → ℕ → Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ)) → Bool := fun (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 : ℕ) (x5 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))) => (x3.wires (PEqualNP.GenericRejection.incidenceInput x5.toLeft x5.toRight)).getD x4 Bool.false; have x4 : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x4 : PEqualNP.CircuitLowerBounds.Circuit) => ¬∃ (x5 : ℕ) (x6 : ℕ), (PEqualNP.MetaComplexity.NestedCover.gateAt x4 x5).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x4 x6).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ PEqualNP.EdgeOwnership.InCone (26 : ℕ) x4 x5 x6; ∀ (x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 x7 : ℕ),   PEqualNP.MetaComplexity.Monotone2 x5 →     PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x5 →       x4 x5 →         (∀ (x11 x12 : Fin (13 : ℕ)),             x11 ∈ x1 x12 →               have x14 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ)) := {Sum.inl x11, Sum.inr x12};               (x3 x5 x6 x14 && x3 x5 x7 x14) = Bool.true) →           (∀ (x12 x13 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))), x12.card ≤ (2 : ℕ) → x13.card ≤ (2 : ℕ) → x2 (x12 ∪ x13) → (x3 x5 x6 x12 && x3 x5 x7 x13) = Bool.false) → (∀ x13 ∈ [x6, x7], ∃ (x15 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))), x15.card ≤ (2 : ℕ) ∧ x2 x15 ∧ x3 x5 x13 x15 = Bool.true) → (PEqualNP.MetaComplexity.NestedCover.gateAt x5 (x5.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.or → (62 : ℕ) ≤ x5.size) :
    (have x1 : Fin (13 : ℕ) → Finset (Fin (13 : ℕ)) := PEqualNP.HeptadCover.singerLines3; have x2 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ)) → Prop := fun (x2 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))) => PEqualNP.HeptadCover.IsFree (PEqualNP.HeptadCover.incidences x1) x2 ∧ x2.toRight.card ≤ (3 : ℕ) ∧ (∀ (x3 : Fin (13 : ℕ)), (x2.toLeft ∩ x1 x3).card ≤ (2 : ℕ)) ∧ ∀ (x3 : Fin (13 : ℕ)), {x4 ∈ x2.toRight | x3 ∈ x1 x4}.card ≤ (2 : ℕ); have x3 : PEqualNP.CircuitLowerBounds.Circuit → ℕ → Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ)) → Bool := fun (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 : ℕ) (x5 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))) => (x3.wires (PEqualNP.GenericRejection.incidenceInput x5.toLeft x5.toRight)).getD x4 Bool.false; have x4 : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x4 : PEqualNP.CircuitLowerBounds.Circuit) => ¬∃ (x5 : ℕ) (x6 : ℕ), (PEqualNP.MetaComplexity.NestedCover.gateAt x4 x5).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x4 x6).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ PEqualNP.EdgeOwnership.InCone (26 : ℕ) x4 x5 x6; ∀ (x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 x7 : ℕ),   PEqualNP.MetaComplexity.Monotone2 x5 →     PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x5 →       x4 x5 →         (∀ (x11 x12 : Fin (13 : ℕ)),             x11 ∈ x1 x12 →               have x14 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ)) := {Sum.inl x11, Sum.inr x12};               (x3 x5 x6 x14 && x3 x5 x7 x14) = Bool.true) →           (∀ (x12 x13 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))), x12.card ≤ (2 : ℕ) → x13.card ≤ (2 : ℕ) → x2 (x12 ∪ x13) → (x3 x5 x6 x12 && x3 x5 x7 x13) = Bool.false) → (∀ x13 ∈ [x6, x7], ∃ (x15 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))), x15.card ≤ (2 : ℕ) ∧ x2 x15 ∧ x3 x5 x13 x15 = Bool.true) → (PEqualNP.MetaComplexity.NestedCover.gateAt x5 (x5.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and → (63 : ℕ) ≤ x5.size) := by
  let Vertex := Fin 13 ⊕ Fin 13
  let good (S : Finset Vertex) := IsFree (incidences singerLines3) S ∧ S.toRight.card ≤ 3 ∧
    (∀ l : Fin 13, (S.toLeft ∩ singerLines3 l).card ≤ 2) ∧
    ∀ p : Fin 13, {l ∈ S.toRight | p ∈ singerLines3 l}.card ≤ 2
  let edge : Vertex → Vertex → Prop := Sum.elim
    (fun p => Sum.elim (fun _ => False) (fun l => p ∈ singerLines3 l))
    (fun l => Sum.elim (fun p => p ∈ singerLines3 l) (fun _ => False))
  let wire (C : Circuit) (w : ℕ) (T : Finset Vertex) :=
    (C.wires (incidenceInput T.toLeft T.toRight)).getD w false
  have gateAt_eq (C : Circuit) (j : ℕ) (hj : j < C.size) : gateAt C j = C.gates[j] := by
    exact List.getD_eq_getElem _ _ hj
  have legal_of (C : Circuit) (hm : Monotone2 C) (g : Gate) (hg : g ∈ C.gates) :
      (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
    obtain ⟨hh,hlen⟩ := hm g hg
    rcases hh with aa | oo
    · exact ⟨Or.inl aa,hlen⟩
    · exact ⟨Or.inr oo,hlen⟩
  have stepKeep {A B : Type} (append : List A → B → List A)
      (step : ∀ l g, ∃ tail, append l g = l ++ tail) (gs : List B) (p : List A) :
      ∃ tail, gs.foldl append p = p ++ tail := by
    induction gs generalizing p with
    | nil => exact ⟨[],by simp⟩
    | cons g gs ih =>
      obtain ⟨a,ha⟩ := step p g
      obtain ⟨b,hb⟩ := ih (append p g)
      refine ⟨a++b,?_⟩
      rw [List.foldl_cons,hb,ha,List.append_assoc]
  let step (p : List Bool) (g : Gate) := p ++ [g.op.eval (g.inputs.map fun i => p.getD i false)]
  have wireFold (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl
  have foldLength (gs : List Gate) (p : List Bool) : (gs.foldl step p).length = p.length + gs.length := by
    induction gs generalizing p with
    | nil => simp
    | cons g gs ih =>
      simp only [List.foldl_cons,ih,step,List.length_append,List.length_cons,List.length_nil]
      omega
  have inputLength (T : Finset Vertex) : (incidenceInput T.toLeft T.toRight).length = 26 := by
    change ((List.ofFn fun p : Fin 13 => decide (p ∈ T.toLeft)) ++
      (List.ofFn fun l : Fin 13 => decide (l ∈ T.toRight))).length = 26
    rw [List.length_append,List.length_ofFn,List.length_ofFn]
  have val_big (C : Circuit) (w : ℕ) (T : Finset Vertex) (past : 26+C.gates.length ≤ w) :
      wire C w T = false := by
    unfold wire
    rw [wireFold,List.getD_eq_default _ _ (by rw [foldLength,inputLength]; exact past)]
  have val_input (C : Circuit) (w : ℕ) (T : Finset Vertex) (raw : w < 26) :
      wire C w T = (incidenceInput T.toLeft T.toRight).getD w false := by
    unfold wire
    obtain ⟨extra,eq⟩ := stepKeep step (fun p g => ⟨_,rfl⟩) C.gates
      (incidenceInput T.toLeft T.toRight)
    rw [wireFold,eq,List.getD_append _ _ _ _ (by rw [inputLength]; exact raw)]
  have no_and_outlet (C : Circuit) (hm : Monotone2 C) (rb : ReadsBack 26 C)
      (flat : ¬∃ i j, (gateAt C i).op = .and ∧ (gateAt C j).op = .and ∧ InCone 26 C i j)
      (j : ℕ) (hj : j < C.size) (S : Finset Vertex) (small : S.card ≤ 2) (hS : good S)
      (positive : ∀ p l : Fin 13, p ∈ singerLines3 l → wire C (26+j) {Sum.inl p, Sum.inr l} = true)
      (negative : ∀ T : Finset Vertex, T.card ≤ 2 → good (T ∪ S) → wire C (26+j) T = false) :
      C.gates[j].op ≠ .and := by
    intro hAnd
    have gate : (gateAt C j).op = .and := by simpa only [gateAt_eq C j hj] using hAnd
    apply PEqualNP.Outside.L_meta_17675.Physical.privateCap C j hm rb flat hj gate S small hS ?_ negative
    intro e inc
    exact positive e.1 e.2 (by simpa [Shared7971.Board,incidences] using inc)
  have outlets_before_final_and (C : Circuit) (hm : Monotone2 C) (rb : ReadsBack 26 C)
      (flat : ¬∃ i j, (gateAt C i).op = .and ∧ (gateAt C j).op = .and ∧ InCone 26 C i j)
      (u v : ℕ)
      (positive : ∀ p l : Fin 13, p ∈ singerLines3 l →
        (wire C u {Sum.inl p, Sum.inr l} && wire C v {Sum.inl p, Sum.inr l}) = true)
      (negative : ∀ T S : Finset Vertex, T.card ≤ 2 → S.card ≤ 2 → good (T ∪ S) →
        (wire C u T && wire C v S) = false)
      (witnesses : ∀ w ∈ [u,v], ∃ S : Finset Vertex, S.card ≤ 2 ∧ good S ∧ wire C w S = true)
      (lastAnd : (gateAt C (C.size-1)).op = .and) :
      u < 26 + (C.size-1) ∧ v < 26 + (C.size-1) := by
    have nonempty : 0 < C.size := by
      by_contra! impossible
      have empty : C.gates = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero impossible)
      change (C.gates.getD (C.size-1) ⟨.or,[]⟩).op = .and at lastAnd
      rw [empty] at lastAnd
      cases lastAnd
    have hJ : C.size-1 < C.size := by omega
    rw [gateAt_eq C _ hJ] at lastAnd
    obtain ⟨Su,smallU,goodU,yesU⟩ := witnesses u (by simp)
    obtain ⟨Sv,smallV,goodV,yesV⟩ := witnesses v (by simp)
    have posU (p l : Fin 13) (h : p ∈ singerLines3 l) : wire C u {Sum.inl p,Sum.inr l} = true :=
      (Bool.and_eq_true_iff.mp (positive p l h)).1
    have posV (p l : Fin 13) (h : p ∈ singerLines3 l) : wire C v {Sum.inl p,Sum.inr l} = true :=
      (Bool.and_eq_true_iff.mp (positive p l h)).2
    have negU (T : Finset Vertex) (small : T.card ≤ 2) (h : good (T ∪ Sv)) : wire C u T = false := by
      simpa [yesV] using negative T Sv small smallV h
    have negV (T : Finset Vertex) (small : T.card ≤ 2) (h : good (T ∪ Su)) : wire C v T = false := by
      simpa [yesU] using negative Su T smallU small (Finset.union_comm T Su ▸ h)
    have bounded (w : ℕ) (S : Finset Vertex) (small : S.card ≤ 2) (hS : good S)
        (pos : ∀ p l : Fin 13, p ∈ singerLines3 l → wire C w {Sum.inl p, Sum.inr l} = true)
        (neg : ∀ T : Finset Vertex, T.card ≤ 2 → good (T ∪ S) → wire C w T = false) :
        w < 26 + (C.size-1) := by
      by_contra! hn
      by_cases equal : w = 26 + (C.size-1)
      · subst w
        exact no_and_outlet C hm rb flat _ hJ S small hS pos neg lastAnd
      · have past : 26 + C.gates.length ≤ w := by
          change 26 + C.size ≤ w
          omega
        have inc : (0 : Fin 13) ∈ singerLines3 0 := by decide
        have shown := pos 0 0 inc
        rw [val_big C w _ past] at shown
        cases shown
    exact ⟨bounded u Sv smallV goodV posU negU, bounded v Su smallU goodU posV negV⟩
  let contract (C : Circuit) (u v : ℕ) : Prop :=
    Monotone2 C ∧ ReadsBack 26 C ∧
    (¬∃ i j, (gateAt C i).op = .and ∧ (gateAt C j).op = .and ∧ InCone 26 C i j) ∧
    (∀ p l : Fin 13, p ∈ singerLines3 l →
      (wire C u {Sum.inl p, Sum.inr l} && wire C v {Sum.inl p,Sum.inr l}) = true) ∧
    (∀ T S : Finset Vertex, T.card ≤ 2 → S.card ≤ 2 → good (T ∪ S) →
      (wire C u T && wire C v S) = false) ∧
    (∀ w ∈ [u,v], ∃ S : Finset Vertex, S.card ≤ 2 ∧ good S ∧ wire C w S = true)
  have not_raw (C : Circuit) (w : ℕ)
      (pos : ∀ p l : Fin 13, p ∈ singerLines3 l → wire C w {Sum.inl p,Sum.inr l} = true) : 26 ≤ w := by
    by_contra! below
    let i : Fin 26 := ⟨w,below⟩
    have p0 := pos 0 0 (by decide)
    have p1 := pos 1 1 (by decide)
    rw [val_input C w _ below] at p0 p1
    have finite : ∀ i : Fin 26,
      let zero : Finset Vertex := {Sum.inl 0,Sum.inr 0}
      let one : Finset Vertex := {Sum.inl 1,Sum.inr 1}
      (incidenceInput zero.toLeft zero.toRight).getD i.val false = true →
      (incidenceInput one.toLeft one.toRight).getD i.val false = true → False := by decide +kernel
    exact finite i p0 p1
  let takeCircuit (C : Circuit) (k : ℕ) : Circuit := ⟨C.gates.take k,C.output⟩
  have gate_prefix (C : Circuit) (k j : ℕ) (hj : j < (takeCircuit C k).size) :
      gateAt (takeCircuit C k) j = gateAt C j := by
    have original : j < C.gates.length := by
      have h := List.length_take_le (l := C.gates) (i := k)
      change j < (C.gates.take k).length at hj
      rw [List.length_take] at hj
      omega
    rw [gateAt_eq _ _ hj,gateAt_eq _ _ original]
    exact List.getElem_take
  have cone_length (C : Circuit) : (cones 26 C).length = C.size := by
    change (C.gates.foldl (coneStep 26) []).length = C.gates.length
    have inductionStep (gs : List Gate) (p : List (List ℕ)) :
        (gs.foldl (coneStep 26) p).length = p.length + gs.length := by
      induction gs generalizing p with
      | nil => simp
      | cons g gs ih =>
        rw [List.foldl_cons,ih]
        change (p ++ [_]).length + gs.length = p.length + (g::gs).length
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
    rw [inductionStep]
    simp
  have prefix_cone (C : Circuit) (k i j : ℕ) (hj : j < (takeCircuit C k).size) :
      InCone 26 (takeCircuit C k) i j ↔ InCone 26 C i j := by
    have factor : cones 26 C = (C.gates.drop k).foldl (coneStep 26) (cones 26 (takeCircuit C k)) := by
      unfold cones takeCircuit
      rw [← List.foldl_append,List.take_append_drop]
    obtain ⟨extra,he⟩ := stepKeep (coneStep 26) (fun p g => ⟨_,rfl⟩) (C.gates.drop k) (cones 26 (takeCircuit C k))
    unfold InCone
    rw [factor,he,List.getD_append _ _ _ _ (by simpa [cone_length] using hj)]
  have prefix_wire (C : Circuit) (k w : ℕ) (T : Finset Vertex) (hw : w < 26+k)
      (hk : k ≤ C.size) : wire (takeCircuit C k) w T = wire C w T := by
    let x := incidenceInput T.toLeft T.toRight
    change ((takeCircuit C k).wires x).getD w false = (C.wires x).getD w false
    rw [wireFold,wireFold]
    change ((C.gates.take k).foldl step x).getD w false = (C.gates.foldl step x).getD w false
    obtain ⟨extra,he⟩ := stepKeep step (fun p g => ⟨_,rfl⟩)
      (C.gates.drop k) ((C.gates.take k).foldl step x)
    have same : C.gates.foldl step x = ((C.gates.take k).foldl step x) ++ extra := by
      rw [← he,← List.foldl_append,List.take_append_drop]
    have hk' : k ≤ C.gates.length := hk
    rw [same,List.getD_append _ _ _ _ (by
      rw [foldLength,List.length_take,Nat.min_eq_left hk']
      change w < (incidenceInput T.toLeft T.toRight).length + k
      rw [inputLength]
      exact hw)]
  have trim_to_last_or (C : Circuit) (u v : ℕ) (h : contract C u v)
      (lastAnd : (gateAt C (C.size-1)).op = .and) :
      ∃ D : Circuit, D.size < C.size ∧ contract D u v ∧ (gateAt D (D.size-1)).op = .or := by
    rcases h with ⟨hm,rb,flat,pos,neg,ws⟩
    have early := outlets_before_final_and C hm rb flat u v pos neg ws lastAnd
    have posU (p l : Fin 13) (hp : p ∈ singerLines3 l) : wire C u {Sum.inl p,Sum.inr l} = true :=
      (Bool.and_eq_true_iff.mp (pos p l hp)).1
    have posV (p l : Fin 13) (hp : p ∈ singerLines3 l) : wire C v {Sum.inl p,Sum.inr l} = true :=
      (Bool.and_eq_true_iff.mp (pos p l hp)).2
    have uraw := not_raw C u posU
    have vraw := not_raw C v posV
    let j := max u v - 26
    let D := takeCircuit C (j+1)
    have maxEq : max u v = 26+j := by dsimp [j]; omega
    have within : j+1 < C.size := by omega
    have prefixLength : j+1 ≤ C.gates.length := Nat.le_of_lt within
    have sizeD : D.size = j+1 := by
      change (C.gates.take (j+1)).length = j+1
      rw [List.length_take,Nat.min_eq_left prefixLength]
    have sameU (T : Finset Vertex) : wire D u T = wire C u T :=
      prefix_wire C (j+1) u T (by omega) (by omega)
    have sameV (T : Finset Vertex) : wire D v T = wire C v T :=
      prefix_wire C (j+1) v T (by omega) (by omega)
    have lastIndex : D.size-1 = j := by omega
    have hJ : j < C.size := by omega
    have hJD : j < D.size := by omega
    have notAnd : C.gates[j].op ≠ .and := by
      rcases le_total u v with uv | vu
      · have j_eq : v = 26+j := (max_eq_right uv).symm.trans maxEq
        obtain ⟨S,small,clean,yes⟩ := ws u (by simp)
        have no (T : Finset Vertex) (hsmall : T.card ≤ 2) (hg : good (T ∪ S)) : wire C v T = false := by
          simpa [yes] using neg S T small hsmall (Finset.union_comm T S ▸ hg)
        exact no_and_outlet C hm rb flat j hJ S small clean (by simpa [← j_eq] using posV)
          (by simpa [← j_eq] using no)
      · have j_eq : u = 26+j := (max_eq_left vu).symm.trans maxEq
        obtain ⟨S,small,clean,yes⟩ := ws v (by simp)
        have no (T : Finset Vertex) (hsmall : T.card ≤ 2) (hg : good (T ∪ S)) : wire C u T = false := by
          simpa [yes] using neg T S hsmall small hg
        exact no_and_outlet C hm rb flat j hJ S small clean (by simpa [← j_eq] using posU)
          (by simpa [← j_eq] using no)
    have lastOr : (gateAt D (D.size-1)).op = .or := by
      rw [lastIndex,gate_prefix C (j+1) j hJD,gateAt_eq C j hJ]
      exact ((legal_of C hm _ (List.getElem_mem hJ)).1).resolve_left notAnd
    refine ⟨D,by omega,?_,lastOr⟩
    refine ⟨fun g hg => hm g (List.mem_of_mem_take hg),?_,?_,?_,?_,?_⟩
    · intro k hk a ha
      rw [gate_prefix C (j+1) k hk] at ha
      have hk' : k < D.size := hk
      have oldIndex : k < C.size := by omega
      exact rb k oldIndex a ha
    · rintro ⟨a,b,ha,hb,hcone⟩
      have inside (t : ℕ) (hop : (gateAt D t).op = .and) : t < D.size := by
        by_contra! outside
        change (D.gates.getD t ⟨.or,[]⟩).op = .and at hop
        rw [List.getD_eq_default _ _ outside] at hop
        cases hop
      have ha' := inside a ha
      have hb' := inside b hb
      exact flat ⟨a,b, gate_prefix C (j+1) a ha' ▸ ha, gate_prefix C (j+1) b hb' ▸ hb,
        (prefix_cone C (j+1) a b hb').mp hcone⟩
    · intro p l hl
      simpa only [sameU,sameV] using pos p l hl
    · intro T S hT hS both
      simpa only [sameU,sameV] using neg T S hT hS both
    · intro w hw
      obtain ⟨S,small,clean,yes⟩ := ws w hw
      refine ⟨S,small,clean,?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · simpa only [sameU] using yes
      · obtain rfl := List.mem_singleton.mp hw
        simpa only [sameV] using yes
  intro lines supports value noNest C u v hm rb flat positive negative witnesses lastAnd
  have h : contract C u v := ⟨hm,rb,flat,positive,negative,witnesses⟩
  obtain ⟨D,smaller,hh,orLast⟩ := trim_to_last_or C u v h lastAnd
  obtain ⟨hmD,rbD,flatD,posD,negD,witnessD⟩ := hh
  have low := hLastOr D u v hmD rbD flatD posD negD witnessD orLast
  omega
