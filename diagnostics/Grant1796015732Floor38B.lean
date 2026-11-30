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


namespace PEqualNP.Outside.L_meta_7969

open PEqualNP.HeptadCover

private abbrev Index := Fin 13
private abbrev Indices := Finset Index

-- An explicit form of the thirteen Singer lines for the finite checks.
private def line (l : Index) : Indices :=
  match l.val with
  | 0 => {0, 1, 3, 9}
  | 1 => {1, 2, 4, 10}
  | 2 => {2, 3, 5, 11}
  | 3 => {3, 4, 6, 12}
  | 4 => {0, 4, 5, 7}
  | 5 => {1, 5, 6, 8}
  | 6 => {2, 6, 7, 9}
  | 7 => {3, 7, 8, 10}
  | 8 => {4, 8, 9, 11}
  | 9 => {5, 9, 10, 12}
  | 10 => {0, 6, 10, 11}
  | 11 => {1, 7, 11, 12}
  | _ => {0, 2, 8, 12}

private lemma line_eq (l : Index) : line l = singerLines3 l := by
  fin_cases l <;> decide +kernel

private abbrev PointsOk (P : Indices) : Prop :=
  ∀ l : Index, (P ∩ line l).card ≤ 2

private abbrev LinesOk (L : Indices) : Prop :=
  ∀ p : Index, (L.filter fun l => p ∈ line l).card ≤ 2

private abbrev Bounds (P L : Indices) : Prop :=
  L.card ≤ 3 ∧ PointsOk P ∧ LinesOk L

private def offLines (P : Indices) : Indices :=
  Finset.univ.filter fun l => Disjoint (line l) P

private lemma offLines_eq (P : Indices) : offLines P = missLines singerLines3 P := by
  simp only [offLines, missLines, line_eq]

-- Entries pair a quadrangle with a bit mask of its missing lines.
-- Row a covers the eligible pairs whose point set is {0, a, b}.
-- For a = 0 only the singleton point set is needed.
private def pointRow (a : Index) : List (List Index × ℕ) :=
  match a.val with
  | 0 => [([0, 1, 2, 5], 392),
      ([0, 1, 4, 8], 580),
      ([0, 2, 3, 4], 2592),
      ([0, 3, 5, 6], 2306),
      ([0, 3, 10, 12], 352),
      ([0, 4, 6, 9], 2180),
      ([0, 5, 8, 10], 2120),
      ([0, 5, 11, 12], 194),
      ([0, 7, 8, 9], 14),
      ([0, 1, 2, 6], 896),
      ([0, 2, 7, 11], 552),
      ([0, 3, 7, 11], 546),
      ([0, 4, 9, 12], 164),
      ([0, 1, 6, 7], 772),
      ([0, 1, 2, 7], 776),
      ([0, 1, 2, 11], 648),
      ([0, 1, 4, 6], 644),
      ([0, 1, 4, 11], 704),
      ([0, 1, 4, 12], 196),
      ([0, 1, 5, 10], 328),
      ([0, 1, 5, 11], 200),
      ([0, 1, 5, 12], 448),
      ([0, 1, 6, 12], 388),
      ([0, 1, 7, 8], 524),
      ([0, 1, 7, 10], 268),
      ([0, 1, 8, 10], 76),
      ([0, 1, 8, 11], 584),
      ([0, 1, 10, 12], 324),
      ([0, 2, 3, 6], 2816),
      ([0, 2, 3, 7], 800),
      ([0, 2, 3, 10], 2336),
      ([0, 2, 4, 6], 2688),
      ([0, 2, 4, 9], 2208),
      ([0, 2, 4, 11], 672),
      ([0, 2, 5, 6], 2432),
      ([0, 2, 5, 9], 2184),
      ([0, 2, 5, 10], 2312),
      ([0, 2, 7, 10], 296),
      ([0, 2, 9, 10], 2088),
      ([0, 2, 9, 11], 168),
      ([0, 3, 4, 8], 2624),
      ([0, 3, 4, 10], 2144),
      ([0, 3, 4, 11], 608),
      ([0, 3, 5, 8], 2114),
      ([0, 3, 5, 10], 2368),
      ([0, 3, 5, 12], 322),
      ([0, 3, 6, 7], 770),
      ([0, 3, 6, 8], 2562),
      ([0, 3, 7, 12], 290),
      ([0, 3, 8, 11], 578),
      ([0, 3, 11, 12], 98),
      ([0, 4, 6, 8], 2564),
      ([0, 4, 8, 10], 2116),
      ([0, 4, 9, 10], 2084),
      ([0, 4, 10, 12], 100),
      ([0, 4, 11, 12], 224),
      ([0, 5, 6, 9], 2178),
      ([0, 5, 6, 12], 386),
      ([0, 5, 8, 9], 2058),
      ([0, 5, 8, 11], 74),
      ([0, 5, 9, 11], 138),
      ([0, 6, 7, 8], 518),
      ([0, 6, 7, 12], 262),
      ([0, 6, 8, 9], 2054),
      ([0, 6, 9, 12], 134),
      ([0, 7, 8, 11], 522),
      ([0, 7, 9, 10], 44),
      ([0, 7, 9, 11], 42),
      ([0, 7, 9, 12], 38),
      ([0, 7, 10, 12], 292),
      ([0, 8, 9, 10], 2060),
      ([0, 9, 11, 12], 162)]
  | 1 => [([0, 1, 2, 5], 392),
      ([0, 1, 4, 8], 580),
      ([0, 1, 6, 7], 772),
      ([0, 1, 10, 12], 324),
      ([0, 1, 2, 11], 648),
      ([0, 1, 4, 12], 196),
      ([0, 1, 8, 10], 76),
      ([0, 1, 5, 11], 200),
      ([0, 1, 2, 6], 896),
      ([0, 1, 2, 7], 776)]
  | 2 => [([0, 2, 3, 4], 2592),
      ([0, 2, 5, 6], 2432),
      ([0, 2, 7, 10], 296),
      ([0, 2, 9, 11], 168),
      ([0, 1, 2, 6], 896),
      ([0, 2, 5, 9], 2184),
      ([0, 2, 7, 11], 552),
      ([0, 2, 3, 10], 2336),
      ([0, 2, 4, 6], 2688)]
  | 3 => [([0, 3, 4, 8], 2624),
      ([0, 3, 7, 12], 290),
      ([0, 3, 5, 6], 2306),
      ([0, 3, 4, 10], 2144),
      ([0, 3, 7, 11], 546),
      ([0, 3, 5, 12], 322),
      ([0, 2, 3, 6], 2816),
      ([0, 3, 8, 11], 578),
      ([0, 2, 3, 10], 2336)]
  | 4 => [([0, 4, 6, 8], 2564),
      ([0, 4, 11, 12], 224),
      ([0, 4, 9, 10], 2084),
      ([0, 4, 6, 9], 2180),
      ([0, 4, 8, 10], 2116),
      ([0, 1, 4, 11], 704),
      ([0, 1, 4, 12], 196),
      ([0, 2, 3, 4], 2592)]
  | 5 => [([0, 5, 6, 9], 2178),
      ([0, 5, 8, 10], 2120),
      ([0, 5, 11, 12], 194),
      ([0, 5, 6, 12], 386),
      ([0, 5, 9, 11], 138),
      ([0, 1, 5, 10], 328),
      ([0, 2, 5, 6], 2432),
      ([0, 3, 5, 8], 2114)]
  | 6 => [([0, 6, 7, 8], 518),
      ([0, 6, 9, 12], 134),
      ([0, 2, 3, 6], 2816),
      ([0, 6, 7, 12], 262),
      ([0, 6, 8, 9], 2054),
      ([0, 1, 2, 6], 896),
      ([0, 2, 4, 6], 2688)]
  | _ => []

private lemma mem_offLines (P : Indices) (l : Index) :
    l ∈ offLines P ↔ ∀ p ∈ P, p ∉ line l := by
  simp only [offLines, Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_left]
  exact ⟨fun h p hp hpl => h hpl hp, fun h p hpl hp => h p hp hpl⟩

private def decode (mask : ℕ) : Indices :=
  Finset.univ.filter fun l => mask.testBit l.val = true

private lemma mem_decode (mask : ℕ) (l : Index) :
    l ∈ decode mask ↔ mask.testBit l.val = true := by
  simp [decode]

private def listMask : List Index → ℕ
  | [] => 0
  | p :: ps => (2 ^ p.val) ||| listMask ps

private lemma listMask_bit (ps : List Index) (n : ℕ) :
    (listMask ps).testBit n = true ↔ ∃ p ∈ ps, p.val = n := by
  induction ps with
  | nil => simp [listMask]
  | cons p ps ih =>
    simp only [listMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨q, hq, h⟩)
      · exact ⟨p, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr hq, h⟩
    · rintro ⟨q, rfl | hq, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, hq, h⟩

private def encode (P : Indices) : ℕ :=
  listMask ((List.finRange 13).filter fun p => decide (p ∈ P))

private lemma encode_bit (P : Indices) (n : ℕ) :
    (encode P).testBit n = true ↔ ∃ p ∈ P, p.val = n := by
  simp [encode, listMask_bit]

private lemma encode_inter (P Q : Indices) : encode (P ∩ Q) = encode P &&& encode Q := by
  apply Nat.eq_of_testBit_eq
  intro n
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_and, Bool.and_eq_true, encode_bit, Finset.mem_inter]
  constructor
  · rintro ⟨p, ⟨hp, hq⟩, hn⟩
    exact ⟨⟨p, hp, hn⟩, ⟨p, hq, hn⟩⟩
  · rintro ⟨⟨p, hp, hpn⟩, ⟨q, hq, hqn⟩⟩
    have h : p = q := Fin.ext (hpn.trans hqn.symm)
    exact ⟨p, ⟨hp, h ▸ hq⟩, hpn⟩

private lemma encode_zero (P : Indices) : encode P = 0 ↔ P = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hb := (encode_bit P p.val).mpr ⟨p, hp, rfl⟩
    rw [h, Nat.zero_testBit] at hb
    cases hb
  · rintro rfl
    decide +kernel

private def lineMask (l : Index) : ℕ :=
  match l.val with
  | 0 => 523
  | 1 => 1046
  | 2 => 2092
  | 3 => 4184
  | 4 => 177
  | 5 => 354
  | 6 => 708
  | 7 => 1416
  | 8 => 2832
  | 9 => 5664
  | 10 => 3137
  | 11 => 6274
  | _ => 4357

private lemma lineMask_eq (l : Index) : lineMask l = encode (line l) := by
  fin_cases l <;> decide +kernel

private lemma mask_disjoint (l : Index) (P : Indices) :
    lineMask l &&& encode P = 0 ↔ Disjoint (line l) P := by
  rw [lineMask_eq, ← encode_inter, encode_zero, Finset.disjoint_iff_inter_eq_empty]

private lemma mask_triple (a b c : Index) :
    lineMask a &&& lineMask b &&& lineMask c = 0 ↔
      Disjoint (line a ∩ line b) (line c) := by
  rw [lineMask_eq, lineMask_eq, lineMask_eq, ← encode_inter, ← encode_inter,
    encode_zero, Finset.disjoint_iff_inter_eq_empty]

private lemma encode_toFinset (ps : List Index) : encode ps.toFinset = listMask ps := by
  apply Nat.eq_of_testBit_eq
  intro n
  apply Bool.eq_iff_iff.mpr
  simp only [encode_bit, listMask_bit, List.mem_toFinset]

private lemma listMask_subset {ps : List Index} {mask : ℕ}
    (h : listMask ps &&& mask = listMask ps) : ps.toFinset ⊆ decode mask := by
  intro l hl
  have hp := (listMask_bit ps l.val).mpr ⟨l, List.mem_toFinset.mp hl, rfl⟩
  have hm := congrArg (fun n : ℕ => n.testBit l.val) h
  simp only [Nat.testBit_and, hp, Bool.true_and] at hm
  exact (mem_decode mask l).mpr hm

private lemma decode_encode (P : Indices) : decode (encode P) = P := by
  ext l
  rw [mem_decode, encode_bit]
  exact ⟨fun ⟨p, hp, hv⟩ => (Fin.ext hv : p = l) ▸ hp, fun hl => ⟨l, hl, rfl⟩⟩

private lemma lineMask_bit (l p : Index) : (lineMask l).testBit p.val = true ↔ p ∈ line l := by
  rw [← mem_decode, lineMask_eq, decode_encode]

private def checkPoints (ps : List Index) : Bool :=
  let pts := ps.dedup
  decide (pts.length ≤ 2) ||
    (List.finRange 13).all fun l =>
      decide (pts.countP (fun p => (lineMask l).testBit p.val) ≤ 2)

private lemma checkPoints_spec (ps : List Index) : checkPoints ps = true ↔ PointsOk ps.toFinset := by
  have hc : ps.dedup.length = ps.toFinset.card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup ps), List.toFinset_dedup]
  have hf (l : Index) :
      (ps.dedup.countP fun p => (lineMask l).testBit p.val) =
        (ps.toFinset ∩ line l).card := by
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_dedup ps).filter _)]
    congr 1
    ext p
    simp [lineMask_bit]
  simp only [checkPoints, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies, hc, hf]
  exact ⟨fun h l => h.elim
    (fun h => (Finset.card_le_card Finset.inter_subset_left).trans h) (fun h => h l), Or.inr⟩

private def verified (row : List (List Index × ℕ)) : Bool :=
  row.all fun (ps, mask) =>
    let bits := listMask ps
    decide (ps.dedup.length = 4) && checkPoints ps &&
      (List.finRange 13).all fun l => !mask.testBit l.val || decide (lineMask l &&& bits = 0)

private lemma row_sound {row : List (List Index × ℕ)} (h : verified row = true)
    {ps : List Index} {mask : ℕ} (hm : (ps, mask) ∈ row) :
    IsQuadrangle singerLines3 ps.toFinset ∧ decode mask ⊆ offLines ps.toFinset := by
  have hv := List.all_eq_true.mp h (ps, mask) hm
  change (decide (ps.dedup.length = 4) && checkPoints ps &&
    (List.finRange 13).all (fun l => !mask.testBit l.val ||
      decide (lineMask l &&& listMask ps = 0))) = true at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, checkPoints_spec, List.all_eq_true,
    List.mem_finRange, true_implies] at hv
  have hc : ps.toFinset.card = 4 := by
    rw [← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup ps)]
    exact hv.1.1
  refine ⟨⟨hc, by simpa only [PointsOk, line_eq] using hv.1.2⟩, ?_⟩
  intro l hl
  have hd := hv.2 l
  rw [(mem_decode mask l).mp hl, ← encode_toFinset] at hd
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hd
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mask_disjoint l ps.toFinset).mp hd⟩

private def available (ps : List Index) : List Index :=
  let bits := listMask ps
  (List.finRange 13).filter fun l => decide (lineMask l &&& bits = 0)

private lemma mem_available (ps : List Index) (l : Index) :
    l ∈ available ps ↔ l ∈ offLines ps.toFinset := by
  simp [available, offLines, ← encode_toFinset, mask_disjoint]

private lemma nodup_available (ps : List Index) : (available ps).Nodup := by
  unfold available
  exact (List.nodup_finRange 13).filter _

private def checkTriple (ls : List Index) : Bool :=
  match ls with
  | [a, b, c] => decide (lineMask a &&& lineMask b &&& lineMask c = 0)
  | _ => true

private lemma checkTriple_true {ls : List Index} (hn : ls.Nodup) (h : LinesOk ls.toFinset) :
    checkTriple ls = true := by
  match ls with
  | [a, b, c] =>
    apply decide_eq_true
    apply (mask_triple a b c).mpr
    refine Finset.disjoint_left.mpr ?_
    intro p hp hc
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hp
    have hall : [a, b, c].toFinset ⊆ [a, b, c].toFinset.filter (fun l => p ∈ line l) := by
      intro l hl
      refine Finset.mem_filter.mpr ⟨hl, ?_⟩
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have hh := (Finset.card_le_card hall).trans (h p)
    rw [List.toFinset_card_of_nodup hn] at hh
    exact (by decide : ¬ 3 ≤ 2) hh
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl

private lemma linesOk_of_checkTriple (ls : List Index) (hlen : ls.length ≤ 3)
    (h : checkTriple ls = true) : LinesOk ls.toFinset := by
  have small (xs : List Index) (hxs : xs.length ≤ 2) : LinesOk xs.toFinset :=
    fun p => (Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((List.toFinset_card_le (l := xs)).trans hxs)
  match ls with
  | [] => exact small [] (by decide)
  | [a] => exact small [a] (by simp)
  | [a, b] => exact small [a, b] (by simp)
  | [a, b, c] =>
    have hd : Disjoint (line a ∩ line b) (line c) := (mask_triple a b c).mp (of_decide_eq_true h)
    intro p
    by_contra! hbig
    let L := [a, b, c].toFinset
    have hEq : L.filter (fun l => p ∈ line l) = L :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        ((List.toFinset_card_le (l := [a, b, c])).trans (show 3 ≤ (L.filter fun l => p ∈ line l).card from hbig))
    have hp (l : Index) (hl : l ∈ [a, b, c]) : p ∈ line l := by
      have hl' : l ∈ L := List.mem_toFinset.mpr hl
      rw [← hEq] at hl'
      exact (Finset.mem_filter.mp hl').2
    exact Finset.disjoint_left.mp hd (Finset.mem_inter.mpr ⟨hp a (by simp), hp b (by simp)⟩)
      (hp c (by simp))
  | _ :: _ :: _ :: _ :: _ => simp at hlen; omega

private lemma available_toFinset (ps : List Index) :
    (available ps).toFinset = offLines ps.toFinset := by
  ext l
  simp [mem_available]

private def covers (row : List (List Index × ℕ)) (ps : List Index) : Bool :=
  if checkPoints ps then
    let bits := listMask ps
    let witnesses := row.filter fun QL => decide (bits &&& listMask QL.1 = bits)
    let others := available ps
    (List.range (min 3 (4 - ps.dedup.length) + 1)).all fun n =>
      (others.sublistsLen n).all fun ls =>
        !checkTriple ls || witnesses.any (fun QL => ls.all fun l => QL.2.testBit l.val)
  else true

private abbrev Extends (P L : Indices) : Prop :=
  ∃ Q, IsQuadrangle singerLines3 Q ∧ P ⊆ Q ∧ L ⊆ offLines Q

private lemma covered {row : List (List Index × ℕ)} {L : Indices} {ps : List Index}
    (hrow : verified row = true) (hcover : covers row ps = true)
    (hPL : ps.toFinset.card + L.card ≤ 4) (hL : L ⊆ offLines ps.toFinset)
    (hb : Bounds ps.toFinset L) : Extends ps.toFinset L := by
  unfold covers at hcover
  rw [ite_eq_left ((checkPoints_spec ps).mpr hb.2.1)] at hcover
  let ls := (available ps).filter fun l => decide (l ∈ L)
  have hsub : List.Sublist ls (available ps) := List.filter_sublist
  have hln : ls.Nodup := (nodup_available ps).sublist hsub
  have hs : ls.toFinset = L := by
    ext l
    simp only [ls, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_available]
    exact ⟨And.right, fun h => ⟨hL h, h⟩⟩
  have hr : ls.length ∈ List.range (min 3 (4 - ps.dedup.length) + 1) := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup ps), List.toFinset_dedup,
      List.mem_range, ← List.toFinset_card_of_nodup hln, hs, Nat.lt_succ_iff]
    exact le_min hb.1 (by omega)
  have hm := List.mem_sublistsLen_self hsub
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hcover _ hr) ls hm
  rw [checkTriple_true hln (hs.symm ▸ hb.2.2)] at ht
  simp only [Bool.not_true, Bool.false_or] at ht
  obtain ⟨⟨qs, mask⟩, hQ, hbits⟩ := List.any_eq_true.mp ht
  have hf := List.mem_filter.mp hQ
  obtain ⟨hq, he⟩ := row_sound hrow hf.1
  have hp := listMask_subset (of_decide_eq_true hf.2)
  rw [← encode_toFinset, decode_encode] at hp
  exact ⟨qs.toFinset, hq, hp, fun l hl => he
    ((mem_decode mask l).mpr (List.all_eq_true.mp hbits l (List.mem_toFinset.mp (hs.symm ▸ hl))))⟩

private def pointChecks (a : Index) : Bool :=
  (List.finRange 13).all fun b =>
    if (a = 0 ∧ b = 0) ∨ (a ≠ 0 ∧ (b = 0 ∨ a < b)) then
      covers (pointRow a) [0, a, b]
    else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma point_checked (a : Index) :
    a.val ≤ 6 → verified (pointRow a) = true ∧ pointChecks a = true := by
  fin_cases a <;> decide +kernel

private lemma pointCase {P : Indices} (h0 : 0 ∈ P) (hc : P.card ≤ 3) :
    ∃ a b : Index, P = {0, a, b} ∧
      ((a = 0 ∧ b = 0) ∨ (a ≠ 0 ∧ (b = 0 ∨ a < b))) := by
  have he : (P.erase 0).card ≤ 2 := by
    rw [Finset.card_erase_of_mem h0]
    omega
  have hP := Finset.insert_erase h0
  by_cases hempty : P.erase 0 = ∅
  · exact ⟨0, 0, by simpa [hempty] using hP.symm, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  have hsingle := Finset.insert_erase ha
  have he' : ((P.erase 0).erase a).card ≤ 1 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  by_cases hrest : (P.erase 0).erase a = ∅
  · refine ⟨a, 0, ?_, Or.inr ⟨ha0, Or.inl rfl⟩⟩
    rw [hrest] at hsingle
    rw [← hP, ← hsingle]
    simpa using (Finset.pair_comm (0 : Index) a)
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hrest
  have hb' := Finset.mem_erase.mp hb
  have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb'.2).1
  have hh : (P.erase 0).erase a = {b} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hb)
      (by simpa using he')).symm
  rw [hh] at hsingle
  have heq : P = {0, a, b} := by rw [← hP, ← hsingle]
  rcases lt_or_gt_of_ne hb'.1 with h | h
  · exact ⟨b, a, by rw [heq, Finset.pair_comm a b], Or.inr ⟨hb0, Or.inr h⟩⟩
  · exact ⟨a, b, heq, Or.inr ⟨ha0, Or.inr h⟩⟩

private def shift (c : Index) : Equiv.Perm Index where
  toFun p := ⟨(p.val + 13 - c.val) % 13, Nat.mod_lt _ (by decide)⟩
  invFun p := ⟨(p.val + c.val) % 13, Nat.mod_lt _ (by decide)⟩
  left_inv p := by
    apply Fin.ext
    change ((p.val + 13 - c.val) % 13 + c.val) % 13 = p.val
    omega
  right_inv p := by
    apply Fin.ext
    change ((p.val + c.val) % 13 + 13 - c.val) % 13 = p.val
    omega

private lemma shift_self (c : Index) : shift c c = 0 := by
  apply Fin.ext
  change (c.val + 13 - c.val) % 13 = 0
  omega

private lemma shift_mem (c p l : Index) : shift c p ∈ line (shift c l) ↔ p ∈ line l := by
  have hmod :
      ((shift c p).val + 13 - (shift c l).val) % 13 = (p.val + 13 - l.val) % 13 := by
    change ((p.val + 13 - c.val) % 13 + 13 - (l.val + 13 - c.val) % 13) % 13 =
      (p.val + 13 - l.val) % 13
    omega
  simp only [line_eq, singerLines3, Finset.mem_filter, Finset.mem_univ, true_and, hmod]

private def move (c : Index) (P : Indices) : Indices :=
  P.map (shift c).toEmbedding

private lemma mem_move (c p : Index) (P : Indices) : shift c p ∈ move c P ↔ p ∈ P :=
  by simp [move]

private lemma card_move (c : Index) (P : Indices) : (move c P).card = P.card :=
  Finset.card_map _

private lemma move_filter (c : Index) (P : Indices) {f g : Index → Prop}
    [DecidablePred f] [DecidablePred g] (h : ∀ x, f x ↔ g (shift c x)) :
    move c (P.filter f) = (move c P).filter g := by
  ext y
  obtain ⟨x, rfl⟩ := (shift c).surjective y
  simp only [mem_move, Finset.mem_filter, h]

private lemma point_bound_move (c : Index) (P : Indices) :
    PointsOk (move c P) ↔ PointsOk P := by
  have h (l : Index) : ((move c P) ∩ line (shift c l)).card = (P ∩ line l).card := by
    rw [← Finset.filter_mem_eq_inter, ← Finset.filter_mem_eq_inter]
    rw [← move_filter c P (fun p => (shift_mem c p l).symm), card_move]
  constructor
  · intro hb l
    rw [← h l]
    exact hb (shift c l)
  · intro hb l
    obtain ⟨l, rfl⟩ := (shift c).surjective l
    rw [h]
    exact hb l

private lemma line_bound_move (c : Index) (L : Indices) :
    LinesOk (move c L) ↔ LinesOk L := by
  have h (p : Index) :
      ((move c L).filter fun l => shift c p ∈ line l).card =
        (L.filter fun l => p ∈ line l).card := by
    rw [← move_filter c L (fun l => (shift_mem c p l).symm), card_move]
  constructor
  · intro hb p
    rw [← h p]
    exact hb (shift c p)
  · intro hb p
    obtain ⟨p, rfl⟩ := (shift c).surjective p
    rw [h]
    exact hb p

private lemma offLines_move (c : Index) (P : Indices) :
    offLines (move c P) = move c (offLines P) := by
  ext l
  obtain ⟨l, rfl⟩ := (shift c).surjective l
  rw [mem_move, mem_offLines, mem_offLines]
  constructor
  · intro h p hp hpl
    exact h _ ((mem_move c p P).mpr hp) ((shift_mem c p l).mpr hpl)
  · intro h p hp hpl
    obtain ⟨p, rfl⟩ := (shift c).surjective p
    exact h _ ((mem_move c p P).mp hp) ((shift_mem c p l).mp hpl)

private lemma bounds_move (c : Index) (P L : Indices) :
    Bounds (move c P) (move c L) ↔ Bounds P L := by
  simp only [Bounds, card_move, point_bound_move, line_bound_move]

private lemma quad_move (c : Index) (P : Indices) :
    IsQuadrangle singerLines3 (move c P) ↔ IsQuadrangle singerLines3 P := by
  have h (Q : Indices) : IsQuadrangle singerLines3 Q ↔ Q.card = 4 ∧ PointsOk Q := by
    simp only [IsQuadrangle, PointsOk, line_eq]
  simp only [h, card_move, point_bound_move]

private lemma extends_unshift (c : Index) {P L : Indices}
    (h : Extends (move c P) (move c L)) : Extends P L := by
  obtain ⟨Q, hq, hp, hl⟩ := h
  let R := Q.map (shift c).symm.toEmbedding
  have hR : move c R = Q := by
    ext p
    obtain ⟨p, rfl⟩ := (shift c).surjective p
    simp [R, mem_move, Finset.mem_map_equiv]
  refine ⟨R, (quad_move c R).mp (hR.symm ▸ hq), ?_, ?_⟩
  · intro p hm
    exact (mem_move c p R).mp (hR.symm ▸ hp ((mem_move c p P).mpr hm))
  · intro l hm
    have he : offLines Q = move c (offLines R) := hR ▸ offLines_move c R
    exact (mem_move c l (offLines R)).mp (he ▸ hl ((mem_move c l L).mpr hm))

private abbrev Anchored (P : Indices) : Prop :=
  0 ∈ P ∧ (P = {0} ∨ ∃ r ∈ P, r ≠ 0 ∧ r.val ≤ 6)

private lemma extend_normal (P L : Indices)
    (ht : P.card + L.card ≤ 4) (hi : L ⊆ offLines P) (hb : Bounds P L)
    (h0 : Anchored P) : Extends P L := by
  obtain ⟨h0, hshort⟩ := h0
  by_cases h4 : P.card = 4
  · exact ⟨P, ⟨h4, by simpa only [PointsOk, line_eq] using hb.2.1⟩, le_rfl, hi⟩
  obtain ⟨a, b, rfl, hab⟩ := pointCase h0 (by omega)
  have ha : a.val ≤ 6 := by
    rcases hshort with he | ⟨r, hr, hr0, hr6⟩
    · have ham : a ∈ ({0, a, b} : Indices) := by simp
      rw [he, Finset.mem_singleton] at ham
      simp [ham]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact (hr0 rfl).elim
      · exact hr6
      · rcases hab with ⟨ha0, _⟩ | ⟨_, hb0 | hab⟩
        · simp [ha0]
        · exact (hr0 hb0).elim
        · have : a.val < r.val := hab
          omega
  have hc := List.all_eq_true.mp (point_checked a ha).2 b (by simp)
  rw [ite_eq_left hab] at hc
  have hs : ([0, a, b] : List Index).toFinset = {0, a, b} := by simp
  rw [← hs] at ht hi hb ⊢
  exact covered (point_checked a ha).1 hc ht hi hb

private lemma short_direction (p q : Index) (hne : p ≠ q) :
    (shift p q).val ≤ 6 ∨ (shift q p).val ≤ 6 := by
  have hv : p.val ≠ q.val := fun h => hne (Fin.ext h)
  change (q.val + 13 - p.val) % 13 ≤ 6 ∨ (p.val + 13 - q.val) % 13 ≤ 6
  omega

private lemma extend_nonempty (P L : Indices) (hP : P.Nonempty)
    (ht : P.card + L.card ≤ 4) (hi : L ⊆ offLines P) (hb : Bounds P L) : Extends P L := by
  have hmove (c : Index) (h0 : Anchored (move c P)) : Extends P L := by
    apply extends_unshift c
    refine extend_normal _ _ (by simpa only [card_move] using ht) ?_
      ((bounds_move c P L).mpr hb) h0
    rw [offLines_move]
    exact Finset.map_subset_map.mpr hi
  obtain ⟨p, hp⟩ := hP
  have hzero {c : Index} (hc : c ∈ P) : 0 ∈ move c P :=
    shift_self c ▸ (mem_move c c P).mpr hc
  by_cases hs : P = {p}
  · exact hmove p ⟨hzero hp, Or.inl (by simp [hs, move, shift_self])⟩
  obtain ⟨q, hq, hqp⟩ : ∃ q ∈ P, q ≠ p := by
    by_contra! h
    apply hs
    exact Finset.Subset.antisymm (fun q hq => Finset.mem_singleton.mpr (h q hq))
      (Finset.singleton_subset_iff.mpr hp)
  have hshort {c r : Index} (hc : c ∈ P) (hr : r ∈ P) (hne : r ≠ c)
      (hd : (shift c r).val ≤ 6) : Extends P L := by
    apply hmove c
    refine ⟨hzero hc, Or.inr ⟨shift c r, (mem_move c r P).mpr hr, ?_, hd⟩⟩
    exact fun h => hne ((shift c).injective (h.trans (shift_self c).symm))
  exact (short_direction p q hqp.symm).elim (hshort hp hq hqp) (hshort hq hp hqp.symm)

private lemma line_card (l : Index) : (line l).card = 4 := by
  fin_cases l <;> decide +kernel

-- At most three four-point lines leave at least one of the thirteen points free.
private lemma extend (P L : Indices)
    (ht : P.card + L.card ≤ 4) (hi : L ⊆ offLines P) (hb : Bounds P L) : Extends P L := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · have hc : (L.biUnion line).card ≤ L.card * 4 :=
      (Finset.card_biUnion_le (s := L) (t := line)).trans_eq (Finset.sum_const_nat (fun l _ => line_card l))
    obtain ⟨p, hp⟩ : ∃ p : Index, p ∉ L.biUnion line := by
      by_contra! h
      have hu : (Finset.univ : Indices) ⊆ L.biUnion line := fun p _ => h p
      have hn := Finset.card_le_card hu
      simp only [Finset.card_univ, Fintype.card_fin] at hn
      have hL := hb.1
      omega
    have hfree : L ⊆ offLines ({p} : Indices) := by
      intro l hl
      rw [mem_offLines]
      intro q hq hql
      rw [Finset.mem_singleton.mp hq] at hql
      exact hp (Finset.mem_biUnion.mpr ⟨l, hl, hql⟩)
    have hsingle : PointsOk ({p} : Indices) := fun l =>
      (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
    obtain ⟨Q, hq, _, hl⟩ :=
      extend_nonempty {p} L (by simp) (by simp; have := hb.1; omega)
        hfree ⟨hb.1, hsingle, hb.2.2⟩
    exact ⟨Q, hq, Finset.empty_subset _, hl⟩
  · exact extend_nonempty P L hP ht hi hb

private def larger (a : Index) : List Index :=
  (List.finRange 13).filter fun b => decide (a < b)

private def checkQuad (a : Index) : Bool :=
  ((larger a).sublistsLen 2).all fun R =>
    let qs := 0 :: a :: R
    let L := available qs
    !checkPoints qs || (decide (L.length ≤ 3) && checkTriple L)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma quad_checked (a : Index) (ha : a ≠ 0) : checkQuad a = true := by
  fin_cases a
  · exact (ha rfl).elim
  all_goals decide +kernel

private lemma bounds_quad {Q : Indices} (hq : IsQuadrangle singerLines3 Q) :
    Bounds Q (offLines Q) := by
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < Q.card by rw [hq.1]; decide)
  have hQ := (quad_move c Q).mpr hq
  rw [← bounds_move c Q, ← offLines_move]
  let V := move c Q
  change Bounds V (offLines V)
  have h0 : 0 ∈ V := shift_self c ▸ (mem_move c c Q).mpr hc
  have hn : (V.erase 0).card = 3 := by rw [Finset.card_erase_of_mem h0, hQ.1]
  have hne : (V.erase 0).Nonempty := Finset.card_pos.mp (by rw [hn]; decide)
  let a := (V.erase 0).min' hne
  have ha : a ∈ V.erase 0 := Finset.min'_mem _ _
  let R := (larger a).filter fun b => decide (b ∈ (V.erase 0).erase a)
  have hsub : List.Sublist R (larger a) := List.filter_sublist
  have hr : R.toFinset = (V.erase 0).erase a := by
    ext b
    simp only [R, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    intro hb
    have hba := Finset.mem_erase.mp hb
    have hlt : a < b := lt_of_le_of_ne (Finset.min'_le _ _ hba.2) hba.1.symm
    simp [larger, hlt]
  have hlen : R.length = 2 := by
    rw [← List.toFinset_card_of_nodup
      (((List.nodup_finRange 13).filter _).sublist hsub),
      hr, Finset.card_erase_of_mem ha, hn]
  have hm : R ∈ (larger a).sublistsLen 2 := List.mem_sublistsLen.mpr ⟨hsub, hlen⟩
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  have hb := List.all_eq_true.mp (quad_checked a ha0) R hm
  dsimp only at hb
  have hset : (0 :: a :: R).toFinset = V := by
    rw [List.toFinset_cons, List.toFinset_cons, hr, Finset.insert_erase ha, Finset.insert_erase h0]
  have hp : PointsOk V := by simpa only [PointsOk, line_eq] using hQ.2
  have hcheck : checkPoints (0 :: a :: R) = true := (checkPoints_spec _).mpr (hset.symm ▸ hp)
  rw [hcheck] at hb
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hb
  have he : (available (0 :: a :: R)).toFinset = offLines V := by rw [available_toFinset, hset]
  rw [← he]
  exact ⟨(List.toFinset_card_le (l := available (0 :: a :: R))).trans hb.1, hp,
    linesOk_of_checkTriple _ hb.1 hb.2⟩

private lemma free_iff (V : Finset (Index ⊕ Index)) :
    IsFree (incidences singerLines3) V ↔ V.toRight ⊆ offLines V.toLeft := by
  constructor
  · intro hf l hl
    rw [mem_offLines]
    intro p hp hpl
    have hi : (p, l) ∈ incidences singerLines3 := by
      simpa [incidences, line_eq] using hpl
    exact hf (p, l) hi ⟨Finset.mem_toLeft.mp hp, Finset.mem_toRight.mp hl⟩
  · intro hf pl hpl hv
    have hi : pl.1 ∈ line pl.2 := by simpa [incidences, line_eq] using hpl
    exact (mem_offLines _ _).mp (hf (Finset.mem_toRight.mpr hv.2)) _
      (Finset.mem_toLeft.mpr hv.1) hi

private lemma bounds_subset {P P' L L' : Indices}
    (hp : P ⊆ P') (hl : L ⊆ L') (hb : Bounds P' L') : Bounds P L := by
  exact ⟨(Finset.card_le_card hl).trans hb.1,
    fun l => (Finset.card_le_card (Finset.inter_subset_inter_right hp)).trans (hb.2.1 l),
    fun p => (Finset.card_le_card (Finset.filter_subset_filter _ hl)).trans (hb.2.2 p)⟩

end PEqualNP.Outside.L_meta_7969

open PEqualNP.HeptadCover PEqualNP.Outside.L_meta_7969

theorem PEqualNP.Outside.L_meta_7969 :
    have x1 : Fin (13 : ℕ) → Finset (Fin (13 : ℕ)) := PEqualNP.HeptadCover.singerLines3; have x2 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ)) → Prop := fun (x2 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))) => PEqualNP.HeptadCover.IsFree (PEqualNP.HeptadCover.incidences x1) x2 ∧ x2.toRight.card ≤ (3 : ℕ) ∧ (∀ (x3 : Fin (13 : ℕ)), (x2.toLeft ∩ x1 x3).card ≤ (2 : ℕ)) ∧ ∀ (x3 : Fin (13 : ℕ)), {x4 ∈ x2.toRight | x3 ∈ x1 x4}.card ≤ (2 : ℕ); ∀ (x3 : Finset (Fin (13 : ℕ) ⊕ Fin (13 : ℕ))), x3.card ≤ (4 : ℕ) → (x2 x3 ↔ ∃ (x5 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle x1 x5 ∧ x3 ⊆ PEqualNP.HeptadCover.supp x1 x5) := by
  intro S admissible V hV
  change (IsFree (incidences singerLines3) V ∧ V.toRight.card ≤ 3 ∧
    (∀ l : Index, (V.toLeft ∩ singerLines3 l).card ≤ 2) ∧
    (∀ p : Index, (V.toRight.filter fun l => p ∈ singerLines3 l).card ≤ 2)) ↔ _
  simp only [← line_eq]
  constructor
  · rintro ⟨hf, hb⟩
    obtain ⟨Q, hq, hp, hl⟩ := extend V.toLeft V.toRight
      (Finset.card_toLeft_add_card_toRight.trans_le hV) ((free_iff V).mp hf) hb
    rw [offLines_eq] at hl
    exact ⟨Q, hq, by
      rw [supp, Finset.subset_disjSum]
      exact ⟨hp, hl⟩⟩
  · rintro ⟨Q, hq, hsub⟩
    have hp : V.toLeft ⊆ Q := by simpa [supp] using Finset.toLeft_subset_toLeft hsub
    have hl : V.toRight ⊆ offLines Q := by
      simpa [supp, offLines_eq] using Finset.toRight_subset_toRight hsub
    refine ⟨(free_iff V).mpr ?_, bounds_subset hp hl (bounds_quad hq)⟩
    intro l hm
    rw [mem_offLines]
    exact fun p hpm => (mem_offLines _ _).mp (hl hm) p (hp hpm)

namespace PEqualNP.Outside.L_meta_17675.Floor
open Shared7971 PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Outside.AuxSmall7971 PEqualNP.HeptadCover PEqualNP.GenericRejection
theorem quadReject {C : Circuit} {a b : Nat} (hm : Monotone2 C) (hb : ReadsBack 26 C)
    (fl : flat C) (sep : cross C a b) (Q : Finset (Fin 13)) (hq : IsQuadrangle singerLines3 Q) :
    value C (supp singerLines3 Q) a = false ∨ value C (supp singerLines3 Q) b = false := by
  by_contra! h
  have yesA : value C (supp singerLines3 Q) a = true := by simpa using h.1
  have yesB : value C (supp singerLines3 Q) b = true := by simpa using h.2
  obtain ⟨A,asub,ac,ah⟩ := small_witness C hm hb fl _ a 2 (by decide) (fun bad => (by omega : False).elim) yesA
  obtain ⟨B,bsub,bc,bh⟩ := small_witness C hm hb fl _ b 2 (by decide) (fun bad => (by omega : False).elim) yesB
  have card : (A∪B).card ≤ 4 := (Finset.card_union_le _ _).trans (by omega)
  have good : generic (A∪B) := (PEqualNP.Outside.L_meta_7969 _ card).mpr
    ⟨Q,hq,Finset.union_subset asub bsub⟩
  have no := sep A B ac bc good
  simp [ah,bh] at no
end PEqualNP.Outside.L_meta_17675.Floor


-- The general incidence lower bound is due to Zamua, PR #6620.
-- Here it applies to the AND-output case of L-meta-4510.
-- The branch count adapts L-meta-1483 to circuits tested only on pairs.
-- The incidence count uses the argument of L-meta-1955 for every positive order.
namespace PEqualNP.Outside.L_meta_4510_aux

section WireValues

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Relation

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs rest : List Gate) (w : List Bool) :
    wiresFrom (gs ++ rest) w = wiresFrom rest (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    change wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) = _
    rw [ht]; simp

theorem wiresFrom_length (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem prefix_val (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def val {n : ℕ} (C : Circuit) (x : Fin n → Bool) (i : ℕ) : Bool :=
  (wiresFrom C.gates (List.ofFn x)).getD i false

theorem val_input {n : ℕ} (C : Circuit) (x : Fin n → Bool) (i : Fin n) :
    val C x i.val = x i := by
  rw [val, prefix_val _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
  simp

theorem val_beyond {n : ℕ} (C : Circuit) (x : Fin n → Bool) {i : ℕ}
    (hi : n + C.gates.length ≤ i) : val C x i = false := by
  rw [val, List.getD_eq_default _ _ (by simpa [wiresFrom_length] using hi)]

def operand {n : ℕ} (C : Circuit) (x : Fin n → Bool) (j i : ℕ) : Bool :=
  if i < j then val C x i else false

theorem val_gate {n : ℕ} (C : Circuit) (x : Fin n → Bool) {p : ℕ} {g : Gate}
    (hp : C.gates[p]? = some g) :
    val C x (n+p) = g.op.eval (g.inputs.map (operand C x (n+p))) := by
  obtain ⟨hb, heq⟩ := List.getElem?_eq_some_iff.1 hp
  have hsplit : C.gates = (C.gates.take p ++ [g]) ++ C.gates.drop (p+1) := by
    conv_lhs => rw [← List.take_append_drop (p+1) C.gates]
    rw [List.take_succ_eq_append_getElem hb, heq]
  let w := wiresFrom (C.gates.take p) (List.ofFn x)
  have hw : w.length = n+p := by
    simp [w, wiresFrom_length, List.length_take, Nat.min_eq_left hb.le]
  have hread (i : ℕ) : w.getD i false = operand C x (n+p) i := by
    by_cases hi : i < n+p
    · have hv : val C x i = w.getD i false := by
        unfold val
        conv_lhs => rw [hsplit, List.append_assoc, wiresFrom_append]
        exact prefix_val _ w i (hw.symm ▸ hi)
      simp only [operand, ite_eq_left hi, hv]
    · rw [operand, ite_eq_right hi, List.getD_eq_default _ _ (by omega)]
  have he : (g.inputs.map fun i => w.getD i false) = g.inputs.map (operand C x (n+p)) :=
    List.map_congr_left fun i _ => hread i
  unfold val
  conv_lhs => rw [hsplit, List.append_assoc, wiresFrom_append]
  change (wiresFrom (C.gates.drop (p+1))
    (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).getD (n+p) false = _
  rw [prefix_val _ _ _ (by simp [hw]), ← hw, he]
  simp [hw]

def Next (n : ℕ) (C : Circuit) (a b : ℕ) : Prop :=
  a < b ∧ ∃ p g, C.gates[p]? = some g ∧ b = n+p ∧ a ∈ g.inputs

def Live (n : ℕ) (C : Circuit) (i : ℕ) : Prop :=
  ReflTransGen (Next n C) i C.output

def LNext (n : ℕ) (C : Circuit) (a b : ℕ) : Prop := Next n C a b ∧ Live n C b

def Trace (n : ℕ) (C : Circuit) (P : ℕ → Prop) (i j : ℕ) : Prop :=
  ReflTransGen (fun a b => P a ∧ LNext n C a b) i j

theorem next_le {n : ℕ} {C : Circuit} {a b : ℕ} (h : ReflTransGen (Next n C) a b) :
    a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans h.1.le

theorem trace_le {n : ℕ} {C : Circuit} {P : ℕ → Prop} {a b : ℕ}
    (h : Trace n C P a b) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans h.2.1.1.le

theorem live_before {n : ℕ} {C : Circuit} {a b : ℕ} (hn : Next n C a b) (h : Live n C b) :
    Live n C a := (ReflTransGen.single hn).trans h

theorem trace_start {n : ℕ} {C : Circuit} {P : ℕ → Prop} {a b : ℕ}
    (h : Trace n C P a b) (hb : P b) : P a := by
  rcases h.cases_head with rfl | ⟨_, hs, _⟩
  · exact hb
  · exact hs.1

theorem align {n : ℕ} {C : Circuit} {P Q : ℕ → Prop} {v b : ℕ}
    (p : Trace n C P v b)
    (unique : ∀ a j j', a < b → P a → LNext n C a j → LNext n C a j' → j = j') :
    ∀ d, Trace n C Q v d → (d < b ∧ P d) ∨ Trace n C Q b d := by
  induction p using ReflTransGen.head_induction_on with
  | refl =>
    intro d q
    exact Or.inr q
  | head hp pt ih =>
    intro d q
    have hlt := hp.2.1.1.trans_le (trace_le pt)
    rcases q.cases_head with rfl | ⟨j, hq, qt⟩
    · exact Or.inl ⟨hlt, hp.1⟩
    · have e := unique _ _ _ hlt hp.1 hp.2 hq.2
      subst j
      exact ih _ qt

theorem difference {n : ℕ} (C : Circuit) (x y : Fin n → Bool) :
    ∀ j, Live n C j → val C x j ≠ val C y j →
      ∃ i : Fin n, x i ≠ y i ∧ Trace n C (fun a => val C x a ≠ val C y a) i.val j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hd
    by_cases hin : j < n
    · let i : Fin n := ⟨j,hin⟩
      exact ⟨i, by simpa only [← val_input C x i, ← val_input C y i] using hd, .refl⟩
    have hb : j < n+C.gates.length := by
      by_contra! he
      exact hd ((val_beyond C x he).trans (val_beyond C y he).symm)
    obtain ⟨p, hp, rfl⟩ : ∃ p, p < C.gates.length ∧ j = n+p := ⟨j-n, by omega, by omega⟩
    let g := C.gates[p]
    have hg : C.gates[p]? = some g := List.getElem?_eq_some_iff.2 ⟨hp, rfl⟩
    have hdiff : ∃ i ∈ g.inputs, i < n+p ∧ val C x i ≠ val C y i := by
      by_contra! hn
      apply hd
      rw [val_gate C x hg, val_gate C y hg]
      apply congrArg _
      apply List.map_congr_left
      intro i hi
      by_cases hj : i < n+p
      · simp [operand, hj, hn i hi hj]
      · simp [operand, hj]
    obtain ⟨a, ha, hlt, ha'⟩ := hdiff
    have hs : Next n C a (n+p) := ⟨hlt,p,g,hg,rfl,ha⟩
    obtain ⟨i, hi, hpath⟩ := ih a hlt (live_before hs hj) ha'
    exact ⟨i, hi, hpath.tail ⟨ha',hs,hj⟩⟩

end WireValues

section Monotonicity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Relation

variable {n : ℕ} {C : Circuit}

theorem acts_mono (hC : Monotone2 C) {x y : Fin n → Bool}
    (hxy : ∀ i, x i = true → y i = true) :
    ∀ j, val C x j = true → val C y j = true := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hin : j < n
    · let i : Fin n := ⟨j, hin⟩
      simpa only [← val_input C x i, ← val_input C y i] using hxy i (by
        simpa only [← val_input C x i] using hj)
    by_cases hgt : n + C.gates.length ≤ j
    · rw [val_beyond C x hgt] at hj
      contradiction
    obtain ⟨p, hp, rfl⟩ : ∃ p, p < C.gates.length ∧ j = n+p := ⟨j-n, by omega, by omega⟩
    let g := C.gates[p]
    have hg : C.gates[p]? = some g := List.getElem?_eq_some_iff.2 ⟨hp, rfl⟩
    have hgate := (hC g (List.mem_of_getElem? hg)).1
    have hm (a : ℕ) : operand C x (n+p) a = true → operand C y (n+p) a = true := by
      by_cases ha : a < n+p
      · simp only [operand, ite_eq_left ha]
        exact ih a ha
      · simp [operand, ha]
    rw [val_gate C x hg] at hj
    rw [val_gate C y hg]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgate
    rcases hgate with h | h
    · simp only [h, GateOp.eval, List.all_map, Function.comp_apply, id, List.all_eq_true] at hj ⊢
      exact fun a ha => hm a (hj a ha)
    · simp only [h, GateOp.eval, List.any_map, Function.comp_apply, id, List.any_eq_true] at hj ⊢
      obtain ⟨a, ha, he⟩ := hj
      exact ⟨a, ha, hm a he⟩

def point (s : Finset (Fin n)) (i : Fin n) : Bool := decide (i ∈ s)

theorem point_mono {s t : Finset (Fin n)} (h : s ⊆ t) :
    ∀ i, point s i = true → point t i = true := by
  intro i hi
  simpa only [point, decide_eq_true_eq] using h (by simpa only [point, decide_eq_true_eq] using hi)

theorem point_insert {s : Finset (Fin n)} {v u : Fin n} (h : u ≠ v) :
    point (insert v s) u = point s u := by simp [point, h]

def Carries (C : Circuit) (v : Fin n) (a : ℕ) : Prop :=
  val C (point {v}) a ≠ val C (point (∅ : Finset (Fin n))) a

theorem carries_iff (hC : Monotone2 C) {v : Fin n} {a : ℕ} :
    Carries C v a ↔
      val C (point {v}) a = true ∧ val C (point (∅ : Finset (Fin n))) a = false := by
  have hm := acts_mono hC (point_mono (Finset.empty_subset {v})) a
  unfold Carries
  cases ha : val C (point {v}) a <;>
    cases hb : val C (point (∅ : Finset (Fin n))) a <;> simp_all

theorem singleton_path {v : Fin n} {a : ℕ} (ha : Live n C a) (hd : Carries C v a) :
    Trace n C (Carries C v) v.val a := by
  obtain ⟨i, hi, hpath⟩ := difference C (point {v}) (point ∅) a ha hd
  have e : i = v := by
    by_contra h
    exact hi (by simp [point, h])
  exact e ▸ hpath

theorem influence {v : Fin n} {P : ℕ → Prop} {b j : ℕ} {x y : Fin n → Bool}
    (path : Trace n C P v.val b)
    (unique : ∀ a k k', a < b → P a → LNext n C a k → LNext n C a k' → k = k')
    (agrees : ∀ i, i ≠ v → x i = y i) (hj : Live n C j) (hd : val C x j ≠ val C y j) :
    (j < b ∧ P j) ∨ (b ≤ j ∧ val C x b ≠ val C y b) := by
  obtain ⟨i, hi, trace⟩ := difference C x y j hj hd
  have e : i = v := by
    by_contra h
    exact hi (agrees i h)
  subst i
  rcases align path unique j trace with ha | hb
  · exact Or.inl ha
  · exact Or.inr ⟨trace_le hb, trace_start hb hd⟩

noncomputable def readers (n : ℕ) (C : Circuit) (a : ℕ) : Finset ℕ :=
  open Classical in (Finset.range (n+C.gates.length)).filter (fun b => LNext n C a b)

theorem next_in_range {a b : ℕ} (h : Next n C a b) : b < n+C.gates.length := by
  obtain ⟨_,p,g,hg,rfl,_⟩ := h
  exact Nat.add_lt_add_left (List.getElem?_eq_some_iff.1 hg).1 n

theorem mem_readers {a b : ℕ} : b ∈ readers n C a ↔ LNext n C a b := by
  classical
  unfold readers
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨next_in_range h.1, h⟩⟩

def Branch (n : ℕ) (C : Circuit) (a : ℕ) : Prop := 2 ≤ (readers n C a).card

theorem nonbranch_unique {a j j' : ℕ} (h : ¬ Branch n C a)
    (hj : LNext n C a j) (hj' : LNext n C a j') : j = j' := by
  apply Finset.card_le_one_iff.1 (show (readers n C a).card ≤ 1 from by
    unfold Branch at h; omega) (mem_readers.2 hj) (mem_readers.2 hj')

def Eligible (C : Circuit) (v : Fin n) : Prop := ∃ b, Live n C b ∧ Carries C v b ∧ Branch n C b

noncomputable def firstBranch (C : Circuit) (v : Fin n) (h : Eligible C v) : ℕ := by
  classical exact Nat.find h

theorem firstBranch_spec (v : Fin n) (h : Eligible C v) :
    Live n C (firstBranch C v h) ∧ Carries C v (firstBranch C v h) ∧ Branch n C (firstBranch C v h) := by
  classical exact Nat.find_spec h

theorem firstBranch_unique (v : Fin n) (h : Eligible C v) :
    ∀ a j j', a < firstBranch C v h → Carries C v a → LNext n C a j → LNext n C a j' → j = j' := by
  classical
  intro a j j' hl hc hj hj'
  apply nonbranch_unique _ hj hj'
  intro hb
  exact (Nat.not_le_of_gt hl) (Nat.find_min' h ⟨live_before hj.1 hj.2,hc,hb⟩)

theorem no_eligible_unique {v : Fin n} (h : ¬ Eligible C v) :
    ∀ a j j', Carries C v a → LNext n C a j → LNext n C a j' → j = j' := by
  intro a j j' hc hj hj'
  exact nonbranch_unique (fun hb => h ⟨a,live_before hj.1 hj.2,hc,hb⟩) hj hj'

end Monotonicity

section EdgeTests

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Relation

variable {n : ℕ} {C : Circuit} {G : SimpleGraph (Fin n)}

def GraphEval (C : Circuit) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v w : Fin n, val C (point {v,w}) C.output = true ↔ G.Adj v w

theorem point_pair (he : GraphEval C G) (v w : Fin n) :
    val C (point {v,w}) C.output = true ↔ G.Adj v w := he v w

theorem point_pair_quiet (he : GraphEval C G) {v w : Fin n} (hn : ¬ G.Adj v w) :
    val C (point {v,w}) C.output = false := by
  rw [← Bool.not_eq_true, point_pair he]
  exact hn

theorem point_single_quiet (he : GraphEval C G) (v : Fin n) :
    val C (point {v}) C.output = false := by
  simpa using point_pair_quiet he (G.irrefl (v := v))

theorem edge_at_output (he : GraphEval C G) {v w : Fin n} (hvw : G.Adj v w) :
    n ≤ C.output ∧ C.output < n+C.gates.length := by
  have hp := (point_pair he v w).2 hvw
  constructor
  · by_contra! hl
    let i : Fin n := ⟨C.output,hl⟩
    have hv := point_single_quiet he i
    rw [show C.output = i.val from rfl,val_input] at hv
    simp [point] at hv
  · by_contra! hgt
    rw [val_beyond C _ hgt] at hp
    contradiction

theorem two_inputs {l : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b)
    (hl : l.length ≤ 2) :
    ∀ i ∈ l, i = a ∨ i = b := by
  have hsub : ({a,b} : Finset ℕ) ⊆ l.toFinset := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact List.mem_toFinset.mpr ha
    · exact List.mem_toFinset.mpr hb
  have hcard : l.toFinset.card ≤ ({a,b} : Finset ℕ).card := by
    simpa [hne] using l.toFinset_card_le.trans hl
  have hEq := Finset.eq_of_subset_of_card_le hsub hcard
  intro i hi
  have hm : i ∈ ({a,b} : Finset ℕ) := hEq.symm ▸ (List.mem_toFinset.mpr hi)
  simpa using hm

theorem carries_separate (hC : Monotone2 C) {v w : Fin n} {a : ℕ}
    (h1 : val C (point {v}) a = true) (h0 : val C (point {w}) a = false) :
    Carries C v a ∧ ¬ Carries C w a := by
  have hb : val C (point (∅ : Finset (Fin n))) a = false := by
    rw [← Bool.not_eq_true]
    intro hc
    have hh := acts_mono hC (point_mono (Finset.empty_subset {w})) a hc
    rw [h0] at hh
    contradiction
  rw [carries_iff hC,carries_iff hC]
  simp [h1,h0,hb]

theorem meeting_gate (hC : Monotone2 C) (he : GraphEval C G) {v w : Fin n}
    (hvw : G.Adj v w) :
    ∃ p g a b, C.gates[p]? = some g ∧ g.op = GateOp.and ∧ Live n C (n+p) ∧
      LNext n C a (n+p) ∧ LNext n C b (n+p) ∧
      Carries C v a ∧ ¬ Carries C w a ∧ Carries C w b ∧ ¬ Carries C v b ∧
      (∀ i ∈ g.inputs, i = a ∨ i = b) := by
  classical
  let P (i : ℕ) := Live n C i ∧ val C (point {v,w}) i = true ∧
    val C (point {v}) i = false ∧ val C (point {w}) i = false
  have hex : ∃ i, P i :=
    ⟨C.output, .refl, (point_pair he v w).2 hvw, point_single_quiet he v, point_single_quiet he w⟩
  let j := Nat.find hex
  have hj : P j := Nat.find_spec hex
  have earlier (i : ℕ) (hlt : i < j) (hl : Live n C i)
      (htrue : val C (point {v,w}) i = true) :
      val C (point {v}) i = true ∨ val C (point {w}) i = true := by
    by_contra! h
    have h' : P i := ⟨hl, htrue, by simpa using h.1, by simpa using h.2⟩
    exact (Nat.not_le_of_gt hlt) (Nat.find_min' hex h')
  have hge : n ≤ j := by
    by_contra! hh
    let i : Fin n := ⟨j,hh⟩
    obtain ⟨_,ht,hv,hw⟩ := hj
    rw [show j = i.val from rfl,val_input] at ht hv hw
    simp only [point,decide_eq_true_eq,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with h | h
    · simp [point,h] at hv
    · simp [point,h] at hw
  have hlt : j < n+C.gates.length := by
    by_contra! hh
    have ht := hj.2.1
    rw [val_beyond C _ hh] at ht
    contradiction
  let p := j-n
  have hp : p < C.gates.length := by dsimp [p]; omega
  have ep : n+p = j := by dsimp [p]; omega
  let g := C.gates[p]
  have hg : C.gates[p]? = some g := List.getElem?_eq_some_iff.2 ⟨hp,rfl⟩
  have hl := hC g (List.mem_of_getElem? hg)
  have hh : Live n C (n+p) := ep ▸ hj.1
  have hs1 : val C (point {v,w}) (n+p) = true := ep ▸ hj.2.1
  have hs2 : val C (point {v}) (n+p) = false := ep ▸ hj.2.2.1
  have hs3 : val C (point {w}) (n+p) = false := ep ▸ hj.2.2.2
  have reads (i : ℕ) (hi : i < n+p) (hm : i ∈ g.inputs) : LNext n C i (n+p) :=
    ⟨⟨hi,p,g,hg,rfl,hm⟩,hh⟩
  have hAnd : g.op = GateOp.and := by
    rcases hl.1 with h | h
    · exact h
    have hop : g.op = GateOp.or := h
    simp only [val_gate C _ hg, hop, GateOp.eval, List.any_map, Function.comp_apply, id,
      List.any_eq_true] at hs1
    obtain ⟨i,hi,ht⟩ := hs1
    have hi' : i < n+p := by
      by_contra hh'
      simp [operand,hh'] at ht
    have ht' : val C (point {v,w}) i = true := by simpa [operand,hi'] using ht
    rcases earlier i (ep ▸ hi') (live_before (reads i hi' hi).1 hh) ht' with hV | hW
    · have hs := hs2
      rw [← Bool.not_eq_true, val_gate C _ hg,hop,GateOp.eval,List.any_map,List.any_eq_true] at hs
      exact (hs ⟨i,hi,by simpa [operand,hi'] using hV⟩).elim
    · have hs := hs3
      rw [← Bool.not_eq_true, val_gate C _ hg,hop,GateOp.eval,List.any_map,List.any_eq_true] at hs
      exact (hs ⟨i,hi,by simpa [operand,hi'] using hW⟩).elim
  have hAll : ∀ i ∈ g.inputs, operand C (point {v,w}) (n+p) i = true := by
    simpa [val_gate C _ hg,hAnd,GateOp.eval,List.all_eq_true] using hs1
  have hFalse (x : Fin n → Bool) (hX : val C x (n+p) = false) :
      ∃ i ∈ g.inputs, operand C x (n+p) i = false := by
    by_contra! h
    have ht : val C x (n+p) = true := by
      rw [val_gate C _ hg,hAnd,GateOp.eval,List.all_map,List.all_eq_true]
      intro i hi
      simpa using h i hi
    rw [hX] at ht
    contradiction
  obtain ⟨a,ha,hwa⟩ := hFalse _ hs3
  obtain ⟨b,hb,hvb⟩ := hFalse _ hs2
  have before (i : ℕ) (h : i ∈ g.inputs) : i < n+p := by
    by_contra hi
    have hX := hAll i h
    simp [operand,hi] at hX
  have ha' := before a ha
  have hb' := before b hb
  rw [operand,ite_eq_left ha'] at hwa
  rw [operand,ite_eq_left hb'] at hvb
  have near (i : ℕ) (h : i ∈ g.inputs) :
      val C (point {v}) i = true ∨ val C (point {w}) i = true := by
    have hi := before i h
    apply earlier i (ep ▸ hi) (live_before (reads i hi h).1 hh)
    simpa [operand,hi] using hAll i h
  have hva := (near a ha).resolve_right (by rw [hwa]; decide)
  have hwb := (near b hb).resolve_left (by rw [hvb]; decide)
  have hne : a ≠ b := fun e => Bool.noConfusion (hva.symm.trans (e ▸ hvb))
  exact ⟨p,g,a,b,hg,hAnd,hh,reads a ha' ha,reads b hb' hb,
    (carries_separate hC hva hwa).1,(carries_separate hC hva hwa).2,
    (carries_separate hC hwb hvb).1,(carries_separate hC hwb hvb).2,
    two_inputs ha hb hne hl.2⟩

theorem covers_edge (hC : Monotone2 C) (he : GraphEval C G) {v w a₀ b₀ : Fin n}
    (hvw : G.Adj v w) (ha₀ : G.Adj v a₀) (_ha₁ : a₀ ≠ w)
    (hb₀ : G.Adj w b₀) (_hb₁ : b₀ ≠ v) (hind : a₀ = b₀ ∨ ¬ G.Adj a₀ b₀) :
    Eligible C v ∨ Eligible C w := by
  by_contra! bad
  obtain ⟨p,g,a,b,hg,hAnd,hj,ha,hb,hva,hwa,hwb,hvb,hs⟩ := meeting_gate hC he hvw
  have pathV : Trace n C (Carries C v) v.val (n+p) :=
    (singleton_path (live_before ha.1 ha.2) hva).tail ⟨hva,ha⟩
  have pathW : Trace n C (Carries C w) w.val (n+p) :=
    (singleton_path (live_before hb.1 hb.2) hwb).tail ⟨hwb,hb⟩
  have uniqueV : ∀ k j j', k < n+p → Carries C v k → LNext n C k j → LNext n C k j' → j=j' :=
    fun k j j' _ => no_eligible_unique bad.1 k j j'
  have uniqueW : ∀ k j j', k < n+p → Carries C w k → LNext n C k j → LNext n C k j' → j=j' :=
    fun k j j' _ => no_eligible_unique bad.2 k j j'
  let S : Finset (Fin n) := {a₀,b₀}
  let x := point S
  let y := point (insert v S)
  let z := point (insert w S)
  have hzero : val C x C.output = false :=
    point_pair_quiet he (hind.elim (fun e => e ▸ G.irrefl (v := a₀)) id)
  have hY : val C y C.output = true := by
    apply acts_mono hC (point_mono (s := {v,a₀}) (t := insert v S) (by simp [S])) C.output
    exact (he v a₀).2 ha₀
  have hZ : val C z C.output = true := by
    apply acts_mono hC (point_mono (s := {w,b₀}) (t := insert w S) (by simp [S])) C.output
    exact (he w b₀).2 hb₀
  have jout := next_le hj
  have hvj := influence pathV uniqueV (fun _ hi => (point_insert hi).symm) ReflTransGen.refl (show val C x C.output ≠ val C y C.output from by rw [hzero,hY]; decide)
  have hwj := influence pathW uniqueW (fun _ hi => (point_insert hi).symm) ReflTransGen.refl (show val C x C.output ≠ val C z C.output from by rw [hzero,hZ]; decide)
  have hdiffV := (hvj.resolve_left (fun h => (Nat.not_lt_of_ge jout) h.1)).2
  have hdiffW := (hwj.resolve_left (fun h => (Nat.not_lt_of_ge jout) h.1)).2
  have hX : val C x (n+p) = false := by
    rw [← Bool.not_eq_true]
    intro htrue
    exact hdiffV (htrue.trans (acts_mono hC (point_mono (Finset.subset_insert _ _)) _ htrue).symm)
  have hyj : val C y (n+p) = true := by
    rw [hX] at hdiffV
    simpa using hdiffV.symm
  have hzj : val C z (n+p) = true := by
    rw [hX] at hdiffW
    simpa using hdiffW.symm
  have hAX : val C x a = val C z a := by
    by_contra h
    rcases influence pathW uniqueW (fun _ hi => (point_insert hi).symm) (live_before ha.1 ha.2) h with h' | h'
    · exact hwa h'.2
    · exact (Nat.not_le_of_gt ha.1.1) h'.1
  have hBX : val C x b = val C y b := by
    by_contra h
    rcases influence pathV uniqueV (fun _ hi => (point_insert hi).symm) (live_before hb.1 hb.2) h with h' | h'
    · exact hvb h'.2
    · exact (Nat.not_le_of_gt hb.1.1) h'.1
  have hYall : ∀ i ∈ g.inputs, operand C y (n+p) i = true := by
    simpa [val_gate C _ hg,hAnd,GateOp.eval,List.all_eq_true] using hyj
  have hZall : ∀ i ∈ g.inputs, operand C z (n+p) i = true := by
    simpa [val_gate C _ hg,hAnd,GateOp.eval,List.all_eq_true] using hzj
  have hin (i : ℕ) : LNext n C i (n+p) → i ∈ g.inputs := by
    rintro ⟨⟨_,k,g',he',hk,hmem⟩,_⟩
    have e : k=p := by omega
    subst k
    rw [hg] at he'
    cases he'
    exact hmem
  have hxA := hZall a (hin a ha)
  have hxB := hYall b (hin b hb)
  rw [operand,ite_eq_left ha.1.1,← hAX] at hxA
  rw [operand,ite_eq_left hb.1.1,← hBX] at hxB
  have hs' : val C x (n+p) = true := by
    rw [val_gate C _ hg,hAnd,GateOp.eval,List.all_map,List.all_eq_true]
    intro i hi
    rcases hs i hi with rfl | rfl
    · simpa [Function.comp_apply,operand,ha.1.1] using hxA
    · simpa [Function.comp_apply,operand,hb.1.1] using hxB
  rw [hX] at hs'
  contradiction

end EdgeTests

section BranchCount

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Relation

variable {n : ℕ} {C : Circuit} {G : SimpleGraph (Fin n)}

theorem value_at_branch {v : Fin n} {x y : Fin n → Bool} (hv : Eligible C v)
    (agrees : ∀ i, i ≠ v → x i = y i)
    (hb : val C x (firstBranch C v hv) = val C y (firstBranch C v hv)) :
    val C x C.output = val C y C.output := by
  by_contra h
  have spec := firstBranch_spec v hv
  have path := singleton_path spec.1 spec.2.1
  rcases influence path (firstBranch_unique v hv) agrees ReflTransGen.refl h with bad | bad
  · exact (Nat.not_lt_of_ge (next_le spec.1)) bad.1
  · exact bad.2 hb

theorem branch_injective (hC : Monotone2 C) (he : GraphEval C G)
    (htwins : ∀ v w : Fin n, v ≠ w → ¬ G.Adj v w → 2 ≤ (G.neighborSet v).ncard →
      2 ≤ (G.neighborSet w).ncard → ∃ u : Fin n, ¬ (G.Adj v u ↔ G.Adj w u))
    {v w : Fin n} (hv : Eligible C v) (hw : Eligible C w)
    (hdv : 2 ≤ (G.neighborSet v).ncard) (hdw : 2 ≤ (G.neighborSet w).ncard)
    (h : firstBranch C v hv = firstBranch C w hw) : v = w := by
  classical
  by_contra hne
  let b := firstBranch C v hv
  have hw_b : firstBranch C w hw = b := h.symm
  have hvtrue : val C (point {v}) b = true :=
    (carries_iff hC).1 (firstBranch_spec v hv).2.1 |>.1
  have hwtrue : val C (point {w}) b = true := by
    rw [← hw_b]
    exact (carries_iff hC).1 (firstBranch_spec w hw).2.1 |>.1
  by_cases hadj : G.Adj v w
  · have hbig : val C (point (insert w ({v} : Finset (Fin n)))) b = true :=
      acts_mono hC (point_mono (Finset.subset_insert _ _)) b hvtrue
    have eq := value_at_branch hw
      (x := point {v}) (y := point (insert w ({v} : Finset (Fin n))))
      (fun _ hi => (point_insert hi).symm) (by rw [hw_b,hvtrue,hbig])
    have hy : val C (point (insert w ({v} : Finset (Fin n)))) C.output = true :=
      (point_pair he w v).2 (G.adj_symm hadj)
    rw [point_single_quiet he v,hy] at eq
    contradiction
  obtain ⟨u,hu⟩ := htwins v w hne hadj hdv hdw
  have hx : val C (point {v,u}) b = true := acts_mono hC
    (point_mono (by simp)) b hvtrue
  have hy : val C (point {w,u}) b = true := acts_mono hC
    (point_mono (by simp)) b hwtrue
  have hxyz : val C (point (insert w ({v,u} : Finset (Fin n)))) b = true :=
    acts_mono hC (point_mono (Finset.subset_insert _ _)) b hx
  have hEq : (insert w ({v,u} : Finset (Fin n))) = insert v {w,u} :=
    Finset.insert_comm _ _ _
  have e1 := value_at_branch hw
    (x := point {v,u}) (y := point (insert w ({v,u} : Finset (Fin n))))
    (fun _ hi => (point_insert hi).symm) (by rw [hw_b,hx,hxyz])
  have e2 := value_at_branch hv
    (x := point {w,u}) (y := point (insert v ({w,u} : Finset (Fin n))))
    (fun _ hi => (point_insert hi).symm) (by rw [← hEq]; exact hy.trans hxyz.symm)
  have e : val C (point {v,u}) C.output = val C (point {w,u}) C.output :=
    e1.trans (by rw [hEq,e2])
  apply hu
  rw [← point_pair he v u, ← point_pair he w u, e]

noncomputable def living (n : ℕ) (C : Circuit) : Finset ℕ :=
  open Classical in (Finset.range (n+C.gates.length)).filter (Live n C)

theorem mem_living {w : ℕ} : w ∈ living n C ↔ w < n+C.gates.length ∧ Live n C w := by
  classical
  simp [living]

theorem input_live (he : GraphEval C G) {v u : Fin n} (hvu : G.Adj v u) :
    Live n C v.val := by
  have hx : val C (point {u}) C.output = false := point_single_quiet he u
  have hy : val C (point {v,u}) C.output = true := (point_pair he v u).2 hvu
  obtain ⟨i,hi,trace⟩ := difference C (point {u}) (point {v,u}) C.output ReflTransGen.refl
    (by rw [hx,hy]; decide)
  have ei : i=v := by
    by_contra h
    exact hi ((point_insert h).symm)
  subst i
  rcases trace.cases_head with h | ⟨b,hb,_⟩
  · rw [h]
    exact .refl
  · exact live_before hb.2.1 hb.2.2

theorem live_readers_nonempty {a : ℕ} (ha : Live n C a) (hneq : a ≠ C.output) :
    (readers n C a).Nonempty := by
  rcases ha.cases_head with h | ⟨b,hb,hpath⟩
  · exact (hneq h).elim
  · exact ⟨b,mem_readers.2 ⟨hb,hpath⟩⟩

theorem readers_filter (a : ℕ) :
    open Classical in readers n C a = (living n C).filter (fun b => LNext n C a b) := by
  classical
  ext b
  simp only [mem_readers,Finset.mem_filter,mem_living]
  exact ⟨fun h => ⟨⟨next_in_range h.1,h.2⟩,h⟩, And.right⟩

theorem incoming_bound {j : ℕ} (hC : Monotone2 C) (hj : j ∈ living n C) :
    open Classical in ((living n C).filter fun i => LNext n C i j).card ≤ if j<n then 0 else 2 := by
  classical
  by_cases hi : j < n
  · rw [ite_eq_left hi]
    apply Nat.le_of_eq
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.2
    intro i hm
    obtain ⟨_,⟨_,p,g,hg,hp,_⟩,_⟩ := Finset.mem_filter.mp hm
    omega
  rw [ite_eq_right hi]
  have hj' := (mem_living.1 hj).1
  let p := j-n
  have hp : p < C.gates.length := by dsimp [p]; omega
  have he : j=n+p := by dsimp [p]; omega
  let g := C.gates[p]
  have hg : C.gates[p]? = some g := List.getElem?_eq_some_iff.2 ⟨hp,rfl⟩
  have hsub : ((living n C).filter fun i => LNext n C i j) ⊆ g.inputs.toFinset := by
    intro a ha
    obtain ⟨_,⟨_,q,g',hg',hq,hm⟩,_⟩ := Finset.mem_filter.1 ha
    have ep : p=q := by omega
    subst q
    rw [hg] at hg'
    cases hg'
    exact List.mem_toFinset.2 hm
  exact (Finset.card_le_card hsub).trans (g.inputs.toFinset_card_le.trans
    (hC g (List.mem_of_getElem? hg)).2)

theorem branch_budget (hC : Monotone2 C) (he : GraphEval C G)
    (hdegree : ∀ v : Fin n, ∃ u, G.Adj v u) (ho : C.output ∈ living n C) :
    open Classical in n + ((living n C).filter (Branch n C)).card ≤ C.size + 1 := by
  classical
  let W := living n C
  let S := W.filter (fun a => ¬ a < n)
  let B := W.filter (Branch n C)
  let R := W.erase C.output
  have hSub : Finset.range n ⊆ W := by
    intro a ha
    have hi := Finset.mem_range.1 ha
    let v : Fin n := ⟨a,hi⟩
    obtain ⟨u,hu⟩ := hdegree v
    exact mem_living.2 ⟨by omega,input_live he hu⟩
  have hW : W.card = n + S.card := by
    have h := Finset.card_sdiff_add_card_eq_card hSub
    have e : W \ Finset.range n = S := by ext a; simp [S]
    rw [e,Finset.card_range] at h
    omega
  have hR : R.card + 1 = W.card := by
    dsimp [R]
    have h := Finset.card_erase_add_one ho
    exact h
  have hS : S.card ≤ C.gates.length := by
    rw [show C.gates.length = (Finset.range C.gates.length).card by simp]
    apply Finset.card_le_card_of_injOn (fun a => a-n)
    · intro a ha
      have h : a < n+C.gates.length := (mem_living.1 (Finset.mem_filter.1 ha).1).1
      have h0 : n ≤ a := Nat.le_of_not_gt (Finset.mem_filter.1 ha).2
      apply Finset.mem_range.2
      change a-n < C.gates.length
      omega
    · intro a ha b hb hab
      have h1 : n ≤ a := Nat.le_of_not_gt (Finset.mem_filter.1 ha).2
      have h2 : n ≤ b := Nat.le_of_not_gt (Finset.mem_filter.1 hb).2
      change a-n=b-n at hab
      omega
  have hoNone : ¬ Branch n C C.output := by
    intro h
    have hgt : 0 < (readers n C C.output).card := by unfold Branch at h; omega
    obtain ⟨b,hb⟩ := Finset.card_pos.1 hgt
    have hs := mem_readers.1 hb
    exact (Nat.not_lt_of_ge (next_le hs.2)) hs.1.1
  have hlow : R.card+B.card ≤ ∑ a ∈ W, (readers n C a).card := by
    have eR : (∑ a ∈ W, (if a=C.output then 0 else 1 : ℕ)) = R.card := by
      calc
        _ = ∑ a ∈ W, (if a≠C.output then 1 else 0 : ℕ) := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases h : a=C.output <;> simp [h]
        _ = R.card := by rw [← Finset.sum_filter]; simp [R,Finset.filter_ne']
    have eB : (∑ a ∈ W, (if Branch n C a then 1 else 0 : ℕ)) = B.card := by
      rw [← Finset.sum_filter]
      simp [B]
    rw [← eR,← eB,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a ha
    have hl := (mem_living.1 ha).2
    by_cases heq : a=C.output
    · subst a
      simp [hoNone]
    · by_cases hb : Branch n C a
      · have hb' : 2 ≤ (readers n C a).card := hb
        simpa [heq,hb] using hb'
      · simpa [heq,hb] using Nat.succ_le_of_lt (Finset.card_pos.2 (live_readers_nonempty hl heq))
  have hcomm :
      (∑ a ∈ W, (readers n C a).card) =
        ∑ j ∈ W, (W.filter fun a => LNext n C a j).card := by
    simp_rw [readers_filter,Finset.card_eq_sum_ones,Finset.sum_filter]
    exact Finset.sum_comm
  have hupp : (∑ j ∈ W, (W.filter fun a => LNext n C a j).card) ≤ 2*S.card := by
    have H : (∑ j ∈ W, (W.filter fun a => LNext n C a j).card) ≤
        ∑ j ∈ W, (if j<n then 0 else 2 : ℕ) :=
      Finset.sum_le_sum fun j hj => incoming_bound hC hj
    have e : (∑ j ∈ W, (if j<n then 0 else 2 : ℕ)) = 2*S.card := by
      simp [S,Finset.sum_ite, Nat.mul_comm]
    exact H.trans_eq e
  rw [hcomm] at hlow
  change n+B.card ≤ C.gates.length+1
  omega

end BranchCount

section CircuitBound

theorem step614 :
    ∀ (n t : ℕ) (G : SimpleGraph (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit), (∀ v : Fin n, ∃ w : Fin n, G.Adj v w) → (∀ v w : Fin n, v ≠ w → ¬ G.Adj v w → 2 ≤ (G.neighborSet v).ncard → 2 ≤ (G.neighborSet w).ncard → ∃ u : Fin n, ¬ (G.Adj v u ↔ G.Adj w u)) → (∀ v w : Fin n, G.Adj v w → 2 ≤ (G.neighborSet v).ncard → 2 ≤ (G.neighborSet w).ncard → ∃ a b : Fin n, G.Adj v a ∧ a ≠ w ∧ G.Adj w b ∧ b ≠ v ∧ (a = b ∨ ¬ G.Adj a b)) → (∀ S : Finset (Fin n), (∀ u v : Fin n, G.Adj u v → 2 ≤ (G.neighborSet u).ncard → 2 ≤ (G.neighborSet v).ncard → u ∈ S ∨ v ∈ S) → t ≤ S.card) → PEqualNP.MetaComplexity.Monotone2 C → GraphEval C G → n + t ≤ C.size + 1 := by
  open PEqualNP.Outside.L_meta_4510_aux in
  classical
  intro n t G C hdegree htwins hadj ht hC he
  by_cases hn : n=0
  · subst n
    have ht0 := ht ∅ (fun u => Fin.elim0 u)
    simp at ht0
    omega
  have hE : GraphEval C G := he
  let v : Fin n := ⟨0, by omega⟩
  obtain ⟨w, hve⟩ := hdegree v
  have ho := (edge_at_output hE hve).2
  have ho' : C.output ∈ living n C := mem_living.2 ⟨ho, Relation.ReflTransGen.refl⟩
  let S : Finset (Fin n) := Finset.univ.filter fun v =>
    2 ≤ (G.neighborSet v).ncard ∧ Eligible C v
  have hS (u : Fin n) : u ∈ S ↔ 2 ≤ (G.neighborSet u).ncard ∧ Eligible C u := by
    simp [S]
  have htc : t ≤ S.card := by
    apply ht S
    intro a b hab hda hdb
    obtain ⟨u,v,hu,hu',hv,hv',hind⟩ := hadj a b hab hda hdb
    rcases covers_edge hC hE hab hu hu' hv hv' hind with ha | hb
    · exact Or.inl ((hS a).2 ⟨hda,ha⟩)
    · exact Or.inr ((hS b).2 ⟨hdb,hb⟩)
  let B := (living n C).filter (Branch n C)
  let f (u : Fin n) := if h : Eligible C u then firstBranch C u h else 0
  have hf (u : Fin n) (hu : Eligible C u) : f u = firstBranch C u hu := by simp [f,hu]
  have hcap : S.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn f
    · intro u hu
      obtain ⟨_,hs⟩ := (hS u).1 hu
      have hb := firstBranch_spec u hs
      have hlt := (next_le hb.1).trans_lt ho
      show f u ∈ B
      rw [hf u hs]
      exact Finset.mem_filter.2 ⟨mem_living.2 ⟨hlt,hb.1⟩,hb.2.2⟩
    · intro u hu v hv huv
      obtain ⟨hdu,hsu⟩ := (hS u).1 hu
      obtain ⟨hdv,hsv⟩ := (hS v).1 hv
      rw [hf u hsu,hf v hsv] at huv
      exact branch_injective hC hE htwins hsu hsv hdu hdv huv
  have hbudget := branch_budget hC hE hdegree ho'
  exact (Nat.add_le_add_left (htc.trans hcap) n).trans hbudget

end CircuitBound

section MinimumDegree
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {n t : ℕ} {G : SimpleGraph (Fin n)} {C : Circuit}
def NoSq (G : SimpleGraph (Fin n)) := ∀ a b c d : Fin n, a≠c → b≠d →
  ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)
theorem other_neighbor {x y : Fin n} (deg : 2 ≤ (G.neighborSet x).ncard) :
    ∃ a, G.Adj x a ∧ a ≠ y := by
  obtain ⟨a,b,ha,hb,ab⟩ := (Set.one_lt_ncard_iff (s := G.neighborSet x)).mp deg
  by_cases ay : a=y
  · exact ⟨b,hb,ay ▸ ab.symm⟩
  · exact ⟨a,ha,ay⟩

theorem min_two_bound (ns : NoSq G) (deg : ∀ x, 2 ≤ (G.neighborSet x).ncard)
    (minimal : ∀ S : Finset (Fin n), CoverPromise.IsVertexCover G S → t ≤ S.card)
    (mono : Monotone2 C) (works : GraphEval C G) : n + t ≤ C.size+1 := by
  apply step614 n t G C _ _ _ _ mono works
  · intro v
    obtain ⟨a,ha,_⟩ := other_neighbor (y := v) (deg v)
    exact ⟨a,ha⟩
  · intro v w vw _ dv _
    by_contra! twin
    obtain ⟨a,b,ha,hb,ab⟩ := (Set.one_lt_ncard_iff (s := G.neighborSet v)).mp dv
    exact ns v a w b vw ab ⟨ha,((twin a).mp ha).symm,(twin b).mp hb,hb.symm⟩
  · intro v w e dv dw
    obtain ⟨a,ha,aw⟩ := other_neighbor (y := w) dv
    obtain ⟨b,hb,bv⟩ := other_neighbor (y := v) dw
    exact ⟨a,b,ha,aw,hb,bv,Or.inr (fun ab => ns v a b w bv.symm aw ⟨ha,ab,hb.symm,e.symm⟩)⟩
  · exact fun S cv => minimal S (fun u v e => cv u v e (deg u) (deg v))

end MinimumDegree

section PlaneGeometry
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GenericRejection

theorem lines_through (q N : ℕ) (I : Fin N → Fin N → Prop) [DecidableRel I] (hq : 0 < q)
    (hN : N = q ^ 2 + q + 1)
    (hl : ∀ l : Fin N, (Finset.univ.filter (fun p => I p l)).card = q + 1)
    (hu : ∀ pa pb : Fin N, pa ≠ pb → ∃! lb : Fin N, I pa lb ∧ I pb lb) (p : Fin N) :
    (Finset.univ.filter (fun l => I p l)).card = q + 1 := by
  have : Nonempty (Fin N) := ⟨p⟩
  choose! f hf using fun (p' : Fin N) (h : p' ≠ p) => (hu p' p h).exists
  have hfu : ∀ p' l, p' ≠ p → I p' l → I p l → f p' = l := by
    intro p' l h h1 h2
    exact (hu p' p h).unique (hf p' h) ⟨h1, h2⟩
  have hcount := Finset.card_eq_sum_card_fiberwise (s := Finset.univ.erase p)
    (t := Finset.univ.filter (fun l => I p l)) (f := f) (fun p' hp' => by
      have hne := Finset.ne_of_mem_erase hp'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf p' hne).2⟩)
  have hfib : ∀ l ∈ Finset.univ.filter (fun l => I p l),
      ((Finset.univ.erase p).filter (fun p' => f p' = l)).card = q := by
    intro l hl'
    have hpl : I p l := (Finset.mem_filter.mp hl').2
    have e : (Finset.univ.erase p).filter (fun p' => f p' = l)
        = (Finset.univ.filter (fun p' => I p' l)).erase p := by
      ext p'
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · rintro ⟨hne, hfl⟩
        exact ⟨hne, hfl ▸ (hf p' hne).1⟩
      · rintro ⟨hne, hI⟩
        exact ⟨hne, hfu p' l hne hI hpl⟩
    rw [e, Finset.card_erase_of_mem (show p ∈ Finset.univ.filter (fun p' => I p' l) from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpl⟩), hl l]
    rfl
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcount
  subst hN
  have h2 : q ^ 2 + q + 1 - 1 = (q + 1) * q := by
    rw [Nat.add_sub_cancel]
    ring
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (hcount.symm.trans h2)

theorem cardL {N : ℕ} (I : Fin N → Fin N → Prop) [DecidableRel I] (A B : Finset (Fin N)) :
    ((A ×ˢ B).filter (fun pw : Fin N × Fin N => I pw.1 pw.2)).card
      = ∑ p ∈ A, (B.filter (fun w => I p w)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.card_filter]

theorem cardR {N : ℕ} (I : Fin N → Fin N → Prop) [DecidableRel I] (A B : Finset (Fin N)) :
    ((A ×ˢ B).filter (fun pw : Fin N × Fin N => I pw.1 pw.2)).card
      = ∑ w ∈ B, (A.filter (fun p => I p w)).card := by
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.card_filter]

theorem cover {N : ℕ} (q : ℕ) (I : Fin N → Fin N → Prop) [DecidableRel I]
    (hl : ∀ l : Fin N, (Finset.univ.filter (fun p => I p l)).card = q + 1)
    (hpt : ∀ p : Fin N, (Finset.univ.filter (fun l => I p l)).card = q + 1)
    (A B : Finset (Fin N)) (hc : ∀ p w : Fin N, I p w → p ∈ A ∨ w ∈ B) :
    N ≤ A.card + B.card := by
  have hE : (((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
      (fun pw : Fin N × Fin N => I pw.1 pw.2)).card = N * (q + 1) := by
    rw [cardR, Finset.sum_congr rfl (fun w _ => hl w), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hA : ((A ×ˢ (Finset.univ : Finset (Fin N))).filter
      (fun pw : Fin N × Fin N => I pw.1 pw.2)).card = A.card * (q + 1) := by
    rw [cardL, Finset.sum_congr rfl (fun p _ => hpt p), Finset.sum_const, smul_eq_mul]
  have hB : (((Finset.univ : Finset (Fin N)) ×ˢ B).filter
      (fun pw : Fin N × Fin N => I pw.1 pw.2)).card = B.card * (q + 1) := by
    rw [cardR, Finset.sum_congr rfl (fun w _ => hl w), Finset.sum_const, smul_eq_mul]
  have hsub : ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
      (fun pw : Fin N × Fin N => I pw.1 pw.2)
      ⊆ ((A ×ˢ (Finset.univ : Finset (Fin N))).filter (fun pw : Fin N × Fin N => I pw.1 pw.2))
        ∪ (((Finset.univ : Finset (Fin N)) ×ˢ B).filter (fun pw : Fin N × Fin N => I pw.1 pw.2)) := by
    rintro ⟨p, w⟩ h
    have hI : I p w := (Finset.mem_filter.mp h).2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
      Finset.mem_product]
    rcases hc p w hI with h1 | h1
    · exact Or.inl ⟨⟨h1, Finset.mem_univ _⟩, hI⟩
    · exact Or.inr ⟨⟨Finset.mem_univ _, h1⟩, hI⟩
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [hE, hA, hB, ← Nat.add_mul] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.succ_pos q)

variable {N : ℕ}

abbrev L (p : Fin N) := Fin.castAdd N p
abbrev R (l : Fin N) := Fin.natAdd N l

def incident (S : Fin N → Finset (Fin N)) : Fin N ⊕ Fin N → Fin N ⊕ Fin N → Prop
  | .inl p, .inr l => p ∈ S l
  | .inr l, .inl p => p ∈ S l
  | _, _ => False

def plane (S : Fin N → Finset (Fin N)) : SimpleGraph (Fin (N+N)) where
  Adj v w := incident S (finSumFinEquiv.symm v) (finSumFinEquiv.symm w)
  symm := ⟨fun v w => by cases finSumFinEquiv.symm v <;> cases finSumFinEquiv.symm w <;> exact id⟩
  loopless := ⟨fun v => by cases finSumFinEquiv.symm v <;> exact id⟩

@[local simp] theorem planeLL (S : Fin N → Finset (Fin N)) (v w : Fin N) :
    ¬ (plane S).Adj (L v) (L w) := by simp only [plane,L,finSumFinEquiv_symm_apply_castAdd,incident,not_false_eq_true]
@[local simp] theorem planeRR (S : Fin N → Finset (Fin N)) (v w : Fin N) :
    ¬ (plane S).Adj (R v) (R w) := by simp only [plane,R,finSumFinEquiv_symm_apply_natAdd,incident,not_false_eq_true]
@[local simp] theorem planeLR (S : Fin N → Finset (Fin N)) (v w : Fin N) :
    (plane S).Adj (L v) (R w) ↔ v ∈ S w := by simp only [plane,L,R,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,incident]
@[local simp] theorem planeRL (S : Fin N → Finset (Fin N)) (v w : Fin N) :
    (plane S).Adj (R w) (L v) ↔ v ∈ S w := by simp only [plane,L,R,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,incident]

theorem squareFree (S : Fin N → Finset (Fin N))
    (hu : ∀ p r : Fin N, p ≠ r → ∃! l, p ∈ S l ∧ r ∈ S l) : NoSq (plane S) := by
  intro a b c d
  induction a using Fin.addCases with | left a | right a =>
    induction b using Fin.addCases with | left b | right b =>
      induction c using Fin.addCases with | left c | right c =>
        induction d using Fin.addCases with | left d | right d =>
          simp only [planeLL, planeRR, planeLR, planeRL, false_and, and_false, not_false_eq_true,
            implies_true] <;>
            first
            | exact fun ac bd ⟨h1,h2,h3,h4⟩ => bd (congrArg R ((hu a c (fun e => ac (congrArg L e))).unique ⟨h1,h2⟩ ⟨h4,h3⟩))
            | exact fun ac bd ⟨h1,h2,h3,h4⟩ => ac (congrArg R ((hu b d (fun e => bd (congrArg L e))).unique ⟨h1,h4⟩ ⟨h2,h3⟩))

def splitSet (T : Finset (Fin (N+N))) : Finset (Fin N ⊕ Fin N) :=
  T.map finSumFinEquiv.symm.toEmbedding

@[local simp] theorem left_mem (T : Finset (Fin (N+N))) (p : Fin N) :
    p ∈ (splitSet T).toLeft ↔ L p ∈ T := by
  simp [splitSet, Finset.mem_map_equiv, L]
@[local simp] theorem right_mem (T : Finset (Fin (N+N))) (l : Fin N) :
    l ∈ (splitSet T).toRight ↔ R l ∈ T := by
  simp [splitSet, Finset.mem_map_equiv, R]
theorem split_card (T : Finset (Fin (N+N))) :
    (splitSet T).toLeft.card + (splitSet T).toRight.card = T.card := by
  rw [Finset.card_toLeft_add_card_toRight, splitSet, Finset.card_map]

theorem input_split (T : Finset (Fin (N+N))) :
    List.ofFn (point T) = incidenceInput (splitSet T).toLeft (splitSet T).toRight := by
  rw [incidenceInput, ← List.ofFn_fin_append]
  congr 1
  funext i
  induction i using Fin.addCases <;> simp only [Fin.append, Fin.addCases_left, Fin.addCases_right, point, left_mem, right_mem, L, R]

theorem two_neighbors (S : Fin N → Finset (Fin N)) {q : ℕ} (hq : 0 < q)
    (hl : ∀ l, (S l).card = q+1)
    (hp : ∀ p, (Finset.univ.filter (fun l => p ∈ S l)).card = q+1) :
    ∀ v, 2 ≤ ((plane S).neighborSet v).ncard := by
  intro v
  induction v using Fin.addCases with
  | left p =>
    obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1 <
      (Finset.univ.filter (fun l => p ∈ S l)).card by rw [hp]; omega)
    apply (Set.one_lt_ncard_iff (s := _)).mpr
    exact ⟨R a, R b, (planeLR _ _ _).2 (Finset.mem_filter.mp ha).2,
      (planeLR _ _ _).2 (Finset.mem_filter.mp hb).2, fun e => ab ((Fin.natAdd_injective _ _) e)⟩
  | right l =>
    obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1 < (S l).card by rw [hl]; omega)
    apply (Set.one_lt_ncard_iff (s := _)).mpr
    exact ⟨L a, L b, (planeRL _ _ _).2 ha, (planeRL _ _ _).2 hb,
      fun e => ab ((Fin.castAdd_injective _ _) e)⟩

end PlaneGeometry

section PlaneInputs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GenericRejection
variable {N : ℕ}

@[local simp] theorem side_ne (p l : Fin N) : L p ≠ R l := by
  intro e
  have h := congrArg finSumFinEquiv.symm e
  simp only [L,R,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd, reduceCtorEq] at h

theorem incident_input (p l : Fin N) :
    List.ofFn (point {L p, R l}) = incidenceInput {p} {l} := by
  rw [input_split]
  congr 1
  · ext a
    simp only [left_mem, Finset.mem_insert, Finset.mem_singleton, side_ne, or_false, L, Fin.castAdd_inj]
  · ext a
    simp only [right_mem, Finset.mem_insert, Finset.mem_singleton, Ne.symm (side_ne p a), false_or, R, Fin.natAdd_inj]

theorem pair_test (S : Fin N → Finset (Fin N)) (C : Circuit)
    (right : RightOnIncidentPairs S C)
    (reject : ∀ X Y : Finset (Fin N), X.card + Y.card ≤ 3 →
      IsFalseInput S X Y → C.eval (incidenceInput X Y) = false) : GraphEval C (plane S) := by
  intro v w
  constructor
  · intro positive
    by_contra no
    let T : Finset (Fin (N+N)) := {v,w}
    have small : T.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have quiet : IsFalseInput S (splitSet T).toLeft (splitSet T).toRight := by
      intro l hl
      apply Finset.disjoint_left.mpr
      intro p hp hin
      have ep := (left_mem _ _).mp hin
      have el := (right_mem _ _).mp hl
      have edge := (planeLR S p l).mpr hp
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ep el
      rcases ep with hv | hw <;> rcases el with hv' | hw'
      · rw [hv,hv'] at edge
        exact (plane S).irrefl edge
      · exact no (hv ▸ hw' ▸ edge)
      · exact no ((plane S).adj_symm (hw ▸ hv' ▸ edge))
      · rw [hw,hw'] at edge
        exact (plane S).irrefl edge
    change C.eval (List.ofFn (point T)) = true at positive
    rw [input_split, reject _ _ (by rw [split_card]; omega) quiet] at positive
    contradiction
  · intro e
    change C.eval (List.ofFn (point {v,w})) = true
    induction v using Fin.addCases with | left v | right v =>
      induction w using Fin.addCases with | left w | right w =>
        first
        | exact ((planeLL S _ _) e).elim
        | exact ((planeRR S _ _) e).elim
        | rw [incident_input]; exact right w v ((planeLR S _ _).mp e)
        | rw [Finset.pair_comm, incident_input]; exact right v w ((planeRL S _ _).mp e)

end PlaneInputs

end PEqualNP.Outside.L_meta_4510_aux

open PEqualNP.Outside.L_meta_4510_aux in
theorem PEqualNP.Outside.L_meta_4510 : ∀ (x1 x2 : ℕ) (x3 : Fin x2 → Finset (Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit), (0 : ℕ) < x1 → x2 = x1 ^ (2 : ℕ) + x1 + (1 : ℕ) → (∀ (x7 : Fin x2), (x3 x7).card = x1 + (1 : ℕ)) → (∀ (x8 x9 : Fin x2), x8 ≠ x9 → ∃! x11 : Fin x2, x8 ∈ x3 x11 ∧ x9 ∈ x3 x11) → PEqualNP.TopForm.IsAO2 (x2 + x2) x4 → x2 + x2 ≤ x4.output → x4.output < x2 + x2 + x4.size → (∃ (x12 : PEqualNP.CircuitLowerBounds.Gate), x4.gates[x4.output - (x2 + x2)]? = Option.some x12 ∧ x12.op = PEqualNP.CircuitLowerBounds.GateOp.and) → PEqualNP.GenericRejection.RightOnIncidentPairs x3 x4 → (∀ (x14 x15 : Finset (Fin x2)), x14.card + x15.card ≤ (3 : ℕ) → PEqualNP.GenericRejection.IsFalseInput x3 x14 x15 → x4.eval (PEqualNP.GenericRejection.incidenceInput x14 x15) = Bool.false) → x2 + x2 + x2 ≤ x4.size + (1 : ℕ) := by
  intro q N S C hq hN lines uniqueLine hC _ _ _ right reject
  let I (p l : Fin N) := p ∈ S l
  have hl (l) : (Finset.univ.filter (fun p => I p l)).card = q+1 := by
    simpa [I] using lines l
  have hp := lines_through q N I hq hN hl uniqueLine
  apply min_two_bound (G := plane S) (squareFree S uniqueLine)
    (two_neighbors S hq lines hp) _ _ (pair_test S C right reject)
  · intro T cv
    rw [← split_card T]
    apply cover q I hl hp
    intro p l h
    simpa only [left_mem, right_mem] using cv (L p) (R l) ((planeLR S p l).mpr h)
  · intro g hg
    exact ⟨hC.1 g hg, (hC.2.2 g hg).le⟩

namespace PEqualNP.Outside.L_meta_2880
open PEqualNP.CircuitLowerBounds

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (wf gs x).getD o false := rfl

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

theorem wf_keep (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) i (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wf_prefix (pre post : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length + pre.length) :
    (wf (pre ++ post) w).getD i false = (wf pre w).getD i false := by
  have : wf (pre ++ post) w = wf post (wf pre w) := by simp [wf, List.foldl_append]
  rw [this]
  exact wf_keep post _ i (by rw [wf_len]; exact hi)

theorem getD_snoc_lt (L : List Bool) (a : Bool) (w : ℕ) (h : w < L.length) :
    (L ++ [a]).getD w false = L.getD w false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (L : List Bool) (a : Bool) : (L ++ [a]).getD L.length false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_snoc_gt (L : List Bool) (a : Bool) (w : ℕ) (h : L.length < w) :
    (L ++ [a]).getD w false = false := by
  rw [List.getD_eq_default]; simp; omega

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List ℕ)
    (U V : List Bool) (h : ∀ i, U.getD i false = true → V.getD i false = true) :
    op.eval (ins.map fun i => U.getD i false) = true →
    op.eval (ins.map fun i => V.getD i false) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id]
    exact fun hall i hi => h i (hall i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id]
    exact fun ⟨i, hi, hv⟩ => ⟨i, hi, h i hv⟩

theorem ofFn_mono (n : ℕ) (x y : Fin n → Bool) (hxy : ∀ v : Fin n, x v = true → y v = true)
    (w : ℕ) : (List.ofFn x).getD w false = true → (List.ofFn y).getD w false = true := by
  by_cases hw : w < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some]
    exact hxy ⟨w, hw⟩
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp


theorem mono2 (gs : List Gate)
    (hleg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ U V : List Bool, U.length = V.length →
      (∀ i, U.getD i false = true → V.getD i false = true) →
      ∀ i, (wf gs U).getD i false = true → (wf gs V).getD i false = true := by
  induction gs with
  | nil => intro U V _ h i; exact h i
  | cons g gs ih =>
    intro U V hlen h i
    have hg := (hleg g (by simp)).1
    have := ih (fun g' hg' => hleg g' (by simp [hg']))
      (U ++ [g.op.eval (g.inputs.map fun i => U.getD i false)])
      (V ++ [g.op.eval (g.inputs.map fun i => V.getD i false)]) (by simp [hlen]) (by
        intro t
        rcases Nat.lt_trichotomy t U.length with ht | ht | ht
        · rw [getD_snoc_lt _ _ _ ht, getD_snoc_lt _ _ _ (by omega)]; exact h t
        · subst ht
          rw [getD_snoc_eq]
          have e2 := getD_snoc_eq V (g.op.eval (g.inputs.map fun i => V.getD i false))
          rw [← hlen] at e2
          rw [e2]
          exact eval_mono g.op hg g.inputs U V h
        · rw [getD_snoc_gt _ _ _ ht]; intro hf; exact absurd hf (by simp)) i
    simpa [wf] using this

theorem cmono (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) (n : ℕ)
    (x y : Fin n → Bool) (hxy : x ≤ y) :
    C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true := by
  intro h
  have h' : (wf C.gates (List.ofFn x)).getD C.output false = true := h
  exact mono2 C.gates (fun g hg => ⟨by
      rcases (hC g hg).1 with h | h
      · exact Or.inl h
      · exact Or.inr h, (hC g hg).2⟩) (List.ofFn x) (List.ofFn y) (by simp)
    (fun i => ofFn_mono n x y (fun v hv => by
      have := hxy v
      rw [Bool.le_iff_imp] at this
      exact this hv) i) C.output h'

end PEqualNP.Outside.L_meta_2880

open PEqualNP.Outside.L_meta_2880 PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_2880 : ∀ (x1 : ℕ) (x2 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x2 → ∀ (x4 : (Fin x1 → Bool) → Prop), (∀ (x5 : Fin x1 → Bool), Minimal x4 x5 → x2.eval (List.ofFn x5) = Bool.true) → (∀ (x6 : Fin x1 → Bool), Maximal (fun (x7 : Fin x1 → Bool) => ¬x4 x7) x6 → x2.eval (List.ofFn x6) = Bool.false) → ∀ (x7 : Fin x1 → Bool), x2.eval (List.ofFn x7) = Bool.true ↔ x4 x7 := by
  intro n C hC P hmin hmax x
  constructor
  · intro hx
    by_contra hP
    obtain ⟨z, hxz, hz⟩ := Finite.exists_le_maximal (p := fun x7 : Fin n → Bool => ¬ P x7) hP
    have := cmono C hC n x z hxz hx
    rw [hmax z hz] at this
    exact absurd this (by simp)
  · intro hP
    obtain ⟨y, hyx, hy⟩ := Finite.exists_le_minimal (p := P) hP
    exact cmono C hC n y x hyx (hmin y hy)

namespace Lower1874
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_4510_aux
abbrev I := Fin 13
abbrev V := Fin (13+13)
def D : Finset I := {0,1,3,9}
def pair (p l : I) (i : V) := decide (i=p.castAdd 13 ∨ i=Fin.natAdd 13 l)
def near (p l : I) := (p-l)∈D
instance (p l : I) : Decidable (near p l) := inferInstanceAs (Decidable ((p-l)∈D))
def side (i : V) := i.val<13
def name (i : V) := Fin.ofNat 13 i.val
def edge (u v : V) := if u.val<13 then decide (13≤v.val ∧ (name u-name v)∈D)
  else decide (v.val<13 ∧ (name v-name u)∈D)
def G : SimpleGraph V where
  Adj u v := edge u v=true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (edge u v=true))

def positive (p l : I) := List.ofFn (fun u : I => decide (u=p)) ++ List.ofFn (fun v : I => decide (v=l))
def negative (Q : Finset I) := List.ofFn (fun p : I => decide (p∈Q)) ++
  List.ofFn (fun l : I => decide (∀ p∈Q,p-l∉D))
def quad (Q : Finset I) := Q.card=4 ∧ ∀ l : I, (Q.filter fun p => p-l∈D).card≤2
instance (Q : Finset I) : Decidable (quad Q) := inferInstanceAs (Decidable (_ ∧ _))
def bits (Q : Finset I) : V → Bool := Fin.append (fun p : I => decide (p∈Q))
  (fun l : I => decide (∀ p∈Q,p-l∉D))
theorem packP : ∀ p l : I, List.ofFn (pair p l)=positive p l := by decide +kernel
theorem packQ (Q : Finset I) : List.ofFn (bits Q)=negative Q := List.ofFn_fin_append _ _
def extend (s : List Nat) (v : List Bool) := v ++ [s.any fun w => v.getD w false]
def header (C : Circuit) (s : List Nat) : Circuit := ⟨⟨.or,s⟩::C.gates,C.output⟩
theorem prefixed (C : Circuit) (s : List Nat) (v : List Bool) : (header C s).eval v = C.eval (extend s v) := by
  have q : GateOp.or.eval (s.map fun w => v.getD w false)=s.any (fun w=>v.getD w false) := by
    simp [GateOp.eval,List.any_map,Function.comp_def]
  change (C.gates.foldl _ (v ++ [GateOp.or.eval (s.map fun w=> v.getD w false)])).getD C.output false = _
  rw [q] <;> rfl
theorem headerLegal (C : Circuit) (s : List Nat) (hs : s.length≤2) (hm : Monotone2 C) : Monotone2 (header C s) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl|h
  · exact ⟨by simp,hs⟩
  · exact hm _ h

def quads : Array (Finset I) := #[{0,1,2,5},{0,1,2,6},{0,1,2,7},{0,1,2,11},{0,1,4,6},{0,1,4,8},{0,1,4,11},{0,1,4,12},{0,1,5,10},{0,1,5,11},{0,1,5,12},{0,1,6,7},{0,1,6,12},{0,1,7,8},{0,1,7,10},{0,1,8,10},{0,1,8,11},{0,1,10,12},{0,2,3,4},{0,2,3,6},{0,2,3,7},{0,2,3,10},{0,2,4,6},{0,2,4,9},{0,2,4,11},{0,2,5,6},{0,2,5,9},{0,2,7,10},{0,2,7,11},{0,2,9,10},{0,2,9,11},{0,3,4,8},{0,3,4,10},{0,3,4,11},{0,3,5,6},{0,3,5,8},{0,3,5,12},{0,3,6,7},{0,3,6,8},{0,3,7,11},{0,3,7,12},{0,3,11,12},{0,4,6,8},{0,4,6,9},{0,4,9,10},{0,4,9,12},{0,5,6,9},{0,5,8,9},{0,6,7,8},{0,7,8,9},{1,2,3,6},{1,2,3,7},{1,2,3,8},{1,2,3,12},{1,2,5,7},{1,2,5,9},{1,2,6,11},{1,2,8,9},{1,3,4,5},{1,3,4,7},{1,3,4,11},{1,3,5,7},{1,3,5,10},{1,3,6,7},{1,3,6,10},{1,3,8,11},{1,3,8,12},{1,3,10,11},{1,4,5,9},{1,4,6,7},{1,4,7,8},{1,5,7,9},{1,6,9,10},{2,3,4,7},{2,3,4,8},{2,3,4,9},{2,3,6,8},{2,3,9,10},{2,4,5,6},{2,4,5,8},{2,4,5,12},{2,4,6,8},{2,4,6,11},{2,4,7,8},{2,4,7,11},{2,5,6,10},{2,5,7,8},{2,6,8,10},{3,4,5,9},{3,4,7,9},{3,5,6,7},{3,5,7,9},{3,6,8,9},{4,5,6,10},{4,5,8,10},{4,6,7,8},{5,6,7,11}]
def index : Array Nat := #[0,0,0,18,4,0,1,2,5,23,8,3,7,0,34,4,0,0,18,5,0,0,1,0,18,0,0,0,0,50,4,0,1,2,5,55,8,3,7,0,0,4,0,50,0,5,0,0,1,51,0,58,0,0,0,18,18,0,1,2,52,23,21,3,53,78,0,0,0,50,18,0,0,0,1,51,18,0,18,50,18,18,18,34,19,20,31,75,21,33,36,0,34,0,0,50,18,31,0,19,18,51,18,58,4,4,18,18,4,58,4,59,5,23,32,6,7,78,0,4,0,0,18,5,4,0,4,58,18,58,0,0,0,34,58,0,25,54,35,26,8,9,10,78,34,0,0,0,0,8,0,0,0,54,25,58,1,1,1,19,4,25,1,11,38,43,64,56,12,78,34,4,0,50,0,0,1,1,1,0,19,63,2,2,2,20,59,54,11,2,13,49,14,28,40,83,37,11,2,0,20,0,0,2,2,51,0,59,5,5,52,31,5,35,38,13,5,47,15,16,66,79,35,5,13,52,0,5,0,0,5,52,31,0,23,55,23,75,23,26,43,49,47,23,29,30,45,0,46,43,26,57,23,0,23,0,0,55,23,68,8,8,21,21,32,8,64,14,15,29,8,67,17,85,0,14,8,64,21,8,0,8,0,0,21,62,3,3,3,33,6,9,56,28,16,30,67,3,41,82,39,0,3,56,24,6,3,0,3,0,0,60,7,7,53,36,7,10,12,40,66,45,17,41,7,80,36,7,0,53,40,7,7,10,0,53,0,0,0,0,78,0,78,78,78,83,79,0,85,82,80,78,96,95,86,87,84,94,78,85,81,79,78,93,34,0,0,34,0,34,34,37,35,46,0,39,36,96,34,48,47,92,39,35,46,34,37,91,34,90,4,4,0,0,4,0,4,11,5,43,14,0,7,95,48,4,13,72,44,5,4,11,4,70,42,69,0,0,0,0,0,0,0,2,13,26,8,3,0,86,47,13,0,57,27,8,0,0,2,54,26,71,0,50,50,50,0,0,50,0,52,57,64,56,53,87,92,72,57,50,77,65,56,50,50,52,76,64,18,0,18,18,18,0,0,20,0,23,21,24,40,84,39,44,27,77,18,32,23,20,18,73,18,89,5,5,0,31,5,8,0,0,5,0,8,6,7,94,35,5,8,65,32,5,6,8,5,58,31,58,0,0,0,0,4,0,1,0,0,23,0,3,7,78,46,4,0,56,23,6,0,0,1,55,22,68,0,0,0,19,0,0,1,2,0,0,8,0,10,85,34,11,0,50,20,8,0,0,1,51,19,61,1,1,1,18,4,0,1,2,5,0,0,3,0,81,37,4,2,50,18,5,1,1,1,51,18,59,0,51,51,51,58,54,0,51,52,55,0,0,53,79,91,70,54,52,73,58,55,51,51,51,74,58,18,0,18,18,18,25,19,0,31,23,21,0,0,78,34,42,26,76,18,31,22,19,18,74,18,88,0,58,0,58,58,58,63,59,0,68,62,60,0,93,90,69,71,64,89,58,68,61,59,58,88,58]
def box (u v : V) : Finset I := quads[(index[26*u.val+v.val]?.getD 0)]?.getD ∅
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem coverage : ∀ u v : V, edge u v=false → quad (box u v) ∧
    bits (box u v) u=true ∧ bits (box u v) v=true := by decide +kernel
theorem flags : ∀ u v : V,edge u v=true → ∃ p l : I, p-l∈D ∧
    ((u=p.castAdd 13 ∧ v=Fin.natAdd 13 l) ∨ (v=p.castAdd 13 ∧ u=Fin.natAdd 13 l)) := by decide +kernel
def Pos (C : Circuit) := ∀ p l : I, p-l∈D → C.eval (positive p l)=true
def Neg (C : Circuit) := ∀ Q : Finset I, quad Q → C.eval (negative Q)=false
theorem tests (C : Circuit) (hm : Monotone2 C) (pos : Pos C) (neg : Neg C) : GraphEval C G := by
  intro u v
  change circuitFun 26 C (point {u,v})=true ↔ edge u v=true
  constructor
  · intro h
    cases h' : edge u v with
    | true => rfl
    | false =>
      let Q := box u v
      obtain ⟨hq,hu,hv⟩ := coverage u v h'
      have le : point {u,v} ≤ bits Q := by
        intro k
        apply Bool.le_iff_imp.mpr
        intro hk
        rcases (show k=u ∨ k=v by simpa [point] using hk) with rfl|rfl
        · exact hu
        · exact hv
      have yes := PEqualNP.Outside.L_meta_2880.cmono C hm 26 _ _ le h
      change C.eval (List.ofFn (bits Q))=true at yes
      rw [packQ,neg Q hq] at yes
      contradiction
  · intro adj
    obtain ⟨p,l,incident,loc⟩ := flags u v adj
    have eqp : point {u,v}=pair p l := by
      funext k
      rcases loc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [point,pair,or_comm]
    change C.eval (List.ofFn (point {u,v}))=true
    rw [eqp,packP]
    exact pos p l incident

theorem unrestricted (C : Circuit) (hm : Monotone2 C) (pos : Pos C) (neg : Neg C) : 38 ≤ C.size := by
  have noSq : NoSq G := by
    have distinctN : ∀ u v : V, u≠v → (Finset.univ.filter (fun t : V => edge u t=true ∧ edge v t=true)).card ≤ 1 := by decide +kernel
    rintro a b c d ac bd ⟨ab,bc,cd,da⟩
    exact bd (Finset.card_le_one.mp (distinctN a c ac) b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ab,G.adj_symm bc⟩)
      d (Finset.mem_filter.mpr ⟨Finset.mem_univ _,G.adj_symm da,cd⟩))
  have degree (i : V) : 2 ≤ (G.neighborSet i).ncard := by
    have existsTwo : ∀ i : V, ∃ a b, edge i a=true ∧ edge i b=true ∧ a≠b := by decide +kernel
    obtain ⟨a,b,ha,hb,ne⟩ := existsTwo i
    exact (Set.one_lt_ncard_iff (s:=G.neighborSet i)).mpr ⟨a,b,ha,hb,ne⟩
  have coverMin (S : Finset V) (coverS : CoverPromise.IsVertexCover G S) : 13≤S.card := by
    let P (i : Fin 13) := i.castAdd 13
    let Q (i : Fin 13) := Fin.natAdd 13 i
    have flags : ∀ i : Fin 13, edge (P i) (Q i)=true := by decide +kernel
    let pick (i : Fin 13) := if P i∈S then P i else Q i
    have inside (i : Fin 13) : pick i∈S := by
      by_cases hi : P i∈S
      · simpa [pick,hi] using hi
      · simpa [pick,hi] using (coverS (P i) (Q i) (flags i)).resolve_left hi
    let back (x : V) : Fin 13 := if x.val<13 then Fin.ofNat 13 x.val else Fin.ofNat 13 x.val
    have inv : ∀ i : Fin 13, back (P i)=i ∧ back (Q i)=i := by decide +kernel
    have ret (i : Fin 13) : back (pick i)=i := by dsimp only [pick]; split <;> first | exact (inv i).1 | exact (inv i).2
    have inj : Function.Injective pick := fun a b e => (ret a).symm.trans ((congrArg back e).trans (ret b))
    have h := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=S) pick (fun i _ => inside i) inj.injOn
    simpa only [Finset.card_univ,Fintype.card_fin] using h
  have h := min_two_bound noSq degree coverMin hm (tests C hm pos neg)
  omega



end Lower1874

namespace PEqualNP.Outside.L_meta_18639
abbrev Port:=Fin 32768
abbrev Idx:=Fin 13
def step (b:Bool) (s:List Nat) (g:Port):List Nat :=
 let a:=s.getD (g.val%128) 0
 let c:=s.getD (g.val/128%128) 0
 s.concat (if g.val<16384 then bif b then a+c else min a c else max a c)
def seed (b:Bool) (x:List Nat) : List Nat := 0::(bif b then 0 else 1)::x
def wires (b:Bool) (P:List Port) (x:List Nat):List Nat := P.foldl (step b) (seed b x)
def ev (b:Bool) (P:List Port) (x:List Nat):Nat := (wires b P x).getD (27+P.length) 0
def ds:Finset Idx:={(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))}
def inputs (x y:Idx→Bool):List Nat := List.map Bool.toNat (List.ofFn x ++ List.ofFn y)
def good (S:Finset Idx):Prop := (S.card=3 ∨ S.card=4) ∧ ∀l:Idx,(S.filter (fun p=>p-l∈ds)).card≤2
def arcRow (S:Finset Idx):List Nat:=inputs (fun p=>decide (p∈S)) (fun l=>decide (∀p∈S,p-l∉ds))
def pointRow (p l:Idx):List Nat:=inputs (fun u=>decide (u=p)) (fun u=>decide (u=l))
def gradeRow (S:Finset Nat):List Nat := List.ofFn (fun i:Fin 26=>if i.val∈S then 1 else 0)
def grades (P:List Port) := ∀S∈[Finset.range 13,Finset.Ico 13 26],1<ev true P (gradeRow S)
def positive (P:List Port) := ∀p l:Idx,p-l∈ds→ev false P (pointRow p l)=1
def bad (P:List Port) := ∃S:Finset Idx,good S ∧ ev false P (arcRow S)≠0
def posted:Prop := have x1 : Bool → List (Fin (32768 : ℕ)) → List ℕ → ℕ := fun (x1 : Bool) (x2 : List (Fin (32768 : ℕ))) (x3 : List ℕ) =>   (List.foldl         (fun (x4 : List ℕ) (x5 : Fin (32768 : ℕ)) =>           have x6 : ℕ := x4.getD (↑x5 % (128 : ℕ)) (0 : ℕ);           have x7 : ℕ := x4.getD (↑x5 / (128 : ℕ) % (128 : ℕ)) (0 : ℕ);           x4.concat (if ↑x5 < (16384 : ℕ) then bif x1 then x6 + x7 else Min.min x6 x7 else Max.max x6 x7))         ((0 : ℕ) :: (bif x1 then (0 : ℕ) else (1 : ℕ)) :: x3) x2).getD     ((27 : ℕ) + x2.length) (0 : ℕ); have x2 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))}; have x3 : (Fin (13 : ℕ) → Bool) → (Fin (13 : ℕ) → Bool) → List ℕ := fun (x3 x4 : Fin (13 : ℕ) → Bool) => List.map Bool.toNat (List.ofFn x3 ++ List.ofFn x4); ∀ (x4 : List (Fin (32768 : ℕ))), x4.length ≤ (63 : ℕ) → (∀ x6 ∈ [Finset.range (13 : ℕ), Finset.Ico (13 : ℕ) (26 : ℕ)], (1 : ℕ) < x1 Bool.true x4 (List.ofFn fun (x8 : Fin (26 : ℕ)) => if ↑x8 ∈ x6 then (1 : ℕ) else (0 : ℕ))) → (∀ (x7 x8 : Fin (13 : ℕ)), x7 - x8 ∈ x2 → x1 Bool.false x4 (x3 (fun (x10 : Fin (13 : ℕ)) => Decidable.decide (x10 = x7)) fun (x10 : Fin (13 : ℕ)) => Decidable.decide (x10 = x8)) = (1 : ℕ)) → ∃ (x8 : Finset (Fin (13 : ℕ))), (x8.card = (3 : ℕ) ∨ x8.card = (4 : ℕ)) ∧ (∀ (x9 : Fin (13 : ℕ)), {x10 ∈ x8 | x10 - x9 ∈ x2}.card ≤ (2 : ℕ)) ∧ x1 Bool.false x4 (x3 (fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 ∈ x8)) fun (x9 : Fin (13 : ℕ)) => Decidable.decide (∀ x10 ∈ x8, x10 - x9 ∉ x2)) ≠ (0 : ℕ)
theorem interface : posted ↔ ∀P:List Port,P.length≤63→ grades P→positive P→bad P := by
  constructor
  · intro all P k d pos
    obtain ⟨S,size,arc,v⟩:=all P k d pos
    exact ⟨S,⟨size,arc⟩,v⟩
  · intro all P k d pos
    obtain ⟨S,⟨size,arc⟩,v⟩:=all P k d pos
    exact ⟨S,size,arc,v⟩
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
inductive Atom where
| z
| o
| wire (k:Nat)
def atom (n a:Nat):Atom := match a with
 | 0=>.z
 | 1=>.o
 | k+2=>if k<n then .wire k else .z
def atomVal (w:List Bool) : Atom→Bool
 | .z=>false
 | .o=>true
 | .wire i=>w.getD i false
def gate (isAnd:Bool) (a b:Atom):Gate :=
 match a,b with
 | .wire u,.wire v=>⟨if isAnd then .and else .or,[u,v]⟩
 | .z,.wire v | .wire v,.z=>if isAnd then ⟨.or,[]⟩ else ⟨.or,[v]⟩
 | .o,.wire v | .wire v,.o=>if isAnd then ⟨.and,[v]⟩ else ⟨.and,[]⟩
 | .o,.o =>⟨.and,[]⟩
 | .z,.z =>⟨.or,[]⟩
 | _,_ => if isAnd then ⟨.or,[]⟩ else ⟨.and,[]⟩
def opValue (w:List Bool) (g:Gate):Bool := g.op.eval (g.inputs.map fun i=>w.getD i false)
theorem truth (w:List Bool) (u v:Atom) (b:Bool):
 opValue w (gate b u v) = if b then atomVal w u && atomVal w v else atomVal w u || atomVal w v := by
 cases b <;> cases u <;> cases v <;> simp [opValue,gate,atomVal,GateOp.eval]
theorem mono (u v:Atom) (b:Bool) :
 ((gate b u v).op=.and ∨ (gate b u v).op=.or) ∧ (gate b u v).inputs.length≤2 := by
 cases b <;> cases u <;> cases v <;> simp [gate]
theorem portVal (w:List Bool) (a:Nat):
 (0::1::w.map Bool.toNat).getD a 0=(atomVal w (atom w.length a)).toNat := by
 cases a with
 | zero=>rfl
 | succ a=>
  cases a with
  | zero=>rfl
  | succ a=>
   change (w.map Bool.toNat).getD a 0 = (atomVal w (if a<w.length then Atom.wire a else Atom.z)).toNat
   by_cases h:a<w.length
   · simp only [h,if_true,atomVal,List.getD_eq_getElem?_getD,List.getElem?_map]
     cases w[a]? <;> rfl
   · rw [List.getD_eq_default _ _ (by simpa using (Nat.le_of_not_lt h))]
     simp [h,atomVal,Bool.toNat]
def decodeGate (n:Nat) (v:Port):Gate := gate (decide (v.val<16384))
 (atom n (v.val%128)) (atom n (v.val/128%128))
def gates (n:Nat):List Port→List Gate
 | []=>[]
 | u::l=>decodeGate n u::gates (n+1) l
def circuit (P:List Port):Circuit := ⟨gates 26 P,25+P.length⟩
theorem count (n:Nat) (P:List Port) : (gates n P).length=P.length := by
 induction P generalizing n with
 | nil=>rfl
 | cons g P ih=>simp [gates,ih]
theorem physical (n:Nat) (P:List Port) :
 ∀g∈gates n P,(g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2 := by
 induction P generalizing n with
 | nil=>simp [gates]
 | cons g P ih=>
  intro k hk
  rcases List.mem_cons.mp hk with eq|h
  · subst k; exact mono _ _ _
  · exact ih _ _ h
theorem boolNat (b u v:Bool) :
 (if b then (u&&v) else (u||v)).toNat = if b then min u.toNat v.toNat else max u.toNat v.toNat := by
 cases b <;> cases u <;> cases v <;> rfl
theorem oneStep (w:List Bool) (v:Port):
 step false (0::1::w.map Bool.toNat) v =
 0::1::(w++[opValue w (decodeGate w.length v)]).map Bool.toNat := by
 simp only [step,decodeGate,truth,boolNat,List.map_append,List.map_cons,List.map_nil,
   portVal,List.concat_eq_append,List.cons_append]
 split <;> rename_i h <;> simp [h]
theorem simulate (w:List Bool) (P:List Port):
 P.foldl (step false) (0::1::w.map Bool.toNat)=
 0::1::((gates w.length P).foldl (fun st g=>st++[opValue st g]) w).map Bool.toNat := by
 induction P generalizing w with
 | nil=>rfl
 | cons g l ih=>
  rw [List.foldl_cons,oneStep,ih]
  simp [gates]
theorem evalDecode (w:List Bool) (n:w.length=26) (P:List Port) :
 ev false P (w.map Bool.toNat)=((circuit P).eval w).toNat := by
 change (P.foldl (step false) (0::1::w.map Bool.toNat)).getD (27+P.length) 0=_
 rw [simulate]
 have idx:27+P.length=(25+P.length)+2:=by omega
 rw [idx]
 change ((((gates w.length P).foldl (fun st g=>st++[opValue st g]) w).map Bool.toNat).getD (25+P.length) 0)=_
 rw [n]
 change (((circuit P).wires w).map Bool.toNat).getD (25+P.length) 0 = (((circuit P).wires w).getD (25+P.length) false).toNat
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 cases ((circuit P).wires w)[25+P.length]? <;> rfl

theorem sizeDecode (P:List Port) : (circuit P).size=P.length := count _ _
theorem monoDecode (P:List Port) : Monotone2 (circuit P) := physical _ _
end PEqualNP.Outside.L_meta_18639

namespace PEqualNP.Outside.L_meta_18639
open Lower1874
theorem floor38 (P:List Port) (pos:positive P) (neg:¬bad P):38≤P.length := by
 have yes:Lower1874.Pos (circuit P) := by
  intro p l edge
  have h := evalDecode (Lower1874.positive p l) (by simp [Lower1874.positive]) P
  have e := pos p l edge
  change ev false P ((Lower1874.positive p l).map Bool.toNat)=1 at e
  rw [h] at e
  cases k:(circuit P).eval (Lower1874.positive p l) <;> simp [k,Bool.toNat] at *
 have no:Lower1874.Neg (circuit P) := by
  intro Q quad
  have h := evalDecode (Lower1874.negative Q) (by simp [Lower1874.negative]) P
  by_contra! yes
  apply neg
  refine ⟨Q,⟨Or.inr quad.1,quad.2⟩,?_⟩
  change ev false P ((Lower1874.negative Q).map Bool.toNat)≠0
  rw [h]
  cases v:(circuit P).eval (Lower1874.negative Q) <;> simp [v,Bool.toNat] at *
 have floor:=Lower1874.unrestricted (circuit P) (monoDecode P) yes no
 rwa [sizeDecode] at floor
theorem window : posted ↔ ∀P:List Port,38≤P.length→P.length≤63→ grades P→positive P→bad P := by
 rw [interface]
 constructor
 · exact fun h P _ k=>h P k
 · intro h P k d po
   by_contra no
   exact no (h P (floor38 P po no) k d po)
end PEqualNP.Outside.L_meta_18639
