import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_meta_53214_aux


-- copied from CoverCircuitList
/-!
# The cover circuit, explicit, from an edge list and a cover list

For a graph given as a list of edges `(u, v)` and a vertex cover given as a list, an explicit
circuit for the edge function `q(x) = OR over listed edges (u, v) of (x u AND x v)`.

ASSIGNMENT RULE. Each edge is assigned to the FIRST entry of the cover list that is one of its
ends. Edges with no end in the cover list are assigned to nobody (and dropped). The pass runs over
the cover list keeping the edges not yet assigned: at entry `c`, the remaining edges with an end
`c` are assigned to `c`, and the other end of each, in edge-list order, is a neighbour of `c`.

GATE ORDER (one pass). For each cover entry `c` with at least one assigned edge, in cover-list
order: an OR chain over its neighbour inputs (one gate fewer than neighbours), then one AND gate
reading input `c` and the end of that chain. A cover entry with no assigned edge (for example a
repeated entry) emits no gate. Then an OR chain over the AND gates. The output is the end of the
last chain. With no edge assigned at all there are no gates and the output is wire `n`, which does
not exist and reads `false`.

WIRES. A block that starts when `s` gates exist has its gates at wires `n + s`, `n + s + 1`, and
so on; with `d` neighbours its AND gate is at wire `n + s + d - 1`. The final chain starts at wire
`n + (number of block gates)`.
-/

namespace CCL

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- `c` is an end of the edge `e`. -/
def isEnd (c : ℕ) (e : ℕ × ℕ) : Bool := e.1 == c || e.2 == c

/-- The end of `e` other than `c` (the first end if `c` is not the first end). -/
def other (c : ℕ) (e : ℕ × ℕ) : ℕ := if e.1 = c then e.2 else e.1

/-- Each cover entry, in order, with the list of its assigned neighbours: one pass over the
cover list carrying the edges not yet assigned. -/
def assign (edges : List (ℕ × ℕ)) (cover : List ℕ) : List (ℕ × List ℕ) :=
  (cover.foldl
    (fun st c => (st.1.filter (fun e => !isEnd c e),
      st.2 ++ [(c, (st.1.filter (isEnd c)).map (other c))]))
    (edges, [])).2

/-- The cover entries with at least one assigned neighbour. -/
def blocks (edges : List (ℕ × ℕ)) (cover : List ℕ) : List (ℕ × List ℕ) :=
  (assign edges cover).filter (fun b => decide (0 < b.2.length))

/-- An OR chain whose first gate is at wire `start`: gate `j` reads the previous gate (for
`j = 0`, the wire `first`) and the wire `rest[j]`. One gate per entry of `rest`. -/
def orChain (start first : ℕ) (rest : List ℕ) : List Gate :=
  rest.foldl
    (fun gs v => gs ++ [⟨GateOp.or, [if gs.length = 0 then first else start + gs.length - 1, v]⟩])
    []

/-- The wire at the end of `orChain start first rest`. -/
def chainOut (start first : ℕ) (rest : List ℕ) : ℕ :=
  if rest.length = 0 then first else start + rest.length - 1

/-- The gates of one block `(c, N)` starting at wire `start`: the OR chain over `N`, then the
AND of input `c` with the end of that chain. -/
def blockGates (start : ℕ) (b : ℕ × List ℕ) : List Gate :=
  orChain start (b.2.headD 0) b.2.tail ++
    [⟨GateOp.and, [b.1, chainOut start (b.2.headD 0) b.2.tail]⟩]

/-- All block gates, and the list of the wires of the AND gates. -/
def blockPass (n : ℕ) (bs : List (ℕ × List ℕ)) : List Gate × List ℕ :=
  bs.foldl
    (fun st b => (st.1 ++ blockGates (n + st.1.length) b, st.2 ++ [n + st.1.length + b.2.length - 1]))
    ([], [])

/-- The cover circuit on `n` inputs for the edge list `edges` and the cover list `cover`. -/
def coverCircuit (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ) : Circuit :=
  let bp := blockPass n (blocks edges cover)
  let w := n + bp.1.length
  ⟨bp.1 ++ orChain w (bp.2.headD w) bp.2.tail, chainOut w (bp.2.headD w) bp.2.tail⟩

/-! ## Evaluation of a gate list -/

/-- The wires after running the gates `gs` on the wire list `w`. -/
def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = run C.gates x := rfl

theorem run_append (a b : List Gate) (w : List Bool) : run (a ++ b) w = run b (run a w) := by
  unfold run; rw [List.foldl_append]

theorem run_nil (w : List Bool) : run [] w = w := rfl

theorem run_singleton (g : Gate) (w : List Bool) :
    run [g] w = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl

theorem run_prefix (gs : List Gate) :
    ∀ w : List Bool, ∃ t, run gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [run]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, ?_⟩
    · rw [show g :: gs = [g] ++ gs from rfl, run_append, run_singleton, ht]; simp
    · simp [hl]

theorem run_length (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := run_prefix gs w
  rw [ht, List.length_append, hl]

theorem getD_run (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := run_prefix gs w
  rw [ht]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_snoc_length (l : List Bool) (a : Bool) : (l ++ [a]).getD l.length false = a := by
  simp

theorem eval_or2 (a b : Bool) : GateOp.eval GateOp.or [a, b] = (a || b) := by
  cases a <;> cases b <;> rfl

theorem eval_and2 (a b : Bool) : GateOp.eval GateOp.and [a, b] = (a && b) := by
  cases a <;> cases b <;> rfl

theorem any_congr_mem {α : Type} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, p a = q a) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem getD_ofFn {n : ℕ} (x : Fin n → Bool) (v : ℕ) (h : v < n) :
    (List.ofFn x).getD v false = x ⟨v, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

/-! ## The OR chain -/

theorem orChain_snoc_aux (s f : ℕ) (r : List ℕ) (v : ℕ) :
    orChain s f (r ++ [v]) = orChain s f r ++
      [⟨GateOp.or, [if (orChain s f r).length = 0 then f else s + (orChain s f r).length - 1, v]⟩] := by
  unfold orChain; rw [List.foldl_append]; rfl

theorem orChain_length (s f : ℕ) (r : List ℕ) : (orChain s f r).length = r.length := by
  induction r using List.reverseRecOn with
  | nil => rfl
  | append_singleton r v ih => rw [orChain_snoc_aux]; simp [ih]

theorem orChain_snoc (s f : ℕ) (r : List ℕ) (v : ℕ) :
    orChain s f (r ++ [v]) = orChain s f r ++ [⟨GateOp.or, [chainOut s f r, v]⟩] := by
  rw [orChain_snoc_aux, orChain_length]; rfl

theorem orChain_ops (s f : ℕ) (r : List ℕ) :
    ∀ g ∈ orChain s f r, g.op = GateOp.or ∧ g.inputs.length = 2 := by
  induction r using List.reverseRecOn with
  | nil => intro g hg; simp [orChain] at hg
  | append_singleton r v ih =>
    intro g hg
    rw [orChain_snoc, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact ih g hg
    · exact ⟨rfl, rfl⟩

theorem chainOut_lt (s f : ℕ) (r : List ℕ) (hf : f < s) : chainOut s f r < s + r.length := by
  unfold chainOut; split <;> omega

theorem orChain_eval (s f : ℕ) (r : List ℕ) (w : List Bool) (hw : w.length = s) (hf : f < s)
    (hr : ∀ v ∈ r, v < s) :
    (run (orChain s f r) w).getD (chainOut s f r) false =
      (w.getD f false || r.any (fun v => w.getD v false)) := by
  induction r using List.reverseRecOn with
  | nil => simp [orChain, run_nil, chainOut]
  | append_singleton r v ih =>
    have hr' : ∀ u ∈ r, u < s := fun u hu => hr u (List.mem_append_left _ hu)
    have hv : v < s := hr v (by simp)
    rw [orChain_snoc, run_append, run_singleton]
    have hlen : (run (orChain s f r) w).length = s + r.length := by
      rw [run_length, orChain_length, hw]
    have hco : chainOut s f (r ++ [v]) = (run (orChain s f r) w).length := by
      rw [hlen]; simp [chainOut]
    rw [hco, getD_snoc_length]
    have hv' : (run (orChain s f r) w).getD v false = w.getD v false :=
      getD_run _ _ _ (by omega)
    simp only [List.map_cons, List.map_nil, eval_or2]
    rw [ih hr', hv', List.any_append]
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]

/-! ## One block -/

theorem blockGates_length (s : ℕ) (b : ℕ × List ℕ) :
    (blockGates s b).length = b.2.tail.length + 1 := by
  simp [blockGates, orChain_length]

theorem blockGates_ops (s : ℕ) (b : ℕ × List ℕ) :
    ∀ g ∈ blockGates s b, (g.op = GateOp.or ∨ g.op = GateOp.and) ∧ g.inputs.length = 2 := by
  intro g hg
  unfold blockGates at hg
  rw [List.mem_append, List.mem_singleton] at hg
  rcases hg with hg | rfl
  · obtain ⟨h1, h2⟩ := orChain_ops _ _ _ g hg
    exact ⟨Or.inl h1, h2⟩
  · exact ⟨Or.inr rfl, rfl⟩

theorem blockGates_eval (s c h : ℕ) (t : List ℕ) (w : List Bool) (hw : w.length = s)
    (hc : c < s) (hh : h < s) (ht : ∀ v ∈ t, v < s) :
    (run (blockGates s (c, h :: t)) w).getD (s + t.length) false =
      (w.getD c false && (w.getD h false || t.any (fun v => w.getD v false))) := by
  unfold blockGates
  simp only [List.headD_cons, List.tail_cons]
  rw [run_append, run_singleton]
  have hlen : (run (orChain s h t) w).length = s + t.length := by
    rw [run_length, orChain_length, hw]
  rw [← hlen, getD_snoc_length]
  have hc' : (run (orChain s h t) w).getD c false = w.getD c false := getD_run _ _ _ (by omega)
  simp only [List.map_cons, List.map_nil, eval_and2]
  rw [hc', orChain_eval s h t w hw hh ht]

/-! ## The block pass -/

/-- The step of `blockPass`. -/
def passStep (n : ℕ) (st : List Gate × List ℕ) (b : ℕ × List ℕ) : List Gate × List ℕ :=
  (st.1 ++ blockGates (n + st.1.length) b, st.2 ++ [n + st.1.length + b.2.length - 1])

theorem blockPass_eq (n : ℕ) (bs : List (ℕ × List ℕ)) :
    blockPass n bs = bs.foldl (passStep n) ([], []) := rfl

/-- The value of a block on the wire list `w`. -/
def blockVal (w : List Bool) (b : ℕ × List ℕ) : Bool :=
  w.getD b.1 false && b.2.any (fun v => w.getD v false)

theorem pass_len (n : ℕ) : ∀ (bs : List (ℕ × List ℕ)) (st : List Gate × List ℕ),
    (bs.foldl (passStep n) st).1.length = st.1.length + (bs.map (fun b => b.2.tail.length + 1)).sum ∧
    (bs.foldl (passStep n) st).2.length = st.2.length + bs.length := by
  intro bs
  induction bs with
  | nil => intro st; simp
  | cons b bs ih =>
    intro st
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (passStep n st b)
    rw [h1, h2]
    simp [passStep, blockGates_length]
    omega

theorem pass_ops (n : ℕ) : ∀ (bs : List (ℕ × List ℕ)) (st : List Gate × List ℕ),
    (∀ g ∈ st.1, (g.op = GateOp.or ∨ g.op = GateOp.and) ∧ g.inputs.length = 2) →
    ∀ g ∈ (bs.foldl (passStep n) st).1, (g.op = GateOp.or ∨ g.op = GateOp.and) ∧ g.inputs.length = 2 := by
  intro bs
  induction bs with
  | nil => intro st h; simpa using h
  | cons b bs ih =>
    intro st h
    rw [List.foldl_cons]
    apply ih
    intro g hg
    simp only [passStep, List.mem_append] at hg
    rcases hg with hg | hg
    · exact h g hg
    · exact blockGates_ops _ _ g hg

theorem pass_eval (n : ℕ) (w0 : List Bool) (hw : w0.length = n) :
    ∀ (bs : List (ℕ × List ℕ)) (gs : List Gate) (as : List ℕ) (L : List Bool),
    (∀ b ∈ bs, 0 < b.2.length ∧ b.1 < n ∧ ∀ v ∈ b.2, v < n) →
    (∀ a ∈ as, a < n + gs.length) →
    as.map (fun a => (run gs w0).getD a false) = L →
    (∀ a ∈ (bs.foldl (passStep n) (gs, as)).2, a < n + (bs.foldl (passStep n) (gs, as)).1.length) ∧
    (bs.foldl (passStep n) (gs, as)).2.map
      (fun a => (run (bs.foldl (passStep n) (gs, as)).1 w0).getD a false) = L ++ bs.map (blockVal w0) := by
  intro bs
  induction bs with
  | nil =>
    intro gs as L _ h2 h3
    simp only [List.foldl_nil, List.map_nil, List.append_nil]
    exact ⟨h2, h3⟩
  | cons b bs ih =>
    intro gs as L hb h2 h3
    obtain ⟨hpos, hc, hv⟩ := hb b (by simp)
    obtain ⟨c, N⟩ := b
    obtain ⟨h, t⟩ | ⟨h, t⟩ := N
    · simp at hpos
    rw [List.foldl_cons]
    have hlen : (run gs w0).length = n + gs.length := by rw [run_length, hw]
    have key := ih (gs ++ blockGates (n + gs.length) (c, h :: t))
      (as ++ [n + gs.length + (h :: t).length - 1]) (L ++ [blockVal w0 (c, h :: t)])
      (fun b' hb' => hb b' (by simp [hb']))
      (by
        intro a ha
        rw [List.length_append, blockGates_length]
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · have := h2 a ha; omega
        · simp only [List.length_cons, List.tail_cons]; omega)
      (by
        rw [List.map_append, run_append]
        congr 1
        · rw [← h3]
          apply List.map_congr_left
          intro a ha
          exact getD_run _ _ _ (by rw [hlen]; exact h2 a ha)
        · simp only [List.map_cons, List.map_nil, List.length_cons]
          have e : n + gs.length + (t.length + 1) - 1 = n + gs.length + t.length := by omega
          rw [e]
          have hh : h < n := hv h (by simp)
          have ht : ∀ v ∈ t, v < n := fun v hvt => hv v (by simp [hvt])
          rw [blockGates_eval (n + gs.length) c h t (run gs w0) hlen (by omega) (by omega)
            (fun v hvt => by have := ht v hvt; omega)]
          have g1 : ∀ v, v < n → (run gs w0).getD v false = w0.getD v false :=
            fun v hvn => getD_run _ _ _ (by omega)
          simp only [blockVal, List.any_cons]
          rw [g1 c hc, g1 h hh]
          rw [any_congr_mem t _ (fun v => w0.getD v false) (fun v hvt => g1 v (ht v hvt))])
    simpa [passStep, List.append_assoc] using key

/-! ## The whole circuit, in terms of its blocks -/

theorem blocks_pos (edges : List (ℕ × ℕ)) (cover : List ℕ) :
    ∀ b ∈ blocks edges cover, 0 < b.2.length := by
  intro b hb
  unfold blocks at hb
  rw [List.mem_filter] at hb
  simpa using hb.2

theorem gates_ops (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ) :
    ∀ g ∈ (coverCircuit n edges cover).gates,
      (g.op = GateOp.or ∨ g.op = GateOp.and) ∧ g.inputs.length = 2 := by
  intro g hg
  simp only [coverCircuit, List.mem_append] at hg
  rcases hg with hg | hg
  · rw [blockPass_eq] at hg
    exact pass_ops n _ ([], []) (by simp) g hg
  · obtain ⟨h1, h2⟩ := orChain_ops _ _ _ g hg
    exact ⟨Or.inl h1, h2⟩

theorem circuitFun_blocks (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ) (x : Fin n → Bool)
    (hb : ∀ b ∈ blocks edges cover, 0 < b.2.length ∧ b.1 < n ∧ ∀ v ∈ b.2, v < n) :
    circuitFun n (coverCircuit n edges cover) x =
      (blocks edges cover).any (blockVal (List.ofFn x)) := by
  have hw : (List.ofFn x).length = n := List.length_ofFn
  obtain ⟨hlt, hmap⟩ :=
    pass_eval n (List.ofFn x) hw (blocks edges cover) [] [] [] hb (by simp) (by simp)
  rw [← blockPass_eq] at hlt hmap
  simp only [List.nil_append] at hmap
  unfold circuitFun Circuit.eval coverCircuit
  simp only [wires_eq]
  generalize blockPass n (blocks edges cover) = bp at hlt hmap ⊢
  obtain ⟨gs, as⟩ := bp
  simp only at hlt hmap ⊢
  rw [run_append]
  have hlen : (run gs (List.ofFn x)).length = n + gs.length := by rw [run_length, hw]
  cases as with
  | nil =>
    simp only [List.map_nil] at hmap
    have h0 : blocks edges cover = [] := List.map_eq_nil_iff.mp hmap.symm
    rw [h0]
    simp only [List.headD_nil, List.tail_nil]
    rw [show orChain (n + gs.length) (n + gs.length) [] = [] from rfl, run_nil,
      show chainOut (n + gs.length) (n + gs.length) [] = n + gs.length from rfl,
      List.getD_eq_default _ _ (by omega)]
    rfl
  | cons a as =>
    simp only [List.headD_cons, List.tail_cons]
    rw [orChain_eval (n + gs.length) a as _ hlen (hlt a (by simp))
      (fun v hv => hlt v (by simp [hv]))]
    have := congrArg (fun l => l.any id) hmap
    simp only [List.map_cons, List.any_cons, List.any_map] at this
    exact this

theorem size_nil (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ) (h : blocks edges cover = []) :
    (coverCircuit n edges cover).size = 0 := by
  unfold Circuit.size coverCircuit
  simp only [h, blockPass_eq, List.foldl_nil, List.nil_append]
  rfl

theorem size_blocks (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ) (hne : blocks edges cover ≠ []) :
    (coverCircuit n edges cover).size + 1 =
      ((blocks edges cover).map (fun b => b.2.length)).sum + (blocks edges cover).length := by
  have h := pass_len n (blocks edges cover) ([], [])
  rw [← blockPass_eq] at h
  simp only [List.length_nil, zero_add] at h
  unfold Circuit.size coverCircuit
  simp only [List.length_append, orChain_length, List.length_tail, h.1, h.2]
  have hs : ((blocks edges cover).map (fun b => b.2.tail.length + 1)).sum =
      ((blocks edges cover).map (fun b => b.2.length)).sum := by
    congr 1
    apply List.map_congr_left
    intro b hb
    have := blocks_pos edges cover b hb
    simp only [List.length_tail]
    omega
  simp only [List.length_tail] at hs
  rw [hs]
  have : 0 < (blocks edges cover).length := List.length_pos_iff.mpr hne
  omega

/-! ## The assignment pass -/

/-- The step of `assign`. -/
def assignStep (st : List (ℕ × ℕ) × List (ℕ × List ℕ)) (c : ℕ) :
    List (ℕ × ℕ) × List (ℕ × List ℕ) :=
  (st.1.filter (fun e => !isEnd c e), st.2 ++ [(c, (st.1.filter (isEnd c)).map (other c))])

theorem assign_eq (edges : List (ℕ × ℕ)) (cover : List ℕ) :
    assign edges cover = (cover.foldl assignStep (edges, [])).2 := rfl

theorem isEnd_iff (c : ℕ) (e : ℕ × ℕ) : isEnd c e = true ↔ e.1 = c ∨ e.2 = c := by
  simp [isEnd]

theorem other_lt (c : ℕ) (e : ℕ × ℕ) (n : ℕ) (h1 : e.1 < n) (h2 : e.2 < n) : other c e < n := by
  unfold other; split <;> assumption

theorem assign_len : ∀ (l : List ℕ) (st : List (ℕ × ℕ) × List (ℕ × List ℕ)),
    (l.foldl assignStep st).2.length = st.2.length + l.length := by
  intro l
  induction l with
  | nil => intro st; simp
  | cons c l ih =>
    intro st
    rw [List.foldl_cons, ih]
    simp [assignStep]
    omega

theorem assign_mem : ∀ (l : List ℕ) (R : List (ℕ × ℕ)) (acc : List (ℕ × List ℕ)),
    ∀ b ∈ (l.foldl assignStep (R, acc)).2,
      b ∈ acc ∨ ∀ v ∈ b.2, ∃ e ∈ R, isEnd b.1 e = true ∧ v = other b.1 e := by
  intro l
  induction l with
  | nil => intro R acc b hb; exact Or.inl hb
  | cons c l ih =>
    intro R acc b hb
    rw [List.foldl_cons] at hb
    rcases ih _ _ b hb with h | h
    · simp only [assignStep, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact Or.inl h
      · right
        intro v hv
        simp only [List.mem_map, List.mem_filter] at hv
        obtain ⟨e, ⟨he, hce⟩, rfl⟩ := hv
        exact ⟨e, he, hce, rfl⟩
    · right
      intro v hv
      obtain ⟨e, he, h1, h2⟩ := h v hv
      simp only [assignStep, List.mem_filter] at he
      exact ⟨e, he.1, h1, h2⟩

theorem block_iff (W : ℕ → Bool) (c : ℕ) (R : List (ℕ × ℕ)) :
    (W c && ((R.filter (isEnd c)).map (other c)).any W) = true ↔
      ∃ e ∈ R, isEnd c e = true ∧ W e.1 = true ∧ W e.2 = true := by
  simp only [Bool.and_eq_true, List.any_map, List.any_eq_true, List.mem_filter, Function.comp]
  constructor
  · rintro ⟨hc, e, ⟨he, hce⟩, hv⟩
    refine ⟨e, he, hce, ?_⟩
    rw [isEnd_iff] at hce
    unfold other at hv
    by_cases h1 : e.1 = c
    · rw [if_pos h1] at hv
      exact ⟨by rw [h1]; exact hc, hv⟩
    · rw [if_neg h1] at hv
      rcases hce with h | h
      · exact absurd h h1
      · exact ⟨hv, by rw [h]; exact hc⟩
  · rintro ⟨e, he, hce, h1, h2⟩
    have hce' := (isEnd_iff c e).mp hce
    unfold other
    by_cases h3 : e.1 = c
    · refine ⟨by rw [← h3]; exact h1, e, ⟨he, hce⟩, ?_⟩
      rw [if_pos h3]; exact h2
    · rcases hce' with h | h
      · exact absurd h h3
      · refine ⟨by rw [← h]; exact h2, e, ⟨he, hce⟩, ?_⟩
        rw [if_neg h3]; exact h1

theorem assign_any (W : ℕ → Bool) : ∀ (l : List ℕ) (R : List (ℕ × ℕ)) (acc : List (ℕ × List ℕ)),
    (∃ b ∈ (l.foldl assignStep (R, acc)).2, (W b.1 && b.2.any W) = true) ↔
      (∃ b ∈ acc, (W b.1 && b.2.any W) = true) ∨
        ∃ e ∈ R, (∃ c ∈ l, isEnd c e = true) ∧ W e.1 = true ∧ W e.2 = true := by
  intro l
  induction l with
  | nil => intro R acc; simp
  | cons c l ih =>
    intro R acc
    rw [List.foldl_cons]
    simp only [assignStep]
    rw [ih]
    have hN := block_iff W c R
    constructor
    · rintro (⟨b, hb, hF⟩ | ⟨e, he, ⟨c', hc', hce'⟩, hG⟩)
      · rw [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact Or.inl ⟨b, hb, hF⟩
        · obtain ⟨e, he, hce, hG⟩ := hN.mp hF
          exact Or.inr ⟨e, he, ⟨c, List.mem_cons_self .., hce⟩, hG⟩
      · rw [List.mem_filter] at he
        exact Or.inr ⟨e, he.1, ⟨c', List.mem_cons_of_mem _ hc', hce'⟩, hG⟩
    · rintro (⟨b, hb, hF⟩ | ⟨e, he, ⟨c', hc', hce'⟩, hG⟩)
      · exact Or.inl ⟨b, List.mem_append_left _ hb, hF⟩
      · by_cases hce : isEnd c e = true
        · exact Or.inl ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
            hN.mpr ⟨e, he, hce, hG⟩⟩
        · rw [List.mem_cons] at hc'
          rcases hc' with rfl | hc'
          · exact absurd hce' hce
          · exact Or.inr ⟨e, List.mem_filter.mpr ⟨he, by simpa using hce⟩, ⟨c', hc', hce'⟩, hG⟩

theorem filter_split (R : List (ℕ × ℕ)) (p q : ℕ × ℕ → Bool) :
    (R.filter (fun e => p e || q e)).length =
      (R.filter p).length + ((R.filter (fun e => !p e)).filter q).length := by
  induction R with
  | nil => rfl
  | cons e R ih =>
    cases hp : p e <;> cases hq : q e <;> simp [List.filter_cons, hp, hq, ih] <;> omega

theorem assign_sum : ∀ (l : List ℕ) (R : List (ℕ × ℕ)) (acc : List (ℕ × List ℕ)),
    ((l.foldl assignStep (R, acc)).2.map (fun b => b.2.length)).sum =
      (acc.map (fun b => b.2.length)).sum + (R.filter (fun e => l.any (fun c => isEnd c e))).length := by
  intro l
  induction l with
  | nil => intro R acc; simp
  | cons c l ih =>
    intro R acc
    rw [List.foldl_cons]
    simp only [assignStep]
    rw [ih]
    simp only [List.any_cons]
    rw [filter_split R (isEnd c) (fun e => l.any (fun c => isEnd c e))]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_map]
    omega

theorem assign_pos : ∀ (l : List ℕ) (R : List (ℕ × ℕ)) (acc : List (ℕ × List ℕ)), l.Nodup →
    (∀ c ∈ l, ∃ e ∈ R, isEnd c e = true ∧ ∀ d ∈ l, isEnd d e = true → d = c) →
    (∀ b ∈ acc, b.2 ≠ []) → ∀ b ∈ (l.foldl assignStep (R, acc)).2, b.2 ≠ [] := by
  intro l
  induction l with
  | nil => intro R acc _ _ hacc; exact hacc
  | cons c l ih =>
    intro R acc hnd hpriv hacc
    rw [List.foldl_cons]
    have hcl : c ∉ l := (List.nodup_cons.mp hnd).1
    apply ih _ _ (List.nodup_cons.mp hnd).2
    · intro c' hc'
      obtain ⟨e, he, hce, hd⟩ := hpriv c' (List.mem_cons_of_mem _ hc')
      refine ⟨e, ?_, hce, fun d hdl hde => hd d (List.mem_cons_of_mem _ hdl) hde⟩
      simp only [assignStep, List.mem_filter]
      refine ⟨he, ?_⟩
      cases h : isEnd c e
      · rfl
      · have := hd c (List.mem_cons_self ..) h
        subst this
        exact absurd hc' hcl
    · intro b hb
      simp only [assignStep, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hacc b hb
      · obtain ⟨e, he, hce, _⟩ := hpriv c (List.mem_cons_self ..)
        intro h0
        have : other c e ∈ (R.filter (isEnd c)).map (other c) :=
          List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, hce⟩, rfl⟩
        simp only at h0
        rw [h0] at this
        simp at this

theorem sum_filter_pos (l : List (ℕ × List ℕ)) :
    ((l.filter (fun b => decide (0 < b.2.length))).map (fun b => b.2.length)).sum =
      (l.map (fun b => b.2.length)).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases h : 0 < b.2.length
    · simp [List.filter_cons, h, ih]
    · have h0 : b.2.length = 0 := by omega
      simp [List.filter_cons, h, ih, h0]

/-! ## The three lemmas -/

/-- (C1) The cover circuit has fan-in two and no NOT gate. No hypothesis. -/
theorem fanInTwo_notFree (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ) :
    FanInTwo (coverCircuit n edges cover) ∧
      ∀ g ∈ (coverCircuit n edges cover).gates, g.op ≠ GateOp.not := by
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · obtain ⟨h1, h2⟩ := gates_ops n edges cover g hg
    refine ⟨?_, by omega⟩
    rcases h1 with h | h <;> simp [h]
  · obtain ⟨h1, _⟩ := gates_ops n edges cover g hg
    rcases h1 with h | h <;> rw [h] <;> intro h' <;> cases h'

theorem blocks_ok (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ)
    (hE : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) :
    ∀ b ∈ blocks edges cover, 0 < b.2.length ∧ b.1 < n ∧ ∀ v ∈ b.2, v < n := by
  intro b hb
  have hpos := blocks_pos edges cover b hb
  have hb' : b ∈ assign edges cover := (List.mem_filter.mp hb).1
  rw [assign_eq] at hb'
  rcases assign_mem cover edges [] b hb' with h | h
  · simp at h
  · obtain ⟨v0, hv0⟩ := List.exists_mem_of_length_pos hpos
    obtain ⟨e, he, hce, _⟩ := h v0 hv0
    refine ⟨hpos, ?_, ?_⟩
    · rcases (isEnd_iff _ _).mp hce with h1 | h1
      · rw [← h1]; exact (hE e he).1
      · rw [← h1]; exact (hE e he).2
    · intro v hv
      obtain ⟨e', he', _, rfl⟩ := h v hv
      exact other_lt _ _ _ (hE e' he').1 (hE e' he').2

/-- (C2) The function: if every listed edge has both ends below `n` and an end in the cover
list, the circuit computes the edge function of the edge list (adjacency is membership of the
pair in the list, in either order). -/
theorem circuitFun_eq (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ)
    (hE : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) (hT : ∀ e ∈ edges, e.1 ∈ cover ∨ e.2 ∈ cover) :
    circuitFun n (coverCircuit n edges cover) = fun x : Fin n → Bool =>
      decide (∃ i j : Fin n, ((i.val, j.val) ∈ edges ∨ (j.val, i.val) ∈ edges) ∧
        x i = true ∧ x j = true) := by
  funext x
  rw [circuitFun_blocks n edges cover x (blocks_ok n edges cover hE)]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, decide_eq_true_eq]
  have hA := assign_any (fun v => (List.ofFn x).getD v false) cover edges []
  rw [← assign_eq] at hA
  have hblk : (∃ b ∈ blocks edges cover, blockVal (List.ofFn x) b = true) ↔
      ∃ b ∈ assign edges cover, blockVal (List.ofFn x) b = true := by
    constructor
    · rintro ⟨b, hb, hv⟩
      exact ⟨b, (List.mem_filter.mp hb).1, hv⟩
    · rintro ⟨b, hb, hv⟩
      refine ⟨b, List.mem_filter.mpr ⟨hb, ?_⟩, hv⟩
      simp only [blockVal, Bool.and_eq_true, List.any_eq_true] at hv
      obtain ⟨_, v, hv, _⟩ := hv
      simpa using List.length_pos_of_mem hv
  rw [hblk]
  simp only [blockVal] at hA ⊢
  rw [hA]
  simp only [List.not_mem_nil, false_and, exists_false, false_or]
  constructor
  · rintro ⟨e, he, _, h1, h2⟩
    refine ⟨⟨e.1, (hE e he).1⟩, ⟨e.2, (hE e he).2⟩, Or.inl (by simpa using he), ?_, ?_⟩
    · rw [← getD_ofFn x e.1 (hE e he).1]; exact h1
    · rw [← getD_ofFn x e.2 (hE e he).2]; exact h2
  · rintro ⟨i, j, hij, hi, hj⟩
    have gi : (List.ofFn x).getD i.val false = true := by rw [getD_ofFn x i.val i.isLt]; exact hi
    have gj : (List.ofFn x).getD j.val false = true := by rw [getD_ofFn x j.val j.isLt]; exact hj
    have cov : ∀ e ∈ edges, ∃ c ∈ cover, isEnd c e = true := by
      intro e he
      rcases hT e he with h | h
      · exact ⟨e.1, h, by simp [isEnd]⟩
      · exact ⟨e.2, h, by simp [isEnd]⟩
    rcases hij with h | h
    · exact ⟨_, h, cov _ h, gi, gj⟩
    · exact ⟨_, h, cov _ h, gj, gi⟩

/-- (C2, graph form) The same for a `SimpleGraph (Fin n)` whose adjacency is membership in the
edge list, in the form of the checked rows L-meta-154 and L-meta-221. -/
theorem circuitFun_eq_graph (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ∀ i j : Fin n, G.Adj i j ↔ ((i.val, j.val) ∈ edges ∨ (j.val, i.val) ∈ edges))
    (hE : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) (hT : ∀ e ∈ edges, e.1 ∈ cover ∨ e.2 ∈ cover) :
    circuitFun n (coverCircuit n edges cover) =
      (fun x : Fin n → Bool => decide (∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true)) := by
  rw [circuitFun_eq n edges cover hE hT]
  funext x
  simp only [hG]

theorem sum_blocks (edges : List (ℕ × ℕ)) (cover : List ℕ) :
    ((blocks edges cover).map (fun b => b.2.length)).sum =
      (edges.filter (fun e => cover.any (fun c => isEnd c e))).length := by
  unfold blocks
  rw [sum_filter_pos, assign_eq, assign_sum]
  simp

/-- (C3, inequality) With at least one edge: size + 1 is at most edges + cover entries. -/
theorem size_le (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ) (hne : edges ≠ []) :
    (coverCircuit n edges cover).size + 1 ≤ edges.length + cover.length := by
  by_cases hb : blocks edges cover = []
  · rw [size_nil n edges cover hb]
    have := List.length_pos_iff.mpr hne
    omega
  · rw [size_blocks n edges cover hb, sum_blocks]
    have h1 := List.length_filter_le (fun e => cover.any (fun c => isEnd c e)) edges
    have h2 : (blocks edges cover).length ≤ cover.length := by
      unfold blocks
      have := List.length_filter_le (fun b => decide (0 < b.2.length)) (assign edges cover)
      have hl := assign_len cover (edges, [])
      rw [← assign_eq] at hl
      simp only [List.length_nil, zero_add] at hl
      omega
    omega

/-- (C3, exact, assignment form) With at least one edge, every edge with an end in the cover
list, and every cover entry assigned at least one edge: size + 1 = edges + cover entries. -/
theorem size_eq_of_assign (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ) (hne : edges ≠ [])
    (hT : ∀ e ∈ edges, e.1 ∈ cover ∨ e.2 ∈ cover) (hA : ∀ b ∈ assign edges cover, b.2 ≠ []) :
    (coverCircuit n edges cover).size + 1 = edges.length + cover.length := by
  have hbl : blocks edges cover = assign edges cover := by
    unfold blocks
    rw [List.filter_eq_self]
    intro b hb
    have := hA b hb
    simpa [List.length_pos_iff] using this
  have hlen : (assign edges cover).length = cover.length := by
    rw [assign_eq, assign_len]; simp
  have hcov : cover ≠ [] := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil edges hne
    intro h0
    rcases hT e he with h | h <;> simp [h0] at h
  have hb : blocks edges cover ≠ [] := by
    intro h0
    rw [hbl] at h0
    have := congrArg List.length h0
    rw [hlen] at this
    exact hcov (List.length_eq_zero_iff.mp this)
  rw [size_blocks n edges cover hb, sum_blocks, hbl, hlen]
  rw [List.filter_eq_self.mpr]
  intro e he
  rcases hT e he with h | h
  · simp only [List.any_eq_true]; exact ⟨e.1, h, by simp [isEnd]⟩
  · simp only [List.any_eq_true]; exact ⟨e.2, h, by simp [isEnd]⟩

/-- (C3, exact) With at least one edge, every edge with an end in the cover list, no repeated
cover entry, and every cover entry `c` the only cover end of some listed edge (a private edge;
for an edge with distinct ends: its other end is outside the cover): size + 1 = edges + cover
entries. -/
theorem size_eq (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ) (hne : edges ≠ [])
    (hT : ∀ e ∈ edges, e.1 ∈ cover ∨ e.2 ∈ cover) (hnd : cover.Nodup)
    (hpriv : ∀ c ∈ cover, ∃ e ∈ edges, (e.1 = c ∨ e.2 = c) ∧
      ∀ d ∈ cover, (e.1 = d ∨ e.2 = d) → d = c) :
    (coverCircuit n edges cover).size + 1 = edges.length + cover.length := by
  apply size_eq_of_assign n edges cover hne hT
  rw [assign_eq]
  apply assign_pos cover edges [] hnd
  · intro c hc
    obtain ⟨e, he, hce, hd⟩ := hpriv c hc
    exact ⟨e, he, (isEnd_iff c e).mpr hce, fun d hdc hde => hd d hdc ((isEnd_iff d e).mp hde)⟩
  · simp

end CCL

-- copied from FiniteGateBank
namespace FiniteGateBank

open CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover
open CCL (run run_length run_append run_singleton)

open Classical

variable {X J : Type} {n : Nat}

/-- A list of legal gates, relative to n input wires. -/
structure Net (n : Nat) where
  gates : List Gate
  fan : FanInTwo ⟨gates,0⟩
  back : ∀ j (hj : j < gates.length), ∀ i ∈ gates[j].inputs, i < n+j

def empty (n : Nat) : Net n := ⟨[],by simp [FanInTwo],by simp⟩

def Net.cost (p : Net n) := NotBracket.notCount ⟨p.gates,0⟩

def Net.has (p : Net n) (raw : X → List Bool) (f : X → Bool) :=
  ∃ i, i < n+p.gates.length ∧ ∀ x, (run p.gates (raw x)).getD i false = f x

def Grow (raw : X → List Bool) (p q : Net n) (size neg : Nat) : Prop :=
  (∀ f, p.has raw f → q.has raw f) ∧ q.gates.length ≤ p.gates.length+size ∧ q.cost=p.cost+neg

theorem start (raw : X → List Bool) (p : Net n) : Grow raw p p 0 0 := by simp [Grow]

theorem chain {raw : X → List Bool} {p q r : Net n} {a b c d : Nat}
    (pq : Grow raw p q a b) (qr : Grow raw q r c d) : Grow raw p r (a+c) (b+d) :=
  ⟨fun f h => qr.1 f (pq.1 f h),by have := pq.2.1; have := qr.2.1; omega,
    by rw [qr.2.2,pq.2.2,Nat.add_assoc]⟩

theorem allowance {raw : X → List Bool} {p q : Net n} {a b c : Nat}
    (grow : Grow raw p q a b) (le : a≤c) : Grow raw p q c b :=
  ⟨grow.1,grow.2.1.trans (Nat.add_le_add_left le _),grow.2.2⟩

private def extend (p : Net n) (g : Gate)
    (ops : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (ok : ∀ i ∈ g.inputs, i < n+p.gates.length) : Net n where
  gates := p.gates++[g]
  fan := by
    intro v hv
    rcases List.mem_append.mp hv with old | last
    · exact p.fan v old
    · exact (List.mem_singleton.mp last) ▸ ops
  back := by
    intro j hj i hi
    by_cases h : j < p.gates.length
    · rw [List.getElem_append_left h] at hi
      exact p.back j h i hi
    · have len : j=p.gates.length := by simp at hj; omega
      subst j
      simp at hi
      exact ok i hi

private theorem emit {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (g : Gate)
    (ops : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (ok : ∀ i ∈ g.inputs, i < n+p.gates.length) :
    ∃ q, Grow raw p q 1 (if g.op=.not then 1 else 0) ∧
      q.has raw (fun x => g.op.eval (g.inputs.map (fun i => (run p.gates (raw x)).getD i false))) := by
  let q := extend p g ops ok
  have len (x : X) : (run p.gates (raw x)).length=n+p.gates.length := by rw [run_length,width]
  refine ⟨q,⟨?_,by simp [q,extend],?_⟩,n+p.gates.length,by simp [q,extend],?_⟩
  · rintro f ⟨i,hi,read⟩
    refine ⟨i,by simp [q,extend]; omega,?_⟩
    intro x
    change (run (p.gates++[g]) (raw x)).getD i false = _
    rw [run_append,run_singleton,List.getD_append _ _ _ _ ((len x).symm ▸ hi),read]
  · unfold Net.cost NotBracket.notCount
    simp only [q,extend,List.filter_append,List.length_append]
    split <;> simp_all
  · intro x
    change (run (p.gates++[g]) (raw x)).getD (n+p.gates.length) false = _
    rw [run_append,run_singleton,←len x]; simp

theorem binary {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (a b : X → Bool) (ha : p.has raw a) (hb : p.has raw b) (isAnd : Bool) :
    ∃ q, Grow raw p q 1 0 ∧ q.has raw (fun x => if isAnd then a x && b x else a x || b x) := by
  obtain ⟨i,hi,readI⟩ := ha
  obtain ⟨j,hj,readJ⟩ := hb
  let g : Gate := ⟨if isAnd then .and else .or,[i,j]⟩
  obtain ⟨q,grow,w⟩ := emit width p g (by cases isAnd <;> simp [g]) (by simp [g,hi,hj])
  refine ⟨q,by cases isAnd <;> simpa [g] using grow,?_⟩
  convert w using 2 with x
  cases isAnd <;> simp only [g,Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.map_nil,
    CCL.eval_and2,CCL.eval_or2, readI,readJ] <;> rfl

theorem invert {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (a : X → Bool) (ha : p.has raw a) :
    ∃ q, Grow raw p q 1 1 ∧ q.has raw (fun x => !(a x)) := by
  obtain ⟨i,hi,readI⟩ := ha
  let g : Gate := ⟨.not,[i]⟩
  obtain ⟨q,grow,w⟩ := emit width p g (by simp [g]) (by simp [g,hi])
  refine ⟨q,by simpa [g] using grow,?_⟩
  convert w using 2 with x
  change (!(a x)) = (!((run p.gates (raw x)).getD i false))
  rw [readI]

theorem anyList {raw : X → List Bool} (width : ∀ x, (raw x).length=n) (p : Net n)
    (zero : p.has raw (fun _ => false)) (l : List J) (f : J → X → Bool)
    (known : ∀ i ∈ l, p.has raw (f i)) :
    ∃ q, Grow raw p q l.length 0 ∧ q.has raw (fun x => l.any (fun j => f j x)) := by
  induction l with
  | nil => exact ⟨p,start _ _,zero⟩
  | cons j l ih =>
    obtain ⟨q,gq,old⟩ := ih (fun i hi => known i (by simp [hi]))
    obtain ⟨r,gr,ans⟩ := binary width q _ _ (gq.1 _ (known j (by simp))) old false
    exact ⟨r,chain gq gr,by simpa [List.any_cons] using ans⟩

/-- Append a bounded implementation for every requested output, keeping all earlier wires available. -/
theorem batch {raw : X → List Bool} (p : Net n) (l : List J) (f : J → X → Bool) (s z : Nat)
    (build : ∀ j ∈ l, ∀ q : Net n, (∀ a, p.has raw a → q.has raw a) →
      ∃ r, Grow raw q r s z ∧ r.has raw (f j)) :
    ∃ r, Grow raw p r (l.length*s) (l.length*z) ∧ ∀ j ∈ l, r.has raw (f j) := by
  induction l with
  | nil => exact ⟨p,by simpa using start raw p,by simp⟩
  | cons j l ih =>
    obtain ⟨q,gq,old⟩ := ih (fun i hi => build i (by simp [hi]))
    obtain ⟨r,gr,ans⟩ := build j (by simp) q gq.1
    refine ⟨r,by simpa [Nat.succ_mul] using chain gq gr,?_⟩
    intro i mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact ans
    · exact gr.1 _ (old i h)

theorem Net.readsBack (p : Net n) : ReadsBack n ⟨p.gates,0⟩ := by
  intro j hj i hi
  exact p.back j hj i (by simpa [gateAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj] using hi)

end FiniteGateBank

-- copied from LowMergeWires
/-!
# Wire lemmas for the low-merge inequality

The fold inside `Circuit.wires`: initial segment, length, the value of a gate wire from the wires it
reads (a read at or above the gate's own index is `false`), and monotonicity of AND/OR folds.
-/

namespace LMW
open PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

/-- One gate step of the fold. -/
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

theorem fold_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, gs.foldl step w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (step w g)
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    rw [List.foldl_cons, ht]; simp [step]

theorem fold_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := fold_prefix gs w
  rw [ht]; simp [hl]

theorem fold_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := fold_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem fold_getD_ge (gs : List Gate) (w : List Bool) (i : ℕ)
    (h : w.length + gs.length ≤ i) : (gs.foldl step w).getD i false = false := by
  rw [List.getD_eq_default]; rw [fold_length]; exact h

/-- The value read from wire `i` by gate number `j` on input `x`. -/
def rd (C : Circuit) (x : List Bool) (g i : ℕ) : Bool :=
  if i < g then (C.wires x).getD i false else false

theorem wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.gates.length := fold_length _ _

theorem wires_input (C : Circuit) (x : List Bool) (i : ℕ) (h : i < x.length) :
    (C.wires x).getD i false = x.getD i false := fold_getD_lt _ _ _ h

theorem wires_gate (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false
      = C.gates[j].op.eval (C.gates[j].inputs.map fun i => rd C x (x.length + j) i) := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    simp
  set A := (C.gates.take j).foldl step x with hA
  have hAl : A.length = x.length + j := by
    rw [hA, fold_length]; simp; omega
  have hw : C.wires x = (C.gates.drop (j + 1)).foldl step (step A C.gates[j]) := by
    rw [wires_eq]
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hreadA : ∀ i, A.getD i false = rd C x (x.length + j) i := by
    intro i
    unfold rd
    by_cases hi : i < x.length + j
    · rw [if_pos hi, hw, fold_getD_lt _ (step A C.gates[j]) i (by simp [step]; omega), step,
        List.getD_append _ _ _ _ (by omega)]
    · rw [if_neg hi, List.getD_eq_default]; omega
  rw [hw, fold_getD_lt _ _ _ (by simp [step]; omega), step,
    List.getD_append_right _ _ _ _ (by omega)]
  simp only [hAl, Nat.sub_self]
  simp only [List.getD_cons_zero]
  congr 1
  exact List.map_congr_left (fun i _ => hreadA i)

/-! ## Monotonicity -/

/-- Pointwise order on Bool lists read through `getD`. -/
def LeL (a b : List Bool) : Prop := ∀ i, a.getD i false = true → b.getD i false = true

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (l : List ℕ)
    (f f' : ℕ → Bool) (h : ∀ i, f i = true → f' i = true) :
    op.eval (l.map f) = true → op.eval (l.map f') = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    intro H x hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact h i (H (f i) ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨x, ⟨i, hi, rfl⟩, hx⟩
    exact ⟨f' i, ⟨i, hi, rfl⟩, h i hx⟩

theorem fold_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ a b : List Bool, a.length = b.length → LeL a b →
      LeL (gs.foldl step a) (gs.foldl step b) := by
  induction gs with
  | nil => intro a b _ h; exact h
  | cons g gs ih =>
    intro a b hl h
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    · simp [step, hl]
    · intro i hi
      unfold step at hi ⊢
      by_cases hia : i < a.length
      · rw [List.getD_append _ _ _ _ hia] at hi
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h i hi
      · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
        rw [List.getD_append_right _ _ _ _ (by omega)]
        rw [← hl]
        by_cases he : i - a.length = 0
        · rw [he] at hi ⊢
          simp only [List.getD_cons_zero] at hi ⊢
          exact eval_mono g.op (hgs g List.mem_cons_self) _ _ _ (fun k => h k) hi
        · obtain ⟨m, hm⟩ : ∃ m, i - a.length = m + 1 := ⟨i - a.length - 1, by omega⟩
          rw [hm] at hi; simp at hi

theorem wires_mono (C : Circuit) (hC : IsMonotoneCircuit C) (a b : List Bool)
    (hl : a.length = b.length) (h : LeL a b) : LeL (C.wires a) (C.wires b) :=
  fold_mono C.gates hC a b hl h

end LMW

-- copied from GraphInversionSeeds
namespace GraphInversionSeeds

abbrev I (n : Nat) := Fin n
abbrev Edge (n : Nat) := I n × I n
abbrev F (n : Nat) := (I n → Bool) → Bool

abbrev pos (i : I n) : F n := fun x => x i
abbrev neg (i : I n) : F n := fun x => !(x i)
abbrev eqBit (e : Edge n) : F n := fun x => x e.1 == x e.2
abbrev xorBit (e : Edge n) : F n := fun x => xor (x e.1) (x e.2)
abbrev zz (e : Edge n) : F n := fun x => !(x e.1) && !(x e.2)
abbrev oz (e : Edge n) : F n := fun x => x e.1 && !(x e.2)
abbrev zo (e : Edge n) : F n := fun x => !(x e.1) && x e.2

noncomputable def raw (E : Finset (Edge n)) : Finset (F n) := by
  classical
  exact {fun _ => false,fun _ => true} ∪ Finset.univ.image pos ∪ E.image eqBit ∪ E.image xorBit
noncomputable def target (E : Finset (Edge n)) : Finset (F n) := by
  classical
  exact Finset.univ.image neg ∪ E.image zz ∪ E.image oz ∪ E.image zo

private abbrev bAnd {X : Type} (x y : X → Bool) : X → Bool := fun a => x a && y a
private abbrev bOr {X : Type} (x y : X → Bool) : X → Bool := fun a => x a || y a

def hits (E : Finset (Edge n)) (S : Finset (I n)) : Prop :=
  ∀ C : Finset (I n), C.Nonempty → (∀ e∈E, e.1∈C ↔ e.2∈C) →
    ∃ i∈C, i∈S

def sampleStep {X : Type} (U : Finset (X → Bool)) (z : X → Bool) : Prop :=
  ∃ x∈U, ∃ y∈U, z=bAnd x y ∨ z=bOr x y

abbrev Step (U : Finset (F n)) (z : F n) := sampleStep U z

theorem grow (E : Finset (Edge n)) (S : Finset (I n))
    (D U : Finset (F n)) (cover : hits E S) (rawIn : raw E ⊆ U)
    (targetIn : target E ⊆ D) (seeds : ∀ i∈S, neg i∈U)
    (stable : ∀ z∈D, Step U z → z∈U) : target E ⊆ U := by
  classical
  have input (i : I n) : pos i∈U := rawIn (by simp [raw])
  have same (e) (he : e∈E) : eqBit e∈U := rawIn (by simp only [raw,Finset.mem_union]; exact Or.inl (Or.inr (Finset.mem_image_of_mem _ he)))
  have diff (e) (he : e∈E) : xorBit e∈U := rawIn (by simp only [raw,Finset.mem_union]; exact Or.inr (Finset.mem_image_of_mem _ he))
  have mkAnd {x y z : F n} (hx : x∈U) (hy : y∈U) (hz : z∈target E)
      (eq : z=bAnd x y) : z∈U := stable z (targetIn hz) ⟨x,hx,y,hy,Or.inl eq⟩
  have mkOr {x y z : F n} (hx : x∈U) (hy : y∈U) (hz : z∈target E)
      (eq : z=bOr x y) : z∈U := stable z (targetIn hz) ⟨x,hx,y,hy,Or.inr eq⟩
  have first (e) (he : e∈E) : oz e∈U :=
    mkAnd (input e.1) (diff e he) (by simp only [target,Finset.mem_union]; exact Or.inl (Or.inr (Finset.mem_image_of_mem _ he))) (by
      funext x; cases h : x e.1 <;> cases k : x e.2 <;> simp [oz,pos,bAnd,xorBit,h,k])
  have second (e) (he : e∈E) : zo e∈U :=
    mkAnd (input e.2) (diff e he) (by simp only [target,Finset.mem_union]; exact Or.inr (Finset.mem_image_of_mem _ he)) (by
      funext x; cases h : x e.1 <;> cases k : x e.2 <;> simp [zo,pos,bAnd,xorBit,h,k])
  have zeroLeft (e) (he : e∈E) (hi : neg e.1∈U) : zz e∈U :=
    mkAnd hi (same e he) (by simp only [target,Finset.mem_union]; exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ he)))) (by
      funext x; cases h : x e.1 <;> cases k : x e.2 <;> simp [zz,neg,bAnd,eqBit,h,k])
  have zeroRight (e) (he : e∈E) (hi : neg e.2∈U) : zz e∈U :=
    mkAnd hi (same e he) (by simp only [target,Finset.mem_union]; exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ he)))) (by
      funext x; cases h : x e.1 <;> cases k : x e.2 <;> simp [zz,neg,bAnd,eqBit,h,k])
  have spread (e) (he : e∈E) : neg e.1∈U ↔ neg e.2∈U := by
    constructor
    · intro h
      exact mkOr (zeroLeft e he h) (first e he) (by simp [target]) (by
        funext x; cases h : x e.1 <;> cases k : x e.2 <;> simp [neg,bOr,zz,oz,h,k])
    · intro h
      exact mkOr (zeroRight e he h) (second e he) (by simp [target]) (by
        funext x; cases h : x e.1 <;> cases k : x e.2 <;> simp [neg,bOr,zz,zo,h,k])
  have all (i : I n) : neg i∈U := by
    by_contra absent
    let C := Finset.univ.filter (fun j : I n => neg j∉U)
    have mem (j) : j∈C ↔ neg j∉U := by simp [C]
    obtain ⟨j,hj,hs⟩ := cover C ⟨i,(mem i).mpr absent⟩
      (fun e he => (mem _).trans ((not_congr (spread e he)).trans (mem _).symm))
    exact (mem j).mp hj (seeds j hs)
  intro z hz
  simp only [target,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hz
  rcases hz with (((⟨i,rfl⟩|⟨e,he,rfl⟩)|⟨e,he,rfl⟩)|⟨e,he,rfl⟩)
  · exact all _
  · exact zeroLeft e he (all _)
  · exact first _ he
  · exact second _ he

private theorem obstruction (E : Finset (Edge n)) (S C : Finset (I n))
    (closed : ∀ e∈E, e.1∈C ↔ e.2∈C) (miss : ∀ i∈C, i∉S) :
    ∃ a b : I n → Bool,
      (∀ z∈raw E, z a = true → z b = true) ∧
      (∀ i∈S, neg i a = true → neg i b = true) ∧
      ∀ i∈C, neg i a = true ∧ neg i b = false := by
  classical
  let b := fun i => decide (i∈C)
  have agree (e) (he : e∈E) : b e.1=b e.2 := by simp [b,closed e he]
  refine ⟨fun _ => false,b,?_,?_,?_⟩
  · intro z hz
    simp only [raw,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_image,Finset.mem_univ,true_and] at hz
    rcases hz with ((((rfl|rfl)|⟨i,rfl⟩)|⟨e,he,rfl⟩)|⟨e,he,rfl⟩)
    · simp
    · simp
    · simp [pos]
    · simp [eqBit,agree e he]
    · simp [xorBit]
  · intro i hi
    have out : i∉C := fun h => miss i h hi
    simp [neg,b,out]
  · intro i hi
    simp [neg,b,hi]

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity FiniteGateBank
open Classical

abbrev sampleRow {X : Type} (L : List (X → Bool)) (x : X) := L.map (fun f => f x)
def sampleFits {X : Type} (L : List (X → Bool)) (T : Finset (X → Bool)) (p : Nat) : Prop :=
  ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
    C.output < L.length+C.size ∧ C.size≤p ∧
    ∀ f∈T, ∃ i<L.length+C.size, ∀ x, (C.wires (sampleRow L x)).getD i false=f x

private theorem emitAll {X : Type} [DecidableEq (X → Bool)] (L : List (X → Bool)) (T : Finset (X → Bool))
    (closed : ∀ U, L.toFinset⊆U → (∀ z∈T, sampleStep U z → z∈U) → T⊆U)
    (U : Finset (X → Bool)) (base : L.toFinset⊆U) (net : Net L.length)
    (live : ∀ f∈U, net.has (sampleRow L) f) :
    ∃ net' : Net L.length, net'.cost=net.cost ∧ net'.gates.length≤net.gates.length+(T\U).card ∧
      ∀ f∈T, net'.has (sampleRow L) f := by
  by_cases doneT : T⊆U
  · exact ⟨net,rfl,by omega,fun f hf => live f (doneT hf)⟩
  have advance : ∃ z∈T, z∉U ∧ sampleStep U z := by
    by_contra! none
    exact doneT (closed U base (fun z hz step => by by_contra h; exact none z hz h step))
  obtain ⟨z,hz,fresh,x,hx,y,hy,op⟩ := advance
  have build : ∃ q, Grow (sampleRow L) net q 1 0 ∧ q.has (sampleRow L) z := by
    rcases op with rfl|rfl
    · simpa only [if_true] using binary (raw := sampleRow L) (fun _ => by simp [sampleRow]) net x y (live x hx) (live y hy) true
    · simpa only [Bool.false_eq_true,if_false] using binary (raw := sampleRow L) (fun _ => by simp [sampleRow]) net x y (live x hx) (live y hy) false
  obtain ⟨q,progress,hzq⟩ := build
  have diff : T \ insert z U=(T\U).erase z := by ext i; simp; tauto
  have one : (T\insert z U).card+1=(T\U).card := by
    rw [diff]; exact Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hz,fresh⟩)
  obtain ⟨r,hr,size,done⟩ := emitAll L T closed (insert z U) (base.trans (Finset.subset_insert _ _)) q
    (fun v hv => (Finset.mem_insert.mp hv).elim (fun eq => eq ▸ hzq) (fun h => progress.1 _ (live v h)))
  exact ⟨r,by simpa [progress.2.2] using hr,by have inc := progress.2.1; omega,done⟩
termination_by (T\U).card

theorem tightBuild {X : Type} [DecidableEq (X → Bool)] (L : List (X → Bool)) (T : Finset (X → Bool)) (nonempty : 0<L.length)
    (closed : ∀ U, L.toFinset⊆U → (∀ z∈T, sampleStep U z → z∈U) → T⊆U) :
    sampleFits L T (T\L.toFinset).card := by
  have base (f) (hf : f∈L.toFinset) : (empty L.length).has (sampleRow L) f := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hf)
    refine ⟨i,by simpa [empty] using hi,?_⟩
    intro x
    change (sampleRow L x).getD i false = f x
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simpa [sampleRow] using congrFun he x
  obtain ⟨q,cost,size,all⟩ := emitAll L T closed L.toFinset (by rfl) (empty L.length) base
  let C : Circuit := ⟨q.gates,0⟩
  have no : (C.gates.filter (fun g => decide (g.op=GateOp.not)))=[] := by
    apply List.length_eq_zero_iff.mp
    simpa [C,Net.cost,NotBracket.notCount,empty] using cost
  have positive : Monotone2 C := by
    intro g hg
    have types := q.fan g hg
    have hn : g.op ≠ GateOp.not := by
      intro bad
      have h : g∈C.gates.filter (fun t => decide (t.op=GateOp.not)) := by simp [hg,bad]
      rw [no] at h
      simp at h
    simpa [Set.mem_insert_iff,Set.mem_singleton_iff,hn] using types
  exact ⟨C,positive,q.readsBack,by change 0<L.length+_; omega,by simpa [C,Circuit.size,empty] using size,all⟩

theorem countMissing {X : Type} [DecidableEq (X → Bool)] (L : List (X → Bool)) (T : Finset (X → Bool)) {p} (h : sampleFits L T p) :
    (T\L.toFinset).card≤p := by
  obtain ⟨C,_,_,_,size,all⟩ := h
  let added (j : Fin C.size) : X → Bool := fun x => (C.wires (sampleRow L x)).getD (L.length+j.val) false
  have sub : T\L.toFinset ⊆ Finset.univ.image added := by
    intro f hf
    obtain ⟨present,missing⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨i,hi,he⟩ := all f present
    by_cases input : i<L.length
    · have eq : L[i]=f := by
        funext x
        obtain ⟨tail,old,_⟩ := CCL.run_prefix C.gates (sampleRow L x)
        have q := he x
        rw [CCL.wires_eq,old,List.getD_append _ _ _ _ (by simpa using input),
          List.getD_eq_getElem _ _ (by simpa using input)] at q
        simpa [sampleRow] using q
      exact False.elim (missing (List.mem_toFinset.mpr (eq ▸ List.getElem_mem input)))
    · refine Finset.mem_image.mpr ⟨⟨i-L.length,by omega⟩,Finset.mem_univ _,?_⟩
      funext x
      simpa [added,show L.length+(i-L.length)=i by omega] using he x
  exact (Finset.card_le_card sub).trans ((Finset.card_image_le.trans (by simp)).trans size)

abbrev row (L : List (F n)) (x : I n → Bool) := sampleRow L x
abbrev fits (L : List (F n)) (T : Finset (F n)) (p : Nat) := sampleFits L T p

private theorem lower (E : Finset (Edge n)) (S : Finset (I n)) (L : List (F n))
    (inputs : L.toFinset=raw E ∪ S.image neg) {p} (fit : fits L (target E) p) : hits E S := by
  intro C nonempty closed
  by_contra! miss
  obtain ⟨a,b,base,seed,drops⟩ := obstruction E S C closed miss
  obtain ⟨D,mono,_,_,_,reads⟩ := fit
  have ordered : LMW.LeL (row L a) (row L b) := by
    intro i
    by_cases h : i<L.length
    · simp only [row,List.getD_eq_getElem _ _ (by simpa using h : i<(row L a).length),
        List.getD_eq_getElem _ _ (by simpa using h : i<(row L b).length), List.getElem_map]
      have mem : L[i]∈raw E ∪ S.image neg := inputs ▸ List.mem_toFinset.mpr (List.getElem_mem h)
      rcases Finset.mem_union.mp mem with hr|hs
      · exact base _ hr
      · obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hs
        rw [←eq]
        exact seed j hj
    · simp [row,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h)]
  obtain ⟨i,hi⟩ := nonempty
  obtain ⟨j,_,read⟩ := reads (neg i) (by simp [target])
  have m := LMW.wires_mono D (fun g hg => (mono g hg).1) (row L a) (row L b) (by simp) ordered j
  rw [read a,read b,(drops i hi).1,(drops i hi).2] at m
  simp at m

theorem exactBudget (E : Finset (Edge n)) (S : Finset (I n)) (L : List (F n))
    (inputs : L.toFinset=raw E ∪ S.image neg) (p : Nat) :
    fits L (target E) p ↔ hits E S ∧ ((target E)\L.toFinset).card≤p := by
  refine ⟨fun h => ⟨lower E S L inputs h,countMissing (X:=I n → Bool) L (target E) h⟩,?_⟩
  rintro ⟨cover,budget⟩
  have nonempty : 0<L.length := by
    obtain ⟨f,hf⟩ : L.toFinset.Nonempty := ⟨fun _ => false,by rw [inputs]; simp [raw]⟩
    exact List.length_pos_of_mem (List.mem_toFinset.mp hf)
  obtain ⟨D,hm,hr,ho,sz,all⟩ := tightBuild L (target E) nonempty (by
    intro U hU stable
    rw [inputs] at hU
    exact grow E S (target E) U cover (Finset.union_subset_iff.mp hU).1 (by rfl)
      (fun i hi => (Finset.union_subset_iff.mp hU).2 (Finset.mem_image_of_mem _ hi)) stable)
  exact ⟨D,hm,hr,ho,sz.trans budget,all⟩

private noncomputable def signature (f : F n) : Bool × Bool × Finset (I n) × Finset (I n) :=
  (f (fun _ => false), f (fun _ => true),
   Finset.univ.filter (fun j => f (fun i => decide (i=j)) ≠ f (fun _ => false)),
   Finset.univ.filter (fun j => f (fun i => decide (i≠j)) ≠ f (fun _ => true)))

private theorem sigConst (b : Bool) : signature (n:=n) (fun _ => b) = (b,b,∅,∅) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rfl
  · rfl
  · ext j
    simp [signature]
  · ext j
    simp [signature]

private theorem sigPos (i : I n) : signature (n:=n) (pos i) = (false,true,{i},{i}) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rfl
  · rfl
  · ext j
    by_cases h : i=j <;> simp_all [signature,pos] <;> grind
  · ext j
    by_cases h : i=j <;> simp_all [signature,pos] <;> grind

private theorem sigNeg (i : I n) : signature (n:=n) (neg i) = (true,false,{i},{i}) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rfl
  · rfl
  · ext j
    by_cases h : i=j <;> simp_all [signature,neg] <;> grind
  · ext j
    by_cases h : i=j <;> simp_all [signature,neg] <;> grind

private theorem sigSame (e : Edge n) (h : e.1≠e.2) : signature (n:=n) (eqBit e) = (true,true,{e.1,e.2},{e.1,e.2}) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rfl
  · rfl
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,eqBit] <;> grind
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,eqBit] <;> grind

private theorem sigDiff (e : Edge n) (h : e.1≠e.2) : signature (n:=n) (xorBit e) = (false,false,{e.1,e.2},{e.1,e.2}) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rfl
  · rfl
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,xorBit] <;> grind
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,xorBit] <;> grind

private theorem sigZero (e : Edge n) (h : e.1≠e.2) : signature (n:=n) (zz e) = (true,false,{e.1,e.2},∅) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rfl
  · rfl
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,zz] <;> grind
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,zz] <;> grind

private theorem sigLeft (e : Edge n) (h : e.1≠e.2) : signature (n:=n) (oz e) = (false,false,{e.1},{e.2}) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rfl
  · rfl
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,oz] <;> grind
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,oz] <;> grind

private theorem sigRight (e : Edge n) (h : e.1≠e.2) : signature (n:=n) (zo e) = (false,false,{e.2},{e.1}) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rfl
  · rfl
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,zo] <;> grind
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,zo] <;> grind

private noncomputable def tag (f : F n) : Nat :=
  let z := signature f
  if z.1 then (if z.2.1 then 0 else if z.2.2.2.Nonempty then 1 else 2)
  else if z.2.1 then 0 else if z.2.2.1.card=1 then 3 else 0

private theorem negInj : Function.Injective (neg (n:=n)) := by
  intro i j same
  have h := congrArg signature same
  simpa [sigNeg] using h

theorem countTargets (E : Finset (Edge n)) (sorted : ∀ e∈E, e.1<e.2) (S : Finset (I n)) :
    ((target E) \ (raw E ∪ S.image neg)).card = n + 3*E.card - S.card := by
  classical
  have ne (e) (he : e∈E) := ne_of_lt (sorted e he)
  have zeroTag (e) (he : e∈E) : tag (zz e)=2 := by simp [tag,sigZero e (ne e he)]
  have leftTag (e) (he : e∈E) : tag (oz e)=3 := by simp [tag,sigLeft e (ne e he)]
  have rightTag (e) (he : e∈E) : tag (zo e)=3 := by simp [tag,sigRight e (ne e he)]
  have negTag (i : I n) : tag (neg i)=1 := by simp [tag,sigNeg]
  have rawTag (f) (hf : f∈raw E) : tag f=0 := by
    simp only [raw,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,
      Finset.mem_univ,true_and] at hf
    rcases hf with ((((rfl|rfl)|⟨i,rfl⟩)|⟨e,he,rfl⟩)|⟨e,he,rfl⟩)
    · simp [tag,sigConst]
    · simp [tag,sigConst]
    · simp [tag,sigPos]
    · simp [tag,sigSame e (ne e he)]
    · simp [tag,sigDiff e (ne e he),ne e he]
  have zeroInj : Set.InjOn zz (E : Set (Edge n)) := by
    intro e he d hd eq
    have hs := congrArg (fun z => (signature z).2.2.1) eq
    simp only [sigZero e (ne e he),sigZero d (ne d hd)] at hs
    have ha : e.1∈({d.1,d.2}:Finset (I n)) := hs ▸ Finset.mem_insert_self _ _
    have hb : e.2∈({d.1,d.2}:Finset (I n)) := hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    have ea := sorted e he
    have eb := sorted d hd
    apply Prod.ext <;> apply Fin.ext <;> simp only [Fin.ext_iff] at ha hb <;> change e.1.val < e.2.val at ea <;> change d.1.val < d.2.val at eb <;> omega
  have leftInj : Set.InjOn oz (E : Set (Edge n)) := by
    intro e he d hd eq
    have h := congrArg signature eq
    simp [sigLeft e (ne e he),sigLeft d (ne d hd)] at h
    exact Prod.ext h.1 h.2
  have rightInj : Set.InjOn zo (E : Set (Edge n)) := by
    intro e he d hd eq
    have h := congrArg signature eq
    simp [sigRight e (ne e he),sigRight d (ne d hd)] at h
    exact Prod.ext h.2 h.1
  let V := Finset.univ.image (neg (n:=n))
  let Z := E.image zz
  let A := E.image oz
  let B := E.image zo
  have vTag f (hf : f∈V) : tag f=1 := by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf; exact negTag i
  have zTag f (hf : f∈Z) : tag f=2 := by obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf; exact zeroTag e he
  have aTag f (hf : f∈A) : tag f=3 := by obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf; exact leftTag e he
  have bTag f (hf : f∈B) : tag f=3 := by obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf; exact rightTag e he
  have diffAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro f ha hb
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp hb
    have h := congrArg signature eq
    simp [sigLeft e (ne e he),sigRight d (ne d hd)] at h
    have ea := sorted e he
    have da := sorted d hd
    obtain ⟨ha,hb⟩ := h
    rw [←ha,←hb] at ea
    exact (lt_asymm ea da)
  have dvz : Disjoint V Z := Finset.disjoint_left.mpr (fun {f} h k => by have := vTag f h; have := zTag f k; omega)
  have dva : Disjoint (V∪Z) A := by
    apply Finset.disjoint_left.mpr
    intro f hx hy
    have := aTag _ hy
    rcases Finset.mem_union.mp hx with h|h
    · have := vTag _ h; omega
    · have := zTag _ h; omega
  have dvb : Disjoint (V∪Z∪A) B := by
    apply Finset.disjoint_left.mpr
    intro f hx hy
    have := bTag _ hy
    rcases Finset.mem_union.mp hx with h|h
    · rcases Finset.mem_union.mp h with h|h
      · have := vTag _ h; omega
      · have := zTag _ h; omega
    · exact Finset.disjoint_left.mp diffAB h hy
  have ct : (target E).card=n+3*E.card := by
    change (V∪Z∪A∪B).card=_
    rw [Finset.card_union_of_disjoint dvb,Finset.card_union_of_disjoint dva,Finset.card_union_of_disjoint dvz]
    simp only [V,Z,A,B,Finset.card_image_of_injective _ negInj,Finset.card_image_of_injOn zeroInj,
      Finset.card_image_of_injOn leftInj,Finset.card_image_of_injOn rightInj,Finset.card_univ,Fintype.card_fin]
    omega
  have disj : Disjoint (target E) (raw E) := by
    apply Finset.disjoint_left.mpr
    intro f ht hr
    have h0 := rawTag _ hr
    change f∈V∪Z∪A∪B at ht
    simp only [Finset.mem_union] at ht
    rcases ht with (((h|h)|h)|h)
    · have := vTag _ h; omega
    · have := zTag _ h; omega
    · have := aTag _ h; omega
    · have := bTag _ h; omega
  have sub : S.image neg ⊆ target E := by
    rintro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    simp [target]
  have drop : target E \ (raw E ∪ S.image neg) = target E \ S.image neg := by
    ext f
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun h => ⟨h.1,fun v => h.2 (Or.inr v)⟩,fun h => ⟨h.1,fun v => v.elim
      (Finset.disjoint_left.mp disj h.1) h.2⟩⟩
  rw [drop,Finset.card_sdiff_of_subset sub,ct,Finset.card_image_of_injective _ negInj]

set_option maxHeartbeats 1000000 in
theorem criterion :
∀ (n : Nat) (E : Finset (Fin n × Fin n)), (∀ e ∈ E, e.1 < e.2) →
  ∀ (S : Finset (Fin n)),
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let F := (Fin n → Bool) → Bool
  let bit := fun (i : Fin n) (x : Fin n → Bool) => x i
  let inv := fun (i : Fin n) (x : Fin n → Bool) => !(x i)
  let eqBit := fun (e : Fin n × Fin n) (x : Fin n → Bool) => x e.1 == x e.2
  let diff := fun (e : Fin n × Fin n) (x : Fin n → Bool) => xor (x e.1) (x e.2)
  let raw : Finset F := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit ∪ E.image eqBit ∪ E.image diff
  let starts := raw ∪ S.image inv
  let demand : Finset F := Finset.univ.image inv ∪
    E.image (fun e x => !(x e.1) && !(x e.2)) ∪ E.image (fun e x => x e.1 && !(x e.2)) ∪
    E.image (fun e x => !(x e.1) && x e.2)
  let hit := ∀ C : Finset (Fin n), C.Nonempty → (∀ e∈E, e.1∈C ↔ e.2∈C) → ∃ i∈C, i∈S
  (demand \ starts).card = n+3*E.card-S.card ∧
  ∀ (L : List F), L.toFinset = starts → ∀ p : Nat,
    (∃ D : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length D ∧
      D.output < L.length+D.size ∧ D.size ≤ p ∧
      ∀ f∈demand, ∃ i<L.length+D.size, ∀ x, (D.wires (L.map (fun z => z x))).getD i false = f x) ↔
    hit ∧ n+3*E.card-S.card ≤ p
:= by
  intro n E sorted S
  dsimp only
  have count := countTargets E sorted S
  dsimp only [target,raw,pos,neg,eqBit,xorBit,zz,oz,zo] at count
  constructor
  · convert! count using 0 <;> congr! <;> apply Subsingleton.elim
  intro L h p
  have inputs : L.toFinset = raw E ∪ S.image neg := by
    dsimp only [raw,pos,neg,eqBit,xorBit]
    convert! h using 0 <;> congr! <;> apply Subsingleton.elim
  have bound := exactBudget E S L inputs p
  rw [inputs,countTargets E sorted S] at bound
  dsimp only [fits,sampleFits,target,neg,zz,oz,zo,row,sampleRow,hits] at bound
  convert! bound using 0 <;> congr! <;> apply Subsingleton.elim

end GraphInversionSeeds

-- copied from GraphSeedSamples
namespace GraphSeedSamples

open Classical CircuitLowerBounds MetaComplexity FiniteGateBank

abbrev Word (n : Nat) := Finset (Fin n)
abbrev Test (n : Nat) := Word n → Bool

def row (L : List (Test n)) (x : Word n) := L.map (fun f => f x)
def ordered (L : List (Test n)) (x y : Word n) := ∀ f∈L, f x=true → f y=true

def fits (A : Finset (Word n)) (L : List (Test n)) (T : Finset (Test n)) :=
  ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧ C.output<L.length+C.size ∧
    ∀ f∈T, ∃ j<L.length+C.size, ∀ x∈A, (C.wires (row L x)).getD j false=f x

private theorem everyList {X J : Type} {w : Nat} {r : X → List Bool}
    (width : ∀ x,(r x).length=w) (p : Net w) (one : p.has r (fun _ => true))
    (l : List J) (f : J → X → Bool) (live : ∀ i∈l,p.has r (f i)) :
    ∃ q, Grow r p q l.length 0 ∧ q.has r (fun x => l.all (fun j => f j x)) := by
  induction l with
  | nil => exact ⟨p,start _ _,one⟩
  | cons i l ih =>
    obtain ⟨q,g,old⟩ := ih (fun j hj => live j (by simp [hj]))
    obtain ⟨s,k,out⟩ := binary width q _ _ (g.1 _ (live i (by simp))) old true
    exact ⟨s,chain g k,by simpa [List.all_cons] using out⟩

private theorem interpolation (A : Finset (Word n)) (L : List (Test n)) (T : Finset (Test n))
    (zero : (fun _ => false)∈L) (one : (fun _ => true)∈L) :
    fits A L T ↔ ∀ x∈A, ∀ y∈A, ordered L x y → ∀ f∈T, f x=true → f y=true := by
  constructor
  · rintro ⟨C,mono,_,_,get⟩ x hx y hy ord f hf fv
    obtain ⟨j,_,val⟩ := get f hf
    have le : LMW.LeL (row L x) (row L y) := by
      intro i
      by_cases h : i<L.length
      · rw [List.getD_eq_getElem _ _ (by simpa [row] using h : i<(row L x).length),
          List.getD_eq_getElem _ _ (by simpa [row] using h : i<(row L y).length)]
        simpa [row] using ord L[i] (List.getElem_mem h)
      · simp [row,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h)]
    have imp := LMW.wires_mono C (fun g hg => (mono g hg).1) _ _ (by simp [row]) le j
    rw [val x hx,val y hy] at imp
    exact imp fv
  · intro mono
    let r := fun x : A => row L x.val
    have width (x : A) : (r x).length=L.length := by simp [r,row]
    let p := empty L.length
    have inp (f : Test n) (hf : f∈L) : p.has r (fun x => f x.val) := by
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hf
      refine ⟨i,by simpa [p,empty] using hi,?_⟩
      intro x
      change (row L x.val).getD i false = f x.val
      rw [List.getD_eq_getElem _ _ (by simpa [row] using hi)]
      simpa [row] using congrFun he x.val
    let U := A.toList
    let term := fun (x : Word n) (y : A) => (L.filter (fun f => f x)).all (fun f => f y.val)
    have termIff (x : Word n) (y : A) : term x y=true ↔ ordered L x y := by
      simp only [term,ordered,List.all_eq_true,List.mem_filter,and_imp]
    obtain ⟨q,cq,allTerms⟩ := batch (raw:=r) p U term L.length 0 (by
      intro x _ net keep
      obtain ⟨s,gs,out⟩ := everyList width net (keep _ (inp _ one)) (L.filter (fun f => f x))
        (fun f y => f y.val) (fun f hf => keep _ (inp f (List.mem_filter.mp hf).1))
      exact ⟨s,allowance gs (List.length_filter_le ..),out⟩)
    obtain ⟨s,cs,allOut⟩ := batch (raw:=r) q T.toList (fun f (x : A) => f x.val) U.length 0 (by
      intro f hf net keep
      obtain ⟨v,gv,out⟩ := anyList width net (keep _ (cq.1 _ (inp _ zero))) (U.filter f) term
        (fun x hx => keep _ (allTerms x (List.mem_filter.mp hx).1))
      refine ⟨v,allowance gv (List.length_filter_le ..),?_⟩
      have eq : (fun y : A => (U.filter f).any (fun x => term x y)) = fun y => f y.val := by
        funext y
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true]
        constructor
        · rintro ⟨x,hx,holds⟩
          obtain ⟨a,b⟩ := List.mem_filter.mp hx
          exact mono x (by simpa [U] using a) y.val y.property ((termIff x y).mp holds) f
            (by simpa using hf) b
        · intro b
          exact ⟨y.val,List.mem_filter.mpr ⟨by simpa [U] using y.property,b⟩,
            (termIff _ _).mpr (fun _ _ => id)⟩
      exact eq ▸ out)
    let C : Circuit := ⟨s.gates,0⟩
    have cost : s.cost=0 := by rw [cs.2.2,cq.2.2]; simp [p,empty,Net.cost,NotBracket.notCount]
    have no : (C.gates.filter (fun g => decide (g.op=GateOp.not)))=[] := by
      apply List.length_eq_zero_iff.mp
      simpa [C,Net.cost,NotBracket.notCount] using cost
    refine ⟨C,?_,s.readsBack,by have := List.length_pos_of_mem zero; change 0<L.length+_; omega,?_⟩
    · intro g hg
      have ops := s.fan g hg
      have notGate : g.op≠GateOp.not := by
        intro h
        have m : g∈C.gates.filter (fun t => decide (t.op=GateOp.not)) := by simp [hg,h]
        rw [no] at m
        simp at m
      simpa [Set.mem_insert_iff,Set.mem_singleton_iff,notGate] using ops
    · intro f hf
      obtain ⟨j,hj,h⟩ := allOut f (by simpa using hf)
      exact ⟨j,hj,fun x hx => h ⟨x,hx⟩⟩

abbrev Edge (n : Nat) := Fin n × Fin n
def bit (i : Fin n) (x : Word n) := decide (i∈x)
def inv (i : Fin n) (x : Word n) := decide (i∉x)
def same (e : Edge n) (x : Word n) := decide (e.1∈x ↔ e.2∈x)
def cross (e : Edge n) (x : Word n) := !(same e x)

noncomputable def bank (E : Finset (Edge n)) (S : Word n) : Finset (Test n) :=
  {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪ E.image same ∪ E.image cross ∪ S.image inv

def closed (E : Finset (Edge n)) (V : Word n) := ∀ e∈E, e.1∈V ↔ e.2∈V

private theorem orderIff (E : Finset (Edge n)) (S x y : Word n) :
    ordered (bank E S).toList x y ↔ x⊆y ∧ closed E (y\x) ∧ Disjoint (y\x) S := by
  classical
  constructor
  · intro ord
    have raw (f) (hf : f∈bank E S) := ord f (by simpa using hf)
    have sub : x⊆y := by
      intro i hi
      exact of_decide_eq_true (raw (bit i) (by simp [bank]) (by simpa [bit] using hi))
    refine ⟨sub,?_,?_⟩
    · intro e he
      have a := raw (same e) (by simp only [bank,Finset.mem_union]; exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ he))))
      have b := raw (cross e) (by simp only [bank,Finset.mem_union]; exact Or.inl (Or.inr (Finset.mem_image_of_mem _ he)))
      have s := @sub e.1
      have t := @sub e.2
      simp [same,cross] at a b
      simp only [Finset.mem_sdiff]
      tauto
    · apply Finset.disjoint_left.mpr
      intro i hi hs
      have a := raw (inv i) (by simp only [bank,Finset.mem_union]; exact Or.inr (Finset.mem_image_of_mem _ hs))
      have p := Finset.mem_sdiff.mp hi
      simpa [inv,p.1,p.2] using a
  · rintro ⟨sub,c,d⟩ f hf
    have h : f∈bank E S := by simpa using hf
    simp only [bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,
      Finset.mem_univ,true_and] at h
    rcases h with (((((rfl|rfl)|⟨i,rfl⟩)|⟨e,he,rfl⟩)|⟨e,he,rfl⟩)|⟨i,hi,rfl⟩)
    · exact id
    · exact id
    · simpa [bit] using @sub i
    · have a := c e he
      have s := @sub e.1
      have t := @sub e.2
      simp only [Finset.mem_sdiff] at a
      simp [same]
      tauto
    · have a := c e he
      have s := @sub e.1
      have t := @sub e.2
      simp only [Finset.mem_sdiff] at a
      simp [cross,same]
      tauto
    · simp [inv]
      intro hx hy
      exact Finset.disjoint_left.mp d (Finset.mem_sdiff.mpr ⟨hy,hx⟩) hi

def detects (A : Finset (Word n)) (E : Finset (Edge n)) (S : Word n) :=
  ∀ x∈A, ∀ y∈A, x⊆y → closed E (y\x) → Disjoint (y\x) S → y=x

private theorem fitIff (A : Finset (Word n)) (E : Finset (Edge n)) (S : Word n)
    (T : Finset (Test n)) (required : ∀ i, inv i∈T) :
    fits A (bank E S).toList T ↔ detects A E S := by
  rw [interpolation A _ T (by simp [bank]) (by simp [bank])]
  constructor
  · intro can x hx y hy sub c d
    have ord := (orderIff E S x y).mpr ⟨sub,c,d⟩
    apply Finset.Subset.antisymm _ sub
    intro i hi
    by_contra h
    have v := can x hx y hy ord (inv i) (required i) (by simp [inv,h])
    simpa [inv,hi] using v
  · intro det x hx y hy ord f _ fx
    obtain ⟨sub,c,d⟩ := (orderIff E S x y).mp ord
    rw [det x hx y hy sub c d]
    exact fx

private theorem edgesBound {I : Type} [DecidableEq I] (D : Finset I) (A : Finset (Finset I))
    (nonempty : A.Nonempty)
    (edges : ∀ j∈D, ∃ x∈A, j∉x ∧ insert j x∈A) : D.card+1≤A.card := by
  classical
  induction D using Finset.induction_on generalizing A with
  | empty => simpa using Finset.card_pos.mpr nonempty
  | @insert j D hj ih =>
    let erase := fun u : Finset I => u.erase j
    obtain ⟨w,hw,miss,hw'⟩ := edges j (Finset.mem_insert_self ..)
    have collide : erase w=erase (insert j w) := by simp [erase,miss]
    have smaller : (A.image erase).card < A.card := by
      apply lt_of_le_of_ne Finset.card_image_le
      intro eq
      have k := (Finset.card_image_iff.mp eq) hw hw' collide
      exact miss (k.symm ▸ Finset.mem_insert_self ..)
    have bound := ih (A.image erase) (nonempty.image _) (by
      intro i hi
      have neq : i≠j := fun h => hj (h ▸ hi)
      obtain ⟨x,hx,absent,mem⟩ := edges i (Finset.mem_insert_of_mem hi)
      refine ⟨erase x,Finset.mem_image_of_mem _ hx,by simp [erase,absent],?_⟩
      have eq : erase (insert i x)=insert i (erase x) := by ext z; simp [erase]; grind
      exact eq ▸ Finset.mem_image_of_mem _ mem)
    rw [Finset.card_insert_of_notMem hj]
    omega

noncomputable def block (color : Fin n → Fin c) (j : Fin c) : Word n :=
  Finset.univ.filter (fun i => color i=j)
def cover (color : Fin n → Fin c) (S : Word n) := ∀ j, ∃ i∈S, color i=j
def tested (A : Finset (Word n)) (color : Fin n → Fin c) :=
  ∀ j, ∃ x∈A, Disjoint x (block color j) ∧ x∪block color j∈A

def preserves (A : Finset (Word n)) (E : Finset (Edge n)) (color : Fin n → Fin c)
    (T : Finset (Test n)) :=
  ∀ S, fits A (bank E S).toList T ↔ cover color S

private theorem sampleIff (color : Fin n → Fin c) (onto : Function.Surjective color)
    (E : Finset (Edge n))
    (classes : ∀ V, closed E V ↔ ∀ i k, color i=color k → (i∈V ↔ k∈V))
    (T : Finset (Test n)) (required : ∀ i, inv i∈T) (A : Finset (Word n)) :
    preserves A E color T ↔ tested A color := by
  constructor
  · intro keeps j
    let B := block color j
    let S := Finset.univ\B
    have missed : ¬cover color S := by
      intro cov
      obtain ⟨i,hi,e⟩ := cov j
      simpa [S,B,block,e] using hi
    have fail := fun h => missed ((keeps S).mp ((fitIff A E S T required).mpr h))
    change ¬detects A E S at fail
    unfold detects at fail
    push_neg at fail
    obtain ⟨x,hx,y,hy,sub,cl,d,ne⟩ := fail
    obtain ⟨i,hi⟩ : (y\x).Nonempty := by
      by_contra! h
      exact ne (Finset.Subset.antisymm (fun k hk => by
        by_contra missing
        have m := Finset.mem_sdiff.mpr ⟨hk,missing⟩
        rw [h] at m
        exact Finset.notMem_empty _ m) sub)
    have inside (k) (hk : k∈y\x) : color k=j := by
      by_contra neq
      exact Finset.disjoint_left.mp d hk (by simp [S,B,block,neq])
    have diff : y\x=B := by
      ext k
      constructor
      · intro hk
        simpa [B,block] using inside k hk
      · intro hk
        have eq : color k=j := by simpa [B,block] using hk
        exact ((classes _).mp cl i k ((inside i hi).trans eq.symm)).mp hi
    refine ⟨x,hx,?_,?_⟩
    · change Disjoint x B
      rw [←diff]
      exact Finset.disjoint_sdiff
    · have together : x∪B=y := by rw [←diff]; ext k; simp; grind
      change x∪B∈A
      rwa [together]
  · intro supports S
    rw [fitIff A E S T required]
    constructor
    · intro det j
      by_contra! absent
      obtain ⟨x,hx,d,hi⟩ := supports j
      let B := block color j
      have diff : (x∪B)\x=B := by
        ext v
        have guard : v∈x → v∈B → False := fun h k => Finset.disjoint_left.mp d h k
        simp only [Finset.mem_sdiff,Finset.mem_union]
        change (v∈x ∨ v∈B) ∧ v∉x ↔ v∈B
        grind
      have cl : closed E B := (classes _).mpr (by intro i k eq; simp [B,block,eq])
      have miss : Disjoint B S := Finset.disjoint_left.mpr (by
        intro i he hs
        exact absent i hs (by simpa [B,block] using he))
      have eq := det x hx (x∪B) hi Finset.subset_union_left (by rwa [diff]) (by rwa [diff])
      obtain ⟨i,eqi⟩ := onto j
      have bi : i∈B := by simp [B,block,eqi]
      have inside : i∈x∪B := Finset.mem_union_right _ bi
      exact Finset.disjoint_left.mp d (eq ▸ inside) bi
    · intro hit x _ y _ sub cl dis
      apply Finset.Subset.antisymm _ sub
      intro i hi
      by_contra missing
      have mem : i∈y\x := Finset.mem_sdiff.mpr ⟨hi,missing⟩
      obtain ⟨k,hk,eq⟩ := hit (color i)
      exact Finset.disjoint_left.mp dis (((classes _).mp cl i k eq.symm).mp mem) hk

private theorem leastSample (color : Fin n → Fin c) (onto : Function.Surjective color)
    (A : Finset (Word n)) (full : tested A color) (pos : 0<c) : c+1≤A.card := by
  classical
  choose representative rep using onto
  let project := fun x : Word n => Finset.univ.filter (fun j : Fin c => representative j∈x)
  let P := A.image project
  obtain ⟨w,hw,_,_⟩ := full (⟨0,pos⟩ : Fin c)
  have bound := edgesBound (Finset.univ : Finset (Fin c)) P ⟨_,Finset.mem_image_of_mem _ hw⟩ (by
    intro j _
    obtain ⟨x,hx,d,both⟩ := full j
    have reprB : representative j∈block color j := by simp [block,rep]
    have out : representative j∉x := fun h => Finset.disjoint_left.mp d h reprB
    refine ⟨project x,Finset.mem_image_of_mem _ hx,by simp [project,out],?_⟩
    have eq : project (x∪block color j)=insert j (project x) := by
      ext k
      simp [project,block,rep,or_comm]
    exact eq ▸ Finset.mem_image_of_mem _ both)
  exact (by simpa using bound : c+1≤P.card).trans Finset.card_image_le

private theorem star (color : Fin n → Fin c) :
    ∃ A : Finset (Word n), A.card≤c+1 ∧ tested A color := by
  classical
  let A := insert ∅ (Finset.univ.image (block color))
  refine ⟨A,?_,?_⟩
  · have h := Finset.card_insert_le (∅ : Word n) (Finset.univ.image (block color))
    have b : (Finset.univ.image (block color)).card≤c := Finset.card_image_le.trans (by simp)
    exact h.trans (by omega)
  · intro j
    exact ⟨∅,by simp [A],by simp,by simp [A]⟩

theorem criterion :
∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  Function.Surjective color →
  (∀ V : Finset (Fin n), (∀ e∈E, e.1∈V ↔ e.2∈V) ↔
    ∀ i j, color i=color j → (i∈V ↔ j∈V)) →
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i∈x)
  let inv := fun (i : Fin n) (x : W) => decide (i∉x)
  let same := fun (e : Fin n × Fin n) (x : W) => decide (e.1∈x ↔ e.2∈x)
  let bank := fun S : W => (({fun _ : W => false,fun _ : W => true} : Finset (W → Bool)) ∪
    Finset.univ.image bit ∪ E.image same ∪ E.image (fun e x => !(same e x)) ∪ S.image inv).toList
  let B := fun j : Fin c => Finset.univ.filter (fun i => color i=j)
  ∀ T : Finset (W → Bool), (∀ i, inv i∈T) →
    let keeps := fun A : Finset W => ∀ S : W,
      (∃ D : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (bank S).length D ∧
        D.output < (bank S).length+D.size ∧ ∀ f∈T, ∃ j<(bank S).length+D.size,
          ∀ x∈A, (D.wires ((bank S).map (fun g => g x))).getD j false=f x) ↔
      ∀ j, ∃ i∈S, color i=j
    (∀ A, keeps A ↔ ∀ j, ∃ x∈A, Disjoint x (B j) ∧ x∪B j∈A) ∧
    (∃ A, keeps A ∧ A.card=(if c=0 then 0 else c+1) ∧ ∀ A', keeps A' → A.card≤A'.card)
:= by
  classical
  intro n c E color onto classes
  dsimp only
  intro T req
  change (∀ A, preserves A E color T ↔ tested A color) ∧
    ∃ A, preserves A E color T ∧ A.card=(if c=0 then 0 else c+1) ∧
      ∀ A', preserves A' E color T → A.card≤A'.card
  have iff := sampleIff color onto E classes T req
  refine ⟨iff,?_⟩
  by_cases h : c=0
  · subst c
    exact ⟨∅,(iff _).mpr (fun j => Fin.elim0 j),by simp,by simp⟩
  · have pos : 0<c := Nat.pos_of_ne_zero h
    obtain ⟨A,sz,ok⟩ := star color
    have lo := leastSample color onto A ok pos
    exact ⟨A,(iff _).mpr ok,by simp [h]; omega,
      fun A' hA => sz.trans (leastSample color onto _ ((iff _).mp hA) pos)⟩

end GraphSeedSamples

-- copied from GraphPriceCalibration
namespace GraphPriceCalibration

noncomputable section

open Classical GraphInversionSeeds CircuitLowerBounds MetaComplexity

abbrev Rows (m n : Nat) := Fin m → Fin n → Bool
abbrev Trace (m : Nat) := Fin m → Bool
abbrev proj (x : Rows m n) (f : F n) : Trace m := fun k => f (x k)
abbrev R (x : Rows m n) (E : Finset (Edge n)) := (raw E).image (proj x)
abbrev T (x : Rows m n) (E : Finset (Edge n)) := (target E).image (proj x)
abbrev N (x : Rows m n) (S : Finset (Fin n)) := S.image fun i => proj x (neg i)
abbrev bank (x : Rows m n) (E : Finset (Edge n)) (S : Finset (Fin n)) := R x E ∪ N x S
abbrev price (x : Rows m n) (E : Finset (Edge n)) (S : Finset (Fin n)) :=
  ((T x E) \ bank x E S).card
def serves (color : Fin n → Fin c) (S : Finset (Fin n)) := ∀ j, ∃ i∈S, color i=j
def classes (E : Finset (Edge n)) (color : Fin n → Fin c) := ∀ V : Finset (Fin n),
  (∀ e∈E, e.1∈V ↔ e.2∈V) ↔ ∀ i k, color i=color k → (i∈V ↔ k∈V)
def pure (x : Rows m n) (color : Fin n → Fin c) := ∀ j, ∃ a b,
  (∀ i, color i=j → x a i=false ∧ x b i=true) ∧ (∀ i, color i≠j → x a i=x b i)

private theorem reach (part : classes E color) (h : serves color S) : hits E S := by
  intro V hv closed
  obtain ⟨i,hi⟩ := hv
  obtain ⟨k,hk,eq⟩ := h (color i)
  exact ⟨k,((part _).mp closed i k eq.symm).mp hi,hk⟩

private theorem build (x : Rows m n) (E : Finset (Edge n)) (S : Finset (Fin n))
    (L : List (Trace m)) (inputs : L.toFinset=bank x E S) (h : hits E S) :
    sampleFits L (T x E) (price x E S) := by
  classical
  have occupied : (bank x E S).Nonempty := ⟨_,Finset.mem_union_left _
    (Finset.mem_image_of_mem (proj x) (show (fun _ => false)∈raw E by simp [raw]))⟩
  have len : 0<L.length := by
    rw [←inputs] at occupied
    obtain ⟨f,hf⟩ := occupied
    exact List.length_pos_of_mem (List.mem_toFinset.mp hf)
  apply (by simpa only [inputs] using tightBuild L (T x E) len)
  intro U known stable
  let V := (raw E ∪ target E).filter (fun f => proj x f∈U)
  have base : raw E ⊆ V := by
    intro f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hf,
      known (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf))⟩
  have seeds : ∀ i∈S, neg i∈V := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (by simp [target]),
      known (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))⟩
  have doneT := grow E S (target E) V h base (by rfl) seeds (by
    rintro f hf ⟨a,ha,b,hb,op⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hf,
      stable _ (Finset.mem_image_of_mem _ hf) ⟨proj x a,(Finset.mem_filter.mp ha).2,
        proj x b,(Finset.mem_filter.mp hb).2,?_⟩⟩
    rcases op with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl)
  intro g hg
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
  exact (Finset.mem_filter.mp (doneT hf)).2

private theorem pureOrder (x : Rows m n) (color : Fin n → Fin c) (E : Finset (Edge n))
    (part : classes E color) (j : Fin c) {a b : Fin m}
    (flips : ∀ i, color i=j → x a i=false ∧ x b i=true)
    (fixed : ∀ i, color i≠j → x a i=x b i) :
    ∀ f∈R x E, f a=true → f b=true := by
  intro f hf
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
  have edge (e) (he : e∈E) : color e.1=color e.2 := by
    let V := Finset.univ.filter (fun i => color i=color e.2)
    have closed := (part V).mpr (by intro i k eq; simp [V,eq])
    simpa [V] using (closed e he).mpr (by simp [V])
  simp only [raw,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_image,Finset.mem_univ,true_and] at hg
  rcases hg with ((((rfl|rfl)|⟨i,rfl⟩)|⟨e,he,rfl⟩)|⟨e,he,rfl⟩)
  · exact id
  · exact id
  · by_cases h : color i=j
    · simp [proj,pos,(flips i h).1]
    · simp [proj,pos,fixed i h]
  · by_cases h : color e.2=j
    · have k := (edge e he).trans h
      simp [proj,eqBit,(flips e.1 k).1,(flips e.1 k).2,(flips e.2 h).1,(flips e.2 h).2]
    · have k : color e.1≠j := by simpa [edge e he] using h
      simp [proj,eqBit,fixed e.1 k,fixed e.2 h]
  · by_cases h : color e.2=j
    · have k := (edge e he).trans h
      simp [proj,xorBit,(flips e.1 k).1,(flips e.2 h).1]
    · have k : color e.1≠j := by simpa [edge e he] using h
      simp [proj,xorBit,fixed e.1 k,fixed e.2 h]

private theorem physical (x : Rows m n) (color : Fin n → Fin c) (E : Finset (Edge n))
    (onto : Function.Surjective color) (part : classes E color) (w : pure x color)
    (S : Finset (Fin n)) (L : List (Trace m)) (inputs : L.toFinset=bank x E S) (p : Nat) :
    sampleFits L (T x E) p ↔ serves color S ∧ price x E S≤p := by
  constructor
  · intro fit
    refine ⟨?_,by simpa only [inputs] using countMissing L (T x E) fit⟩
    intro j
    by_contra! missed
    obtain ⟨a,b,flip,fixed⟩ := w j
    have rawOrd := pureOrder x color E part j flip fixed
    obtain ⟨C,mono,_,_,_,all⟩ := fit
    have ord : LMW.LeL (sampleRow L a) (sampleRow L b) := by
      intro k
      by_cases hk : k<L.length
      · rw [List.getD_eq_getElem _ _ (by simpa [sampleRow] using hk : k<(sampleRow L a).length),
            List.getD_eq_getElem _ _ (by simpa [sampleRow] using hk : k<(sampleRow L b).length)]
        simp only [sampleRow,List.getElem_map]
        have mem : L[k]∈bank x E S := inputs ▸ List.mem_toFinset.mpr (List.getElem_mem hk)
        rcases Finset.mem_union.mp mem with hr|hs
        · exact rawOrd _ hr
        · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hs
          rw [←eq]; simp [proj,neg,fixed i (missed i hi)]
      · simp [sampleRow,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hk)]
    obtain ⟨i,hi⟩ := onto j
    obtain ⟨k,_,read⟩ := all (proj x (neg i)) (Finset.mem_image_of_mem _ (by simp [target]))
    have imp := LMW.wires_mono C (fun g hg => (mono g hg).1) _ _
      (by simp [sampleRow]) ord k
    rw [read a,read b] at imp
    simp [proj,neg,(flip i hi).1,(flip i hi).2] at imp
  · rintro ⟨cover,le⟩
    obtain ⟨C,hm,hr,ho,sz,hf⟩ := build x E S L inputs (reach part cover)
    exact ⟨C,hm,hr,ho,sz.trans le,hf⟩

private theorem ordinary (x : Rows m n) (color : Fin n → Fin c) (E : Finset (Edge n))
    (part : classes E color) (w : pure x color) (i : Fin n) : proj x (neg i)∉R x E := by
  intro rawMem
  obtain ⟨a,b,flip,fixed⟩ := w (color i)
  have imp := pureOrder x color E part (color i) flip fixed _ rawMem
  simp [proj,neg,(flip i rfl).1,(flip i rfl).2] at imp

private theorem traceSum (x : Rows m n) (color : Fin n → Fin c) (E : Finset (Edge n))
    (part : classes E color) (w : pure x color) (S : Finset (Fin n)) :
    price x E S + (N x S).card = ((T x E)\R x E).card := by
  let P := (T x E)\R x E
  have sub : N x S ⊆ P := by
    rintro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (by simp [target]),ordinary x color E part w i⟩
  have eq : ((T x E)\bank x E S) = P\N x S := by
    ext f
    simp only [P,bank,Finset.mem_sdiff,Finset.mem_union]; tauto
  unfold price
  rw [eq,Finset.card_sdiff_of_subset sub]
  exact Nat.sub_add_cancel (Finset.card_le_card sub)

private theorem seedCard (x : Rows m n) (color : Fin n → Fin c) (w : pure x color)
    (K : Finset (Fin n)) (inj : Set.InjOn color K) : (N x K).card=K.card := by
  apply Finset.card_image_of_injOn
  intro i hi k hk eq
  apply inj hi hk
  by_contra ne
  obtain ⟨a,b,flip,fixed⟩ := w (color i)
  have v := fixed k (Ne.symm ne)
  have aeq := congrFun eq a
  have beq := congrFun eq b
  simp only [proj,neg,(flip i rfl).1,(flip i rfl).2,Bool.not_false,Bool.not_true,v] at aeq beq
  grind

private theorem fullBound (x : Rows m n) (E : Finset (Edge n)) (sorted : ∀ e∈E,e.1<e.2)
    (S : Finset (Fin n)) : price x E S≤n+3*E.card-S.card := by
  let full := target E \ (raw E ∪ S.image neg)
  have inc : T x E \ bank x E S ⊆ full.image (proj x) := by
    intro f hf
    obtain ⟨ht,absent⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ht
    apply Finset.mem_image_of_mem
    refine Finset.mem_sdiff.mpr ⟨hg,?_⟩
    intro present
    apply absent
    rcases Finset.mem_union.mp present with hr|hs
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans
    (le_of_eq (countTargets E sorted S)))

private theorem calibrate (x : Rows m n) (color : Fin n → Fin c) (E : Finset (Edge n))
    (sorted : ∀ e∈E,e.1<e.2) (part : classes E color) (w : pure x color)
    (K : Finset (Fin n)) (one : ∀ j, ∃! i, i∈K ∧ color i=j)
    (L : Finset (Fin n) → List (Trace m)) (inputs : ∀ S, (L S).toFinset=bank x E S) :
    (∀ S p, sampleFits (L S) (T x E) p ↔ serves color S ∧ price x E S≤p) ∧
    (∀ S, price x E S+(N x S).card=price x E K+K.card) ∧
    ((∀ p, sampleFits (L K) (T x E) p ↔ n+3*E.card-K.card≤p) ↔
     ∀ S p, sampleFits (L S) (T x E) p ↔ serves color S ∧ n+3*E.card-S.card≤p) := by
  have cov : serves color K := fun j => by
    obtain ⟨i,hi,_⟩ := one j
    exact ⟨i,hi⟩
  have onto : Function.Surjective color := fun j => by
    obtain ⟨i,_,eq⟩ := cov j
    exact ⟨i,eq⟩
  have inj : Set.InjOn color K := by
    intro i hi k hk eq
    exact (one (color k)).unique ⟨hi,eq⟩ ⟨hk,rfl⟩
  have phys := fun S => physical x color E onto part w S (L S) (inputs S)
  have identity (S) : price x E S+(N x S).card=price x E K+K.card := by
    rw [←seedCard x color w K inj,traceSum x color E part w,traceSum x color E part w]
  refine ⟨phys,identity,?_⟩
  constructor
  · intro anchor S p
    have lb := (anchor (price x E K)).mp ((phys K _).mpr ⟨cov,le_rfl⟩)
    have kb : K.card≤n := Finset.card_le_univ K |>.trans (by simp)
    have ub := fullBound x E sorted S
    have cnt : (N x S).card≤S.card := Finset.card_image_le
    have eq := identity S
    have exactPrice : price x E S=n+3*E.card-S.card := by omega
    rw [phys,exactPrice]
  · intro all p
    simpa [cov] using all K p

theorem criterion :
∀ (n m c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c) (x : Fin m → Fin n → Bool),
  (∀ e∈E, e.1<e.2) →
  (∀ V : Finset (Fin n), (∀ e∈E, e.1∈V ↔ e.2∈V) ↔
    ∀ i k, color i=color k → (i∈V ↔ k∈V)) →
  (∀ j, ∃ a b, (∀ i, color i=j → x a i=false ∧ x b i=true) ∧
    (∀ i, color i≠j → x a i=x b i)) →
  ∀ K : Finset (Fin n), (∀ j, ∃! i, i∈K ∧ color i=j) →
  let F := (Fin n → Bool) → Bool
  let inv := fun (i : Fin n) (v : Fin n → Bool) => !(v i)
  let project := fun (f : F) (k : Fin m) => f (x k)
  let raw : Finset F := {fun _ => false,fun _ => true} ∪ Finset.univ.image (fun i v => v i) ∪
    E.image (fun e v => v e.1 == v e.2) ∪ E.image (fun e v => xor (v e.1) (v e.2))
  let targets : Finset F := Finset.univ.image inv ∪ E.image (fun e v => !(v e.1) && !(v e.2)) ∪
    E.image (fun e v => v e.1 && !(v e.2)) ∪ E.image (fun e v => !(v e.1) && v e.2)
  let demand := targets.image project
  let seeds := fun S : Finset (Fin n) => S.image (fun i => project (inv i))
  let bank := fun S => raw.image project ∪ seeds S
  let cost := fun S => (demand \ bank S).card
  let cover := fun (S : Finset (Fin n)) => ∀ j, ∃ i∈S, color i=j
  ∀ (inputs : Finset (Fin n) → List (Fin m → Bool)), (∀ S, (inputs S).toFinset=bank S) →
  let fits := fun S p =>
    let L := inputs S
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length D ∧ D.output<L.length+D.size ∧ D.size≤p ∧
      ∀ f∈demand, ∃ i<L.length+D.size, ∀ k, (D.wires (L.map (fun g => g k))).getD i false=f k
  (∀ S p, fits S p ↔ cover S ∧ cost S≤p) ∧
  (∀ S, cost S+(seeds S).card=cost K+K.card) ∧
  ((∀ p, fits K p ↔ n+3*E.card-K.card≤p) ↔ ∀ S p, fits S p ↔ cover S ∧ n+3*E.card-S.card≤p)
:= by
  intro n m c E color x sorted part pairs K one
  dsimp only
  intro inputs bankEq
  exact calibrate x color E sorted part pairs K one inputs bankEq

end

end GraphPriceCalibration

-- copied from GraphSampleDistance
namespace GraphSampleDistance

noncomputable section
open Classical GraphInversionSeeds GraphPriceCalibration CircuitLowerBounds MetaComplexity

abbrev W (n : Nat) := Finset (Fin n)
abbrev asWord (f : F n) (u : W n) := f (fun i => decide (i ∈ u))
abbrev req (E : Finset (Edge n)) := (target E).image asWord
abbrev wire (E : Finset (Edge n)) (S : W n) := (GraphSeedSamples.bank E S).toList

def fitsAt (A : Finset (W n)) (E : Finset (Edge n)) (S : W n) (p : Nat) :=
  ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack (wire E S).length C ∧
    C.output < (wire E S).length+C.size ∧ C.size≤p ∧ ∀ f∈req E, ∃ j<(wire E S).length+C.size,
      ∀ u∈A, (C.wires ((wire E S).map (fun g => g u))).getD j false=f u

def keeps (A : Finset (W n)) (E : Finset (Edge n)) (color : Fin n → Fin c) :=
  ∀ S p, fitsAt A E S p ↔ GraphSeedSamples.cover color S ∧ n+3*E.card-S.card≤p

private theorem unbounded (A : Finset (W n)) (E : Finset (Edge n)) (S : W n) :
    GraphSeedSamples.fits A (wire E S) (req E) ↔ ∃ p, fitsAt A E S p := by
  constructor
  · rintro ⟨C,hm,hr,ho,hw⟩
    exact ⟨C.size,C,hm,hr,ho,le_rfl,hw⟩
  · rintro ⟨_,C,hm,hr,ho,_,hw⟩
    exact ⟨C,hm,hr,ho,hw⟩

private theorem asNeg (i : Fin n) : asWord (neg i) = GraphSeedSamples.inv i := by
  funext u
  simp [asWord,neg,GraphSeedSamples.inv]
private theorem asEq (e : Edge n) : asWord (eqBit e) = GraphSeedSamples.same e := by
  funext u
  by_cases a : e.1∈u <;> by_cases b : e.2∈u <;> simp [asWord,eqBit,GraphSeedSamples.same,a,b]
private theorem asXor (e : Edge n) : asWord (xorBit e) = GraphSeedSamples.cross e := by
  funext u
  by_cases a : e.1∈u <;> by_cases b : e.2∈u <;> simp [asWord,xorBit,GraphSeedSamples.cross,GraphSeedSamples.same,a,b]

private theorem wordBank (E : Finset (Edge n)) (S : W n) :
    GraphSeedSamples.bank E S = (raw E ∪ S.image neg).image asWord := by
  classical
  simp [GraphSeedSamples.bank,raw,Finset.image_union,Finset.image_image,Function.comp_def,
    asNeg,asEq,asXor]
  rfl

private theorem shape (E : Finset (Edge n)) (sorted : ∀ e∈E, e.1<e.2) :
    (target E).card = n+3*E.card := by
  classical
  have upper (X Y : Finset (F n)) := Finset.card_union_le X Y
  have a := upper (Finset.univ.image neg) (E.image zz)
  have b := upper (Finset.univ.image neg ∪ E.image zz) (E.image oz)
  have d := upper (Finset.univ.image neg ∪ E.image zz ∪ E.image oz) (E.image zo)
  have h1 := Finset.card_image_le (s:=E) (f:=zz)
  have h2 := Finset.card_image_le (s:=E) (f:=oz)
  have h3 := Finset.card_image_le (s:=E) (f:=zo)
  have hi := Finset.card_image_le (s:=(Finset.univ : Finset (Fin n))) (f:=neg)
  simp only [Finset.card_univ,Fintype.card_fin] at hi
  have lo := Finset.card_le_card (show target E \ raw E ⊆ target E from Finset.sdiff_subset)
  have eq := countTargets E sorted ∅
  simp only [Finset.image_empty,Finset.union_empty,Finset.card_empty,Nat.sub_zero] at eq
  unfold target at lo eq ⊢
  omega

private def enum (A : Finset (W n)) : Fin A.card ≃ A :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card A = A.card)).symm
private abbrev words (A : Finset (W n)) (k : Fin A.card) := (enum A k).val
private abbrev xrow (A : Finset (W n)) (k : Fin A.card) (i : Fin n) := decide (i∈words A k)
private abbrev readWord (A : Finset (W n)) (f : W n → Bool) (k : Fin A.card) := f (words A k)
private abbrev lines (A : Finset (W n)) (E : Finset (Edge n)) (S : W n) :=
  (wire E S).map (readWord A)

private theorem inputs (A : Finset (W n)) (E : Finset (Edge n)) (S : W n) :
    (lines A E S).toFinset = GraphPriceCalibration.bank (xrow A) E S := by
  classical
  ext v
  simp only [lines,wire,List.mem_toFinset,List.mem_map,Finset.mem_toList,wordBank,
    Finset.mem_image,Finset.mem_union,GraphPriceCalibration.bank]
  constructor
  · rintro ⟨h,⟨f,hf,rfl⟩,rfl⟩
    rcases hf with hr|⟨i,hi,rfl⟩
    · exact Or.inl ⟨f,hr,rfl⟩
    · exact Or.inr ⟨i,hi,rfl⟩
  · rintro (⟨f,hr,rfl⟩|⟨i,hi,rfl⟩)
    · exact ⟨asWord f,⟨f,Or.inl hr,rfl⟩,rfl⟩
    · exact ⟨asWord (neg i),⟨_,Or.inr ⟨i,hi,rfl⟩,rfl⟩,rfl⟩

private theorem fitEq (A : Finset (W n)) (E : Finset (Edge n)) (S : W n) (p : Nat) :
    fitsAt A E S p ↔ sampleFits (lines A E S) (T (xrow A) E) p := by
  classical
  simp only [fitsAt,sampleFits,lines,List.length_map,sampleRow,List.map_map,Function.comp_def]
  constructor
  · rintro ⟨C,hm,hr,ho,hs,h⟩
    refine ⟨C,hm,hr,ho,hs,?_⟩
    rintro g hg
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨j,hj,v⟩ := h _ (Finset.mem_image_of_mem asWord hf)
    exact ⟨j,hj,fun k => v _ (enum A k).property⟩
  · rintro ⟨C,hm,hr,ho,hs,h⟩
    refine ⟨C,hm,hr,ho,hs,?_⟩
    rintro g hg
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨j,hj,v⟩ := h _ (Finset.mem_image_of_mem (proj (xrow A)) hf)
    refine ⟨j,hj,?_⟩
    intro u hu
    obtain ⟨k,hk⟩ := (enum A).surjective ⟨u,hu⟩
    have val := v k
    change (C.wires ((wire E S).map (fun g => g (enum A k).val))).getD j false =
      asWord f (enum A k).val at val
    simpa only [hk] using val

private theorem pureOfTested (A : Finset (W n)) (color : Fin n → Fin c)
    (h : GraphSeedSamples.tested A color) : pure (xrow A) color := by
  intro j
  obtain ⟨u,hu,dis,high⟩ := h j
  obtain ⟨a,ha⟩ := (enum A).surjective ⟨u,hu⟩
  obtain ⟨b,hb⟩ := (enum A).surjective ⟨u∪GraphSeedSamples.block color j,high⟩
  refine ⟨a,b,?_,?_⟩
  · intro i hi
    have mem : i∈GraphSeedSamples.block color j := by simp [GraphSeedSamples.block,hi]
    have missing : i∉u := fun hz => Finset.disjoint_left.mp dis hz mem
    simp [xrow,words,ha,hb,mem,missing]
  · intro i hi
    simp [xrow,words,ha,hb,GraphSeedSamples.block,hi]

def separates (A : Finset (W n)) (E : Finset (Edge n)) :=
  (∀ f∈target E, ∀ g∈target E, f≠g → ∃ u∈A, asWord f u≠asWord g u) ∧
  ∀ f∈target E, ∀ g∈raw E, ∃ u∈A, asWord f u≠asWord g u

private theorem rankTest (A : Finset (W n)) (E : Finset (Edge n)) :
    ((T (xrow A) E) \ R (xrow A) E).card = (target E).card ↔ separates A E := by
  classical
  let p := proj (xrow A)
  have agree (f g : F n) : p f = p g ↔ ∀ u∈A, asWord f u=asWord g u := by
    constructor
    · intro h u hu
      obtain ⟨k,hk⟩ := (enum A).surjective ⟨u,hu⟩
      have val := congrFun h k
      change asWord f (enum A k).val = asWord g (enum A k).val at val
      simpa only [hk] using val
    · intro h
      exact funext (fun k => h _ (enum A k).property)
  have alg : ((target E).image p \ (raw E).image p).card = (target E).card ↔
      Set.InjOn p (target E) ∧ Disjoint ((target E).image p) ((raw E).image p) := by
    constructor
    · intro h
      have small : (target E).image p \ (raw E).image p ⊆ (target E).image p := Finset.sdiff_subset
      have le := Finset.card_le_card small
      have upper := Finset.card_image_le (s:=target E) (f:=p)
      exact ⟨Finset.card_image_iff.mp (by omega), Finset.sdiff_eq_self_iff_disjoint.mp
        (Finset.eq_of_subset_of_card_le small (by omega))⟩
    · rintro ⟨inj,dis⟩
      rw [Finset.sdiff_eq_self_of_disjoint dis,Finset.card_image_of_injOn inj]
  change ((target E).image p \ (raw E).image p).card = (target E).card ↔ _
  rw [alg]
  constructor
  · rintro ⟨inj, dis⟩
    constructor
    · intro f hf g hg ne
      by_contra! h
      exact ne (inj hf hg ((agree _ _).mpr h))
    · intro f hf g hg
      by_contra! h
      exact Finset.disjoint_left.mp dis (Finset.mem_image_of_mem p hf)
        ((agree _ _).mpr h ▸ Finset.mem_image_of_mem p hg)
  · rintro ⟨diff,rawDiff⟩
    constructor
    · intro f hf g hg eq
      by_contra ne
      obtain ⟨u,hu,h⟩ := diff f hf g hg ne
      exact h ((agree _ _).mp eq u hu)
    · apply Finset.disjoint_left.mpr
      intro v ht hr
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨g,hg,eq⟩ := Finset.mem_image.mp hr
      obtain ⟨u,hu,h⟩ := rawDiff f hf g hg
      exact h ((agree _ _).mp eq.symm u hu)

private theorem localTest (A : Finset (W n)) (E : Finset (Edge n)) (color : Fin n → Fin c)
    (onto : Function.Surjective color) (sorted : ∀ e∈E, e.1<e.2) (part : classes E color) :
    keeps A E color ↔ GraphSeedSamples.tested A color ∧ separates A E := by
  classical
  have testedOf (h : keeps A E color) : GraphSeedSamples.tested A color := by
    have reqInv (i : Fin n) : GraphSeedSamples.inv i ∈ req E := by
      rw [←asNeg]; exact Finset.mem_image_of_mem _ (by simp [target])
    apply ((GraphSeedSamples.criterion n c E color onto part (req E) reqInv).1 A).mp
    intro S
    change GraphSeedSamples.fits A (wire E S) (req E) ↔ GraphSeedSamples.cover color S
    rw [unbounded]
    constructor
    · rintro ⟨p,hp⟩
      exact ((h S p).mp hp).1
    · intro cov
      exact ⟨_,(h S _).mpr ⟨cov,le_rfl⟩⟩
  let rep (j : Fin c) := (onto j).choose
  have right (j : Fin c) : color (rep j)=j := (onto j).choose_spec
  let K := Finset.univ.image rep
  have transv (j : Fin c) : ∃! i, i∈K ∧ color i=j := by
    refine ⟨rep j,⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),right j⟩,?_⟩
    rintro v ⟨hv,hj⟩
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hv
    rw [right] at hj
    rw [hj]
  have cov : serves color K := fun j => ⟨_,(transv j).exists.choose_spec⟩
  have kc : K.card≤n := (Finset.card_le_univ K).trans (by simp)
  suffices work : ∀ t : GraphSeedSamples.tested A color, keeps A E color ↔ separates A E by
    exact ⟨fun h => ⟨testedOf h,(work (testedOf h)).mp h⟩,fun ⟨t,h⟩ => (work t).mpr h⟩
  intro test
  have cal := GraphPriceCalibration.criterion n A.card c E color (xrow A) sorted part
    (pureOfTested A color test) K transv (lines A E) (inputs A E)
  have pk (p : Nat) : sampleFits (lines A E K) (T (xrow A) E) p ↔
      price (xrow A) E K ≤ p := by
    exact (cal.1 K p).trans (and_iff_right cov)
  have rank := cal.2.1 ∅
  change price (xrow A) E ∅ + (N (xrow A) ∅).card = price (xrow A) E K + K.card at rank
  simp only [price,GraphPriceCalibration.bank,N,Finset.image_empty,Finset.union_empty,
    Finset.card_empty,Nat.add_zero] at rank
  rw [←rankTest,shape E sorted]
  constructor
  · intro h
    have small := (pk _).mpr le_rfl
    have lb := ((h K _).mp ((fitEq _ _ _ _).mpr small)).2
    have ub := (pk _).mp ((fitEq _ _ _ _).mp ((h K _).mpr ⟨cov,le_rfl⟩))
    change _ ≤ price (xrow A) E K at lb
    change price (xrow A) E K ≤ _ at ub
    change _ = price (xrow A) E K + K.card at rank
    omega
  · intro card
    have cost : price (xrow A) E K=n+3*E.card-K.card := by
      change _ = price (xrow A) E K + K.card at rank
      omega
    have all := cal.2.2.mp (fun p => (pk p).trans (by rw [cost]))
    intro S p
    exact (fitEq _ _ _ _).trans (all S p)

abbrev lows (A : Finset (W n)) (B : W n) :=
  A.filter (fun u => Disjoint u B ∧ u∪B∈A)

private theorem pairLoss (A : Finset (W n)) (B : W n) (w : W n → Nat) (d : Nat) :
    (∀ Z ⊆ A, Z.sum w ≤ d → ∃ u∈A\Z, Disjoint u B ∧ u∪B∈A\Z) ↔
    d < (lows A B).sum (fun u => min (w u) (w (u∪B))) := by
  classical
  let L := lows A B
  let pick (sel : W n → Bool) (u : W n) := if sel u then u else u∪B
  have info (u) (hu : u∈L) := Finset.mem_filter.mp hu
  have side (sel) (u) (hu : u∈L) : pick sel u ∈ A := by
    dsimp [pick]; split
    · exact (info u hu).1
    · exact (info u hu).2.2
  have recovers (sel) (u) (hu : u∈L) : pick sel u \ B = u := by
    dsimp [pick]; split
    · exact Finset.sdiff_eq_self_of_disjoint (info u hu).2.1
    · exact Finset.union_sdiff_cancel_right (info u hu).2.1
  have inj (sel) : Set.InjOn (pick sel) L := by
    intro u hu v hv eq
    exact (recovers sel u hu).symm.trans ((congrArg (fun z => z \ B) eq).trans (recovers sel v hv))
  constructor
  · intro robust
    by_contra! cheap
    let sel (u : W n) := decide (w u ≤ w (u∪B))
    let Z := L.image (pick sel)
    have sub : Z ⊆ A := by
      rintro _ hz; obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz; exact side sel u hu
    have bill : Z.sum w = L.sum (fun u => min (w u) (w (u∪B))) := by
      rw [Finset.sum_image (inj sel)]
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : w u ≤ w (u∪B)
      · simp [pick,sel,h,min_eq_left h]
      · simp [pick,sel,h,min_eq_right (le_of_not_ge h)]
    obtain ⟨u,hu,dis,hv⟩ := robust Z sub (bill.trans_le cheap)
    have low : u∈L := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1,dis,(Finset.mem_sdiff.mp hv).1⟩
    have killed := Finset.mem_image_of_mem (pick sel) low
    change pick sel u ∈ Z at killed
    unfold pick at killed
    split at killed
    · exact (Finset.mem_sdiff.mp hu).2 killed
    · exact (Finset.mem_sdiff.mp hv).2 killed
  · intro large Z _ budget
    by_contra fail
    let sel (u : W n) := decide (u∈Z)
    have killed : L.image (pick sel) ⊆ Z := by
      rintro v hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      by_cases h : u∈Z
      · simpa [pick,sel,h] using h
      · have h' : u∪B∈Z := by
          by_contra high
          exact fail ⟨u,Finset.mem_sdiff.mpr ⟨(info u hu).1,h⟩,(info u hu).2.1,
            Finset.mem_sdiff.mpr ⟨(info u hu).2.2,high⟩⟩
        simpa [pick,sel,h] using h'
    have count : L.sum (fun u => min (w u) (w (u∪B))) ≤ (L.image (pick sel)).sum w := by
      rw [Finset.sum_image (inj sel)]
      apply Finset.sum_le_sum
      intro u _
      dsimp [pick]; split
      · exact min_le_left _ _
      · exact min_le_right _ _
    exact (not_le_of_gt large) (count.trans ((Finset.sum_le_sum_of_subset killed).trans budget))

private theorem traceLoss {α : Type} [DecidableEq α] (A : Finset α) (w : α → Nat)
    (P : α → Prop) [DecidablePred P] (d : Nat) :
    (∀ Z ⊆ A, Z.sum w ≤ d → ∃ u∈A\Z, P u) ↔ d < (A.filter P).sum w := by
  constructor
  · intro robust
    by_contra! h
    obtain ⟨u,hu,yes⟩ := robust (A.filter P) (Finset.filter_subset _ _) h
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1,yes⟩)
  · intro gap Z _ budget
    by_contra fail
    have sub : A.filter P ⊆ Z := by
      intro u hu
      by_contra absent
      exact fail ⟨u,Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu).1,absent⟩,(Finset.mem_filter.mp hu).2⟩
    exact (not_le_of_gt gap) ((Finset.sum_le_sum_of_subset sub).trans budget)

def margin (A : Finset (W n)) (w : W n → Nat) (f g : F n) :=
  (A.filter (fun u => asWord f u≠asWord g u)).sum w

private theorem byType (A : Finset (W n)) (E : Finset (Edge n)) (color : Fin n → Fin c)
    (w : W n → Nat) (d : Nat) (onto : Function.Surjective color)
    (sorted : ∀ e∈E, e.1<e.2) (part : classes E color) :
    (∀ Z ⊆ A, Z.sum w ≤ d → keeps (A\Z) E color) ↔
    (∀ j, d < (lows A (GraphSeedSamples.block color j)).sum
      (fun u => min (w u) (w (u∪GraphSeedSamples.block color j)))) ∧
    (∀ f∈target E, ∀ g∈target E, f≠g → d < margin A w f g) ∧
    ∀ f∈target E, ∀ g∈raw E, d < margin A w f g := by
  constructor
  · intro robust
    have ok := fun Z sub budget => (localTest (A\Z) E color onto sorted part).mp (robust Z sub budget)
    exact ⟨fun j => (pairLoss _ _ _ _).mp (fun Z sub h => (ok Z sub h).1 j),
      fun f hf g hg ne => (traceLoss _ _ _ _).mp (fun Z sub h => (ok Z sub h).2.1 f hf g hg ne),
      fun f hf g hg => (traceLoss _ _ _ _).mp (fun Z sub h => (ok Z sub h).2.2 f hf g hg)⟩
  · rintro ⟨pairs,diff,cross⟩ Z sub budget
    exact (localTest _ _ _ onto sorted part).mpr
      ⟨fun j => (pairLoss _ _ _ _).mpr (pairs j) Z sub budget,
        fun f hf g hg ne => (traceLoss _ _ _ _).mpr (diff f hf g hg ne) Z sub budget,
        fun f hf g hg => (traceLoss _ _ _ _).mpr (cross f hf g hg) Z sub budget⟩

private theorem copyLoss {α : Type} [DecidableEq α] (A : Finset α) (w : α → Nat)
    (pos : ∀ u∈A, 0<w u) (d : Nat) (holds : Finset α → Prop) :
    (∀ lost : α → Nat, A.sum lost ≤ d → holds (A.filter (fun u => lost u < w u))) ↔
    ∀ Z ⊆ A, Z.sum w ≤ d → holds (A\Z) := by
  classical
  constructor
  · intro ok Z sub budget
    let lost (u : α) := if u∈Z then w u else 0
    have cost : A.sum lost = Z.sum w := by
      change (∑ u∈A, if u∈Z then w u else 0) = _
      rw [←Finset.sum_filter]
      congr 1
      ext u
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
    have remaining : A.filter (fun u => lost u < w u) = A\Z := by
      ext u
      by_cases hu : u∈A <;> by_cases hz : u∈Z <;> simp_all [lost]
    exact remaining ▸ ok lost (cost.trans_le budget)
  · intro ok lost budget
    let Z := A.filter (fun u => w u ≤ lost u)
    have bill : Z.sum w ≤ A.sum lost := (Finset.sum_le_sum (s:=Z)
      (fun u hu => (Finset.mem_filter.mp hu).2)).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    have remaining : A\Z=A.filter (fun u => lost u<w u) := by
      ext u
      by_cases hu : u∈A <;> simp [Z,hu]
    exact remaining ▸ ok Z (Finset.filter_subset _ _) (bill.trans budget)

theorem criterion :
∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  Function.Surjective color → (∀ e∈E, e.1<e.2) →
  (∀ V : Finset (Fin n), (∀ e∈E, e.1∈V ↔ e.2∈V) ↔
    ∀ i k, color i=color k → (i∈V ↔ k∈V)) →
  let W := Finset (Fin n)
  let F := (Fin n → Bool) → Bool
  let val := fun (f : F) (u : W) => f (fun i => decide (i∈u))
  let raw : Finset F := {fun _ => false,fun _ => true} ∪ Finset.univ.image (fun i x => x i) ∪
    E.image (fun e x => x e.1 == x e.2) ∪ E.image (fun e x => xor (x e.1) (x e.2))
  let target : Finset F := Finset.univ.image (fun i x => !(x i)) ∪
    E.image (fun e x => !(x e.1) && !(x e.2)) ∪ E.image (fun e x => x e.1 && !(x e.2)) ∪
    E.image (fun e x => !(x e.1) && x e.2)
  let bank := fun S : W => (({fun _ : W => false,fun _ : W => true} : Finset (W → Bool)) ∪
    Finset.univ.image (fun i u => decide (i∈u)) ∪ E.image (fun e u => decide (e.1∈u ↔ e.2∈u)) ∪
    E.image (fun e u => !(decide (e.1∈u ↔ e.2∈u))) ∪ S.image (fun i u => decide (i∉u))).toList
  let block := fun j : Fin c => Finset.univ.filter (fun i => color i=j)
  ∀ (A : Finset W) (w : W → Nat) (d : Nat), (∀ u∈A, 0<w u) →
  let gap := fun f g : F => (A.filter (fun u => val f u ≠ val g u)).sum w
  (∀ lost : W → Nat, A.sum lost ≤ d → ∀ (S : W) (p : Nat),
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (bank S).length C ∧
      C.output < (bank S).length+C.size ∧ C.size ≤ p ∧ ∀ f∈target.image val,
        ∃ j<(bank S).length+C.size, ∀ u∈A.filter (fun u => lost u < w u),
          (C.wires ((bank S).map (fun g => g u))).getD j false=f u) ↔
    (∀ j, ∃ i∈S, color i=j) ∧ n+3*E.card-S.card ≤ p) ↔
  (∀ j, (d < (A.filter (fun u => Disjoint u (block j) ∧ u∪block j∈A)).sum
    (fun u => min (w u) (w (u∪block j))))) ∧
  (∀ f∈target, ∀ g∈target, f≠g → d < gap f g) ∧
  ∀ f∈target, ∀ g∈raw, d < gap f g
 := by
  intro n c E color onto sorted part
  dsimp only
  intro A w d pos
  exact (copyLoss A w pos d (fun left => keeps left E color)).trans
    (byType A E color w d onto sorted part)

end
end GraphSampleDistance


end PEqualNP.Outside.L_meta_53214_aux

namespace PEqualNP.Outside.L_meta_53214_aux
namespace Cube
open Finset
open Classical
open scoped symmDiff



variable {α : Type} [DecidableEq α] [Fintype α]

def HasE (X : Finset (Finset α)) (i : α) : Prop := ∃ y ∈ X, i ∉ y ∧ insert i y ∈ X

noncomputable def Dir (X : Finset (Finset α)) : Finset α := univ.filter (fun i => HasE X i)

theorem mem_Dir {X : Finset (Finset α)} {i : α} : i ∈ Dir X ↔ HasE X i := by
  simp [Dir]

theorem hasE_mono {X Y : Finset (Finset α)} (h : X ⊆ Y) {i : α} (hx : HasE X i) : HasE Y i := by
  obtain ⟨y, hy, hi, hiy⟩ := hx
  exact ⟨y, h hy, hi, h hiy⟩

theorem Dir_mono {X Y : Finset (Finset α)} (h : X ⊆ Y) : Dir X ⊆ Dir Y := by
  intro i hi
  rw [mem_Dir] at hi ⊢
  exact hasE_mono h hi

theorem Dir_split (X : Finset (Finset α)) (j : α) :
    Dir X ⊆ insert j (Dir (X.filter (fun x => j ∉ x)) ∪ Dir (X.filter (fun x => j ∈ x))) := by
  intro i hi
  rw [mem_Dir] at hi
  obtain ⟨y, hy, hiy, hins⟩ := hi
  by_cases hij : i = j
  · simp [hij]
  · rw [mem_insert, mem_union, mem_Dir, mem_Dir]
    right
    by_cases hj : j ∈ y
    · right
      exact ⟨y, mem_filter.mpr ⟨hy, hj⟩, hiy, mem_filter.mpr ⟨hins, mem_insert_of_mem hj⟩⟩
    · left
      refine ⟨y, mem_filter.mpr ⟨hy, hj⟩, hiy, mem_filter.mpr ⟨hins, ?_⟩⟩
      rw [mem_insert]; push_neg; exact ⟨Ne.symm hij, hj⟩

theorem card_split (X : Finset (Finset α)) (j : α) :
    (X.filter (fun x => j ∈ x)).card + (X.filter (fun x => j ∉ x)).card = X.card :=
  card_filter_add_card_filter_not _

theorem lower : ∀ (k : ℕ) (X : Finset (Finset α)), X.card = k → X.Nonempty →
    (Dir X).card + 1 ≤ X.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro X hk hne
  by_cases hD : Dir X = ∅
  · rw [hD, card_empty]; exact hne.card_pos
  · obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hD
    obtain ⟨y, hy, hjy, hins⟩ := mem_Dir.mp hj
    have h0 : y ∈ X.filter (fun x => j ∉ x) := mem_filter.mpr ⟨hy, hjy⟩
    have h1 : insert j y ∈ X.filter (fun x => j ∈ x) := mem_filter.mpr ⟨hins, mem_insert_self j y⟩
    have hsum := card_split X j
    have hc0 : 0 < (X.filter (fun x => j ∉ x)).card := card_pos.mpr ⟨y, h0⟩
    have hc1 : 0 < (X.filter (fun x => j ∈ x)).card := card_pos.mpr ⟨_, h1⟩
    have i0 := ih _ (by omega) (X.filter (fun x => j ∉ x)) rfl ⟨y, h0⟩
    have i1 := ih _ (by omega) (X.filter (fun x => j ∈ x)) rfl ⟨_, h1⟩
    have hs := card_le_card (Dir_split X j)
    have hu := card_union_le (Dir (X.filter (fun x => j ∉ x))) (Dir (X.filter (fun x => j ∈ x)))
    have hi := card_insert_le j (Dir (X.filter (fun x => j ∉ x)) ∪ Dir (X.filter (fun x => j ∈ x)))
    omega

def Tight (X : Finset (Finset α)) : Prop := X.card = (Dir X).card + 1

theorem j_not_dir0 (X : Finset (Finset α)) (j : α) : j ∉ Dir (X.filter (fun x => j ∉ x)) := by
  intro h
  obtain ⟨u, _, _, hiu⟩ := mem_Dir.mp h
  exact (mem_filter.mp hiu).2 (mem_insert_self j u)

theorem j_not_dir1 (X : Finset (Finset α)) (j : α) : j ∉ Dir (X.filter (fun x => j ∈ x)) := by
  intro h
  obtain ⟨u, hu, hju, _⟩ := mem_Dir.mp h
  exact hju (mem_filter.mp hu).2

theorem tight_split {X : Finset (Finset α)} (hX : Tight X) {j : α} (hj : j ∈ Dir X) :
    Tight (X.filter (fun x => j ∉ x)) ∧ Tight (X.filter (fun x => j ∈ x)) ∧
    Disjoint (Dir (X.filter (fun x => j ∉ x))) (Dir (X.filter (fun x => j ∈ x))) ∧
    (X.filter (fun x => j ∉ x)).Nonempty ∧ (X.filter (fun x => j ∈ x)).Nonempty := by
  obtain ⟨y, hy, hjy, hins⟩ := mem_Dir.mp hj
  have h0 : y ∈ X.filter (fun x => j ∉ x) := mem_filter.mpr ⟨hy, hjy⟩
  have h1 : insert j y ∈ X.filter (fun x => j ∈ x) := mem_filter.mpr ⟨hins, mem_insert_self j y⟩
  have hsum := card_split X j
  have i0 := lower _ (X.filter (fun x => j ∉ x)) rfl ⟨y, h0⟩
  have i1 := lower _ (X.filter (fun x => j ∈ x)) rfl ⟨_, h1⟩
  have hs := card_le_card (Dir_split X j)
  have hu := card_union_add_card_inter (Dir (X.filter (fun x => j ∉ x))) (Dir (X.filter (fun x => j ∈ x)))
  have hjn : j ∉ Dir (X.filter (fun x => j ∉ x)) ∪ Dir (X.filter (fun x => j ∈ x)) := by
    intro h
    rcases mem_union.mp h with h | h
    · exact j_not_dir0 X j h
    · exact j_not_dir1 X j h
  have hi := card_insert_of_notMem hjn
  unfold Tight at hX
  refine ⟨?_, ?_, ?_, ⟨y, h0⟩, ⟨_, h1⟩⟩
  · unfold Tight; omega
  · unfold Tight; omega
  · rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]; omega

theorem filter_lt {X : Finset (Finset α)} {p : Finset α → Prop} [DecidablePred p] {x : Finset α} (hx : x ∈ X)
    (hp : ¬ p x) : (X.filter p).card < X.card :=
  card_lt_card (filter_ssubset.mpr ⟨x, hx, hp⟩)

theorem const : ∀ (k : ℕ) (X : Finset (Finset α)), X.card = k → Tight X →
    ∀ x ∈ X, ∀ y ∈ X, ∀ i, i ∉ Dir X → (i ∈ x ↔ i ∈ y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro X hk hX x hx y hy i hi
  by_cases hD : Dir X = ∅
  · have : X.card = 1 := by unfold Tight at hX; rw [hD] at hX; simpa using hX
    obtain ⟨a, ha⟩ := card_eq_one.mp this
    rw [ha, mem_singleton] at hx hy; rw [hx, hy]
  · obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hD
    obtain ⟨t0, t1, -, -, -⟩ := tight_split hX hj
    obtain ⟨u, hu, hju, hins⟩ := mem_Dir.mp hj
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    have hi0 : i ∉ Dir (X.filter (fun x => j ∉ x)) := fun h => hi (Dir_mono (filter_subset _ _) h)
    have hi1 : i ∉ Dir (X.filter (fun x => j ∈ x)) := fun h => hi (Dir_mono (filter_subset _ _) h)
    have lt0 : (X.filter (fun x => j ∉ x)).card < k :=
      by rw [← hk]; exact filter_lt (p := fun x => j ∉ x) hins (by simp)
    have lt1 : (X.filter (fun x => j ∈ x)).card < k := by
      rw [← hk]; exact filter_lt (p := fun x => j ∈ x) hu (by simpa using hju)
    have hu0 : u ∈ X.filter (fun x => j ∉ x) := mem_filter.mpr ⟨hu, hju⟩
    have hu1 : insert j u ∈ X.filter (fun x => j ∈ x) := mem_filter.mpr ⟨hins, mem_insert_self _ _⟩
    have e0 := ih _ lt0 _ rfl t0
    have e1 := ih _ lt1 _ rfl t1
    have bridge : i ∈ insert j u ↔ i ∈ u := by rw [mem_insert]; simp [hij]
    by_cases jx : j ∈ x <;> by_cases jy : j ∈ y
    · exact e1 x (mem_filter.mpr ⟨hx, jx⟩) y (mem_filter.mpr ⟨hy, jy⟩) i hi1
    · rw [e1 x (mem_filter.mpr ⟨hx, jx⟩) _ hu1 i hi1, bridge]
      exact e0 u hu0 y (mem_filter.mpr ⟨hy, jy⟩) i hi0
    · rw [e0 x (mem_filter.mpr ⟨hx, jx⟩) u hu0 i hi0, ← bridge]
      exact e1 _ hu1 y (mem_filter.mpr ⟨hy, jy⟩) i hi1
    · exact e0 x (mem_filter.mpr ⟨hx, jx⟩) y (mem_filter.mpr ⟨hy, jy⟩) i hi0

theorem uniq {X : Finset (Finset α)} (hX : Tight X) {j : α} {u v : Finset α}
    (hu : u ∈ X) (hju : j ∉ u) (hu' : insert j u ∈ X)
    (hv : v ∈ X) (hjv : j ∉ v) (hv' : insert j v ∈ X) : u = v := by
  have hj : j ∈ Dir X := mem_Dir.mpr ⟨u, hu, hju, hu'⟩
  obtain ⟨t0, t1, hd, -, -⟩ := tight_split hX hj
  ext i
  by_cases hij : i = j
  · subst hij; simp [hju, hjv]
  by_cases h0 : i ∈ Dir (X.filter (fun x => j ∉ x))
  · have h1 : i ∉ Dir (X.filter (fun x => j ∈ x)) := disjoint_left.mp hd h0
    have := const _ _ rfl t1 (insert j u) (mem_filter.mpr ⟨hu', mem_insert_self _ _⟩)
      (insert j v) (mem_filter.mpr ⟨hv', mem_insert_self _ _⟩) i h1
    simpa [mem_insert, hij] using this
  · exact const _ _ rfl t0 u (mem_filter.mpr ⟨hu, hju⟩) v (mem_filter.mpr ⟨hv, hjv⟩) i h0

theorem sd_single {u : Finset α} {j : α} (h : j ∉ u) : u ∆ {j} = insert j u := by
  ext i; by_cases hij : i = j
  · subst hij; simp [mem_symmDiff, h]
  · simp [mem_symmDiff, hij]

theorem sd_single' {u : Finset α} {j : α} (h : j ∉ u) : (insert j u) ∆ {j} = u := by
  ext i; by_cases hij : i = j
  · subst hij; simp [mem_symmDiff, h]
  · simp [mem_symmDiff, hij]

theorem rootDir : ∀ (k : ℕ) (X : Finset (Finset α)), X.card = k → Tight X →
    ∀ w ∈ X, ∀ x ∈ X, x ≠ w → ∃ j, j ∈ x ∆ w ∧ w ∆ {j} ∈ X := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro X hk hX w hw x hx hxw
  obtain ⟨j, hj⟩ : ∃ j, j ∈ x ∆ w := by
    by_contra h
    push_neg at h
    apply hxw
    have : x ∆ w = ∅ := eq_empty_of_forall_notMem h
    exact symmDiff_eq_bot.mp this
  have hjD : j ∈ Dir X := by
    by_contra hn
    have := const _ X rfl hX x hx w hw j hn
    rw [mem_symmDiff] at hj
    rcases hj with ⟨a, b⟩ | ⟨a, b⟩
    · exact b (this.mp a)
    · exact b (this.mpr a)
  obtain ⟨t0, t1, hd, -, -⟩ := tight_split hX hjD
  obtain ⟨u, hu, hju, hins⟩ := mem_Dir.mp hjD
  have hu0 : u ∈ X.filter (fun x => j ∉ x) := mem_filter.mpr ⟨hu, hju⟩
  have hu1 : insert j u ∈ X.filter (fun x => j ∈ x) := mem_filter.mpr ⟨hins, mem_insert_self _ _⟩
  rw [mem_symmDiff] at hj
  rcases hj with ⟨hjx, hjw⟩ | ⟨hjw, hjx⟩
  · by_cases huw : u = w
    · subst huw
      refine ⟨j, mem_symmDiff.mpr (Or.inl ⟨hjx, hju⟩), ?_⟩
      rw [sd_single hju]
      exact hins
    · have lt : (X.filter (fun x => j ∉ x)).card < k := by
        rw [← hk]; exact filter_lt (p := fun x => j ∉ x) hx (by simpa using hjx)
      obtain ⟨i, hi, hiX⟩ := ih _ lt _ rfl t0 w (mem_filter.mpr ⟨hw, hjw⟩) u hu0 huw
      refine ⟨i, ?_, (mem_filter.mp hiX).1⟩
      have hi0 : i ∈ Dir (X.filter (fun x => j ∉ x)) := by
        by_contra hn
        have := const _ _ rfl t0 u hu0 w (mem_filter.mpr ⟨hw, hjw⟩) i hn
        rw [mem_symmDiff] at hi
        rcases hi with ⟨a, b⟩ | ⟨a, b⟩
        · exact b (this.mp a)
        · exact b (this.mpr a)
      have hi1 : i ∉ Dir (X.filter (fun x => j ∈ x)) := disjoint_left.mp hd hi0
      have hij : i ≠ j := fun h => j_not_dir0 X j (h ▸ hi0)
      have := const _ _ rfl t1 x (mem_filter.mpr ⟨hx, hjx⟩) (insert j u) hu1 i hi1
      rw [mem_insert] at this
      rw [mem_symmDiff] at hi ⊢
      rcases hi with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨this.mpr (Or.inr a), b⟩
      · refine Or.inr ⟨a, fun hx' => ?_⟩
        rcases this.mp hx' with h | h
        · exact hij h
        · exact b h
  · by_cases huw : insert j u = w
    · subst huw
      refine ⟨j, mem_symmDiff.mpr (Or.inr ⟨mem_insert_self _ _, hjx⟩), ?_⟩
      rw [sd_single' hju]
      exact hu
    · have lt : (X.filter (fun x => j ∈ x)).card < k := by
        rw [← hk]; exact filter_lt (p := fun x => j ∈ x) hx (by simpa using hjx)
      obtain ⟨i, hi, hiX⟩ := ih _ lt _ rfl t1 w (mem_filter.mpr ⟨hw, hjw⟩) (insert j u) hu1 huw
      refine ⟨i, ?_, (mem_filter.mp hiX).1⟩
      have hi1 : i ∈ Dir (X.filter (fun x => j ∈ x)) := by
        by_contra hn
        have := const _ _ rfl t1 (insert j u) hu1 w (mem_filter.mpr ⟨hw, hjw⟩) i hn
        rw [mem_symmDiff] at hi
        rcases hi with ⟨a, b⟩ | ⟨a, b⟩
        · exact b (this.mp a)
        · exact b (this.mpr a)
      have hi0 : i ∉ Dir (X.filter (fun x => j ∉ x)) := fun h => disjoint_left.mp hd h hi1
      have hij : i ≠ j := fun h => j_not_dir1 X j (h ▸ hi1)
      have := const _ _ rfl t0 x (mem_filter.mpr ⟨hx, hjx⟩) u hu0 i hi0
      rw [mem_symmDiff, mem_insert] at hi
      rw [mem_symmDiff]
      rcases hi with ⟨a, b⟩ | ⟨a, b⟩
      · rcases a with a | a
        · exact absurd a hij
        · exact Or.inl ⟨this.mpr a, b⟩
      · refine Or.inr ⟨a, fun hx' => b (Or.inr (this.mp hx'))⟩

/-! Rooted trees with prescribed root directions. -/

noncomputable def Fs (H K : Finset α) : Finset (Finset (Finset α)) :=
  H.powerset.powerset.filter (fun X => ∅ ∈ X ∧ X.card = H.card + 1 ∧
    (∀ i ∈ H, HasE X i) ∧ ∀ j ∈ H, ({j} ∈ X ↔ j ∈ K))

theorem Dir_sub {H : Finset α} {X : Finset (Finset α)} (h : X ⊆ H.powerset) : Dir X ⊆ H := by
  intro i hi
  obtain ⟨y, -, -, hy⟩ := mem_Dir.mp hi
  exact mem_powerset.mp (h hy) (mem_insert_self i y)

theorem tight_of {H : Finset α} {X : Finset (Finset α)} (h : X ⊆ H.powerset)
    (hc : X.card = H.card + 1) (he : ∀ i ∈ H, HasE X i) : Tight X ∧ Dir X = H := by
  have : Dir X = H := Subset.antisymm (Dir_sub h) (fun i hi => mem_Dir.mpr (he i hi))
  exact ⟨by unfold Tight; rw [this]; exact hc, this⟩

theorem mem_Fs {H K : Finset α} {X : Finset (Finset α)} : X ∈ Fs H K ↔
    X ⊆ H.powerset ∧ ∅ ∈ X ∧ X.card = H.card + 1 ∧
    (∀ i ∈ H, HasE X i) ∧ ∀ j ∈ H, ({j} ∈ X ↔ j ∈ K) := by
  simp only [Fs, mem_filter, mem_powerset]

theorem Q1 {X : Finset (Finset α)} (hX : Tight X) (h0 : ∅ ∈ X) {r j : α} (hr : {r} ∈ X)
    (hj : insert r {j} ∈ X) (hjr : j ≠ r) {y : Finset α} (hy : y ∈ X) (hry : r ∉ y) : j ∉ y := by
  have hrD : r ∈ Dir X := mem_Dir.mpr ⟨∅, h0, notMem_empty r, by simpa using hr⟩
  obtain ⟨t0, t1, hd, -, -⟩ := tight_split hX hrD
  have hj1 : j ∈ Dir (X.filter (fun x => r ∈ x)) := by
    refine mem_Dir.mpr ⟨{r}, mem_filter.mpr ⟨hr, mem_singleton_self r⟩, ?_, ?_⟩
    · simpa using hjr
    · refine mem_filter.mpr ⟨?_, ?_⟩
      · rw [pair_comm]; exact hj
      · simp
  have hj0 : j ∉ Dir (X.filter (fun x => r ∉ x)) := fun h => disjoint_left.mp hd h hj1
  have := const _ _ rfl t0 y (mem_filter.mpr ⟨hy, hry⟩) ∅ (mem_filter.mpr ⟨h0, notMem_empty r⟩) j hj0
  simpa using this

theorem Q2 {X : Finset (Finset α)} (hX : Tight X) (h0 : ∅ ∈ X) {r : α} (hr : {r} ∈ X)
    {y : Finset α} (hy : y ∈ X) (hry : r ∈ y) (hne : y ≠ {r}) :
    ∃ j ∈ y, j ≠ r ∧ insert r {j} ∈ X := by
  have hrD : r ∈ Dir X := mem_Dir.mpr ⟨∅, h0, notMem_empty r, by simpa using hr⟩
  obtain ⟨t0, t1, hd, -, -⟩ := tight_split hX hrD
  obtain ⟨j, hj, hjX⟩ := rootDir _ _ rfl t1 {r} (mem_filter.mpr ⟨hr, mem_singleton_self r⟩)
    y (mem_filter.mpr ⟨hy, hry⟩) hne
  rw [mem_symmDiff, mem_singleton] at hj
  have hj' : j ∈ y ∧ j ≠ r := by
    rcases hj with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨a, b⟩
    · exact absurd (a ▸ hry) b
  refine ⟨j, hj'.1, hj'.2, ?_⟩
  have := (mem_filter.mp hjX).1
  rw [sd_single (by simpa using hj'.2), pair_comm] at this
  exact this

noncomputable def gl (r : α) (J : Finset α) (y : Finset α) : Finset α :=
  if ∃ j ∈ y, j ∈ J then insert r y else y

theorem gl_erase (r : α) (J : Finset α) {y : Finset α} (h : r ∉ y) : (gl r J y).erase r = y := by
  unfold gl
  split_ifs
  · exact erase_insert h
  · exact erase_eq_of_notMem h

theorem gl_empty (r : α) (J : Finset α) : gl r J ∅ = ∅ := by
  simp [gl]

theorem gl_single_in (r : α) {J : Finset α} {j : α} (h : j ∈ J) : gl r J {j} = insert r {j} := by
  unfold gl
  rw [if_pos ⟨j, mem_singleton_self j, h⟩]

theorem gl_single_out (r : α) {J : Finset α} {j : α} (h : j ∉ J) : gl r J {j} = {j} := by
  unfold gl
  rw [if_neg]
  rintro ⟨i, hi, hiJ⟩
  rw [mem_singleton] at hi
  exact h (hi ▸ hiJ)

theorem erase_eq_single {y : Finset α} {r j : α} (h : y.erase r = {j}) :
    y = {j} ∨ y = insert r {j} := by
  by_cases hr : r ∈ y
  · right; rw [← h, insert_erase hr]
  · left; rwa [erase_eq_of_notMem hr] at h

theorem fwd_key {H K : Finset α} {r : α} (hr : r ∈ K) (hK : K ⊆ H) {X : Finset (Finset α)}
    (hX : X ∈ Fs H K) :
    ∀ y ∈ X, y ≠ {r} → gl r ((H \ K).filter (fun j => insert r {j} ∈ X)) (y.erase r) = y := by
  obtain ⟨hsub, h0, hc, he, hroot⟩ := mem_Fs.mp hX
  obtain ⟨hT, -⟩ := tight_of hsub hc he
  have hrX : {r} ∈ X := (hroot r (hK hr)).mpr hr
  intro y hy hne
  by_cases hry : r ∈ y
  · obtain ⟨j, hjy, hjr, hjX⟩ := Q2 hT h0 hrX hy hry hne
    have hjH : j ∈ H := mem_powerset.mp (hsub hy) hjy
    have hjK : j ∉ K := by
      intro hjK
      have h1 : {j} ∈ X := (hroot j hjH).mpr hjK
      have := uniq hT (u := ∅) (v := {r}) h0 (notMem_empty j) (by simpa using h1) hrX
        (by simpa using hjr) (by rw [pair_comm]; exact hjX)
      exact (singleton_ne_empty r) this.symm
    unfold gl
    rw [if_pos ⟨j, mem_erase.mpr ⟨hjr, hjy⟩, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hjH, hjK⟩, hjX⟩⟩]
    exact insert_erase hry
  · rw [erase_eq_of_notMem hry]
    unfold gl
    rw [if_neg]
    rintro ⟨j, hjy, hjJ⟩
    obtain ⟨hjHK, hjX⟩ := mem_filter.mp hjJ
    have hjr : j ≠ r := fun e => (mem_sdiff.mp hjHK).2 (e ▸ hr)
    exact Q1 hT h0 hrX hjX hjr hy hry hjy

theorem Fs_rec {H K : Finset α} {r : α} (hr : r ∈ K) (hK : K ⊆ H) :
    (Fs H K).card = ∑ J ∈ (H \ K).powerset, (Fs (H.erase r) (K.erase r ∪ J)).card := by
  rw [← card_sigma]
  have hrH : r ∈ H := hK hr
  refine card_nbij' (fun X => ⟨(H \ K).filter (fun j => insert r {j} ∈ X), X.image (fun x => x.erase r)⟩)
    (fun p => insert {r} (p.2.image (gl r p.1))) ?_ ?_ ?_ ?_
  · -- forward maps into the sigma
    intro X hX
    have hX' := hX
    rw [mem_coe] at hX'
    obtain ⟨hsub, h0, hc, he, hroot⟩ := mem_Fs.mp hX'
    obtain ⟨hT, -⟩ := tight_of hsub hc he
    have hrX : {r} ∈ X := (hroot r hrH).mpr hr
    rw [mem_coe, mem_sigma]
    dsimp only
    refine ⟨mem_powerset.mpr (filter_subset _ _), ?_⟩
    rw [mem_Fs]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact mem_powerset.mpr (erase_subset_erase r (mem_powerset.mp (hsub hx)))
    · exact mem_image.mpr ⟨∅, h0, erase_empty r⟩
    · have himg : X.image (fun x => x.erase r) = (X.erase {r}).image (fun x => x.erase r) := by
        ext z
        simp only [mem_image, mem_erase]
        constructor
        · rintro ⟨x, hx, rfl⟩
          by_cases hxr : x = {r}
          · refine ⟨∅, ⟨(singleton_ne_empty r).symm, h0⟩, ?_⟩
            rw [hxr]; simp
          · exact ⟨x, ⟨hxr, hx⟩, rfl⟩
        · rintro ⟨x, ⟨-, hx⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
      rw [himg, card_image_of_injOn, card_erase_of_mem hrX, card_erase_of_mem hrH, hc]
      · have : 0 < H.card := card_pos.mpr ⟨r, hrH⟩
        omega
      · intro x hx y hy hxy
        simp only [coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff] at hx hy
        try simp only at hxy
        by_cases hxr : r ∈ x <;> by_cases hyr : r ∈ y
        · rw [← insert_erase hxr, ← insert_erase hyr, hxy]
        · exfalso
          rw [erase_eq_of_notMem hyr] at hxy
          have := uniq hT (u := ∅) (v := y) h0 (notMem_empty r) (by simpa using hrX) hy.1 hyr
            (by rw [← hxy, insert_erase hxr]; exact hx.1)
          apply hx.2
          rw [← insert_erase hxr, hxy, ← this]
          simp
        · exfalso
          rw [erase_eq_of_notMem hxr] at hxy
          have := uniq hT (u := ∅) (v := x) h0 (notMem_empty r) (by simpa using hrX) hx.1 hxr
            (by rw [hxy, insert_erase hyr]; exact hy.1)
          apply hy.2
          rw [← insert_erase hyr, ← hxy, ← this]
          simp
        · rw [erase_eq_of_notMem hxr, erase_eq_of_notMem hyr] at hxy
          exact hxy
    · intro i hi
      obtain ⟨hir, hiH⟩ := mem_erase.mp hi
      obtain ⟨y, hy, hiy, hins⟩ := he i hiH
      refine ⟨y.erase r, mem_image_of_mem _ hy, fun h => hiy (mem_of_mem_erase h), ?_⟩
      rw [← erase_insert_of_ne hir]
      exact mem_image_of_mem _ hins
    · intro j hj
      obtain ⟨hjr, hjH⟩ := mem_erase.mp hj
      rw [mem_union, mem_erase, mem_filter, mem_sdiff]
      constructor
      · intro h
        obtain ⟨x, hx, hxe⟩ := mem_image.mp h
        rcases erase_eq_single hxe with rfl | rfl
        · exact Or.inl ⟨hjr, (hroot j hjH).mp hx⟩
        · by_cases hjK : j ∈ K
          · exact Or.inl ⟨hjr, hjK⟩
          · exact Or.inr ⟨⟨hjH, hjK⟩, hx⟩
      · rintro (⟨-, hjK⟩ | ⟨-, hx⟩)
        · refine mem_image.mpr ⟨{j}, (hroot j hjH).mpr hjK, ?_⟩
          exact erase_eq_of_notMem (by simpa using hjr.symm)
        · refine mem_image.mpr ⟨insert r {j}, hx, ?_⟩
          rw [erase_insert (by simpa using hjr.symm)]
  · -- backward maps into Fs
    rintro ⟨J, X'⟩ hp
    rw [mem_coe, mem_sigma] at hp
    obtain ⟨hJ, hX'⟩ := hp
    have hJ' : J ⊆ H \ K := mem_powerset.mp hJ
    obtain ⟨hsub, h0, hc, he, hroot⟩ := mem_Fs.mp hX'
    obtain ⟨hT, -⟩ := tight_of hsub hc he
    have hnr : ∀ y ∈ X', r ∉ y := fun y hy hry =>
      (notMem_erase r H) (mem_powerset.mp (hsub hy) hry)
    have hyH : ∀ y ∈ X', y ⊆ H := fun y hy => (mem_powerset.mp (hsub hy)).trans (erase_subset r H)
    rw [mem_coe, mem_Fs]
    simp only
    have hnotin : {r} ∉ X'.image (gl r J) := by
      intro h
      obtain ⟨y, hy, hye⟩ := mem_image.mp h
      have : y = ∅ := by
        rw [← gl_erase r J (hnr y hy), hye]; simp
      rw [this, gl_empty] at hye
      exact singleton_ne_empty r hye.symm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [mem_insert] at hz
      rcases hz with rfl | hz
      · exact mem_powerset.mpr (singleton_subset_iff.mpr hrH)
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        rw [mem_powerset]
        unfold gl
        split_ifs
        · exact insert_subset hrH (hyH y hy)
        · exact hyH y hy
    · exact mem_insert_of_mem (mem_image.mpr ⟨∅, h0, gl_empty r J⟩)
    · rw [card_insert_of_notMem hnotin, card_image_of_injOn, hc, card_erase_of_mem hrH]
      · have : 0 < H.card := card_pos.mpr ⟨r, hrH⟩
        omega
      · intro x hx y hy hxy
        rw [← gl_erase r J (hnr x hx), ← gl_erase r J (hnr y hy)]
        try simp only at hxy
        rw [hxy]
    · intro i hi
      by_cases hir : i = r
      · subst hir
        exact ⟨∅, mem_insert_of_mem (mem_image.mpr ⟨∅, h0, gl_empty i J⟩), notMem_empty i,
          by simp⟩
      · obtain ⟨u, hu, hiu, hins⟩ := he i (mem_erase.mpr ⟨hir, hi⟩)
        by_cases cu : ∃ j ∈ u, j ∈ J
        · have ci : ∃ j ∈ insert i u, j ∈ J := by
            obtain ⟨j, hj, hjJ⟩ := cu; exact ⟨j, mem_insert_of_mem hj, hjJ⟩
          refine ⟨insert r u, ?_, ?_, ?_⟩
          · refine mem_insert_of_mem (mem_image.mpr ⟨u, hu, ?_⟩)
            unfold gl; rw [if_pos cu]
          · rw [mem_insert]; push_neg; exact ⟨hir, hiu⟩
          · refine mem_insert_of_mem (mem_image.mpr ⟨insert i u, hins, ?_⟩)
            unfold gl; rw [if_pos ci, insert_comm]
        · by_cases ci : ∃ j ∈ insert i u, j ∈ J
          · have hiJ : i ∈ J := by
              obtain ⟨j, hj, hjJ⟩ := ci
              rcases mem_insert.mp hj with rfl | hj
              · exact hjJ
              · exact absurd ⟨j, hj, hjJ⟩ cu
            have hi1 : {i} ∈ X' := (hroot i (mem_erase.mpr ⟨hir, hi⟩)).mpr (mem_union_right _ hiJ)
            have hu0 : u = ∅ := uniq hT hu hiu hins h0 (notMem_empty i) (by simpa using hi1)
            refine ⟨{r}, mem_insert_self _ _, by simpa using hir, ?_⟩
            refine mem_insert_of_mem (mem_image.mpr ⟨{i}, hi1, ?_⟩)
            rw [gl_single_in r hiJ, pair_comm]
          · refine ⟨u, ?_, hiu, ?_⟩
            · refine mem_insert_of_mem (mem_image.mpr ⟨u, hu, ?_⟩)
              unfold gl; rw [if_neg cu]
            · refine mem_insert_of_mem (mem_image.mpr ⟨insert i u, hins, ?_⟩)
              unfold gl; rw [if_neg ci]
    · intro j hj
      constructor
      · intro h
        rw [mem_insert] at h
        rcases h with h | h
        · rw [singleton_inj] at h; exact h ▸ hr
        · by_cases hjr : j = r
          · exact hjr ▸ hr
          obtain ⟨y, hy, hye⟩ := mem_image.mp h
          have hy' : y = {j} := by
            rw [← gl_erase r J (hnr y hy), hye]
            exact erase_eq_of_notMem (by simpa using (Ne.symm hjr))
          subst hy'
          have := (hroot j (mem_erase.mpr ⟨hjr, hj⟩)).mp hy
          rcases mem_union.mp this with h1 | h1
          · exact mem_of_mem_erase h1
          · exfalso
            rw [gl_single_in r h1] at hye
            have : r ∈ ({j} : Finset α) := hye ▸ mem_insert_self r {j}
            exact hjr (mem_singleton.mp this).symm
      · intro hjK
        by_cases hjr : j = r
        · rw [hjr]; exact mem_insert_self _ _
        · have hjJ : j ∉ J := fun h => (mem_sdiff.mp (hJ' h)).2 hjK
          have h1 : {j} ∈ X' :=
            (hroot j (mem_erase.mpr ⟨hjr, hj⟩)).mpr (mem_union_left _ (mem_erase.mpr ⟨hjr, hjK⟩))
          exact mem_insert_of_mem (mem_image.mpr ⟨{j}, h1, gl_single_out r hjJ⟩)
  · -- left inverse
    intro X hX
    rw [mem_coe] at hX
    have key := fwd_key hr hK hX
    obtain ⟨hsub, h0, hc, he, hroot⟩ := mem_Fs.mp hX
    have hrX : {r} ∈ X := (hroot r hrH).mpr hr
    simp only
    ext z
    rw [mem_insert, image_image]
    constructor
    · rintro (rfl | hz)
      · exact hrX
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        simp only [Function.comp]
        by_cases hxr : x = {r}
        · subst hxr; simp only [erase_singleton, gl_empty]; exact h0
        · rw [key x hx hxr]; exact hx
    · intro hz
      by_cases hzr : z = {r}
      · exact Or.inl hzr
      · exact Or.inr (mem_image.mpr ⟨z, hz, key z hz hzr⟩)
  · -- right inverse
    rintro ⟨J, X'⟩ hp
    rw [mem_coe, mem_sigma] at hp
    obtain ⟨hJ, hX'⟩ := hp
    have hJ' : J ⊆ H \ K := mem_powerset.mp hJ
    obtain ⟨hsub, h0, hc, he, hroot⟩ := mem_Fs.mp hX'
    have hnr : ∀ y ∈ X', r ∉ y := fun y hy hry =>
      (notMem_erase r H) (mem_powerset.mp (hsub hy) hry)
    simp only
    rw [Sigma.mk.injEq]
    constructor
    · ext j
      rw [mem_filter, mem_insert]
      constructor
      · rintro ⟨hjHK, h⟩
        have hjr : j ≠ r := fun e => (mem_sdiff.mp hjHK).2 (e ▸ hr)
        rcases h with h | h
        · exfalso
          have : j ∈ ({r} : Finset α) := h ▸ (by simp)
          exact hjr (mem_singleton.mp this)
        · obtain ⟨y, hy, hye⟩ := mem_image.mp h
          have hy' : y = {j} := by
            rw [← gl_erase r J (hnr y hy), hye, erase_insert (by simpa using hjr.symm)]
          subst hy'
          by_contra hjJ
          rw [gl_single_out r hjJ] at hye
          have : r ∈ ({j} : Finset α) := hye ▸ mem_insert_self r {j}
          exact hjr (mem_singleton.mp this).symm
      · intro hjJ
        have hjHK := hJ' hjJ
        have hjr : j ≠ r := fun e => (mem_sdiff.mp hjHK).2 (e ▸ hr)
        refine ⟨hjHK, Or.inr (mem_image.mpr ⟨{j}, ?_, gl_single_in r hjJ⟩)⟩
        exact (hroot j (mem_erase.mpr ⟨hjr, (mem_sdiff.mp hjHK).1⟩)).mpr (mem_union_right _ hjJ)
    · apply heq_of_eq
      rw [image_insert, erase_singleton, image_image]
      have : X'.image ((fun x => x.erase r) ∘ gl r J) = X' := by
        rw [image_congr (g := id), image_id]
        intro y hy
        exact gl_erase r J (hnr y hy)
      rw [this]
      exact insert_eq_of_mem h0

/-! Numerics. -/

def phi (N k : ℕ) : ℕ := if N = 0 then 1 else k * (N + k) ^ (N - 1)

theorem phi_sum (N k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ range (N + 1), N.choose j * phi (N - j) (k - 1 + j) = phi N k := by
  rcases N with _ | n
  · simp [phi]
  rw [sum_range_succ]
  simp only [Nat.choose_self, Nat.sub_self]
  have hlast : phi 0 (k - 1 + (n + 1)) = 1 := by simp [phi]
  rw [hlast]
  set M := n + k with hM
  have hterm : ∀ j ∈ range (n + 1), (n + 1).choose j * phi (n + 1 - j) (k - 1 + j) =
      (n + 1).choose j * ((k - 1 + j) * M ^ (n - j)) := by
    intro j hj
    rw [mem_range] at hj
    unfold phi
    rw [if_neg (by omega)]
    congr 3
    omega
    omega
  rw [sum_congr rfl hterm]
  -- binomial identities
  have hA : (1 + M) ^ (n + 1) = ∑ j ∈ range (n + 1), (n + 1).choose j * (M * M ^ (n - j)) + 1 := by
    rw [add_pow, sum_range_succ]
    simp only [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, mul_one, Nat.cast_id]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]
    ring
  have hB : ∑ j ∈ range (n + 1), (n + 1).choose j * ((n + 1 - j) * M ^ (n - j)) =
      (n + 1) * (1 + M) ^ n := by
    rw [add_pow, mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have := Nat.choose_mul_succ_eq n j
    simp only [one_pow, one_mul, Nat.cast_id]
    calc (n + 1).choose j * ((n + 1 - j) * M ^ (n - j))
        = ((n + 1).choose j * (n + 1 - j)) * M ^ (n - j) := by ring
      _ = (n.choose j * (n + 1)) * M ^ (n - j) := by rw [this]
      _ = (n + 1) * (M ^ (n - j) * n.choose j) := by ring
  have hsum : ∑ j ∈ range (n + 1), (n + 1).choose j * ((k - 1 + j) * M ^ (n - j)) +
      ∑ j ∈ range (n + 1), (n + 1).choose j * ((n + 1 - j) * M ^ (n - j)) =
      ∑ j ∈ range (n + 1), (n + 1).choose j * (M * M ^ (n - j)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [← mul_add, ← add_mul]
    congr 2
    omega
  unfold phi
  rw [if_neg (by omega), show n + 1 - 1 = n by omega, show n + 1 + k = 1 + M by omega]
  rw [hB] at hsum
  have hP : (1 + M) ^ (n + 1) = (1 + M) ^ n * (1 + M) := pow_succ _ _
  set T := ∑ j ∈ range (n + 1), (n + 1).choose j * ((k - 1 + j) * M ^ (n - j))
  set P := (1 + M) ^ n
  have e1 : T + (n + 1) * P + 1 = P * (1 + M) := by rw [← hP, hA, ← hsum]; try ring
  have e2 : P * (1 + M) = P * (n + 1) + k * P := by rw [hM]; ring
  linarith

/-! Rooted trees: total count. -/

noncomputable def Rs (H : Finset α) : Finset (Finset (Finset α)) :=
  H.powerset.powerset.filter (fun X => ∅ ∈ X ∧ X.card = H.card + 1 ∧ ∀ i ∈ H, HasE X i)

theorem Fs_card : ∀ (d : ℕ) (H K : Finset α), H.card = d → K ⊆ H →
    (Fs H K).card = phi (H \ K).card K.card := by
  intro d
  induction d with
  | zero =>
    intro H K hH hK
    have hH0 : H = ∅ := card_eq_zero.mp hH
    subst hH0
    have hK0 : K = ∅ := subset_empty.mp hK
    subst hK0
    have : Fs (∅ : Finset α) ∅ = {{∅}} := by
      ext X
      rw [mem_Fs, mem_singleton]
      simp only [powerset_empty, card_empty, zero_add, notMem_empty, false_implies, implies_true,
        and_true]
      constructor
      · rintro ⟨hs, h0, -⟩
        exact Subset.antisymm hs (singleton_subset_iff.mpr h0)
      · rintro rfl
        exact ⟨Subset.refl _, mem_singleton_self _, card_singleton _⟩
    rw [this]
    simp [phi]
  | succ d ih =>
    intro H K hH hK
    by_cases hK0 : K = ∅
    · subst hK0
      have : Fs H (∅ : Finset α) = ∅ := by
        ext X
        simp only [notMem_empty, iff_false]
        intro hX
        obtain ⟨hsub, h0, hc, he, hroot⟩ := mem_Fs.mp hX
        obtain ⟨hT, -⟩ := tight_of hsub hc he
        have h1 : 1 < X.card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h1
        obtain ⟨x, hx, hx0⟩ : ∃ x ∈ X, x ≠ ∅ := by
          by_cases ha0 : a = ∅
          · exact ⟨b, hb, fun h => hab (ha0.trans h.symm)⟩
          · exact ⟨a, ha, ha0⟩
        obtain ⟨j, hj, hjX⟩ := rootDir _ X rfl hT ∅ h0 x hx hx0
        have hj' : j ∈ x := by
          rw [mem_symmDiff] at hj
          rcases hj with ⟨a, -⟩ | ⟨a, -⟩
          · exact a
          · exact absurd a (notMem_empty j)
        have hjX' : {j} ∈ X := by
          have e : (∅ : Finset α) ∆ {j} = {j} := by
            ext i; simp [mem_symmDiff]
          rw [e] at hjX; exact hjX
        exact (notMem_empty j) ((hroot j (mem_powerset.mp (hsub hx) hj')).mp hjX')
      rw [this, card_empty, sdiff_empty, hH]
      simp [phi]
    · obtain ⟨r, hr⟩ := nonempty_iff_ne_empty.mpr hK0
      have hrH := hK hr
      rw [Fs_rec hr hK]
      have hterm : ∀ J ∈ (H \ K).powerset, (Fs (H.erase r) (K.erase r ∪ J)).card =
          phi ((H \ K).card - J.card) (K.card - 1 + J.card) := by
        intro J hJ
        have hJ' := mem_powerset.mp hJ
        have hdisj : Disjoint (K.erase r) J := by
          rw [disjoint_left]
          intro a ha haJ
          exact (mem_sdiff.mp (hJ' haJ)).2 (mem_of_mem_erase ha)
        have hsub : K.erase r ∪ J ⊆ H.erase r := by
          intro a ha
          rcases mem_union.mp ha with ha | ha
          · exact erase_subset_erase r hK ha
          · have := mem_sdiff.mp (hJ' ha)
            exact mem_erase.mpr ⟨fun e => this.2 (e ▸ hr), this.1⟩
        rw [ih (H.erase r) (K.erase r ∪ J) (by rw [card_erase_of_mem hrH]; omega) hsub]
        congr 1
        · have : H.erase r \ (K.erase r ∪ J) = (H \ K) \ J := by
            ext a
            simp only [mem_sdiff, mem_erase, mem_union]
            constructor
            · rintro ⟨⟨har, haH⟩, hn⟩
              push_neg at hn
              exact ⟨⟨haH, fun haK => hn.1 har haK⟩, hn.2⟩
            · rintro ⟨⟨haH, haK⟩, haJ⟩
              refine ⟨⟨fun e => haK (e ▸ hr), haH⟩, ?_⟩
              rintro (⟨-, h⟩ | h)
              · exact haK h
              · exact haJ h
          rw [this, card_sdiff_of_subset hJ']
        · rw [card_union_of_disjoint hdisj, card_erase_of_mem hr]
      rw [sum_congr rfl hterm]
      rw [sum_powerset_apply_card (fun j => phi ((H \ K).card - j) (K.card - 1 + j))]
      simp only [smul_eq_mul]
      exact phi_sum _ _ (card_pos.mpr ⟨r, hr⟩)

theorem Rs_card (H : Finset α) : (Rs H).card = (H.card + 1) ^ (H.card - 1) := by
  have hmap : ∀ X ∈ Rs H, H.filter (fun j => {j} ∈ X) ∈ H.powerset :=
    fun X _ => mem_powerset.mpr (filter_subset _ _)
  rw [card_eq_sum_card_fiberwise hmap]
  have hfib : ∀ K ∈ H.powerset, ((Rs H).filter (fun X => H.filter (fun j => {j} ∈ X) = K)).card =
      phi (H.card - K.card) K.card := by
    intro K hK
    have hK' := mem_powerset.mp hK
    rw [← card_sdiff_of_subset hK', ← Fs_card _ H K rfl hK']
    congr 1
    ext X
    simp only [mem_filter, Rs, mem_Fs, mem_powerset]
    constructor
    · rintro ⟨⟨hs, h0, hc, he⟩, hK2⟩
      refine ⟨hs, h0, hc, he, fun j hj => ?_⟩
      rw [← hK2, mem_filter]
      exact ⟨fun h => ⟨hj, h⟩, fun h => h.2⟩
    · rintro ⟨hs, h0, hc, he, hroot⟩
      refine ⟨⟨hs, h0, hc, he⟩, ?_⟩
      ext j
      rw [mem_filter]
      constructor
      · rintro ⟨hj, h⟩; exact (hroot j hj).mp h
      · intro h; exact ⟨hK' h, (hroot j (hK' h)).mpr h⟩
  rw [sum_congr rfl hfib]
  rw [sum_powerset_apply_card (fun k => phi (H.card - k) k)]
  simp only [smul_eq_mul]
  have := phi_sum H.card 1 le_rfl
  simp only [Nat.sub_self, zero_add] at this
  rw [this]
  unfold phi
  split_ifs with h
  · rw [h]; norm_num
  · ring

/-! Translation double counting. -/

theorem hasE_sd {Y : Finset (Finset α)} {i : α} (h : HasE Y i) (t : Finset α) :
    HasE (Y.image (· ∆ t)) i := by
  obtain ⟨u, hu, hiu, hins⟩ := h
  by_cases hit : i ∈ t
  · refine ⟨(insert i u) ∆ t, mem_image_of_mem _ hins, ?_, ?_⟩
    · simp [mem_symmDiff, hit]
    · have : insert i ((insert i u) ∆ t) = u ∆ t := by
        ext x
        by_cases hx : x = i
        · subst hx; simp [mem_symmDiff, hit, hiu]
        · simp [mem_symmDiff, hx]
      rw [this]; exact mem_image_of_mem _ hu
  · refine ⟨u ∆ t, mem_image_of_mem _ hu, ?_, ?_⟩
    · simp [mem_symmDiff, hit, hiu]
    · have : insert i (u ∆ t) = (insert i u) ∆ t := by
        ext x
        by_cases hx : x = i
        · subst hx; simp [mem_symmDiff, hit, hiu]
        · simp [mem_symmDiff, hx]
      rw [this]; exact mem_image_of_mem _ hins

noncomputable def Ns (Z H : Finset α) : Finset (Finset (Finset α)) :=
  Z.powerset.powerset.filter (fun Y => Y.card = H.card + 1 ∧ ∀ i ∈ H, HasE Y i)

theorem mem_Ns {Z H : Finset α} {Y : Finset (Finset α)} : Y ∈ Ns Z H ↔
    Y ⊆ Z.powerset ∧ Y.card = H.card + 1 ∧ ∀ i ∈ H, HasE Y i := by
  simp only [Ns, mem_filter, mem_powerset]

theorem mem_Rs {H : Finset α} {X : Finset (Finset α)} : X ∈ Rs H ↔
    X ⊆ H.powerset ∧ ∅ ∈ X ∧ X.card = H.card + 1 ∧ ∀ i ∈ H, HasE X i := by
  simp only [Rs, mem_filter, mem_powerset]

theorem sd_inv (t : Finset α) (Y : Finset (Finset α)) : (Y.image (· ∆ t)).image (· ∆ t) = Y := by
  rw [image_image]
  have : ((· ∆ t) ∘ (· ∆ t) : Finset α → Finset α) = id := by
    funext x; simp [symmDiff_symmDiff_cancel_right]
  rw [this, image_id]

theorem Ns_mul {Z H : Finset α} (hHZ : H ⊆ Z) :
    (Ns Z H).card * (H.card + 1) = 2 ^ Z.card * (Rs H).card := by
  have hsum : ∑ Y ∈ Ns Z H, Y.card = (Ns Z H).card * (H.card + 1) := by
    rw [sum_congr rfl (fun Y hY => (mem_filter.mp hY).2.1), sum_const, smul_eq_mul]
  rw [← hsum, ← card_powerset Z, ← card_product, ← card_sigma]
  refine card_nbij' (fun p => (p.2, p.1.image (· ∆ p.2))) (fun q => ⟨q.2.image (· ∆ q.1), q.1⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨Y, y⟩ hp
    rw [mem_coe, mem_sigma] at hp
    dsimp only at hp
    obtain ⟨hY, hy⟩ := hp
    rw [mem_Ns] at hY
    obtain ⟨hs, hc, he⟩ := hY
    have hD : Dir Y = H := by
      have h1 : H ⊆ Dir Y := fun i hi => mem_Dir.mpr (he i hi)
      have h2 := lower _ Y rfl ⟨y, hy⟩
      exact (eq_of_subset_of_card_le h1 (by omega)).symm
    have hT : Tight Y := by unfold Tight; rw [hD]; exact hc
    rw [mem_coe, mem_product]
    refine ⟨mem_powerset.mpr (mem_powerset.mp (hs hy)), ?_⟩
    rw [mem_Rs]
    refine ⟨?_, mem_image.mpr ⟨y, hy, by simp⟩, ?_, fun i hi => hasE_sd (he i hi) y⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      rw [mem_powerset]
      intro i hi
      by_contra hiH
      rw [← hD] at hiH
      have := const _ Y rfl hT x hx y hy i hiH
      rw [mem_symmDiff] at hi
      rcases hi with ⟨a, b⟩ | ⟨a, b⟩
      · exact b (this.mp a)
      · exact b (this.mpr a)
    · rw [card_image_of_injective _ (symmDiff_left_injective y), hc]
  · rintro ⟨t, Y'⟩ hq
    rw [mem_coe, mem_product] at hq
    obtain ⟨ht, hY'⟩ := hq
    rw [mem_Rs] at hY'
    rw [mem_powerset] at ht
    obtain ⟨hs, h0, hc, he⟩ := hY'
    rw [mem_coe, mem_sigma]
    refine ⟨?_, mem_image.mpr ⟨∅, h0, by simp⟩⟩
    rw [mem_Ns]
    refine ⟨?_, ?_, fun i hi => hasE_sd (he i hi) t⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      rw [mem_powerset]
      intro i hi
      rw [mem_symmDiff] at hi
      rcases hi with ⟨hi, -⟩ | ⟨hi, -⟩
      · exact hHZ (mem_powerset.mp (hs hx) hi)
      · exact ht hi
    · rw [card_image_of_injective _ (symmDiff_left_injective t), hc]
  · rintro ⟨Y, y⟩ _
    simp only
    rw [sd_inv]
  · rintro ⟨t, Y'⟩ _
    simp only
    rw [sd_inv]

def tc (d : ℕ) : ℕ := if d ≤ 1 then 1 else 2 ^ d * (d + 1) ^ (d - 2)

theorem Ns_card {Z H : Finset α} (hHZ : H ⊆ Z) :
    (Ns Z H).card = 2 ^ (Z.card - H.card) * tc H.card := by
  have h := Ns_mul hHZ
  rw [Rs_card] at h
  have hle : H.card ≤ Z.card := card_le_card hHZ
  set d := H.card
  set z := Z.card
  unfold tc
  rcases Nat.lt_or_ge d 2 with hd | hd
  · rw [if_pos (by omega), mul_one]
    interval_cases d
    · simpa using h
    · have : 2 ^ z = 2 ^ (z - 1) * 2 := by
        rw [← pow_succ]; congr 1; omega
      rw [this] at h
      simp at h
      omega
  · rw [if_neg (by omega)]
    have e1 : (d + 1) ^ (d - 1) = (d + 1) ^ (d - 2) * (d + 1) := by
      rw [← pow_succ]; congr 1; omega
    have e2 : 2 ^ z = 2 ^ (z - d) * 2 ^ d := by
      rw [← pow_add]; congr 1; omega
    rw [e1, e2] at h
    apply Nat.eq_of_mul_eq_mul_right (show 0 < d + 1 by omega)
    rw [h]; ring

end Cube
end PEqualNP.Outside.L_meta_53214_aux


namespace PEqualNP.Outside.L_meta_53214_aux
namespace Count
open Finset
open Classical
open Cube

variable {m : ℕ}

theorem ca_ne_nb (i j : Fin m) : Fin.castAdd m i ≠ Fin.natAdd m j := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.coe_castAdd, Fin.coe_natAdd] at this
  have := i.isLt
  omega

theorem ca_inj {i j : Fin m} (h : Fin.castAdd m i = Fin.castAdd m j) : i = j := by
  have := congrArg Fin.val h
  simp only [Fin.coe_castAdd] at this
  exact Fin.ext this

theorem nb_inj {i j : Fin m} (h : Fin.natAdd m i = Fin.natAdd m j) : i = j := by
  have := congrArg Fin.val h
  simp only [Fin.coe_natAdd] at this
  exact Fin.ext (by omega)

def color (v : Fin (m + m)) : Fin m :=
  if h : v.val < m then ⟨v.val, h⟩ else ⟨v.val - m, by have := v.isLt; omega⟩

theorem color_ca (i : Fin m) : color (Fin.castAdd m i) = i := by
  unfold color
  rw [dif_pos (by simp)]
  ext; simp

theorem color_nb (i : Fin m) : color (Fin.natAdd m i) = i := by
  unfold color
  rw [dif_neg (by simp)]
  ext; simp

theorem cases_v (v : Fin (m + m)) :
    v = Fin.castAdd m (color v) ∨ v = Fin.natAdd m (color v) := by
  unfold color
  by_cases h : v.val < m
  · left; rw [dif_pos h]; ext; simp
  · right; rw [dif_neg h]; ext; simp; omega

def patF (x : Finset (Fin (m + m))) (i : Fin m) : Fin 3 :=
  if Fin.castAdd m i ∈ x then (if Fin.natAdd m i ∈ x then 0 else 1)
  else (if Fin.natAdd m i ∈ x then 2 else 0)

def blk (i : Fin m) : Finset (Fin (m + m)) := {Fin.castAdd m i, Fin.natAdd m i}

def Zs (z : Fin m → Fin 3) : Finset (Fin m) := univ.filter (fun i => z i = 0)

def psi (z : Fin m → Fin 3) (x : Finset (Fin (m + m))) : Finset (Fin m) :=
  univ.filter (fun i => z i = 0 ∧ Fin.castAdd m i ∈ x)

def emb (z : Fin m → Fin 3) (s : Finset (Fin m)) : Finset (Fin (m + m)) :=
  (s ∪ univ.filter (fun i => z i = 1)).image (Fin.castAdd m) ∪
    (s ∪ univ.filter (fun i => z i = 2)).image (Fin.natAdd m)

theorem fin3 (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  fin_cases t <;> simp [-Fin.natAdd_eq_addNat]

theorem mem_emb_ca (z : Fin m → Fin 3) (s : Finset (Fin m)) (i : Fin m) :
    Fin.castAdd m i ∈ emb z s ↔ (i ∈ s ∨ z i = 1) := by
  unfold emb
  rw [mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨j, hj, e⟩ | ⟨j, hj, e⟩)
    · rw [ca_inj e] at hj; simpa using hj
    · exact absurd e.symm (ca_ne_nb i j)
  · intro h
    left
    exact ⟨i, by simpa using h, rfl⟩

theorem mem_emb_nb (z : Fin m → Fin 3) (s : Finset (Fin m)) (i : Fin m) :
    Fin.natAdd m i ∈ emb z s ↔ (i ∈ s ∨ z i = 2) := by
  unfold emb
  rw [mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨j, hj, e⟩ | ⟨j, hj, e⟩)
    · exact absurd e (ca_ne_nb j i)
    · rw [nb_inj e] at hj; simpa using hj
  · intro h
    right
    exact ⟨i, by simpa using h, rfl⟩

theorem mem_Zs {z : Fin m → Fin 3} {i : Fin m} : i ∈ Zs z ↔ z i = 0 := by
  simp [-Fin.natAdd_eq_addNat, Zs]

theorem pat_emb {z : Fin m → Fin 3} {s : Finset (Fin m)} (hs : s ⊆ Zs z) :
    patF (emb z s) = z := by
  funext i
  unfold patF
  simp only [mem_emb_ca, mem_emb_nb]
  rcases fin3 (z i) with h | h | h
  · by_cases hi : i ∈ s <;> simp [-Fin.natAdd_eq_addNat, hi, h]
  · have hi : i ∉ s := fun hi => by have := mem_Zs.mp (hs hi); rw [h] at this; exact absurd this (by decide)
    simp [-Fin.natAdd_eq_addNat, hi, h]
  · have hi : i ∉ s := fun hi => by have := mem_Zs.mp (hs hi); rw [h] at this; exact absurd this (by decide)
    simp [-Fin.natAdd_eq_addNat, hi, h]

theorem psi_emb {z : Fin m → Fin 3} {s : Finset (Fin m)} (hs : s ⊆ Zs z) :
    psi z (emb z s) = s := by
  ext i
  unfold psi
  rw [mem_filter, mem_emb_ca]
  constructor
  · rintro ⟨-, h0, h | h⟩
    · exact h
    · rw [h0] at h; exact absurd h (by decide)
  · intro hi
    exact ⟨mem_univ _, mem_Zs.mp (hs hi), Or.inl hi⟩

theorem psi_sub (z : Fin m → Fin 3) (x : Finset (Fin (m + m))) : psi z x ⊆ Zs z := by
  intro i hi
  unfold psi at hi
  exact mem_Zs.mpr (mem_filter.mp hi).2.1

theorem emb_psi {z : Fin m → Fin 3} {x : Finset (Fin (m + m))} (hx : patF x = z) :
    emb z (psi z x) = x := by
  subst hx
  ext v
  rcases cases_v v with h | h
  · rw [h, mem_emb_ca]
    unfold psi
    rw [mem_filter]
    unfold patF
    by_cases ha : Fin.castAdd m (color v) ∈ x <;> by_cases hb : Fin.natAdd m (color v) ∈ x <;>
      simp [-Fin.natAdd_eq_addNat, ha, hb]
  · rw [h, mem_emb_nb]
    unfold psi
    rw [mem_filter]
    unfold patF
    by_cases ha : Fin.castAdd m (color v) ∈ x <;> by_cases hb : Fin.natAdd m (color v) ∈ x <;>
      simp [-Fin.natAdd_eq_addNat, ha, hb]

theorem psi_injOn (z : Fin m → Fin 3) (X : Finset (Finset (Fin (m + m))))
    (hX : ∀ x ∈ X, patF x = z) : Set.InjOn (psi z) X := by
  intro x hx y hy hxy
  rw [← emb_psi (hX x hx), ← emb_psi (hX y hy)]
  try simp only at hxy
  rw [hxy]

theorem emb_injOn (z : Fin m → Fin 3) (Y : Finset (Finset (Fin m)))
    (hY : ∀ s ∈ Y, s ⊆ Zs z) : Set.InjOn (emb z) Y := by
  intro x hx y hy hxy
  rw [← psi_emb (hY x hx), ← psi_emb (hY y hy)]
  try simp only at hxy
  rw [hxy]

theorem disj_blk {u : Finset (Fin (m + m))} {i : Fin m} :
    Disjoint u (blk i) ↔ Fin.castAdd m i ∉ u ∧ Fin.natAdd m i ∉ u := by
  unfold blk
  rw [disjoint_comm, disjoint_insert_left, disjoint_singleton_left]

theorem mem_blk {i : Fin m} (v : Fin (m + m)) :
    v ∈ blk i ↔ v = Fin.castAdd m i ∨ v = Fin.natAdd m i := by
  unfold blk
  simp only [mem_insert, mem_singleton]

theorem mem_union_blk {u : Finset (Fin (m + m))} {i : Fin m} (v : Fin (m + m)) :
    v ∈ u ∪ blk i ↔ v ∈ u ∨ v = Fin.castAdd m i ∨ v = Fin.natAdd m i := by
  rw [mem_union, mem_blk]

theorem edge1 {z : Fin m → Fin 3} {u : Finset (Fin (m + m))} {i : Fin m} (hu : patF u = z)
    (hd : Disjoint u (blk i)) :
    z i = 0 ∧ i ∉ psi z u ∧ patF (u ∪ blk i) = z ∧ psi z (u ∪ blk i) = insert i (psi z u) := by
  rw [disj_blk] at hd
  have hz : z i = 0 := by rw [← hu]; unfold patF; simp [-Fin.natAdd_eq_addNat, hd.1, hd.2]
  refine ⟨hz, ?_, ?_, ?_⟩
  · unfold psi; simp [-Fin.natAdd_eq_addNat, hd.1]
  · rw [← hu]
    funext j
    unfold patF
    by_cases hij : j = i
    · subst hij; simp [-Fin.natAdd_eq_addNat, mem_union, mem_blk, hd.1, hd.2]
    · have h1 : Fin.castAdd m j ≠ Fin.castAdd m i := fun e => hij (ca_inj e)
      have h2 : Fin.castAdd m j ≠ Fin.natAdd m i := ca_ne_nb j i
      have h3 : Fin.natAdd m j ≠ Fin.castAdd m i := fun e => ca_ne_nb i j e.symm
      have h4 : Fin.natAdd m j ≠ Fin.natAdd m i := fun e => hij (nb_inj e)
      simp [-Fin.natAdd_eq_addNat, mem_union, mem_blk, h1, h2, h3, h4]
  · ext j
    unfold psi
    rw [mem_insert, mem_filter, mem_filter, mem_union_blk]
    by_cases hij : j = i
    · subst hij; simp [-Fin.natAdd_eq_addNat, hz]
    · have h1 : Fin.castAdd m j ≠ Fin.castAdd m i := fun e => hij (ca_inj e)
      have h2 : Fin.castAdd m j ≠ Fin.natAdd m i := ca_ne_nb j i
      simp [-Fin.natAdd_eq_addNat, h1, h2, hij]

theorem edge2 {z : Fin m → Fin 3} {s : Finset (Fin m)} {i : Fin m} (hs : s ⊆ Zs z)
    (hz : z i = 0) (hi : i ∉ s) :
    Disjoint (emb z s) (blk i) ∧ emb z s ∪ blk i = emb z (insert i s) := by
  refine ⟨?_, ?_⟩
  · rw [disj_blk, mem_emb_ca, mem_emb_nb, hz]
    simp [-Fin.natAdd_eq_addNat, hi]
  · ext v
    rw [mem_union_blk]
    rcases cases_v v with h | h
    · rw [h, mem_emb_ca, mem_emb_ca, mem_insert]
      constructor
      · rintro (h1 | h1 | h1)
        · tauto
        · exact Or.inl (Or.inl (ca_inj h1))
        · exact absurd h1 (ca_ne_nb _ _)
      · rintro ((h1 | h1) | h1)
        · right; left; rw [h1]
        · left; left; exact h1
        · left; right; exact h1
    · rw [h, mem_emb_nb, mem_emb_nb, mem_insert]
      constructor
      · rintro (h1 | h1 | h1)
        · tauto
        · exact absurd h1.symm (ca_ne_nb _ _)
        · exact Or.inl (Or.inl (nb_inj h1))
      · rintro ((h1 | h1) | h1)
        · right; right; rw [h1]
        · left; left; exact h1
        · left; right; exact h1

def HasEF (A : Finset (Finset (Fin (m + m)))) (i : Fin m) : Prop :=
  ∃ u ∈ A, Disjoint u (blk i) ∧ u ∪ blk i ∈ A

theorem hasEF_to {z : Fin m → Fin 3} {X : Finset (Finset (Fin (m + m)))}
    (hX : ∀ x ∈ X, patF x = z) {i : Fin m} (h : HasEF X i) :
    z i = 0 ∧ HasE (X.image (psi z)) i := by
  obtain ⟨u, hu, hd, hu'⟩ := h
  obtain ⟨hz, hi, -, he⟩ := edge1 (hX u hu) hd
  refine ⟨hz, psi z u, mem_image_of_mem _ hu, hi, ?_⟩
  rw [← he]
  exact mem_image_of_mem _ hu'

theorem hasE_from {z : Fin m → Fin 3} {Y : Finset (Finset (Fin m))}
    (hY : ∀ s ∈ Y, s ⊆ Zs z) {i : Fin m} (hz : z i = 0) (h : HasE Y i) :
    HasEF (Y.image (emb z)) i := by
  obtain ⟨u, hu, hi, hu'⟩ := h
  obtain ⟨hd, he⟩ := edge2 (hY u hu) hz hi
  refine ⟨emb z u, mem_image_of_mem _ hu, hd, ?_⟩
  rw [he]
  exact mem_image_of_mem _ hu'

def fib (A : Finset (Finset (Fin (m + m)))) (z : Fin m → Fin 3) : Finset (Finset (Fin (m + m))) :=
  A.filter (fun x => patF x = z)

def pre (a : Fin m → Fin m → Fin 3) (z : Fin m → Fin 3) : Finset (Fin m) :=
  univ.filter (fun i => a i = z)

def CondC (A : Finset (Finset (Fin (m + m)))) : Prop := ∀ i, HasEF A i

noncomputable def host (P : Finset (Fin m → Fin 3)) (A : Finset (Finset (Fin (m + m)))) :
    Fin m → Fin m → Fin 3 :=
  fun i => if h : ∃ z ∈ P, HasEF (fib A z) i then h.choose else fun _ => 0

theorem fib_pat {A : Finset (Finset (Fin (m + m)))} {z : Fin m → Fin 3} :
    ∀ x ∈ fib A z, patF x = z := fun x hx => (mem_filter.mp hx).2

theorem host_spec {P : Finset (Fin m → Fin 3)} {A : Finset (Finset (Fin (m + m)))}
    (himg : A.image patF = P) (hC : CondC A) (i : Fin m) :
    host P A i ∈ P ∧ HasEF (fib A (host P A i)) i := by
  have h : ∃ z ∈ P, HasEF (fib A z) i := by
    obtain ⟨u, hu, hd, hu'⟩ := hC i
    obtain ⟨-, -, hp, -⟩ := edge1 (rfl : patF u = patF u) hd
    refine ⟨patF u, himg ▸ mem_image_of_mem _ hu, u, mem_filter.mpr ⟨hu, rfl⟩, hd,
      mem_filter.mpr ⟨hu', hp⟩⟩
  unfold host
  rw [dif_pos h]
  exact h.choose_spec

theorem sum_pre {P : Finset (Fin m → Fin 3)} {a : Fin m → Fin m → Fin 3} (ha : ∀ i, a i ∈ P) :
    ∑ z ∈ P, (pre a z).card = m := by
  have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin m))) (t := P) (f := a)
    (fun i _ => ha i)
  rw [card_univ, Fintype.card_fin] at this
  exact this.symm

theorem sum_fib {P : Finset (Fin m → Fin 3)} {A : Finset (Finset (Fin (m + m)))}
    (himg : A.image patF = P) : ∑ z ∈ P, (fib A z).card = A.card := by
  have := card_eq_sum_card_fiberwise (s := A) (t := P) (f := patF)
    (fun x hx => himg ▸ mem_image_of_mem _ hx)
  exact this.symm

theorem fib_ne {P : Finset (Fin m → Fin 3)} {A : Finset (Finset (Fin (m + m)))}
    (himg : A.image patF = P) {z : Fin m → Fin 3} (hz : z ∈ P) : (fib A z).Nonempty := by
  rw [← himg] at hz
  obtain ⟨x, hx, e⟩ := mem_image.mp hz
  exact ⟨x, mem_filter.mpr ⟨hx, e⟩⟩

theorem size_eq {P : Finset (Fin m → Fin 3)} {A : Finset (Finset (Fin (m + m)))}
    (himg : A.image patF = P) (hcard : A.card = m + P.card) {a : Fin m → Fin m → Fin 3}
    (ha : ∀ i, a i ∈ P)
    (hpre : ∀ z ∈ P, ∀ i ∈ pre a z, HasE ((fib A z).image (psi z)) i) :
    ∀ z ∈ P, (fib A z).card = (pre a z).card + 1 := by
  have hge : ∀ z ∈ P, (pre a z).card + 1 ≤ (fib A z).card := by
    intro z hz
    have hc : ((fib A z).image (psi z)).card = (fib A z).card :=
      card_image_of_injOn (psi_injOn z _ fib_pat)
    have hne : ((fib A z).image (psi z)).Nonempty := (fib_ne himg hz).image _
    have hl := lower _ _ rfl hne
    have hsub : pre a z ⊆ Dir ((fib A z).image (psi z)) :=
      fun i hi => mem_Dir.mpr (hpre z hz i hi)
    have := card_le_card hsub
    omega
  have hs : ∑ z ∈ P, ((pre a z).card + 1) = ∑ z ∈ P, (fib A z).card := by
    rw [sum_add_distrib, sum_pre ha, sum_fib himg, hcard, sum_const, smul_eq_mul, mul_one]
  exact (sum_eq_sum_iff_of_le hge).mp hs |> fun h z hz => (h z hz).symm

end Count
end PEqualNP.Outside.L_meta_53214_aux


namespace PEqualNP.Outside.L_meta_53214_aux
namespace Count
open Finset
open Classical
open Cube

variable {m : ℕ}

theorem glue {P : Finset (Fin m → Fin 3)} {g : (Fin m → Fin 3) → Finset (Finset (Fin m))}
    (hgZ : ∀ z ∈ P, ∀ s ∈ g z, s ⊆ Zs z) :
    (∀ z ∈ P, fib (P.biUnion (fun z => (g z).image (emb z))) z = (g z).image (emb z)) ∧
    (∀ z ∉ P, fib (P.biUnion (fun z => (g z).image (emb z))) z = ∅) ∧
    (∀ z ∈ P, (fib (P.biUnion (fun z => (g z).image (emb z))) z).image (psi z) = g z) := by
  have hpatA : ∀ z ∈ P, ∀ s ∈ g z, patF (emb z s) = z := fun z hz s hs => pat_emb (hgZ z hz s hs)
  have hfib : ∀ z ∈ P, fib (P.biUnion (fun z => (g z).image (emb z))) z = (g z).image (emb z) := by
    intro z hz
    ext x
    simp only [fib, mem_filter, mem_biUnion, mem_image]
    constructor
    · rintro ⟨⟨z', hz', s, hs, rfl⟩, hx⟩
      rw [hpatA z' hz' s hs] at hx
      subst hx
      exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨z, hz, s, hs, rfl⟩, hpatA z hz s hs⟩
  refine ⟨hfib, ?_, ?_⟩
  · intro z hz
    ext x
    simp only [fib, mem_filter, mem_biUnion, mem_image, notMem_empty, iff_false]
    rintro ⟨⟨z', hz', s, hs, rfl⟩, hx⟩
    rw [hpatA z' hz' s hs] at hx
    exact hz (hx ▸ hz')
  · intro z hz
    rw [hfib z hz, image_image, image_congr (g := id), image_id]
    intro s hs
    exact psi_emb (hgZ z hz s hs)

theorem count_lifts (P : Finset (Fin m → Fin 3)) :
    (univ.filter (fun A : Finset (Finset (Fin (m + m))) =>
      A.image patF = P ∧ CondC A ∧ A.card = m + P.card)).card =
    ∑ a ∈ univ.filter (fun a : Fin m → Fin m → Fin 3 => ∀ i, a i ∈ P ∧ a i i = 0),
      ∏ z ∈ P, (Ns (Zs z) (pre a z)).card := by
  have hmaps : ∀ A ∈ univ.filter (fun A : Finset (Finset (Fin (m + m))) =>
      A.image patF = P ∧ CondC A ∧ A.card = m + P.card),
      host P A ∈ univ.filter (fun a : Fin m → Fin m → Fin 3 => ∀ i, a i ∈ P ∧ a i i = 0) := by
    intro A hA
    obtain ⟨himg, hC, -⟩ := (mem_filter.mp hA).2
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    obtain ⟨h1, h2⟩ := host_spec himg hC i
    exact ⟨h1, (hasEF_to fib_pat h2).1⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  apply sum_congr rfl
  intro a ha
  have ha' := (mem_filter.mp ha).2
  have haP : ∀ i, a i ∈ P := fun i => (ha' i).1
  have hT : ∏ z ∈ P, (Ns (Zs z) (pre a z)).card =
      (Fintype.piFinset (fun z => if z ∈ P then Ns (Zs z) (pre a z) else {∅})).card := by
    rw [Fintype.card_piFinset]
    rw [prod_congr rfl (fun z _ => (apply_ite card (z ∈ P) (Ns (Zs z) (pre a z)) {∅}))]
    simp only [card_singleton]
    rw [prod_ite_mem, univ_inter]
  rw [hT]
  have hgfacts : ∀ g ∈ Fintype.piFinset (fun z => if z ∈ P then Ns (Zs z) (pre a z) else {∅}),
      (∀ z ∈ P, ∀ s ∈ g z, s ⊆ Zs z) ∧ (∀ z ∈ P, (g z).card = (pre a z).card + 1) ∧
      (∀ z ∈ P, ∀ i ∈ pre a z, HasE (g z) i) ∧ (∀ z ∉ P, g z = ∅) := by
    intro g hg
    rw [Fintype.mem_piFinset] at hg
    have hgP : ∀ z ∈ P, g z ∈ Ns (Zs z) (pre a z) := fun z hz => by
      have := hg z; rwa [if_pos hz] at this
    refine ⟨fun z hz s hs => ?_, fun z hz => (mem_Ns.mp (hgP z hz)).2.1,
      fun z hz => (mem_Ns.mp (hgP z hz)).2.2, fun z hz => ?_⟩
    · exact mem_powerset.mp ((mem_Ns.mp (hgP z hz)).1 hs)
    · have := hg z; rw [if_neg hz] at this; exact mem_singleton.mp this
  refine card_nbij' (fun A => fun z => (fib A z).image (psi z))
    (fun g => P.biUnion (fun z => (g z).image (emb z))) ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_coe, mem_filter] at hA
    obtain ⟨hAL, hh⟩ := hA
    obtain ⟨himg, hC, hcard⟩ := (mem_filter.mp hAL).2
    have hpre : ∀ z ∈ P, ∀ i ∈ pre a z, HasE ((fib A z).image (psi z)) i := by
      intro z hz i hi
      have e : a i = z := (mem_filter.mp hi).2
      have := (host_spec himg hC i).2
      rw [hh, e] at this
      exact (hasEF_to fib_pat this).2
    have hsz := size_eq himg hcard haP hpre
    rw [mem_coe, Fintype.mem_piFinset]
    intro z
    dsimp only
    split_ifs with hz
    · rw [mem_Ns]
      refine ⟨fun s hs => ?_, ?_, hpre z hz⟩
      · obtain ⟨x, -, rfl⟩ := mem_image.mp hs
        exact mem_powerset.mpr (psi_sub z x)
      · rw [card_image_of_injOn (psi_injOn z _ fib_pat), hsz z hz]
    · have : fib A z = ∅ := by
        rw [fib, filter_eq_empty_iff]
        intro x hx hxz
        exact hz (himg ▸ hxz ▸ mem_image_of_mem _ hx)
      rw [this, image_empty]; exact mem_singleton_self _
  · intro g hg
    rw [mem_coe] at hg
    obtain ⟨hgZ, hgc, hgE, -⟩ := hgfacts g hg
    obtain ⟨hfib, -, hback⟩ := glue hgZ
    have hpatA : ∀ z ∈ P, ∀ s ∈ g z, patF (emb z s) = z := fun z hz s hs => pat_emb (hgZ z hz s hs)
    have himg : (P.biUnion (fun z => (g z).image (emb z))).image patF = P := by
      ext z
      simp only [mem_image, mem_biUnion]
      constructor
      · rintro ⟨x, ⟨z', hz', s, hs, rfl⟩, rfl⟩
        rw [hpatA z' hz' s hs]; exact hz'
      · intro hz
        have : (g z).Nonempty := card_pos.mp (by rw [hgc z hz]; omega)
        obtain ⟨s, hs⟩ := this
        exact ⟨emb z s, ⟨z, hz, s, hs, rfl⟩, hpatA z hz s hs⟩
    have hE : ∀ i, HasEF (fib (P.biUnion (fun z => (g z).image (emb z))) (a i)) i := by
      intro i
      rw [hfib (a i) (haP i)]
      exact hasE_from (hgZ (a i) (haP i)) (ha' i).2
        (hgE (a i) (haP i) i (mem_filter.mpr ⟨mem_univ _, rfl⟩))
    have hC : CondC (P.biUnion (fun z => (g z).image (emb z))) := by
      intro i
      obtain ⟨u, hu, hd, hu'⟩ := hE i
      exact ⟨u, (mem_filter.mp hu).1, hd, (mem_filter.mp hu').1⟩
    have hcard : (P.biUnion (fun z => (g z).image (emb z))).card = m + P.card := by
      rw [card_biUnion]
      · rw [sum_congr rfl (fun z hz => card_image_of_injOn (emb_injOn z _ (hgZ z hz)))]
        rw [sum_congr rfl hgc, sum_add_distrib, sum_pre haP, sum_const, smul_eq_mul, mul_one]
      · intro z hz z' hz' hzz'
        simp only [Function.onFun]
        rw [disjoint_left]
        intro x hx hx'
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
        obtain ⟨s', hs', e⟩ := mem_image.mp hx'
        apply hzz'
        rw [← hpatA z hz s hs, ← e, hpatA z' hz' s' hs']
    have hhost : host P (P.biUnion (fun z => (g z).image (emb z))) = a := by
      funext i
      have h : ∃ z ∈ P, HasEF (fib (P.biUnion (fun z => (g z).image (emb z))) z) i :=
        ⟨a i, haP i, hE i⟩
      unfold host
      rw [dif_pos h]
      obtain ⟨hz', hE'⟩ := h.choose_spec
      by_contra hne
      have hE'' := (hasEF_to fib_pat hE').2
      rw [hback _ hz'] at hE''
      have hi : i ∉ pre a h.choose := fun hi => hne ((mem_filter.mp hi).2).symm
      have hsub : insert i (pre a h.choose) ⊆ Dir (g h.choose) := by
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact mem_Dir.mpr hE''
        · exact mem_Dir.mpr (hgE _ hz' j hj)
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem hi] at h1
      have h2 := lower _ (g h.choose) rfl (card_pos.mp (by rw [hgc _ hz']; omega))
      rw [hgc _ hz'] at h2
      omega
    rw [mem_coe, mem_filter]
    exact ⟨mem_filter.mpr ⟨mem_univ _, himg, hC, hcard⟩, hhost⟩
  · intro A hA
    rw [mem_coe, mem_filter] at hA
    obtain ⟨himg, -, -⟩ := (mem_filter.mp hA.1).2
    simp only
    ext x
    rw [mem_biUnion]
    constructor
    · rintro ⟨z, -, hx⟩
      rw [image_image] at hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      simp only [Function.comp]
      rw [emb_psi (fib_pat y hy)]
      exact (mem_filter.mp hy).1
    · intro hx
      refine ⟨patF x, himg ▸ mem_image_of_mem _ hx, ?_⟩
      rw [image_image]
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩, by simp only [Function.comp]; exact emb_psi rfl⟩
  · intro g hg
    rw [mem_coe] at hg
    obtain ⟨hgZ, -, -, hg0⟩ := hgfacts g hg
    obtain ⟨-, hfib0, hback⟩ := glue hgZ
    simp only
    funext z
    by_cases hz : z ∈ P
    · exact hback z hz
    · rw [hfib0 z hz, hg0 z hz, image_empty]

theorem count_final (P : Finset (Fin m → Fin 3)) :
    (univ.filter (fun A : Finset (Finset (Fin (m + m))) =>
      A.image patF = P ∧ CondC A ∧ A.card = m + P.card)).card =
    2 ^ (∑ z ∈ P, (Zs z).card - m) *
      ∑ a ∈ univ.filter (fun a : Fin m → Fin m → Fin 3 => ∀ i, a i ∈ P ∧ a i i = 0),
        ∏ z ∈ P, tc (pre a z).card := by
  rw [count_lifts, mul_sum]
  apply sum_congr rfl
  intro a ha
  have ha' := (mem_filter.mp ha).2
  have hpreZ : ∀ z, pre a z ⊆ Zs z := by
    intro z i hi
    have : a i = z := (mem_filter.mp hi).2
    exact mem_Zs.mpr (this ▸ (ha' i).2)
  rw [prod_congr rfl (fun z _ => Ns_card (hpreZ z)), prod_mul_distrib, prod_pow_eq_pow_sum]
  congr 2
  rw [sum_tsub_distrib _ (fun z _ => card_le_card (hpreZ z)), sum_pre (fun i => (ha' i).1)]

end Count
end PEqualNP.Outside.L_meta_53214_aux


namespace PEqualNP.Outside.L_meta_53214_aux
namespace Count
open Finset
open Classical
open Cube

variable {m : ℕ}

abbrev Fn (n : Nat) := (Fin n → Bool) → Bool

def ev {n : Nat} (f : Fn n) (u : Finset (Fin n)) : Bool := f (fun i => decide (i ∈ u))

def tgt {n : Nat} (E : Finset (Fin n × Fin n)) : Finset (Fn n) :=
  Finset.univ.image (fun i x => !(x i)) ∪
    E.image (fun e x => !(x e.1) && !(x e.2)) ∪ E.image (fun e x => x e.1 && !(x e.2)) ∪
    E.image (fun e x => !(x e.1) && x e.2)

def rawF {n : Nat} (E : Finset (Fin n × Fin n)) : Finset (Fn n) :=
  {fun _ => false,fun _ => true} ∪ Finset.univ.image (fun i x => x i) ∪
    E.image (fun e x => x e.1 == x e.2) ∪ E.image (fun e x => xor (x e.1) (x e.2))

def EM (m : ℕ) : Finset (Fin (m + m) × Fin (m + m)) :=
  univ.image (fun i : Fin m => (Fin.castAdd m i, Fin.natAdd m i))

def Loc (d : Fin m) (L : Bool → Bool → Bool) : Fn (m + m) :=
  fun x => L (x (Fin.castAdd m d)) (x (Fin.natAdd m d))

def T5 (L : Bool → Bool → Bool) : Prop :=
  L = (fun p _ => !p) ∨ L = (fun _ q => !q) ∨ L = (fun p q => !p && !q) ∨
    L = (fun p q => p && !q) ∨ L = (fun p q => !p && q)

def R4 (L : Bool → Bool → Bool) : Prop :=
  L = (fun p _ => p) ∨ L = (fun _ q => q) ∨ L = (fun p q => p == q) ∨ L = (fun p q => xor p q)

theorem loc_of_v (v : Fin (m + m)) (Lc Ln : Bool → Bool) :
    ∃ d L, (L = (fun p _ => Lc p) ∨ L = (fun _ q => Lc q)) ∧
      (fun x : Fin (m + m) → Bool => Lc (x v)) = Loc d L := by
  rcases cases_v v with h | h
  · refine ⟨color v, fun p _ => Lc p, Or.inl rfl, ?_⟩
    funext x; simp only [Loc]; rw [← h]
  · refine ⟨color v, fun _ q => Lc q, Or.inr rfl, ?_⟩
    funext x; simp only [Loc]; rw [← h]

theorem tgt_loc {f : Fn (m + m)} (hf : f ∈ tgt (EM m)) : ∃ d L, T5 L ∧ f = Loc d L := by
  unfold tgt EM at hf
  simp only [mem_union, mem_image, mem_univ, true_and] at hf
  rcases hf with ((⟨v, rfl⟩ | ⟨e, ⟨i, rfl⟩, rfl⟩) | ⟨e, ⟨i, rfl⟩, rfl⟩) | ⟨e, ⟨i, rfl⟩, rfl⟩
  · obtain ⟨d, L, hL, e⟩ := loc_of_v v (fun p => !p) (fun p => !p)
    refine ⟨d, L, ?_, e⟩
    rcases hL with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact ⟨i, _, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
  · exact ⟨i, _, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
  · exact ⟨i, _, Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩

theorem raw_loc {g : Fn (m + m)} (hg : g ∈ rawF (EM m)) :
    (∃ c : Bool, g = fun _ => c) ∨ ∃ d L, R4 L ∧ g = Loc d L := by
  unfold rawF EM at hg
  simp only [mem_union, mem_image, mem_univ, true_and, mem_insert, mem_singleton] at hg
  rcases hg with (((rfl | rfl) | ⟨v, rfl⟩) | ⟨e, ⟨i, rfl⟩, rfl⟩) | ⟨e, ⟨i, rfl⟩, rfl⟩
  · exact Or.inl ⟨false, rfl⟩
  · exact Or.inl ⟨true, rfl⟩
  · right
    obtain ⟨d, L, hL, e⟩ := loc_of_v v (fun p => p) (fun p => p)
    refine ⟨d, L, ?_, e⟩
    rcases hL with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr ⟨i, _, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
  · exact Or.inr ⟨i, _, Or.inr (Or.inr (Or.inr rfl)), rfl⟩

theorem ev_loc (d : Fin m) (L : Bool → Bool → Bool) (u : Finset (Fin (m + m))) :
    ev (Loc d L) u = L (decide (Fin.castAdd m d ∈ u)) (decide (Fin.natAdd m d ∈ u)) := rfl

def FA (P : Finset (Fin m → Fin 3)) (a : Fin m × Bool) : Finset (Fin m → Fin 3) :=
  P.filter (fun z => z a.1 = if a.2 then 2 else 1)

structure Adm (P : Finset (Fin m → Fin 3)) : Prop where
  inj : Function.Injective (FA P)
  ne : ∀ a, (FA P a).Nonempty
  nu : ∀ a i, FA P a ≠ FA P (i, false) ∪ FA P (i, true)
  nv : ∀ a i, FA P a ≠ P \ (FA P (i, false) ∪ FA P (i, true))

theorem pat_row {u : Finset (Fin (m + m))} {d : Fin m} :
    (patF u d = 1 ↔ (Fin.castAdd m d ∈ u ∧ Fin.natAdd m d ∉ u)) ∧
    (patF u d = 2 ↔ (Fin.castAdd m d ∉ u ∧ Fin.natAdd m d ∈ u)) := by
  unfold patF
  by_cases ha : Fin.castAdd m d ∈ u <;> by_cases hb : Fin.natAdd m d ∈ u <;> simp [-Fin.natAdd_eq_addNat, ha, hb]

theorem rows {P : Finset (Fin m → Fin 3)} {A : Finset (Finset (Fin (m + m)))}
    (himg : A.image patF = P) (hC : CondC A) (hP : Adm P) (d : Fin m) (p q : Bool) :
    ∃ u ∈ A, decide (Fin.castAdd m d ∈ u) = p ∧ decide (Fin.natAdd m d ∈ u) = q := by
  obtain ⟨u0, hu0, hd, hu1⟩ := hC d
  rw [disj_blk] at hd
  have r1 : ∀ b : Bool, ∃ u ∈ A, patF u d = (if b then 2 else 1) := by
    intro b
    obtain ⟨z, hz⟩ := hP.ne (d, b)
    obtain ⟨hzP, hzd⟩ := mem_filter.mp hz
    rw [← himg] at hzP
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hzP
    exact ⟨u, hu, hzd⟩
  cases p <;> cases q
  · exact ⟨u0, hu0, by simp [-Fin.natAdd_eq_addNat, hd.1], by simp [-Fin.natAdd_eq_addNat, hd.2]⟩
  · obtain ⟨u, hu, h⟩ := r1 true
    have := (pat_row.2).mp h
    exact ⟨u, hu, by simp [-Fin.natAdd_eq_addNat, this.1], by simp [-Fin.natAdd_eq_addNat, this.2]⟩
  · obtain ⟨u, hu, h⟩ := r1 false
    have := (pat_row.1).mp h
    exact ⟨u, hu, by simp [-Fin.natAdd_eq_addNat, this.1], by simp [-Fin.natAdd_eq_addNat, this.2]⟩
  · exact ⟨u0 ∪ blk d, hu1, by simp [-Fin.natAdd_eq_addNat, mem_union, mem_blk], by simp [-Fin.natAdd_eq_addNat, mem_union, mem_blk]⟩

theorem flip_inv {u : Finset (Fin (m + m))} {d d' : Fin m} (hdd : d' ≠ d) (L : Bool → Bool → Bool) :
    ev (Loc d' L) (u ∪ blk d) = ev (Loc d' L) u := by
  rw [ev_loc, ev_loc]
  have h1 : Fin.castAdd m d' ≠ Fin.castAdd m d := fun e => hdd (ca_inj e)
  have h2 : Fin.castAdd m d' ≠ Fin.natAdd m d := ca_ne_nb d' d
  have h3 : Fin.natAdd m d' ≠ Fin.castAdd m d := fun e => ca_ne_nb d d' e.symm
  have h4 : Fin.natAdd m d' ≠ Fin.natAdd m d := fun e => hdd (nb_inj e)
  simp [-Fin.natAdd_eq_addNat, mem_union, mem_blk, h1, h2, h3, h4]

theorem sep_flip {A : Finset (Finset (Fin (m + m)))} (hC : CondC A) {d d' : Fin m} (hdd : d' ≠ d)
    {Lf : Bool → Bool → Bool} (Lg : Bool → Bool → Bool) (hs : Lf false false ≠ Lf true true) :
    ∃ u ∈ A, ev (Loc d Lf) u ≠ ev (Loc d' Lg) u := by
  obtain ⟨u0, hu0, hd, hu1⟩ := hC d
  rw [disj_blk] at hd
  by_contra hn
  push_neg at hn
  have e0 := hn u0 hu0
  have e1 := hn _ hu1
  rw [flip_inv hdd] at e1
  rw [ev_loc] at e0 e1
  simp [-Fin.natAdd_eq_addNat, hd.1, hd.2, mem_union, mem_blk] at e0 e1
  exact hs (e0.trans e1.symm)

theorem sep_const {A : Finset (Finset (Fin (m + m)))} (hC : CondC A) {d : Fin m}
    {Lf : Bool → Bool → Bool} (c : Bool) (hs : Lf false false ≠ Lf true true) :
    ∃ u ∈ A, ev (Loc d Lf) u ≠ ev (fun _ => c) u := by
  obtain ⟨u0, hu0, hd, hu1⟩ := hC d
  rw [disj_blk] at hd
  by_contra hn
  push_neg at hn
  have e0 := hn u0 hu0
  have e1 := hn _ hu1
  rw [ev_loc] at e0 e1
  simp [-Fin.natAdd_eq_addNat, hd.1, hd.2, mem_union, mem_blk] at e0 e1
  exact hs (e0.trans e1.symm)

def pv (L : Bool → Bool → Bool) (t : Fin 3) : Bool :=
  if t = 1 then L true false else if t = 2 then L false true else L false false

theorem ev_pv {d : Fin m} {L : Bool → Bool → Bool} (hL : L false false = L true true)
    (u : Finset (Fin (m + m))) : ev (Loc d L) u = pv L (patF u d) := by
  rw [ev_loc]
  unfold pv patF
  by_cases ha : Fin.castAdd m d ∈ u <;> by_cases hb : Fin.natAdd m d ∈ u <;> simp [-Fin.natAdd_eq_addNat, ha, hb, hL]

theorem pv_T5 {L : Bool → Bool → Bool} (hT : T5 L) (hL : L false false = L true true) :
    ∃ b : Bool, ∀ t, pv L t = decide (t = if b then 2 else 1) := by
  rcases hT with rfl | rfl | rfl | rfl | rfl
  · simp at hL
  · simp at hL
  · simp at hL
  · refine ⟨false, fun t => ?_⟩
    rcases fin3 t with rfl | rfl | rfl <;> simp [-Fin.natAdd_eq_addNat, pv]
  · refine ⟨true, fun t => ?_⟩
    rcases fin3 t with rfl | rfl | rfl <;> simp [-Fin.natAdd_eq_addNat, pv]

theorem pv_R4 {L : Bool → Bool → Bool} (hT : R4 L) (hL : L false false = L true true) :
    (∀ t, pv L t = decide (t = 0)) ∨ (∀ t, pv L t = decide (t ≠ 0)) := by
  rcases hT with rfl | rfl | rfl | rfl
  · simp at hL
  · simp at hL
  · left; intro t
    rcases fin3 t with rfl | rfl | rfl <;> simp [-Fin.natAdd_eq_addNat, pv]
  · right; intro t
    rcases fin3 t with rfl | rfl | rfl <;> simp [-Fin.natAdd_eq_addNat, pv]

theorem filter_agree {P : Finset (Fin m → Fin 3)} {A : Finset (Finset (Fin (m + m)))}
    (himg : A.image patF = P) {F G : (Fin m → Fin 3) → Bool}
    (h : ∀ u ∈ A, F (patF u) = G (patF u)) : P.filter (fun z => F z = true) = P.filter (fun z => G z = true) := by
  apply filter_congr
  intro z hz
  rw [← himg] at hz
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
  rw [h u hu]

theorem FA_eq (P : Finset (Fin m → Fin 3)) (d : Fin m) (b : Bool) :
    P.filter (fun z => decide (z d = if b then 2 else 1) = true) = FA P (d, b) := by
  unfold FA; simp

theorem FA_zero (P : Finset (Fin m → Fin 3)) (d : Fin m) :
    P.filter (fun z => decide (z d = 0) = true) = P \ (FA P (d, false) ∪ FA P (d, true)) := by
  ext z
  unfold FA
  simp only [mem_filter, mem_sdiff, mem_union, decide_eq_true_eq]
  rcases fin3 (z d) with h | h | h <;> simp [-Fin.natAdd_eq_addNat, h]

theorem FA_nz (P : Finset (Fin m → Fin 3)) (d : Fin m) :
    P.filter (fun z => decide (z d ≠ 0) = true) = FA P (d, false) ∪ FA P (d, true) := by
  ext z
  unfold FA
  simp only [mem_filter, mem_union, decide_eq_true_eq]
  rcases fin3 (z d) with h | h | h <;> simp [-Fin.natAdd_eq_addNat, h]

theorem T5_not_R4 {L : Bool → Bool → Bool} (h1 : T5 L) (h2 : R4 L) : False := by
  rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
    exact absurd h (by decide)

theorem sep_main {P : Finset (Fin m → Fin 3)} {A : Finset (Finset (Fin (m + m)))}
    (himg : A.image patF = P) (hC : CondC A) (hP : Adm P)
    {d d' : Fin m} {Lf Lg : Bool → Bool → Bool} (hf : T5 Lf) (hg : T5 Lg ∨ R4 Lg)
    (hne : d ≠ d' ∨ Lf ≠ Lg) : ∃ u ∈ A, ev (Loc d Lf) u ≠ ev (Loc d' Lg) u := by
  by_cases hdd : d = d'
  · subst hdd
    have hL : Lf ≠ Lg := by
      rcases hne with h | h
      · exact absurd rfl h
      · exact h
    have : ∃ p q, Lf p q ≠ Lg p q := by
      by_contra hn
      push_neg at hn
      exact hL (funext fun p => funext fun q => hn p q)
    obtain ⟨p, q, hpq⟩ := this
    obtain ⟨u, hu, hp, hq⟩ := rows himg hC hP d p q
    refine ⟨u, hu, ?_⟩
    rw [ev_loc, ev_loc, hp, hq]
    exact hpq
  · by_cases sf : Lf false false = Lf true true
    · by_cases sg : Lg false false = Lg true true
      · by_contra hn
        push_neg at hn
        obtain ⟨b, hb⟩ := pv_T5 hf sf
        have hagree : ∀ u ∈ A, (fun z : Fin m → Fin 3 => decide (z d = if b then 2 else 1)) (patF u) =
            (fun z : Fin m → Fin 3 => pv Lg (z d')) (patF u) := by
          intro u hu
          simp only
          rw [← hb, ← ev_pv sf, ← ev_pv sg]
          exact hn u hu
        have hfe := filter_agree (F := fun z => decide (z d = if b then 2 else 1))
          (G := fun z => pv Lg (z d')) himg hagree
        try simp only at hfe
        rw [FA_eq] at hfe
        rcases hg with hg | hg
        · obtain ⟨b', hb'⟩ := pv_T5 hg sg
          have e : P.filter (fun z => pv Lg (z d') = true) =
              P.filter (fun z => decide (z d' = if b' then 2 else 1) = true) :=
            filter_congr (fun z _ => by rw [hb' (z d')])
          rw [e, FA_eq] at hfe
          have := hP.inj hfe
          exact hdd (congrArg Prod.fst this)
        · rcases pv_R4 hg sg with h | h
          · have e : P.filter (fun z => pv Lg (z d') = true) =
                P.filter (fun z => decide (z d' = 0) = true) :=
              filter_congr (fun z _ => by rw [h (z d')])
            rw [e, FA_zero] at hfe
            exact hP.nv (d, b) d' hfe
          · have e : P.filter (fun z => pv Lg (z d') = true) =
                P.filter (fun z => decide (z d' ≠ 0) = true) :=
              filter_congr (fun z _ => by rw [h (z d')])
            rw [e, FA_nz] at hfe
            exact hP.nu (d, b) d' hfe
      · obtain ⟨u, hu, h⟩ := sep_flip hC hdd Lf sg
        exact ⟨u, hu, fun e => h e.symm⟩
    · exact sep_flip hC (Ne.symm hdd) Lg sf

theorem sep_const2 {P : Finset (Fin m → Fin 3)} {A : Finset (Finset (Fin (m + m)))}
    (himg : A.image patF = P) (hC : CondC A) (hP : Adm P)
    {d : Fin m} {Lf : Bool → Bool → Bool} (hf : T5 Lf) (c : Bool) :
    ∃ u ∈ A, ev (Loc d Lf) u ≠ ev (fun _ => c) u := by
  by_cases sf : Lf false false = Lf true true
  · by_contra hn
    push_neg at hn
    obtain ⟨b, hb⟩ := pv_T5 hf sf
    have hval : ∀ u ∈ A, decide (patF u d = if b then 2 else 1) = c := by
      intro u hu
      rw [← hb, ← ev_pv sf]
      exact hn u hu
    cases c
    · obtain ⟨z, hz⟩ := hP.ne (d, b)
      obtain ⟨hzP, hzd⟩ := mem_filter.mp hz
      rw [← himg] at hzP
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hzP
      have := hval u hu
      simp only at hzd
      rw [hzd] at this
      simp at this
    · obtain ⟨z, hz⟩ := hP.ne (d, !b)
      obtain ⟨hzP, hzd⟩ := mem_filter.mp hz
      rw [← himg] at hzP
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hzP
      have := hval u hu
      simp only at hzd
      rw [hzd] at this
      cases b <;> simp at this
  · exact sep_const hC c sf

theorem sepD {P : Finset (Fin m → Fin 3)} {A : Finset (Finset (Fin (m + m)))}
    (himg : A.image patF = P) (hC : CondC A) (hP : Adm P) :
    (∀ f ∈ tgt (EM m), ∀ g ∈ tgt (EM m), f ≠ g → ∃ u ∈ A, ev f u ≠ ev g u) ∧
    (∀ f ∈ tgt (EM m), ∀ g ∈ rawF (EM m), ∃ u ∈ A, ev f u ≠ ev g u) := by
  constructor
  · intro f hf g hg hfg
    obtain ⟨d, Lf, hLf, rfl⟩ := tgt_loc hf
    obtain ⟨d', Lg, hLg, rfl⟩ := tgt_loc hg
    apply sep_main himg hC hP hLf (Or.inl hLg)
    by_contra h
    push_neg at h
    obtain ⟨rfl, rfl⟩ := h
    exact hfg rfl
  · intro f hf g hg
    obtain ⟨d, Lf, hLf, rfl⟩ := tgt_loc hf
    rcases raw_loc hg with ⟨c, rfl⟩ | ⟨d', Lg, hLg, rfl⟩
    · exact sep_const2 himg hC hP hLf c
    · apply sep_main himg hC hP hLf (Or.inr hLg)
      right
      intro e
      subst e
      exact T5_not_R4 hLf hLg

end Count
end PEqualNP.Outside.L_meta_53214_aux


namespace PEqualNP.Outside.L_meta_53214_aux
namespace Bridge
noncomputable section
open Classical Finset
open Count

def bankL {n : Nat} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    List (Finset (Fin n) → Bool) :=
  (({fun _ : Finset (Fin n) => false,fun _ : Finset (Fin n) => true} :
      Finset (Finset (Fin n) → Bool)) ∪
    Finset.univ.image (fun i u => decide (i∈u)) ∪ E.image (fun e u => decide (e.1∈u ↔ e.2∈u)) ∪
    E.image (fun e u => !(decide (e.1∈u ↔ e.2∈u))) ∪ S.image (fun i u => decide (i∉u))).toList

def Inner {n c : Nat} (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (B : Finset (Finset (Fin n))) : Prop :=
  ∀ (S : Finset (Fin n)) (p : Nat),
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (bankL E S).length C ∧
      C.output < (bankL E S).length+C.size ∧ C.size ≤ p ∧ ∀ f∈(tgt E).image ev,
        ∃ j<(bankL E S).length+C.size, ∀ u∈B,
          (C.wires ((bankL E S).map (fun g => g u))).getD j false=f u) ↔
    (∀ j, ∃ i∈S, color i=j) ∧ n+3*E.card-S.card ≤ p

theorem crit {n c : Nat} (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (surj : Function.Surjective color) (sorted : ∀ e ∈ E, e.1 < e.2)
    (part : ∀ V : Finset (Fin n), (∀ e ∈ E, e.1 ∈ V ↔ e.2 ∈ V) ↔
      ∀ i k, color i = color k → (i ∈ V ↔ k ∈ V))
    (A : Finset (Finset (Fin n))) :
    Inner E color A ↔
    ((∀ j, ∃ u ∈ A, Disjoint u (univ.filter (fun i => color i = j)) ∧
        u ∪ univ.filter (fun i => color i = j) ∈ A) ∧
     (∀ f ∈ tgt E, ∀ g ∈ tgt E, f ≠ g → ∃ u ∈ A, ev f u ≠ ev g u) ∧
     (∀ f ∈ tgt E, ∀ g ∈ rawF E, ∃ u ∈ A, ev f u ≠ ev g u)) := by
  have h := GraphSampleDistance.criterion n c E color surj sorted part A (fun _ => 1) 0
    (fun _ _ => Nat.one_pos)
  have h1 : (∀ lost : Finset (Fin n) → Nat, A.sum lost ≤ 0 →
      Inner E color (A.filter (fun u => lost u < 1))) ↔
    ((∀ j, 0 < (A.filter (fun u => Disjoint u (univ.filter (fun i => color i = j)) ∧
        u ∪ univ.filter (fun i => color i = j) ∈ A)).sum
        (fun u => min ((fun _ => 1) u) ((fun _ => 1) (u ∪ univ.filter (fun i => color i = j))))) ∧
     (∀ f ∈ tgt E, ∀ g ∈ tgt E, f ≠ g → 0 < (A.filter (fun u => ev f u ≠ ev g u)).sum (fun _ => 1)) ∧
     (∀ f ∈ tgt E, ∀ g ∈ rawF E, 0 < (A.filter (fun u => ev f u ≠ ev g u)).sum (fun _ => 1))) := h
  have hL : (∀ lost : Finset (Fin n) → Nat, A.sum lost ≤ 0 →
      Inner E color (A.filter (fun u => lost u < 1))) ↔ Inner E color A := by
    constructor
    · intro hl
      have := hl (fun _ => 0) (by simp)
      have e : A.filter (fun u => (fun _ => 0 : Finset (Fin n) → Nat) u < 1) = A :=
        filter_true_of_mem (fun u _ => Nat.zero_lt_one)
      rw [e] at this
      exact this
    · intro hi lost hlost
      have e : A.filter (fun u => lost u < 1) = A := by
        apply filter_true_of_mem
        intro u hu
        have := (sum_eq_zero_iff.mp (Nat.le_zero.mp hlost)) u hu
        omega
      rw [e]
      exact hi
  rw [hL] at h1
  rw [h1]
  simp only [min_self, sum_const, smul_eq_mul, mul_one, card_pos, filter_nonempty_iff]

theorem main_core : ∀ m : Nat, 0 < m →
  let n := m+m
  let E : Finset (Fin n × Fin n) := Finset.univ.image
    (fun i : Fin m => (Fin.castAdd m i, Fin.natAdd m i))
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin m, Fin.castAdd m i ∈ S ∨ Fin.natAdd m i ∈ S) ∧ n+3*m-S.card ≤ p
  let K := Fin m → Fin 3
  let pat := fun (x : W) (i : Fin m) =>
    if bit (Fin.castAdd m i) x then
      (if bit (Fin.natAdd m i) x then 0 else 1 : Fin 3)
    else (if bit (Fin.natAdd m i) x then 2 else 0 : Fin 3)
  let admissible := fun P : Finset K =>
    let f := fun a : Fin m × Bool => P.filter (fun z => z a.1 = if a.2 then 2 else 1)
    Function.Injective f ∧ (∀ a, (f a).Nonempty) ∧
    (∀ i, ∃ z ∈ P, z i = 0) ∧
    ∀ a i, let u := f (i,false) ∪ f (i,true)
      f a ≠ u ∧ f a ≠ P \ u
  let treeCount := fun d : Nat => if d ≤ 1 then 1 else 2^d * (d+1)^(d-2)
  ∀ P : Finset K, admissible P →
    let residual := ∑ z ∈ P, (Finset.univ.filter (fun i : Fin m => z i = 0)).card
    let choices := Finset.univ.filter (fun a : Fin m → K => ∀ i, a i ∈ P ∧ a i i = 0)
    let lifts := Finset.univ.filter (fun A : Finset W =>
      A.image pat = P ∧ keeps A ∧ A.card = m+P.card)
    lifts.card = 2^(residual-m) * ∑ a ∈ choices,
      ∏ z ∈ P, treeCount ((Finset.univ.filter (fun i : Fin m => a i = z)).card) := by
  intro m hm n E W bit neg same raw need keeps K pat admissible treeCount P hP residual choices lifts
  have hE : E = EM m := rfl
  have hbank : ∀ S : Finset (Fin n), (raw ∪ S.image neg).toList = bankL E S := by
    intro S
    unfold bankL
    have hs : same = fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u) := by
      funext e u
      simp only [same, bit]
      by_cases a : e.1 ∈ u <;> by_cases b : e.2 ∈ u <;> simp [a, b]
    have hn' : neg = fun i u => decide (i ∉ u) := by
      funext i u
      simp only [neg, bit]
      by_cases a : i ∈ u <;> simp [a]
    simp only [raw, hs, hn', bit]
    rfl
  have hneed : need = (tgt E).image ev := by
    simp only [need, neg, bit, tgt, Finset.image_union, Finset.image_image]
    rfl
  have hEcard : E.card = m := by
    rw [hE]
    unfold EM
    rw [card_image_of_injective _ (fun i j h => ca_inj (congrArg Prod.fst h)), card_univ,
      Fintype.card_fin]
  have hcov : ∀ S : Finset (Fin n), (∀ i : Fin m, Fin.castAdd m i ∈ S ∨ Fin.natAdd m i ∈ S) ↔
      ∀ j, ∃ i ∈ S, color i = j := by
    intro S
    constructor
    · intro h j
      rcases h j with h | h
      · exact ⟨_, h, color_ca j⟩
      · exact ⟨_, h, color_nb j⟩
    · intro h i
      obtain ⟨v, hv, hc⟩ := h i
      rcases cases_v v with e | e
      · left; rw [hc] at e; rw [← e]; exact hv
      · right; rw [hc] at e; rw [← e]; exact hv
  have surj : Function.Surjective (color (m := m)) := fun j => ⟨_, color_ca j⟩
  have sorted : ∀ e ∈ E, e.1 < e.2 := by
    intro e he
    rw [hE] at he
    unfold EM at he
    obtain ⟨i, -, rfl⟩ := mem_image.mp he
    rw [Fin.lt_def]
    simp only [Fin.coe_castAdd, Fin.coe_natAdd]
    have := i.isLt
    omega
  have part : ∀ V : Finset (Fin n), (∀ e ∈ E, e.1 ∈ V ↔ e.2 ∈ V) ↔
      ∀ i k, color i = color k → (i ∈ V ↔ k ∈ V) := by
    intro V
    constructor
    · intro h i k hc
      have hj := h (Fin.castAdd m (color i), Fin.natAdd m (color i))
        (by rw [hE]; unfold EM; exact mem_image_of_mem _ (mem_univ _))
      simp only at hj
      rcases cases_v i with ei | ei <;> rcases cases_v k with ek | ek <;>
        rw [ei, ek, ← hc] <;> simp [hj]
    · intro h e he
      rw [hE] at he
      unfold EM at he
      obtain ⟨i, -, rfl⟩ := mem_image.mp he
      exact h _ _ (by rw [color_ca, color_nb])
  have hblock : ∀ j : Fin m, univ.filter (fun i => color i = j) = blk j := by
    intro j
    ext v
    rw [mem_filter, blk, mem_insert, mem_singleton]
    constructor
    · rintro ⟨-, hc⟩
      rcases cases_v v with e | e
      · left; rw [e, hc]
      · right; rw [e, hc]
    · rintro (rfl | rfl)
      · exact ⟨mem_univ _, color_ca j⟩
      · exact ⟨mem_univ _, color_nb j⟩
  have hk : ∀ A : Finset W, keeps A ↔ Inner E color A := by
    intro A
    simp only [keeps]
    unfold Inner
    apply forall_congr'; intro S; apply forall_congr'; intro p
    rw [hbank S, hneed, hcov S, hEcard]
  have hk2 : ∀ A : Finset W, keeps A ↔ (CondC A ∧
      (∀ f ∈ tgt (EM m), ∀ g ∈ tgt (EM m), f ≠ g → ∃ u ∈ A, ev f u ≠ ev g u) ∧
      (∀ f ∈ tgt (EM m), ∀ g ∈ rawF (EM m), ∃ u ∈ A, ev f u ≠ ev g u)) := by
    intro A
    rw [hk A, crit E color surj sorted part A]
    have hb' : ∀ j : Fin m, (univ.filter (fun i : Fin n => color i = j)) = blk j := hblock
    simp only [hb']
    rfl
  have hpat : pat = patF := by
    funext x i
    simp only [pat, bit, patF]
    by_cases a : Fin.castAdd m i ∈ x <;> by_cases b : Fin.natAdd m i ∈ x <;>
      simp [-Fin.natAdd_eq_addNat, a, b]
  have hAdm : Adm P := by
    obtain ⟨h1, h2, -, h4⟩ := hP
    exact ⟨h1, h2, fun a i => (h4 a i).1, fun a i => (h4 a i).2⟩
  have hlifts : lifts = univ.filter (fun A : Finset (Finset (Fin (m + m))) =>
      A.image patF = P ∧ CondC A ∧ A.card = m + P.card) := by
    ext A
    simp only [lifts, mem_filter, mem_univ, true_and]
    rw [hpat]
    constructor
    · rintro ⟨himg, hkA, hc⟩
      exact ⟨himg, ((hk2 A).mp hkA).1, hc⟩
    · rintro ⟨himg, hC, hc⟩
      exact ⟨himg, (hk2 A).mpr ⟨hC, sepD himg hC hAdm⟩, hc⟩
  rw [hlifts]
  exact count_final P

end
end Bridge
end PEqualNP.Outside.L_meta_53214_aux

open PEqualNP.Outside.L_meta_53214_aux in
theorem PEqualNP.Outside.L_meta_53214 : ∀ m : Nat, 0 < m →
  let n := m+m
  let E : Finset (Fin n × Fin n) := Finset.univ.image
    (fun i : Fin m => (Fin.castAdd m i, Fin.natAdd m i))
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin m, Fin.castAdd m i ∈ S ∨ Fin.natAdd m i ∈ S) ∧ n+3*m-S.card ≤ p
  let K := Fin m → Fin 3
  let pat := fun (x : W) (i : Fin m) =>
    if bit (Fin.castAdd m i) x then
      (if bit (Fin.natAdd m i) x then 0 else 1 : Fin 3)
    else (if bit (Fin.natAdd m i) x then 2 else 0 : Fin 3)
  let admissible := fun P : Finset K =>
    let f := fun a : Fin m × Bool => P.filter (fun z => z a.1 = if a.2 then 2 else 1)
    Function.Injective f ∧ (∀ a, (f a).Nonempty) ∧
    (∀ i, ∃ z ∈ P, z i = 0) ∧
    ∀ a i, let u := f (i,false) ∪ f (i,true)
      f a ≠ u ∧ f a ≠ P \ u
  let treeCount := fun d : Nat => if d ≤ 1 then 1 else 2^d * (d+1)^(d-2)
  ∀ P : Finset K, admissible P →
    let residual := ∑ z ∈ P, (Finset.univ.filter (fun i : Fin m => z i = 0)).card
    let choices := Finset.univ.filter (fun a : Fin m → K => ∀ i, a i ∈ P ∧ a i i = 0)
    let lifts := Finset.univ.filter (fun A : Finset W =>
      A.image pat = P ∧ keeps A ∧ A.card = m+P.card)
    lifts.card = 2^(residual-m) * ∑ a ∈ choices,
      ∏ z ∈ P, treeCount ((Finset.univ.filter (fun i : Fin m => a i = z)).card) := by
  intro m hm
  have h := Bridge.main_core m hm
  dsimp only at h ⊢
  intro P hP
  have hP' := hP
  convert h P (by convert hP')
