import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_971_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-! ## Core: strict binary DAGs, evaluation, and the shared definitions -/

/-- Gate operation: `true` is AND, `false` is OR. -/
def gop : Bool → Bool → Bool → Bool
  | true, a, b => a && b
  | false, a, b => a || b

@[simp] theorem gop_true (a b : Bool) : gop true a b = (a && b) := rfl
@[simp] theorem gop_false (a b : Bool) : gop false a b = (a || b) := rfl

/-- A binary DAG: gate `j` is `(isAnd, a, b)` and, with `n` inputs, drives wire `n + j`. -/
abbrev Dag := List (Bool × ℕ × ℕ)

def tag (D : Dag) (j : ℕ) : Bool := (D.getD j (false, 0, 0)).1
def opA (D : Dag) (j : ℕ) : ℕ := (D.getD j (false, 0, 0)).2.1
def opB (D : Dag) (j : ℕ) : ℕ := (D.getD j (false, 0, 0)).2.2

/-- One evaluation step: append the value of gate `g` read on the current wire list. -/
def wstep (w : List Bool) (g : Bool × ℕ × ℕ) : List Bool :=
  w ++ [gop g.1 (w.getD g.2.1 false) (w.getD g.2.2 false)]

/-- The wire list of `D` started from the wire list `w`. -/
def wl (D : Dag) (w : List Bool) : List Bool := D.foldl wstep w

/-- Value of wire `w` of `D` on input `x` (`false` beyond the last wire). -/
def val (D : Dag) {n : ℕ} (x : Fin n → Bool) (w : ℕ) : Bool :=
  (wl D (List.ofFn x)).getD w false

/-- Strict binary DAG on `n` inputs: both operands are earlier wires and they differ. -/
def Strict (n : ℕ) (D : Dag) : Prop :=
  ∀ j, j < D.length → opA D j < n + j ∧ opB D j < n + j ∧ opA D j ≠ opB D j

/-- The gates reading wire `w`. -/
def readers (D : Dag) (w : ℕ) : Finset ℕ :=
  (Finset.range D.length).filter (fun j => opA D j = w ∨ opB D j = w)

def fanout (D : Dag) (w : ℕ) : ℕ := (readers D w).card

/-- Every wire except the last one has a reader. -/
def Live (n : ℕ) (D : Dag) : Prop := ∀ w, w + 1 < n + D.length → 1 ≤ fanout D w

/-- Strict, live, nonempty; the output is the last wire `n + D.length - 1`. -/
def StrictLive (n : ℕ) (D : Dag) : Prop := Strict n D ∧ Live n D ∧ D ≠ []

/-- The output wire. -/
def outW (n : ℕ) (D : Dag) : ℕ := n + D.length - 1

/-- Singleton assignment. -/
def single {n : ℕ} (v : Fin n) : Fin n → Bool := fun i => decide (i = v)

/-- Singleton support of a wire. -/
def supp (n : ℕ) (D : Dag) (w : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => val D (single v) w = true)

/-- Surplus carried by a set of wires. -/
def surplusOn (D : Dag) (K : Finset ℕ) : ℕ := ∑ w ∈ K, (fanout D w - 1)

/-- The wires other than the output. -/
def inner (n : ℕ) (D : Dag) : Finset ℕ := Finset.range (n + D.length - 1)

def totalSurplus (n : ℕ) (D : Dag) : ℕ := surplusOn D (inner n D)

def Bplus (n : ℕ) (D : Dag) : ℕ :=
  surplusOn D ((inner n D).filter (fun w => (supp n D w).Nonempty))

def Bzero (n : ℕ) (D : Dag) : ℕ :=
  surplusOn D ((inner n D).filter (fun w => ¬ (supp n D w).Nonempty))

/-- Branching wires. -/
def branchW (n : ℕ) (D : Dag) : Finset ℕ :=
  (Finset.range (n + D.length)).filter (fun w => 2 ≤ fanout D w)

/-- Eligible labels: carried by some branching wire. -/
def eligSet (n : ℕ) (D : Dag) : Finset (Fin n) := (branchW n D).biUnion (supp n D)

def ineligSet (n : ℕ) (D : Dag) : Finset (Fin n) := Finset.univ \ eligSet n D

/-- Multiplicity-aware surplus units `⟨w, i⟩` with `i + 1 < fanout w`. -/
def units (n : ℕ) (D : Dag) : Finset (Σ _ : ℕ, ℕ) :=
  (inner n D).sigma (fun w => Finset.range (fanout D w - 1))

def unitsPlus (n : ℕ) (D : Dag) : Finset (Σ _ : ℕ, ℕ) :=
  (units n D).filter (fun u => (supp n D u.1).Nonempty)

def unitsOn (n : ℕ) (D : Dag) (K : Finset ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (units n D).filter (fun u => u.1 ∈ K)

/-- Arcs are operand positions `(gate, side)`; `false` is the first operand. -/
def arcs (D : Dag) : Finset (ℕ × Bool) := Finset.range D.length ×ˢ Finset.univ

def src (D : Dag) (e : ℕ × Bool) : ℕ := if e.2 = true then opB D e.1 else opA D e.1

def exitArcs (n : ℕ) (D : Dag) (K : Finset ℕ) : Finset (ℕ × Bool) :=
  (arcs D).filter (fun e => src D e ∈ K ∧ n + e.1 ∉ K)

def merges (n : ℕ) (D : Dag) (K : Finset ℕ) : Finset ℕ :=
  (Finset.range D.length).filter (fun j => n + j ∈ K ∧ opA D j ∈ K ∧ opB D j ∈ K)

def sources (n : ℕ) (K : Finset ℕ) : Finset ℕ := K.filter (fun w => w < n)

/-- Union carrier of a label set `T`. -/
def carrierT (n : ℕ) (D : Dag) (T : Finset (Fin n)) : Finset ℕ :=
  (Finset.range (n + D.length)).filter (fun w => (supp n D w ∩ T).Nonempty)

/-- Difference carrier: wires carrying `x` and not `y`. -/
def carrierDiff (n : ℕ) (D : Dag) (x y : Fin n) : Finset ℕ :=
  (Finset.range (n + D.length)).filter (fun w => x ∈ supp n D w ∧ y ∉ supp n D w)

/-- A choice of one pure branching carrier for every eligible label. -/
def PureBranch (n : ℕ) (D : Dag) (b : Fin n → ℕ) : Prop :=
  ∀ v ∈ eligSet n D, 2 ≤ fanout D (b v) ∧ supp n D (b v) = {v}

def reservedUnits (n : ℕ) (D : Dag) (b : Fin n → ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (eligSet n D).image (fun v => (⟨b v, 0⟩ : Σ _ : ℕ, ℕ))

def residualUnits (n : ℕ) (D : Dag) (b : Fin n → ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  unitsPlus n D \ reservedUnits n D b

/-! ### Evaluation lemmas -/

theorem tag_eq (D : Dag) (j : ℕ) (h : j < D.length) : tag D j = (D[j]).1 := by
  simp [tag, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem opA_eq (D : Dag) (j : ℕ) (h : j < D.length) : opA D j = (D[j]).2.1 := by
  simp [opA, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem opB_eq (D : Dag) (j : ℕ) (h : j < D.length) : opB D j = (D[j]).2.2 := by
  simp [opB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem wl_cons (g : Bool × ℕ × ℕ) (D : Dag) (w : List Bool) :
    wl (g :: D) w = wl D (wstep w g) := rfl

theorem wl_append (D E : Dag) (w : List Bool) : wl (D ++ E) w = wl E (wl D w) := by
  simp [wl, List.foldl_append]

theorem wstep_length (w : List Bool) (g : Bool × ℕ × ℕ) : (wstep w g).length = w.length + 1 := by
  simp [wstep]

theorem wl_length (D : Dag) : ∀ w : List Bool, (wl D w).length = w.length + D.length := by
  induction D with
  | nil => intro w; simp [wl]
  | cons g D ih => intro w; rw [wl_cons, ih, wstep_length]; simp; omega

theorem wstep_getD_lt (w : List Bool) (g : Bool × ℕ × ℕ) (i : ℕ) (h : i < w.length) :
    (wstep w g).getD i false = w.getD i false := by
  simp [wstep, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem wl_getD_lt (D : Dag) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wl D w).getD i false = w.getD i false := by
  induction D with
  | nil => intro w i _; rfl
  | cons g D ih =>
    intro w i h
    rw [wl_cons, ih _ _ (by rw [wstep_length]; omega), wstep_getD_lt _ _ _ h]

theorem getD_ge (w : List Bool) (i : ℕ) (h : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem wstep_getD_last (w : List Bool) (g : Bool × ℕ × ℕ) :
    (wstep w g).getD w.length false = gop g.1 (w.getD g.2.1 false) (w.getD g.2.2 false) := by
  simp [wstep, List.getD_eq_getElem?_getD]

/-- The value of the gate `j` wire in terms of the wire list of the first `j` gates. -/
theorem wl_getD_gate (D : Dag) (w : List Bool) (j : ℕ) (hj : j < D.length) :
    (wl D w).getD (w.length + j) false =
      gop (tag D j) ((wl (D.take j) w).getD (opA D j) false)
        ((wl (D.take j) w).getD (opB D j) false) := by
  have hsplit : D = D.take j ++ D[j] :: D.drop (j + 1) := by simp
  have hlen : (wl (D.take j) w).length = w.length + j := by
    rw [wl_length, List.length_take]; omega
  rw [tag_eq D j hj, opA_eq D j hj, opB_eq D j hj]
  conv_lhs => rw [hsplit, wl_append, wl_cons]
  rw [wl_getD_lt _ _ _ (by rw [wstep_length, hlen]; omega), ← hlen, wstep_getD_last]

/-- Wires of an initial segment agree with the full wire list below its length. -/
theorem wl_take_getD (D : Dag) (w : List Bool) (j i : ℕ) (hi : i < w.length + j)
    (hj : j ≤ D.length) :
    (wl (D.take j) w).getD i false = (wl D w).getD i false := by
  have hsplit : D = D.take j ++ D.drop j := by simp
  have hlen : (wl (D.take j) w).length = w.length + j := by
    rw [wl_length, List.length_take]; omega
  conv_rhs => rw [hsplit, wl_append]
  rw [wl_getD_lt (D.drop j) (wl (D.take j) w) i (by rw [hlen]; exact hi)]

theorem val_input (D : Dag) {n : ℕ} (x : Fin n → Bool) (i : ℕ) (h : i < n) :
    val D x i = x ⟨i, h⟩ := by
  unfold val
  rw [wl_getD_lt _ _ _ (by simpa using h)]
  simp [List.getD_eq_getElem?_getD, h]

theorem val_ge (D : Dag) {n : ℕ} (x : Fin n → Bool) (w : ℕ) (h : n + D.length ≤ w) :
    val D x w = false := by
  unfold val
  exact getD_ge _ _ (by rw [wl_length]; simpa using h)

/-- Values of an initial segment of a DAG. -/
theorem val_take (D : Dag) {n : ℕ} (x : Fin n → Bool) (k w : ℕ) (hw : w < n + k)
    (hk : k ≤ D.length) : val (D.take k) x w = val D x w := by
  unfold val
  exact wl_take_getD D _ k w (by simpa using hw) hk

/-- The gate equation of a strict DAG. -/
theorem val_gate {n : ℕ} {D : Dag} (hS : Strict n D) (x : Fin n → Bool) (j : ℕ)
    (hj : j < D.length) :
    val D x (n + j) = gop (tag D j) (val D x (opA D j)) (val D x (opB D j)) := by
  obtain ⟨ha, hb, -⟩ := hS j hj
  have h := wl_getD_gate D (List.ofFn x) j hj
  simp only [List.length_ofFn] at h
  unfold val
  rw [h, wl_take_getD D _ j _ (by simpa using ha) hj.le,
    wl_take_getD D _ j _ (by simpa using hb) hj.le]

/-- A strict DAG has exactly one solution of its input and gate equations. -/
theorem val_unique {n : ℕ} {D : Dag} (hS : Strict n D) (x : Fin n → Bool) (f : ℕ → Bool)
    (hin : ∀ i (h : i < n), f i = x ⟨i, h⟩)
    (hg : ∀ j, j < D.length → f (n + j) = gop (tag D j) (f (opA D j)) (f (opB D j))) :
    ∀ w, w < n + D.length → val D x w = f w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hn : w < n
    · rw [val_input D x w hn, hin w hn]
    · obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
      have hj : j < D.length := by omega
      obtain ⟨ha, hb, -⟩ := hS j hj
      rw [val_gate hS x j hj, hg j hj, ih _ ha (by omega), ih _ hb (by omega)]

/-! ## Block A: official Monotone2 circuits to strict live binary DAGs -/

/-- Symbolic reference: a Boolean constant or an emitted wire index. -/
abbrev Ref := Bool ⊕ ℕ

/-- Value of a symbolic reference on a wire list. -/
def refVal (W : List Bool) : Ref → Bool
  | Sum.inl b => b
  | Sum.inr k => W.getD k false

/-- Stage-dependent lookup: an index not yet mapped reads constant false. -/
def na_look (m : List Ref) (i : ℕ) : Ref := m.getD i (Sum.inl false)

/-- Two-operand simplifier: a reference, or two distinct emitted wires needing a gate. -/
def na_comb (t : Bool) : Ref → Ref → Ref ⊕ (ℕ × ℕ)
  | Sum.inl a, r => Sum.inl (if a = t then r else Sum.inl a)
  | Sum.inr i, Sum.inl b => Sum.inl (if b = t then Sum.inr i else Sum.inl b)
  | Sum.inr i, Sum.inr j => if i = j then Sum.inl (Sum.inr i) else Sum.inr (i, j)

def na_isAnd : GateOp → Bool
  | GateOp.and => true
  | _ => false

/-- One translation step for an official gate; the state is (map of old wires, emitted DAG). -/
def na_step (n : ℕ) (st : List Ref × Dag) (g : Gate) : List Ref × Dag :=
  match g.inputs with
  | [] => (st.1 ++ [Sum.inl (na_isAnd g.op)], st.2)
  | [a] => (st.1 ++ [na_look st.1 a], st.2)
  | a :: b :: _ =>
    match na_comb (na_isAnd g.op) (na_look st.1 a) (na_look st.1 b) with
    | Sum.inl r => (st.1 ++ [r], st.2)
    | Sum.inr p => (st.1 ++ [Sum.inr (n + st.2.length)], st.2 ++ [(na_isAnd g.op, p.1, p.2)])

/-- A reference is valid below the bound `B`. -/
def na_ok (B : ℕ) : Ref → Prop
  | Sum.inl _ => True
  | Sum.inr k => k < B

/-- Structural invariant of the translation state. -/
def na_Good (n : ℕ) (st : List Ref × Dag) : Prop :=
  Strict n st.2 ∧ ∀ r ∈ st.1, na_ok (n + st.2.length) r

theorem na_ok_mono {B B' : ℕ} (h : B ≤ B') (r : Ref) (hr : na_ok B r) : na_ok B' r := by
  rcases r with b | k
  · trivial
  · exact lt_of_lt_of_le hr h

theorem na_look_val (W : List Bool) (m : List Ref) (i : ℕ) :
    refVal W (na_look m i) = (m.map (refVal W)).getD i false := by
  simp only [na_look, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases m[i]? <;> rfl

theorem na_look_ok (B : ℕ) (m : List Ref) (hm : ∀ r ∈ m, na_ok B r) (i : ℕ) :
    na_ok B (na_look m i) := by
  simp only [na_look, List.getD_eq_getElem?_getD]
  rcases h : m[i]? with _ | r
  · trivial
  · exact hm r (List.mem_of_getElem? h)

theorem na_refVal_wstep (W : List Bool) (g : Bool × ℕ × ℕ) (r : Ref) (hr : na_ok W.length r) :
    refVal (wstep W g) r = refVal W r := by
  rcases r with b | k
  · rfl
  · exact wstep_getD_lt W g k hr

theorem na_comb_inl (t : Bool) (W : List Bool) (a b r : Ref) (h : na_comb t a b = Sum.inl r) :
    refVal W r = gop t (refVal W a) (refVal W b) := by
  rcases a with a | i
  · simp only [na_comb, Sum.inl.injEq] at h
    subst h
    cases t <;> cases a <;> simp [refVal]
  · rcases b with b | j
    · simp only [na_comb, Sum.inl.injEq] at h
      subst h
      cases t <;> cases b <;> simp [refVal]
    · simp only [na_comb] at h
      split_ifs at h with hij
      simp only [Sum.inl.injEq] at h
      subst h; subst hij
      cases t <;> simp [refVal]

theorem na_comb_ok (B : ℕ) (t : Bool) (a b r : Ref) (ha : na_ok B a) (hb : na_ok B b)
    (h : na_comb t a b = Sum.inl r) : na_ok B r := by
  rcases a with a | i
  · simp only [na_comb, Sum.inl.injEq] at h
    subst h; split_ifs
    · exact hb
    · trivial
  · rcases b with b | j
    · simp only [na_comb, Sum.inl.injEq] at h
      subst h; split_ifs
      · exact ha
      · trivial
    · simp only [na_comb] at h
      split_ifs at h
      simp only [Sum.inl.injEq] at h
      subst h; exact ha

theorem na_comb_inr (t : Bool) (a b : Ref) (p : ℕ × ℕ) (h : na_comb t a b = Sum.inr p) :
    a = Sum.inr p.1 ∧ b = Sum.inr p.2 ∧ p.1 ≠ p.2 := by
  rcases a with a | i
  · simp [na_comb] at h
  · rcases b with b | j
    · simp [na_comb] at h
    · simp only [na_comb] at h
      split_ifs at h with hij
      cases h
      exact ⟨rfl, rfl, hij⟩

theorem na_eval0 (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    op.eval [] = na_isAnd op := by
  rcases hop with rfl | rfl <;> rfl

theorem na_eval1 (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) (u : Bool) :
    op.eval [u] = u := by
  rcases hop with rfl | rfl <;> simp [GateOp.eval]

theorem na_eval2 (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (u v : Bool) : op.eval [u, v] = gop (na_isAnd op) u v := by
  rcases hop with rfl | rfl <;> simp [GateOp.eval, na_isAnd]

theorem na_getD_append_lt (D E : Dag) (k : ℕ) (h : k < D.length) :
    (D ++ E).getD k (false, 0, 0) = D.getD k (false, 0, 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem na_getD_snoc (D : Dag) (g : Bool × ℕ × ℕ) :
    (D ++ [g]).getD D.length (false, 0, 0) = g := by
  simp [List.getD_eq_getElem?_getD]

theorem na_strict_snoc {n : ℕ} {D : Dag} (hS : Strict n D) (t : Bool) (i j : ℕ)
    (hi : i < n + D.length) (hj : j < n + D.length) (hij : i ≠ j) :
    Strict n (D ++ [(t, i, j)]) := by
  intro k hk
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hk' : k < D.length
  · simp only [opA, opB, na_getD_append_lt D _ k hk']
    exact hS k hk'
  · have hkD : k = D.length := by omega
    subst hkD
    simp only [opA, opB, na_getD_snoc]
    exact ⟨hi, hj, hij⟩

theorem na_strict_take {n : ℕ} {D : Dag} (hS : Strict n D) (k : ℕ) : Strict n (D.take k) := by
  intro j hj
  simp only [List.length_take] at hj
  have hj1 : j < k := by omega
  have hj2 : j < D.length := by omega
  have e : (D.take k).getD j (false, 0, 0) = D.getD j (false, 0, 0) := by
    simp [List.getD_eq_getElem?_getD, hj1]
  simp only [opA, opB, e]
  exact hS j hj2

/-- One step keeps the invariant, emits at most one gate, and tracks the official fold. -/
theorem na_step_spec (n : ℕ) (st : List Ref × Dag) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : na_Good n st) :
    na_Good n (na_step n st g) ∧ (na_step n st g).2.length ≤ st.2.length + 1 ∧
    ∀ (x : Fin n → Bool) (w : List Bool), st.1.map (refVal (wl st.2 (List.ofFn x))) = w →
      (na_step n st g).1.map (refVal (wl (na_step n st g).2 (List.ofFn x))) =
        w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := by
  obtain ⟨m, D⟩ := st
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  obtain ⟨hS, hok⟩ := h
  dsimp only at hS hok hop hlen ⊢
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · refine ⟨⟨hS, ?_⟩, by simp [na_step], fun x w hw => ?_⟩
    · intro r hr
      simp only [na_step, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hok r hr
      · trivial
    · subst hw
      simp only [na_step, List.map_append, List.map_cons, List.map_nil, refVal, na_eval0 op hop]
  · refine ⟨⟨hS, ?_⟩, by simp [na_step], fun x w hw => ?_⟩
    · intro r hr
      simp only [na_step, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hok r hr
      · exact na_look_ok _ m hok a
    · subst hw
      simp only [na_step, List.map_append, List.map_cons, List.map_nil, na_eval1 op hop,
        na_look_val]
  · have hla := na_look_ok _ m hok a
    have hlb := na_look_ok _ m hok b
    rcases hc : na_comb (na_isAnd op) (na_look m a) (na_look m b) with r | p
    · refine ⟨⟨by simpa only [na_step, hc] using hS, ?_⟩, by simp [na_step, hc],
        fun x w hw => ?_⟩
      · intro r' hr
        simp only [na_step, hc, List.mem_append, List.mem_singleton] at hr ⊢
        rcases hr with hr | rfl
        · exact hok r' hr
        · exact na_comb_ok _ _ _ _ _ hla hlb hc
      · subst hw
        simp only [na_step, hc, List.map_append, List.map_cons, List.map_nil, na_eval2 op hop,
          na_comb_inl _ (wl D (List.ofFn x)) _ _ _ hc, na_look_val]
    · obtain ⟨ea, eb, hne⟩ := na_comb_inr _ _ _ _ hc
      rw [ea] at hla
      rw [eb] at hlb
      have hS' := na_strict_snoc hS (na_isAnd op) p.1 p.2 hla hlb hne
      refine ⟨⟨by simpa only [na_step, hc] using hS', ?_⟩, by simp [na_step, hc],
        fun x w hw => ?_⟩
      · intro r' hr
        simp only [na_step, hc, List.mem_append, List.mem_singleton, List.length_append,
          List.length_singleton] at hr ⊢
        rcases hr with hr | rfl
        · exact na_ok_mono (by omega) r' (hok r' hr)
        · show n + D.length < n + (D.length + 1)
          omega
      · subst hw
        have hWlen : (wl D (List.ofFn x)).length = n + D.length := by
          rw [wl_length, List.length_ofFn]
        have hW' : wl (D ++ [(na_isAnd op, p.1, p.2)]) (List.ofFn x) =
            wstep (wl D (List.ofFn x)) (na_isAnd op, p.1, p.2) := by
          rw [wl_append]; rfl
        have h1 : m.map (refVal (wstep (wl D (List.ofFn x)) (na_isAnd op, p.1, p.2))) =
            m.map (refVal (wl D (List.ofFn x))) :=
          List.map_congr_left (fun r hr => na_refVal_wstep _ _ r (by rw [hWlen]; exact hok r hr))
        have h2 : (wstep (wl D (List.ofFn x)) (na_isAnd op, p.1, p.2)).getD (n + D.length) false =
            gop (na_isAnd op) ((m.map (refVal (wl D (List.ofFn x)))).getD a false)
              ((m.map (refVal (wl D (List.ofFn x)))).getD b false) := by
          rw [← hWlen, wstep_getD_last, ← na_look_val, ← na_look_val, ea, eb]; rfl
        simp only [na_step, hc, hW', List.map_append, List.map_cons, List.map_nil, h1, refVal,
          h2, na_eval2 op hop]
  · simp at hlen

/-- The whole translation fold keeps the invariant and tracks the official wire list. -/
theorem na_fold_spec (n : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ st : List Ref × Dag, na_Good n st →
      na_Good n (gs.foldl (na_step n) st) ∧
      (gs.foldl (na_step n) st).2.length ≤ st.2.length + gs.length ∧
      ∀ (x : Fin n → Bool) (w : List Bool), st.1.map (refVal (wl st.2 (List.ofFn x))) = w →
        (gs.foldl (na_step n) st).1.map
            (refVal (wl (gs.foldl (na_step n) st).2 (List.ofFn x))) =
          gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w := by
  induction gs with
  | nil => intro st h; exact ⟨h, by simp, fun x w hw => hw⟩
  | cons g gs ih =>
    intro st h
    obtain ⟨h1, h2, h3⟩ := na_step_spec n st g (hgs g (by simp)) h
    obtain ⟨i1, i2, i3⟩ := ih (fun g' hg' => hgs g' (by simp [hg'])) _ h1
    refine ⟨i1, ?_, fun x w hw => ?_⟩
    · simp only [List.foldl_cons, List.length_cons]; omega
    · simp only [List.foldl_cons]; exact i3 x _ (h3 x w hw)

theorem na_init (n : ℕ) (x : Fin n → Bool) :
    ((List.range n).map Sum.inr).map (refVal (wl ([] : Dag) (List.ofFn x))) = List.ofFn x := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [refVal, wl, List.getD_eq_getElem?_getD, h1]

/-- Translation: a constant, an input projection, or a strict DAG no larger than `C`. -/
theorem exists_strict_of_monotone2 {n : ℕ} (C : Circuit) (hmono : Monotone2 C) :
    (∃ b : Bool, ∀ x : Fin n → Bool, C.eval (List.ofFn x) = b) ∨
    (∃ i : Fin n, ∀ x : Fin n → Bool, C.eval (List.ofFn x) = x i) ∨
    (∃ D : Dag, Strict n D ∧ D ≠ [] ∧ D.length ≤ C.size ∧
      ∀ x : Fin n → Bool, val D x (outW n D) = C.eval (List.ofFn x)) := by
  have h0 : na_Good n ((List.range n).map Sum.inr, ([] : Dag)) := by
    refine ⟨fun j hj => absurd hj (by simp), fun r hr => ?_⟩
    simp only [List.mem_map, List.mem_range] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    simpa [na_ok] using hk
  obtain ⟨⟨hS, hok⟩, hlen, hsem⟩ := na_fold_spec n C.gates hmono _ h0
  generalize C.gates.foldl (na_step n) ((List.range n).map Sum.inr, ([] : Dag)) = st
    at hS hok hlen hsem
  obtain ⟨m, D⟩ := st
  dsimp only at hS hok hlen hsem
  have hev : ∀ x : Fin n → Bool,
      C.eval (List.ofFn x) = refVal (wl D (List.ofFn x)) (na_look m C.output) := by
    intro x
    rw [na_look_val, hsem x (List.ofFn x) (na_init n x)]
    rfl
  have hk := na_look_ok _ m hok C.output
  rcases hr : na_look m C.output with b | k
  · exact Or.inl ⟨b, fun x => by rw [hev x, hr]; rfl⟩
  · rw [hr] at hk
    have hk' : k < n + D.length := hk
    by_cases hkn : k < n
    · exact Or.inr (Or.inl ⟨⟨k, hkn⟩, fun x => by rw [hev x, hr]; exact val_input D x k hkn⟩)
    · have hl : (D.take (k - n + 1)).length = k - n + 1 := by
        rw [List.length_take]; omega
      refine Or.inr (Or.inr ⟨D.take (k - n + 1), na_strict_take hS _, ?_, ?_, fun x => ?_⟩)
      · intro h
        rw [h] at hl
        simp at hl
      · rw [hl]
        simp only [List.length_nil, Nat.zero_add] at hlen
        unfold Circuit.size
        omega
      · have ho : outW n (D.take (k - n + 1)) = k := by unfold outW; rw [hl]; omega
        rw [ho, val_take D x (k - n + 1) k (by omega) (by omega), hev x, hr]
        rfl

theorem na_no_reader {D : Dag} {w : ℕ} (h : fanout D w = 0) (j : ℕ) (hj : j < D.length) :
    opA D j ≠ w ∧ opB D j ≠ w := by
  unfold fanout readers at h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  have := h (Finset.mem_range.mpr hj)
  tauto

/-- Shift an operand index down past a deleted wire `c`. -/
def na_sh (c a : ℕ) : ℕ := if c < a then a - 1 else a

/-- Inverse shift: the old index of a new wire or gate. -/
def na_up (c w : ℕ) : ℕ := if w < c then w else w + 1

/-- Delete gate `j` and shift larger operand indices down by one. -/
def na_del (n j : ℕ) (D : Dag) : Dag :=
  (D.eraseIdx j).map (fun g => (g.1, na_sh (n + j) g.2.1, na_sh (n + j) g.2.2))

theorem na_del_length (n j : ℕ) (D : Dag) (hj : j < D.length) :
    (na_del n j D).length = D.length - 1 := by
  simp [na_del, List.length_eraseIdx, hj]

theorem na_del_ops (n j : ℕ) (D : Dag) (k : ℕ) (hk : na_up j k < D.length) :
    tag (na_del n j D) k = tag D (na_up j k) ∧
    opA (na_del n j D) k = na_sh (n + j) (opA D (na_up j k)) ∧
    opB (na_del n j D) k = na_sh (n + j) (opB D (na_up j k)) := by
  have e : (na_del n j D).getD k (false, 0, 0) =
      ((D.getD (na_up j k) (false, 0, 0)).1, na_sh (n + j) (D.getD (na_up j k) (false, 0, 0)).2.1,
        na_sh (n + j) (D.getD (na_up j k) (false, 0, 0)).2.2) := by
    simp only [na_del, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eraseIdx]
    unfold na_up at hk ⊢
    split_ifs at hk ⊢ <;> simp [List.getElem?_eq_getElem hk]
  unfold tag opA opB
  rw [e]
  exact ⟨rfl, rfl, rfl⟩

theorem na_del_strict {n : ℕ} {D : Dag} (hS : Strict n D) (j : ℕ) (hj : j < D.length)
    (hf : fanout D (n + j) = 0) : Strict n (na_del n j D) := by
  intro k hk
  rw [na_del_length n j D hj] at hk
  have hk' : na_up j k < D.length := by unfold na_up; split_ifs <;> omega
  have hk2 : (k < j ∧ na_up j k = k) ∨ (j ≤ k ∧ na_up j k = k + 1) := by
    unfold na_up; split_ifs <;> omega
  obtain ⟨ha, hb, hab⟩ := hS _ hk'
  obtain ⟨ra, rb⟩ := na_no_reader hf _ hk'
  obtain ⟨-, ea, eb⟩ := na_del_ops n j D k hk'
  rw [ea, eb]
  generalize na_up j k = k' at *
  generalize opA D k' = a at *
  generalize opB D k' = b at *
  refine ⟨?_, ?_, ?_⟩ <;> unfold na_sh <;> split_ifs <;> omega

theorem na_del_val {n : ℕ} {D : Dag} (hS : Strict n D) (j : ℕ) (hj : j < D.length)
    (hf : fanout D (n + j) = 0) (x : Fin n → Bool) (w : ℕ) (hw : w < n + (D.length - 1)) :
    val (na_del n j D) x w = val D x (na_up (n + j) w) := by
  refine val_unique (na_del_strict hS j hj hf) x (fun u => val D x (na_up (n + j) u))
    (fun i hi => ?_) (fun k hk => ?_) w (by rw [na_del_length n j D hj]; exact hw)
  · have e : na_up (n + j) i = i := by unfold na_up; split_ifs <;> omega
    show val D x (na_up (n + j) i) = x ⟨i, hi⟩
    rw [e]; exact val_input D x i hi
  · rw [na_del_length n j D hj] at hk
    have hk' : na_up j k < D.length := by unfold na_up; split_ifs <;> omega
    obtain ⟨et, ea, eb⟩ := na_del_ops n j D k hk'
    obtain ⟨ra, rb⟩ := na_no_reader hf _ hk'
    have e1 : na_up (n + j) (n + k) = n + na_up j k := by unfold na_up; split_ifs <;> omega
    have e2 : ∀ a, a ≠ n + j → na_up (n + j) (na_sh (n + j) a) = a := by
      intro a ha; unfold na_up na_sh; split_ifs <;> omega
    show val D x (na_up (n + j) (n + k)) = gop (tag (na_del n j D) k)
      (val D x (na_up (n + j) (opA (na_del n j D) k)))
      (val D x (na_up (n + j) (opB (na_del n j D) k)))
    rw [e1, et, ea, eb, e2 _ ra, e2 _ rb]
    exact val_gate hS x _ hk'

theorem na_live_aux {n : ℕ} (F : (Fin n → Bool) → Bool)
    (hess : ∀ i : Fin n, ∃ x y : Fin n → Bool, (∀ k, k ≠ i → x k = y k) ∧ F x ≠ F y) :
    ∀ (s : ℕ) (D : Dag), D.length = s → Strict n D → D ≠ [] →
      (∀ x : Fin n → Bool, val D x (outW n D) = F x) →
      ∃ D' : Dag, StrictLive n D' ∧ D'.length ≤ s ∧
        ∀ x : Fin n → Bool, val D' x (outW n D') = F x := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro D hlen hS hne hD
    have hpos : 0 < D.length := List.length_pos_iff.mpr hne
    by_cases hL : Live n D
    · exact ⟨D, ⟨hS, hL, hne⟩, hlen.le, hD⟩
    · obtain ⟨w, hw, hf0⟩ : ∃ w, w + 1 < n + D.length ∧ fanout D w = 0 := by
        by_contra hcon
        exact hL (fun w hw => by
          by_contra h0
          exact hcon ⟨w, hw, by omega⟩)
      by_cases hwn : w < n
      · exfalso
        obtain ⟨x, y, hxy, hFne⟩ := hess ⟨w, hwn⟩
        apply hFne
        rw [← hD x, ← hD y]
        have hout : outW n D ≠ w := by unfold outW; omega
        have key := val_unique hS y (fun u => if u = w then y ⟨w, hwn⟩ else val D x u)
          (fun i hi => by
            by_cases hiw : i = w
            · subst hiw; simp
            · simp only [hiw, ite_false]
              rw [val_input D x i hi]
              exact hxy ⟨i, hi⟩ (fun h => hiw (congrArg Fin.val h)))
          (fun j hj => by
            obtain ⟨ha, hb⟩ := na_no_reader hf0 j hj
            have hnj : n + j ≠ w := by omega
            simp only [hnj, ha, hb, ite_false]
            exact val_gate hS x j hj)
          (outW n D) (by unfold outW; omega)
        simp only [hout, ite_false] at key
        exact key.symm
      · obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
        have hj : j < D.length := by omega
        have hl := na_del_length n j D hj
        obtain ⟨D', h1, h2, h3⟩ := ih (D.length - 1) (by omega) (na_del n j D) hl
          (na_del_strict hS j hj hf0)
          (fun h => by rw [h] at hl; simp at hl; omega)
          (fun x => by
            have ho : outW n (na_del n j D) = n + (D.length - 1) - 1 := by unfold outW; rw [hl]
            have hu : na_up (n + j) (n + (D.length - 1) - 1) = outW n D := by
              unfold na_up outW; split_ifs <;> omega
            rw [ho, na_del_val hS j hj hf0 x _ (by omega), hu]
            exact hD x)
        exact ⟨D', h1, by omega, h3⟩

/-- Liveness by minimality: a strict DAG for a function with all inputs essential can be
replaced by a strict live one that is no larger. -/
theorem exists_strictLive_of_strict {n : ℕ} (F : (Fin n → Bool) → Bool)
    (hess : ∀ i : Fin n, ∃ x y : Fin n → Bool, (∀ k, k ≠ i → x k = y k) ∧ F x ≠ F y)
    (D : Dag) (hS : Strict n D) (hne : D ≠ [])
    (hD : ∀ x : Fin n → Bool, val D x (outW n D) = F x) :
    ∃ D' : Dag, StrictLive n D' ∧ D'.length ≤ D.length ∧
      ∀ x : Fin n → Bool, val D' x (outW n D') = F x :=
  na_live_aux F hess D.length D rfl hS hne hD

/-- The bridge from the official model to strict live binary DAGs. -/
theorem normalize_strictLive {n : ℕ} (C : Circuit) (hmono : Monotone2 C)
    (hnc : ∀ b : Bool, ∃ x : Fin n → Bool, C.eval (List.ofFn x) ≠ b)
    (hnp : ∀ i : Fin n, ∃ x : Fin n → Bool, C.eval (List.ofFn x) ≠ x i)
    (hess : ∀ i : Fin n, ∃ x y : Fin n → Bool, (∀ k, k ≠ i → x k = y k) ∧
      C.eval (List.ofFn x) ≠ C.eval (List.ofFn y)) :
    ∃ D : Dag, StrictLive n D ∧ D.length ≤ C.size ∧
      ∀ x : Fin n → Bool, val D x (outW n D) = C.eval (List.ofFn x) := by
  rcases exists_strict_of_monotone2 (n := n) C hmono with
    ⟨b, hb⟩ | ⟨i, hi⟩ | ⟨D, hS, hne, hlen, hD⟩
  · obtain ⟨x, hx⟩ := hnc b
    exact absurd (hb x) hx
  · obtain ⟨x, hx⟩ := hnp i
    exact absurd (hi x) hx
  · obtain ⟨D', h1, h2, h3⟩ :=
      exists_strictLive_of_strict (fun x => C.eval (List.ofFn x)) hess D hS hne hD
    exact ⟨D', h1, by omega, h3⟩

/-! ## Block B: surplus identity, supports, carrier flow, units -/

section SurplusFlow

variable {n : ℕ} {D : Dag}

theorem sb_mem_inner {w : ℕ} : w ∈ inner n D ↔ w + 1 < n + D.length := by
  unfold inner; rw [Finset.mem_range]; omega

theorem sb_src_false (j : ℕ) : src D (j, false) = opA D j := by simp [src]

theorem sb_src_true (j : ℕ) : src D (j, true) = opB D j := by simp [src]

/-! ### Fanout and the global surplus identity -/

theorem fanout_eq_zero_of_ge (hS : Strict n D) (w : ℕ) (h : n + D.length ≤ w + 1) :
    fanout D w = 0 := by
  unfold fanout readers
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj
  have hj2 := Finset.mem_range.mp hj
  have := hS j hj2
  omega

theorem lt_of_fanout_pos (hS : Strict n D) {w : ℕ} (h : 1 ≤ fanout D w) :
    w + 1 < n + D.length := by
  by_contra hc
  have := fanout_eq_zero_of_ge hS w (by omega)
  omega

theorem sb_card_arcs_filter (P : ℕ × Bool → Prop) [DecidablePred P] :
    ((arcs D).filter P).card = ∑ j ∈ Finset.range D.length,
      ((if P (j, false) then 1 else 0) + (if P (j, true) then 1 else 0)) := by
  rw [Finset.card_filter, arcs, Finset.sum_product]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Fintype.sum_bool, add_comm]

theorem sb_card_arcs : (arcs D).card = 2 * D.length := by
  simp [arcs, Finset.card_product, Nat.mul_comm]

theorem sb_src_lt (hS : Strict n D) (e : ℕ × Bool) (he : e ∈ arcs D) :
    src D e + 1 < n + D.length := by
  obtain ⟨j, c⟩ := e
  have hj : j < D.length := by simpa [arcs] using he
  have := hS j hj
  cases c
  · rw [sb_src_false]; omega
  · rw [sb_src_true]; omega

/-- Fanout counts the operand positions reading the wire. -/
theorem sb_fanout_arcs (hS : Strict n D) (w : ℕ) :
    fanout D w = ((arcs D).filter (fun e => src D e = w)).card := by
  rw [sb_card_arcs_filter, fanout, readers, Finset.card_filter]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have := (hS j (Finset.mem_range.mp hj)).2.2
  rw [sb_src_false, sb_src_true]
  split_ifs <;> omega

theorem sb_sum_fanout_eq (hS : Strict n D) (K : Finset ℕ) :
    ∑ w ∈ K, fanout D w = ((arcs D).filter (fun e => src D e ∈ K)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := src D)
    (s := (arcs D).filter (fun e => src D e ∈ K)) (t := K)
    (fun e he => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2)]
  refine Finset.sum_congr rfl (fun w hw => ?_)
  rw [sb_fanout_arcs hS, Finset.filter_filter]
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he, rfl⟩; exact ⟨he, hw, rfl⟩
  · rintro ⟨he, -, h⟩; exact ⟨he, h⟩

theorem sb_surplus_add_card {K : Finset ℕ} (hL : ∀ w ∈ K, 1 ≤ fanout D w) :
    surplusOn D K + K.card = ∑ w ∈ K, fanout D w := by
  rw [surplusOn, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun w hw => Nat.sub_add_cancel (hL w hw))

theorem sum_fanout (hS : Strict n D) :
    ∑ w ∈ Finset.range (n + D.length), fanout D w = 2 * D.length := by
  rw [sb_sum_fanout_eq hS, Finset.filter_true_of_mem, sb_card_arcs]
  intro e he
  have := sb_src_lt hS e he
  exact Finset.mem_range.mpr (by omega)

/-- The global identity `B = s - n + 1`, in addition form. -/
theorem surplus_identity (h : StrictLive n D) : totalSurplus n D + n = D.length + 1 := by
  obtain ⟨hS, hL, hne⟩ := h
  have hpos : 0 < D.length := List.length_pos_iff.mpr hne
  have h1 : surplusOn D (inner n D) + (inner n D).card = ∑ w ∈ inner n D, fanout D w :=
    sb_surplus_add_card (fun w hw => hL w (sb_mem_inner.mp hw))
  have h2 : ∑ w ∈ inner n D, fanout D w = 2 * D.length := by
    rw [sb_sum_fanout_eq hS, Finset.filter_true_of_mem, sb_card_arcs]
    intro e he
    exact sb_mem_inner.mpr (sb_src_lt hS e he)
  have h3 : (inner n D).card = n + D.length - 1 := Finset.card_range _
  unfold totalSurplus
  omega

theorem totalSurplus_split (n : ℕ) (D : Dag) : totalSurplus n D = Bplus n D + Bzero n D := by
  unfold totalSurplus Bplus Bzero surplusOn
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem Bplus_le_total (n : ℕ) (D : Dag) : Bplus n D ≤ totalSurplus n D := by
  rw [totalSurplus_split]; omega

theorem Bplus_le_twelve (h13 : totalSurplus n D ≤ 13) (h0 : 1 ≤ Bzero n D) :
    Bplus n D ≤ 12 := by
  rw [totalSurplus_split] at h13; omega

/-- Every wire has a reader path to the output. -/
theorem live_reaches_out (h : StrictLive n D) (w : ℕ) (hw : w < n + D.length) :
    Relation.ReflTransGen (fun a b => b < n + D.length ∧ n ≤ b ∧
      (opA D (b - n) = a ∨ opB D (b - n) = a)) w (outW n D) := by
  obtain ⟨hS, hL, -⟩ := h
  generalize hk : n + D.length - w = k
  induction k using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    by_cases hlast : w + 1 = n + D.length
    · have hw2 : w = outW n D := by unfold outW; omega
      rw [hw2]
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp (hL w (by omega))
      simp only [readers, Finset.mem_filter, Finset.mem_range] at hj
      have hs := hS j hj.1
      refine Relation.ReflTransGen.head (b := n + j) ⟨by omega, by omega, ?_⟩
        (ih (n + D.length - (n + j)) (by omega) (n + j) (by omega) rfl)
      simpa using hj.2

/-! ### Semantics of singleton supports -/

theorem mem_supp {v : Fin n} {w : ℕ} : v ∈ supp n D w ↔ val D (single v) w = true := by
  simp [supp]

theorem val_mono (hS : Strict n D) (x y : Fin n → Bool) (hxy : ∀ i, x i = true → y i = true)
    (w : ℕ) : val D x w = true → val D y w = true := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases hn : w < n
    · rw [val_input D x w hn, val_input D y w hn]; exact hxy _
    · by_cases hw : w < n + D.length
      · obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
        have hj : j < D.length := by omega
        obtain ⟨ha, hb, -⟩ := hS j hj
        rw [val_gate hS x j hj, val_gate hS y j hj]
        have h1 := ih _ ha
        have h2 := ih _ hb
        cases tag D j <;>
          simp only [gop_true, gop_false, Bool.and_eq_true, Bool.or_eq_true] <;> tauto
      · rw [val_ge D x w (by omega)]; simp

theorem val_zero (hS : Strict n D) (w : ℕ) : val D (fun _ : Fin n => false) w = false := by
  by_cases hw : w < n + D.length
  · exact val_unique hS _ (fun _ => false) (fun _ _ => rfl)
      (fun j _ => by cases tag D j <;> rfl) w hw
  · exact val_ge D _ w (by omega)

theorem supp_input (D : Dag) (i : Fin n) : supp n D i.val = {i} := by
  ext v
  rw [mem_supp, val_input D (single v) i.val i.isLt]
  simp [single, eq_comm]

theorem supp_ge (D : Dag) (w : ℕ) (h : n + D.length ≤ w) : supp n D w = ∅ := by
  ext v
  simp [mem_supp, val_ge D (single v) w h]

theorem supp_gate (hS : Strict n D) (j : ℕ) (hj : j < D.length) :
    supp n D (n + j) = if tag D j = true then supp n D (opA D j) ∩ supp n D (opB D j)
      else supp n D (opA D j) ∪ supp n D (opB D j) := by
  ext v
  rw [mem_supp, val_gate hS _ j hj]
  cases tag D j <;> simp [mem_supp]

/-! ### Carrier flow -/

/-- `e_K + M_K = sources_K + B_K` for a wire set missing the output in which every gate
has an operand. -/
theorem carrier_flow (h : StrictLive n D) (K : Finset ℕ) (hK : K ⊆ inner n D)
    (hpred : ∀ j, j < D.length → n + j ∈ K → opA D j ∈ K ∨ opB D j ∈ K) :
    (exitArcs n D K).card + (merges n D K).card = (sources n K).card + surplusOn D K := by
  obtain ⟨hS, hL, -⟩ := h
  have hKlt : ∀ w ∈ K, w + 1 < n + D.length := fun w hw => sb_mem_inner.mp (hK hw)
  have h1 : surplusOn D K + K.card = ((arcs D).filter (fun e => src D e ∈ K)).card := by
    rw [← sb_sum_fanout_eq hS, sb_surplus_add_card (fun w hw => hL w (hKlt w hw))]
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (arcs D).filter (fun e => src D e ∈ K)) (fun e : ℕ × Bool => n + e.1 ∈ K)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have h3 : ((arcs D).filter (fun e => src D e ∈ K ∧ n + e.1 ∈ K)).card =
      ((Finset.range D.length).filter (fun j => n + j ∈ K)).card + (merges n D K).card := by
    rw [sb_card_arcs_filter, merges, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have := hpred j (Finset.mem_range.mp hj)
    rw [sb_src_false, sb_src_true]
    by_cases hj2 : n + j ∈ K <;> by_cases ha : opA D j ∈ K <;> by_cases hb : opB D j ∈ K <;>
      simp_all
  have h4 : K.card = (sources n K).card +
      ((Finset.range D.length).filter (fun j => n + j ∈ K)).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := K) (fun w => w < n), sources]
    congr 1
    have himg : K.filter (fun w => ¬ w < n) =
        ((Finset.range D.length).filter (fun j => n + j ∈ K)).image (fun j => n + j) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hw, hn⟩
        have := hKlt w hw
        exact ⟨w - n, ⟨by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩, by omega⟩
      · rintro ⟨j, ⟨-, hj⟩, rfl⟩
        exact ⟨hj, by omega⟩
    rw [himg, Finset.card_image_of_injective _ (add_right_injective n)]
  unfold exitArcs
  omega

theorem sb_carrierT_sub (T : Finset (Fin n))
    (hout : supp n D (outW n D) ∩ T = ∅) : carrierT n D T ⊆ inner n D := by
  intro w hw
  simp only [carrierT, Finset.mem_filter, Finset.mem_range] at hw
  rw [sb_mem_inner]
  by_contra hc
  have hw2 : w = outW n D := by unfold outW; omega
  rw [hw2, hout] at hw
  exact Finset.not_nonempty_empty hw.2

theorem sb_sources_carrierT (D : Dag) (T : Finset (Fin n)) :
    (sources n (carrierT n D T)).card = T.card := by
  have himg : sources n (carrierT n D T) = T.image (fun v : Fin n => v.val) := by
    ext w
    simp only [sources, carrierT, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨⟨-, v, hv⟩, hw⟩
      have hs : supp n D w = {⟨w, hw⟩} := supp_input D ⟨w, hw⟩
      rw [hs, Finset.mem_inter, Finset.mem_singleton] at hv
      exact ⟨v, hv.2, by rw [hv.1]⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨by have := v.isLt; omega, v, ?_⟩, v.isLt⟩
      rw [supp_input]; simp [hv]
  rw [himg, Finset.card_image_of_injective _ Fin.val_injective]

/-- Flow for the union carrier of a label set. -/
theorem carrier_flow_union (h : StrictLive n D) (T : Finset (Fin n))
    (hout : supp n D (outW n D) ∩ T = ∅) :
    (exitArcs n D (carrierT n D T)).card + (merges n D (carrierT n D T)).card =
      T.card + surplusOn D (carrierT n D T) := by
  rw [← sb_sources_carrierT D T]
  refine carrier_flow h _ (sb_carrierT_sub T hout) (fun j hj hK => ?_)
  obtain ⟨ha, hb, -⟩ := h.1 j hj
  simp only [carrierT, Finset.mem_filter, Finset.mem_range] at hK ⊢
  obtain ⟨v, hv⟩ := hK.2
  rw [Finset.mem_inter, supp_gate h.1 j hj] at hv
  split_ifs at hv with ht
  · rw [Finset.mem_inter] at hv
    exact Or.inl ⟨by omega, v, Finset.mem_inter.mpr ⟨hv.1.1, hv.2⟩⟩
  · rw [Finset.mem_union] at hv
    rcases hv.1 with h1 | h1
    · exact Or.inl ⟨by omega, v, Finset.mem_inter.mpr ⟨h1, hv.2⟩⟩
    · exact Or.inr ⟨by omega, v, Finset.mem_inter.mpr ⟨h1, hv.2⟩⟩

/-- Flow for the carrier of `x` without `y`. -/
theorem carrier_flow_diff (h : StrictLive n D) (x y : Fin n) (hxy : x ≠ y)
    (hout : x ∉ supp n D (outW n D)) :
    (exitArcs n D (carrierDiff n D x y)).card + (merges n D (carrierDiff n D x y)).card =
      1 + surplusOn D (carrierDiff n D x y) := by
  have hsub : carrierDiff n D x y ⊆ inner n D := by
    intro w hw
    simp only [carrierDiff, Finset.mem_filter, Finset.mem_range] at hw
    rw [sb_mem_inner]
    by_contra hc
    have hw2 : w = outW n D := by unfold outW; omega
    rw [hw2] at hw
    exact hout hw.2.1
  have hsrc : sources n (carrierDiff n D x y) = {x.val} := by
    ext w
    simp only [sources, carrierDiff, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, hx, -⟩, hw⟩
      have hs : supp n D w = {⟨w, hw⟩} := supp_input D ⟨w, hw⟩
      rw [hs, Finset.mem_singleton] at hx
      rw [hx]
    · rintro rfl
      refine ⟨⟨by have := x.isLt; omega, ?_, ?_⟩, x.isLt⟩
      · rw [supp_input]; exact Finset.mem_singleton_self x
      · rw [supp_input, Finset.mem_singleton]; exact fun hc => hxy hc.symm
  have hfl := carrier_flow h _ hsub (fun j hj hK => ?_)
  · rw [hsrc, Finset.card_singleton] at hfl; exact hfl
  · obtain ⟨ha, hb, -⟩ := h.1 j hj
    simp only [carrierDiff, Finset.mem_filter, Finset.mem_range] at hK ⊢
    obtain ⟨-, hx, hy⟩ := hK
    rw [supp_gate h.1 j hj] at hx hy
    split_ifs at hx hy with ht
    · rw [Finset.mem_inter] at hx hy
      by_cases hya : y ∈ supp n D (opA D j)
      · exact Or.inr ⟨by omega, hx.2, fun hc => hy ⟨hya, hc⟩⟩
      · exact Or.inl ⟨by omega, hx.1, hya⟩
    · rw [Finset.mem_union] at hx hy
      rcases hx with h1 | h1
      · exact Or.inl ⟨by omega, h1, fun hc => hy (Or.inl hc)⟩
      · exact Or.inr ⟨by omega, h1, fun hc => hy (Or.inr hc)⟩

/-! ### Multiplicity-aware surplus units -/

theorem mem_units {u : Σ _ : ℕ, ℕ} :
    u ∈ units n D ↔ u.1 ∈ inner n D ∧ u.2 + 1 < fanout D u.1 := by
  rw [units, Finset.mem_sigma, Finset.mem_range]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem sb_card_units_filter (n : ℕ) (D : Dag) (p : ℕ → Prop) [DecidablePred p] :
    ((units n D).filter (fun u => p u.1)).card = surplusOn D ((inner n D).filter p) := by
  have hs : (units n D).filter (fun u => p u.1) =
      ((inner n D).filter p).sigma (fun w => Finset.range (fanout D w - 1)) := by
    ext u; simp only [units, Finset.mem_filter, Finset.mem_sigma]; tauto
  rw [hs, Finset.card_sigma, surplusOn]
  simp

theorem card_units (n : ℕ) (D : Dag) : (units n D).card = totalSurplus n D := by
  rw [units, Finset.card_sigma, totalSurplus, surplusOn]
  simp

theorem card_unitsPlus (n : ℕ) (D : Dag) : (unitsPlus n D).card = Bplus n D := by
  unfold unitsPlus Bplus
  exact sb_card_units_filter n D (fun w => (supp n D w).Nonempty)

theorem card_unitsOn (K : Finset ℕ) (hK : K ⊆ inner n D) :
    (unitsOn n D K).card = surplusOn D K := by
  rw [unitsOn, sb_card_units_filter n D (fun w => w ∈ K), Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hK]

/-! ### Eligible labels and reserved units -/

theorem mem_eligSet {v : Fin n} :
    v ∈ eligSet n D ↔ ∃ w, 2 ≤ fanout D w ∧ v ∈ supp n D w := by
  simp only [eligSet, branchW, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨w, ⟨-, h2⟩, hv⟩; exact ⟨w, h2, hv⟩
  · rintro ⟨w, h2, hv⟩
    refine ⟨w, ⟨?_, h2⟩, hv⟩
    by_contra hc
    rw [supp_ge D w (by omega)] at hv
    exact Finset.notMem_empty v hv

theorem mem_ineligSet {v : Fin n} :
    v ∈ ineligSet n D ↔ ∀ w, v ∈ supp n D w → fanout D w ≤ 1 := by
  rw [ineligSet, Finset.mem_sdiff, mem_eligSet]
  constructor
  · rintro ⟨-, h⟩ w hw
    by_contra hc
    exact h ⟨w, by omega, hw⟩
  · intro h
    refine ⟨Finset.mem_univ v, ?_⟩
    rintro ⟨w, hw, hv⟩
    have := h w hv
    omega

theorem sb_singleton_inter_nonempty {v : Fin n} {T : Finset (Fin n)} :
    (({v} : Finset (Fin n)) ∩ T).Nonempty ↔ v ∈ T := by
  constructor
  · rintro ⟨u, hu⟩
    rw [Finset.mem_inter, Finset.mem_singleton] at hu
    exact hu.1 ▸ hu.2
  · intro h
    exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, h⟩⟩

theorem sb_reserved_inj (b : Fin n → ℕ) (hb : PureBranch n D b) :
    Set.InjOn (fun v => (⟨b v, 0⟩ : Σ _ : ℕ, ℕ)) (eligSet n D : Set (Fin n)) := by
  intro v hv v2 hv2 he
  have hbv : b v = b v2 := congrArg Sigma.fst he
  have h1 := (hb v hv).2
  rw [hbv, (hb v2 hv2).2] at h1
  exact (Finset.singleton_injective h1).symm

theorem reserved_subset (hS : Strict n D) (b : Fin n → ℕ) (hb : PureBranch n D b) :
    reservedUnits n D b ⊆ unitsPlus n D := by
  intro u hu
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨h2, hs⟩ := hb v hv
  have h1 : 1 ≤ fanout D (b v) := by omega
  rw [unitsPlus, Finset.mem_filter, mem_units]
  refine ⟨⟨sb_mem_inner.mpr (lt_of_fanout_pos hS h1), ?_⟩, ?_⟩
  · show 0 + 1 < fanout D (b v)
    omega
  · show (supp n D (b v)).Nonempty
    rw [hs]; exact Finset.singleton_nonempty v

theorem card_reserved (b : Fin n → ℕ) (hb : PureBranch n D b) :
    (reservedUnits n D b).card = (eligSet n D).card :=
  Finset.card_image_of_injOn (sb_reserved_inj b hb)

/-- `p ≤ B_+`. -/
theorem elig_le_Bplus (hS : Strict n D) (b : Fin n → ℕ) (hb : PureBranch n D b) :
    (eligSet n D).card ≤ Bplus n D := by
  rw [← card_reserved b hb, ← card_unitsPlus]
  exact Finset.card_le_card (reserved_subset hS b hb)

theorem card_residual (hS : Strict n D) (b : Fin n → ℕ) (hb : PureBranch n D b) :
    (residualUnits n D b).card + (eligSet n D).card = Bplus n D := by
  rw [← card_reserved b hb, ← card_unitsPlus]
  exact Finset.card_sdiff_add_card_eq_card (reserved_subset hS b hb)

/-- `B_T = |T ∩ S| +` the number of residual units carrying a label of `T`. -/
theorem surplus_carrierT_eq (hS : Strict n D) (b : Fin n → ℕ) (hb : PureBranch n D b)
    (T : Finset (Fin n)) :
    surplusOn D (carrierT n D T) = (T ∩ eligSet n D).card +
      ((residualUnits n D b).filter (fun u => (supp n D u.1 ∩ T).Nonempty)).card := by
  have h1 : surplusOn D (carrierT n D T) =
      ((units n D).filter (fun u => (supp n D u.1 ∩ T).Nonempty)).card := by
    rw [sb_card_units_filter n D (fun w => (supp n D w ∩ T).Nonempty)]
    symm
    refine Finset.sum_subset (fun w hw => ?_) (fun w hw hnot => ?_)
    · rw [Finset.mem_filter] at hw
      have := sb_mem_inner.mp hw.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw.2⟩
    · rw [carrierT, Finset.mem_filter] at hw
      have hni : w ∉ inner n D := fun hc => hnot (Finset.mem_filter.mpr ⟨hc, hw.2⟩)
      rw [sb_mem_inner] at hni
      simp [fanout_eq_zero_of_ge hS w (by omega)]
  have h2 : (units n D).filter (fun u => (supp n D u.1 ∩ T).Nonempty) =
      (reservedUnits n D b).filter (fun u => (supp n D u.1 ∩ T).Nonempty) ∪
        (residualUnits n D b).filter (fun u => (supp n D u.1 ∩ T).Nonempty) := by
    ext u
    have hsub := reserved_subset hS b hb
    simp only [residualUnits, unitsPlus, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · intro hu
      by_cases hr : u ∈ reservedUnits n D b
      · exact Or.inl ⟨hr, hu.2⟩
      · exact Or.inr ⟨⟨⟨hu.1, hu.2.mono Finset.inter_subset_left⟩, hr⟩, hu.2⟩
    · rintro (hu | hu)
      · exact ⟨(Finset.mem_filter.mp (hsub hu.1)).1, hu.2⟩
      · exact ⟨hu.1.1.1, hu.2⟩
  have h3 : Disjoint ((reservedUnits n D b).filter (fun u => (supp n D u.1 ∩ T).Nonempty))
      ((residualUnits n D b).filter (fun u => (supp n D u.1 ∩ T).Nonempty)) :=
    Finset.disjoint_filter_filter Finset.disjoint_sdiff
  have h4 : (reservedUnits n D b).filter (fun u => (supp n D u.1 ∩ T).Nonempty) =
      (T ∩ eligSet n D).image (fun v => (⟨b v, 0⟩ : Σ _ : ℕ, ℕ)) := by
    rw [reservedUnits, Finset.filter_image]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨hv, hne⟩
      rw [(hb v hv).2, sb_singleton_inter_nonempty] at hne
      exact ⟨hne, hv⟩
    · rintro ⟨hT, hv⟩
      refine ⟨hv, ?_⟩
      rw [(hb v hv).2, sb_singleton_inter_nonempty]
      exact hT
  rw [h1, h2, Finset.card_union_of_disjoint h3, h4,
    Finset.card_image_of_injOn ((sb_reserved_inj b hb).mono
      (Finset.coe_subset.mpr Finset.inter_subset_right))]

/-- `B_T ≤ |T ∩ S| + (B_+ - p)`, in addition form. -/
theorem surplus_carrierT_le (hS : Strict n D) (b : Fin n → ℕ) (hb : PureBranch n D b)
    (T : Finset (Fin n)) :
    surplusOn D (carrierT n D T) + (eligSet n D).card ≤
      (T ∩ eligSet n D).card + Bplus n D := by
  have h1 := surplus_carrierT_eq hS b hb T
  have h2 := card_residual hS b hb
  have h3 := Finset.card_filter_le (residualUnits n D b)
    (fun u => (supp n D u.1 ∩ T).Nonempty)
  omega

end SurplusFlow

/-! ## Block T: transport along a permutation of the input labels -/

/-- The action of `σ` on wires: input wires are permuted, gate wires are fixed. -/
def liftP {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : ℕ) : ℕ :=
  if h : w < n then (σ ⟨w, h⟩).val else w

/-- The DAG with every operand moved by `liftP σ`. -/
def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (D : Dag) : Dag :=
  D.map (fun g => (g.1, liftP σ g.2.1, liftP σ g.2.2))

theorem tr_liftP_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) {w : ℕ} (h : w < n) :
    liftP σ w = (σ ⟨w, h⟩).val := by
  simp [liftP, h]

theorem tr_liftP_ge {n : ℕ} (σ : Equiv.Perm (Fin n)) {w : ℕ} (h : n ≤ w) : liftP σ w = w := by
  simp [liftP, Nat.not_lt.mpr h]

theorem tr_liftP_lt_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) {m : ℕ} (hm : n ≤ m) (w : ℕ) :
    liftP σ w < m ↔ w < m := by
  by_cases h : w < n
  · rw [tr_liftP_lt σ h]
    have := (σ ⟨w, h⟩).isLt
    constructor <;> intro <;> omega
  · rw [tr_liftP_ge σ (Nat.not_lt.mp h)]

theorem liftP_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : ℕ) : liftP σ⁻¹ (liftP σ w) = w := by
  by_cases h : w < n
  · rw [tr_liftP_lt σ h, tr_liftP_lt σ⁻¹ (σ ⟨w, h⟩).isLt]; simp
  · rw [tr_liftP_ge σ (Nat.not_lt.mp h), tr_liftP_ge σ⁻¹ (Nat.not_lt.mp h)]

theorem tr_liftP_inv' {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : ℕ) : liftP σ (liftP σ⁻¹ w) = w := by
  simpa using liftP_inv σ⁻¹ w

theorem tr_liftP_inj {n : ℕ} (σ : Equiv.Perm (Fin n)) {a b : ℕ} :
    liftP σ a = liftP σ b ↔ a = b := by
  refine ⟨fun h => ?_, congrArg _⟩
  have := congrArg (liftP σ⁻¹) h
  rwa [liftP_inv, liftP_inv] at this

theorem relabel_length {n : ℕ} (σ : Equiv.Perm (Fin n)) (D : Dag) :
    (relabel σ D).length = D.length := by
  simp [relabel]

theorem tr_tag {n : ℕ} (σ : Equiv.Perm (Fin n)) (D : Dag) (j : ℕ) (hj : j < D.length) :
    tag (relabel σ D) j = tag D j := by
  rw [tag_eq _ j (by rw [relabel_length]; exact hj), tag_eq D j hj]; simp [relabel]

theorem tr_opA {n : ℕ} (σ : Equiv.Perm (Fin n)) (D : Dag) (j : ℕ) (hj : j < D.length) :
    opA (relabel σ D) j = liftP σ (opA D j) := by
  rw [opA_eq _ j (by rw [relabel_length]; exact hj), opA_eq D j hj]; simp [relabel]

theorem tr_opB {n : ℕ} (σ : Equiv.Perm (Fin n)) (D : Dag) (j : ℕ) (hj : j < D.length) :
    opB (relabel σ D) j = liftP σ (opB D j) := by
  rw [opB_eq _ j (by rw [relabel_length]; exact hj), opB_eq D j hj]; simp [relabel]

theorem relabel_strict {n : ℕ} (σ : Equiv.Perm (Fin n)) {D : Dag} (hS : Strict n D) :
    Strict n (relabel σ D) := by
  intro j hj
  rw [relabel_length] at hj
  obtain ⟨ha, hb, hab⟩ := hS j hj
  rw [tr_opA σ D j hj, tr_opB σ D j hj]
  exact ⟨(tr_liftP_lt_iff σ (Nat.le_add_right n j) _).mpr ha,
    (tr_liftP_lt_iff σ (Nat.le_add_right n j) _).mpr hb, fun h => hab ((tr_liftP_inj σ).mp h)⟩

/-- The relabelled DAG on `x` has the values of the old DAG on `x ∘ σ`. -/
theorem relabel_val {n : ℕ} (σ : Equiv.Perm (Fin n)) {D : Dag} (hS : Strict n D)
    (x : Fin n → Bool) (w : ℕ) :
    val (relabel σ D) x (liftP σ w) = val D (fun i => x (σ i)) w := by
  by_cases hw : w < n + D.length
  · refine (val_unique (relabel_strict σ hS) x
      (fun w' => val D (fun i => x (σ i)) (liftP σ⁻¹ w')) ?_ ?_ (liftP σ w) ?_).trans ?_
    · intro i hi
      show val D (fun i => x (σ i)) (liftP σ⁻¹ i) = x ⟨i, hi⟩
      rw [tr_liftP_lt σ⁻¹ hi, val_input D _ _ (σ⁻¹ ⟨i, hi⟩).isLt]
      simp
    · intro j hj
      rw [relabel_length] at hj
      show val D (fun i => x (σ i)) (liftP σ⁻¹ (n + j)) =
        gop (tag (relabel σ D) j) (val D (fun i => x (σ i)) (liftP σ⁻¹ (opA (relabel σ D) j)))
          (val D (fun i => x (σ i)) (liftP σ⁻¹ (opB (relabel σ D) j)))
      rw [tr_liftP_ge σ⁻¹ (Nat.le_add_right n j), tr_tag σ D j hj, tr_opA σ D j hj,
        tr_opB σ D j hj, liftP_inv, liftP_inv, val_gate hS _ j hj]
    · rw [relabel_length]; exact (tr_liftP_lt_iff σ (Nat.le_add_right _ _) w).mpr hw
    · show val D (fun i => x (σ i)) (liftP σ⁻¹ (liftP σ w)) = _
      rw [liftP_inv]
  · have hw' := Nat.not_lt.mp hw
    rw [tr_liftP_ge σ (le_trans (Nat.le_add_right _ _) hw'),
      val_ge _ _ _ (by rw [relabel_length]; exact hw'), val_ge _ _ _ hw']

theorem relabel_fanout {n : ℕ} (σ : Equiv.Perm (Fin n)) (D : Dag) (w : ℕ) :
    fanout (relabel σ D) (liftP σ w) = fanout D w := by
  unfold fanout readers
  rw [relabel_length]
  congr 1
  apply Finset.filter_congr
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [tr_opA σ D j hj', tr_opB σ D j hj', tr_liftP_inj, tr_liftP_inj]

theorem relabel_live {n : ℕ} (σ : Equiv.Perm (Fin n)) {D : Dag} (hL : Live n D) :
    Live n (relabel σ D) := by
  rcases eq_or_ne D [] with rfl | hne
  · exact hL
  · intro w' hw'
    rw [relabel_length] at hw'
    have hpos := List.length_pos_iff.mpr hne
    rw [← tr_liftP_inv' σ w', relabel_fanout]
    apply hL
    by_cases h : w' < n
    · have := (tr_liftP_lt_iff σ⁻¹ le_rfl w').mpr h
      omega
    · rw [tr_liftP_ge σ⁻¹ (Nat.not_lt.mp h)]; exact hw'

theorem relabel_strictLive {n : ℕ} (σ : Equiv.Perm (Fin n)) {D : Dag} (h : StrictLive n D) :
    StrictLive n (relabel σ D) :=
  ⟨relabel_strict σ h.1, relabel_live σ h.2.1, by simpa [relabel] using h.2.2⟩

theorem relabel_out {n : ℕ} (σ : Equiv.Perm (Fin n)) {D : Dag} (hS : Strict n D) (hne : D ≠ [])
    (x : Fin n → Bool) :
    val (relabel σ D) x (outW n (relabel σ D)) = val D (fun i => x (σ i)) (outW n D) := by
  have hpos := List.length_pos_iff.mpr hne
  have e : outW n (relabel σ D) = liftP σ (outW n D) := by
    rw [tr_liftP_ge σ (by unfold outW; omega)]; simp [outW, relabel_length]
  rw [e, relabel_val σ hS]

theorem tr_single_comp {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    (fun i => single v (σ i)) = single (σ⁻¹ v) := by
  funext i
  simp only [single, decide_eq_decide]
  constructor
  · intro h; rw [← h]; simp
  · intro h; rw [h]; simp

theorem relabel_supp {n : ℕ} (σ : Equiv.Perm (Fin n)) {D : Dag} (hS : Strict n D) (w : ℕ) :
    supp n (relabel σ D) (liftP σ w) = (supp n D w).image σ := by
  ext v
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  rw [relabel_val σ hS, tr_single_comp]
  constructor
  · intro h; exact ⟨σ⁻¹ v, h, by simp⟩
  · rintro ⟨a, ha, rfl⟩; simpa using ha

/-- Reindexing a filtered sum over an initial range by `liftP σ`. -/
theorem tr_sum_liftP {n : ℕ} (σ : Equiv.Perm (Fin n)) {m : ℕ} (hm : n ≤ m) (P : ℕ → Prop)
    [DecidablePred P] (g : ℕ → ℕ) :
    ∑ w ∈ (Finset.range m).filter (fun w => P (liftP σ w)), g (liftP σ w) =
      ∑ w ∈ (Finset.range m).filter P, g w := by
  refine Finset.sum_nbij' (liftP σ) (liftP σ⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    exact ⟨(tr_liftP_lt_iff σ hm a).mpr ha.1, ha.2⟩
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    exact ⟨(tr_liftP_lt_iff σ⁻¹ hm a).mpr ha.1, by rw [tr_liftP_inv']; exact ha.2⟩
  · intro a _; exact liftP_inv σ a
  · intro a _; exact tr_liftP_inv' σ a
  · intro a _; rfl

/-- Surplus on a filtered set of inner wires is preserved when the filters correspond. -/
theorem tr_surplus_filter {n : ℕ} (σ : Equiv.Perm (Fin n)) (D : Dag) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ w, Q (liftP σ w) ↔ P w) :
    surplusOn (relabel σ D) ((inner n (relabel σ D)).filter Q) =
      surplusOn D ((inner n D).filter P) := by
  rcases eq_or_ne D [] with rfl | hne
  · simp [surplusOn, relabel, fanout, readers]
  · have hpos := List.length_pos_iff.mpr hne
    have hm : n ≤ n + D.length - 1 := by omega
    unfold surplusOn inner
    rw [relabel_length]
    exact (tr_sum_liftP σ hm Q (fun w => fanout (relabel σ D) w - 1)).symm.trans
      (Finset.sum_congr (Finset.filter_congr fun w _ => hPQ w)
        fun w _ => by rw [relabel_fanout])

theorem relabel_totalSurplus {n : ℕ} (σ : Equiv.Perm (Fin n)) (D : Dag) :
    totalSurplus n (relabel σ D) = totalSurplus n D := by
  simpa [totalSurplus] using
    tr_surplus_filter σ D (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)

theorem relabel_Bplus {n : ℕ} (σ : Equiv.Perm (Fin n)) {D : Dag} (hS : Strict n D) :
    Bplus n (relabel σ D) = Bplus n D :=
  tr_surplus_filter σ D _ _ (fun w => by rw [relabel_supp σ hS]; simp)

theorem relabel_Bzero {n : ℕ} (σ : Equiv.Perm (Fin n)) {D : Dag} (hS : Strict n D) :
    Bzero n (relabel σ D) = Bzero n D :=
  tr_surplus_filter σ D _ _ (fun w => by rw [relabel_supp σ hS]; simp)

theorem relabel_eligSet {n : ℕ} (σ : Equiv.Perm (Fin n)) {D : Dag} (hS : Strict n D) :
    eligSet n (relabel σ D) = (eligSet n D).image σ := by
  ext v
  simp only [eligSet, Finset.mem_biUnion, Finset.mem_image, branchW, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨w', ⟨hw', hf⟩, hv⟩
    obtain ⟨w, rfl⟩ : ∃ w, w' = liftP σ w := ⟨liftP σ⁻¹ w', (tr_liftP_inv' σ w').symm⟩
    rw [relabel_supp σ hS, Finset.mem_image] at hv
    obtain ⟨a, ha, rfl⟩ := hv
    rw [relabel_fanout] at hf
    rw [relabel_length, tr_liftP_lt_iff σ (Nat.le_add_right _ _)] at hw'
    exact ⟨a, ⟨w, ⟨hw', hf⟩, ha⟩, rfl⟩
  · rintro ⟨a, ⟨w, ⟨hw, hf⟩, ha⟩, rfl⟩
    refine ⟨liftP σ w, ⟨?_, ?_⟩, ?_⟩
    · rw [relabel_length]; exact (tr_liftP_lt_iff σ (Nat.le_add_right _ _) w).mpr hw
    · rw [relabel_fanout]; exact hf
    · rw [relabel_supp σ hS]; exact Finset.mem_image_of_mem _ ha

theorem relabel_ineligSet {n : ℕ} (σ : Equiv.Perm (Fin n)) {D : Dag} (hS : Strict n D) :
    ineligSet n (relabel σ D) = (ineligSet n D).image σ := by
  ext v
  simp only [ineligSet, relabel_eligSet σ hS, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · intro h
    exact ⟨σ⁻¹ v, fun hm => h ⟨σ⁻¹ v, hm, by simp⟩, by simp⟩
  · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact ha (σ.injective hab ▸ hb)

theorem relabel_pureBranch {n : ℕ} (σ : Equiv.Perm (Fin n)) {D : Dag} (hS : Strict n D)
    (b : Fin n → ℕ) (hb : PureBranch n D b) :
    PureBranch n (relabel σ D) (fun v => liftP σ (b (σ⁻¹ v))) := by
  intro v hv
  rw [relabel_eligSet σ hS, Finset.mem_image] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  obtain ⟨hf, hs⟩ := hb u hu
  have e : σ⁻¹ (σ u) = u := by simp
  show 2 ≤ fanout (relabel σ D) (liftP σ (b (σ⁻¹ (σ u)))) ∧
    supp n (relabel σ D) (liftP σ (b (σ⁻¹ (σ u)))) = {σ u}
  rw [e, relabel_fanout, relabel_supp σ hS, hs, Finset.image_singleton]
  exact ⟨hf, rfl⟩

/-! ## Block C: Heawood / Fano geometry and independent sets up to automorphism -/

/-- The official 21 oriented edges (point, line), in the official order. -/
def edgeList : List (ℕ × ℕ) :=
  [(0, 7), (0, 8), (0, 10), (1, 7), (1, 9), (1, 13), (2, 8), (2, 12), (2, 13), (3, 7), (3, 11),
    (3, 12), (4, 10), (4, 11), (4, 13), (5, 9), (5, 10), (5, 12), (6, 8), (6, 9), (6, 11)]

/-- The official Heawood edge predicate on an assignment. -/
def HeawoodEdge (x : Fin 14 → Bool) : Prop :=
  ∃ u v : Fin 14, (u.val, v.val) ∈ edgeList ∧ x u = true ∧ x v = true

/-- Undirected Heawood adjacency. -/
abbrev Adj (u v : Fin 14) : Prop := (u.val, v.val) ∈ edgeList ∨ (v.val, u.val) ∈ edgeList

/-- Fano incidence of point `p` and line `l`; line `l` is the official vertex `l + 7`. -/
def inc (p l : Fin 7) : Bool :=
  (([11, 69, 98, 49, 88, 44, 22] : List ℕ).getD l.val 0).testBit p.val

/-- Fast Boolean adjacency through neighbour bit masks. -/
def hc_adjB (u v : Fin 14) : Bool :=
  (([1408, 8832, 12544, 6272, 11264, 5632, 2816, 11, 69, 98, 49, 88, 44, 22] : List ℕ).getD
    u.val 0).testBit v.val

theorem hc_adjB_iff : ∀ u v : Fin 14, hc_adjB u v = true ↔ Adj u v := by decide +kernel

theorem hc_edge_inc : ∀ p l : Fin 7, (p.val, l.val + 7) ∈ edgeList ↔ inc p l = true := by
  decide +kernel

theorem hc_edge_sides : ∀ u v : Fin 14, (u.val, v.val) ∈ edgeList → u.val < 7 ∧ 7 ≤ v.val := by
  decide +kernel

theorem edge_iff_inc (u v : Fin 14) : (u.val, v.val) ∈ edgeList ↔
    ∃ p l : Fin 7, u.val = p.val ∧ v.val = l.val + 7 ∧ inc p l = true := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := hc_edge_sides u v h
    have hv : v.val = v.val - 7 + 7 := by omega
    refine ⟨⟨u.val, h1⟩, ⟨v.val - 7, by omega⟩, rfl, hv, (hc_edge_inc _ _).mp ?_⟩
    rw [← hv]; exact h
  · rintro ⟨p, l, hu, hv, hi⟩
    rw [hu, hv]; exact (hc_edge_inc p l).mpr hi

theorem adj_symm {u v : Fin 14} : Adj u v → Adj v u := Or.symm

theorem adj_irrefl (u : Fin 14) : ¬ Adj u u := by revert u; decide +kernel

theorem heawoodEdge_iff_adj (x : Fin 14 → Bool) :
    HeawoodEdge x ↔ ∃ u v : Fin 14, Adj u v ∧ x u = true ∧ x v = true := by
  constructor
  · rintro ⟨u, v, h, hu, hv⟩; exact ⟨u, v, Or.inl h, hu, hv⟩
  · rintro ⟨u, v, h | h, hu, hv⟩
    · exact ⟨u, v, h, hu, hv⟩
    · exact ⟨v, u, h, hv, hu⟩

theorem degree_three (v : Fin 14) : (Finset.univ.filter (fun u => Adj v u)).card = 3 := by
  rw [Finset.filter_congr (fun u _ => (hc_adjB_iff v u).symm)]
  revert v; decide +kernel

theorem fano_unique_line (p q : Fin 7) (h : p ≠ q) :
    ∃! l : Fin 7, inc p l = true ∧ inc q l = true := by
  revert p q; unfold ExistsUnique; decide +kernel

theorem fano_unique_point (l m : Fin 7) (h : l ≠ m) :
    ∃! p : Fin 7, inc p l = true ∧ inc p m = true := by
  revert l m; unfold ExistsUnique; decide +kernel

theorem common_nbr_le_one (u v : Fin 14) (h : u ≠ v) :
    (Finset.univ.filter (fun z => Adj u z ∧ Adj v z)).card ≤ 1 := by
  rw [Finset.filter_congr (fun z _ => and_congr (hc_adjB_iff u z).symm (hc_adjB_iff v z).symm)]
  revert u v; decide +kernel

theorem hc_nbr_diff : ∀ v w : Fin 14, v ≠ w →
    ∃ z, hc_adjB v z = true ∧ hc_adjB w z = false := by decide +kernel

theorem nbr_diff_exists (v w : Fin 14) (h : v ≠ w) : ∃ z, Adj v z ∧ ¬ Adj w z := by
  obtain ⟨z, h1, h2⟩ := hc_nbr_diff v w h
  refine ⟨z, (hc_adjB_iff v z).mp h1, fun h3 => ?_⟩
  rw [← hc_adjB_iff, h2] at h3
  exact Bool.false_ne_true h3

def IsCover (S : Finset (Fin 14)) : Prop := ∀ u v : Fin 14, Adj u v → u ∈ S ∨ v ∈ S

def IsIndep (I : Finset (Fin 14)) : Prop := ∀ u ∈ I, ∀ v ∈ I, ¬ Adj u v

theorem indep_iff_cover_compl (I : Finset (Fin 14)) : IsIndep I ↔ IsCover (Finset.univ \ I) := by
  constructor
  · intro h u v huv
    by_contra hc
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_or, not_not] at hc
    exact h u hc.1 v hc.2 huv
  · intro h u hu v hv huv
    rcases h u v huv with h1 | h1 <;> simp [hu, hv] at h1

/-- The explicit perfect matching. -/
def matching : List (Fin 14 × Fin 14) :=
  [(0, 7), (1, 13), (2, 8), (3, 12), (4, 11), (5, 10), (6, 9)]

/-- The matching partner of a vertex. -/
def hc_mate (v : Fin 14) : Fin 14 :=
  Fin.ofNat 14 (([7, 13, 8, 12, 11, 10, 9, 0, 2, 6, 5, 4, 3, 1] : List ℕ).getD v.val 0)

theorem hc_match1 : ∀ e ∈ matching, Adj e.1 e.2 := by decide +kernel

theorem hc_match2 : ∀ v : Fin 14, hc_adjB v (hc_mate v) = true ∧ hc_mate (hc_mate v) = v := by
  decide +kernel

theorem hc_match3 : ∀ v : Fin 14, (v, hc_mate v) ∈ matching ∨ (hc_mate v, v) ∈ matching := by
  decide +kernel

theorem matching_adj : (∀ e ∈ matching, Adj e.1 e.2) ∧ ∀ v : Fin 14, Adj v (hc_mate v) ∧
    hc_mate (hc_mate v) = v ∧ ((v, hc_mate v) ∈ matching ∨ (hc_mate v, v) ∈ matching) :=
  ⟨hc_match1, fun v => ⟨(hc_adjB_iff _ _).mp (hc_match2 v).1, (hc_match2 v).2, hc_match3 v⟩⟩

theorem cover_card_ge_seven (S : Finset (Fin 14)) (h : IsCover S) : 7 ≤ S.card := by
  have hsub : (Finset.univ : Finset (Fin 14)) ⊆ S ∪ S.image hc_mate := by
    intro v _
    rcases h v (hc_mate v) (matching_adj.2 v).1 with hv | hv
    · exact Finset.mem_union_left _ hv
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hv, (matching_adj.2 v).2.1⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le S (S.image hc_mate)
  have h3 := Finset.card_image_le (s := S) (f := hc_mate)
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem indep_card_le_seven (I : Finset (Fin 14)) (h : IsIndep I) : I.card ≤ 7 := by
  have h1 := cover_card_ge_seven _ ((indep_iff_cover_compl I).mp h)
  rw [Finset.card_univ_sdiff, Fintype.card_fin] at h1
  omega

/-- Automorphisms of the Heawood graph. -/
def IsAut (σ : Equiv.Perm (Fin 14)) : Prop := ∀ u v : Fin 14, Adj (σ u) (σ v) ↔ Adj u v

theorem hc_isAut_of {σ : Equiv.Perm (Fin 14)}
    (h : ∀ u v : Fin 14, hc_adjB (σ u) (σ v) = hc_adjB u v) : IsAut σ := fun u v => by
  rw [← hc_adjB_iff, ← hc_adjB_iff u v, h]

theorem isAut_one : IsAut 1 := fun _ _ => Iff.rfl

theorem isAut_mul {σ τ : Equiv.Perm (Fin 14)} (hσ : IsAut σ) (hτ : IsAut τ) : IsAut (σ * τ) :=
  fun u v => (hσ (τ u) (τ v)).trans (hτ u v)

theorem isAut_inv {σ : Equiv.Perm (Fin 14)} (hσ : IsAut σ) : IsAut σ⁻¹ := fun u v => by
  rw [Equiv.Perm.inv_def]
  have h := hσ (σ.symm u) (σ.symm v)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact h.symm

theorem heawoodEdge_aut (σ : Equiv.Perm (Fin 14)) (hσ : IsAut σ) (x : Fin 14 → Bool) :
    HeawoodEdge (fun i => x (σ i)) ↔ HeawoodEdge x := by
  rw [heawoodEdge_iff_adj, heawoodEdge_iff_adj]
  constructor
  · rintro ⟨u, v, h, hu, hv⟩; exact ⟨σ u, σ v, (hσ u v).mpr h, hu, hv⟩
  · rintro ⟨u, v, h, hu, hv⟩
    refine ⟨σ.symm u, σ.symm v, ?_, by simpa using hu, by simpa using hv⟩
    rw [← hσ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact h

theorem indep_image_aut {σ : Equiv.Perm (Fin 14)} (hσ : IsAut σ) {I : Finset (Fin 14)}
    (hI : IsIndep I) : IsIndep (I.image σ) := by
  intro u hu v hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
  rw [hσ a b]; exact hI a ha b hb

/-- A vertex map given by a table of images. -/
def hc_ofList (l : List ℕ) (v : Fin 14) : Fin 14 := Fin.ofNat 14 (l.getD v.val 0)

/-- The duality (a polarity): swaps the point side and the line side. -/
def dualPerm : Equiv.Perm (Fin 14) :=
  ⟨hc_ofList [13, 8, 7, 12, 10, 11, 9, 2, 1, 6, 4, 5, 3, 0],
    hc_ofList [13, 8, 7, 12, 10, 11, 9, 2, 1, 6, 4, 5, 3, 0],
    by intro x; revert x; decide +kernel, by intro x; revert x; decide +kernel⟩

theorem dualPerm_isAut : IsAut dualPerm := hc_isAut_of (by decide +kernel)

/-- A collineation of order seven: the cyclic shift of the points. -/
def collPerm : Equiv.Perm (Fin 14) :=
  ⟨hc_ofList [1, 2, 3, 4, 5, 6, 0, 13, 7, 8, 9, 10, 11, 12],
    hc_ofList [6, 0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 7],
    by intro x; revert x; decide +kernel, by intro x; revert x; decide +kernel⟩

theorem collPerm_isAut : IsAut collPerm := hc_isAut_of (by decide +kernel)

/-- The fourteen canonical independent sets, by decreasing size. -/
def canonI : List (Finset (Fin 14)) :=
  [{0, 1, 2, 3, 4, 5, 6}, {0, 1, 2, 3, 4, 5}, {0, 1, 2, 3, 4}, {0, 1, 2, 5, 11}, {0, 1, 2, 3},
    {0, 1, 2, 5}, {0, 1, 2, 11}, {0, 1, 11, 12}, {0, 1, 2}, {0, 1, 3}, {0, 1, 11}, {0, 1},
    {0, 9}, {0}]

/-- The empty set followed by the canonical sets. -/
def hc_rep (n : Fin 15) : Finset (Fin 14) := ((∅ : Finset (Fin 14)) :: canonI).getD n.val ∅

theorem hc_rep_of_mem {R : Finset (Fin 14)} (h : R ∈ canonI) :
    ∃ n : Fin 15, n ≠ 0 ∧ hc_rep n = R := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  have hi' : i < 14 := hi
  refine ⟨⟨i + 1, by omega⟩, by simp [Fin.ext_iff], ?_⟩
  show ((∅ : Finset (Fin 14)) :: canonI).getD (i + 1) ∅ = canonI[i]
  rw [List.getD_cons_succ]; exact List.getD_eq_getElem _ _ hi

/-- Independence through the fast adjacency. -/
abbrev hc_ind (I : Finset (Fin 14)) : Prop := ∀ u ∈ I, ∀ v ∈ I, hc_adjB u v = false

theorem hc_ind_iff {I : Finset (Fin 14)} : hc_ind I ↔ IsIndep I := by
  refine forall₂_congr fun u _ => forall₂_congr fun v _ => ?_
  rw [← hc_adjB_iff, Bool.not_eq_true]

theorem hc_rep_ind : ∀ n : Fin 15, hc_ind (hc_rep n) := by decide +kernel

theorem canonI_indep : ∀ R ∈ canonI, IsIndep R := by
  intro R h
  obtain ⟨n, -, rfl⟩ := hc_rep_of_mem h
  exact hc_ind_iff.mp (hc_rep_ind n)

theorem canonI_by_card (R : Finset (Fin 14)) (h : R ∈ canonI) :
    (R.card = 7 ∧ R = {0, 1, 2, 3, 4, 5, 6}) ∨ (R.card = 6 ∧ R = {0, 1, 2, 3, 4, 5}) ∨
    (R.card = 5 ∧ (R = {0, 1, 2, 3, 4} ∨ R = {0, 1, 2, 5, 11})) ∨
    (R.card = 4 ∧ (R = {0, 1, 2, 3} ∨ R = {0, 1, 2, 5} ∨ R = {0, 1, 2, 11} ∨
      R = {0, 1, 11, 12})) ∨
    (R.card = 3 ∧ (R = {0, 1, 2} ∨ R = {0, 1, 3} ∨ R = {0, 1, 11})) ∨
    (R.card = 2 ∧ (R = {0, 1} ∨ R = {0, 9})) ∨ (R.card = 1 ∧ R = {0}) := by
  obtain ⟨n, hn, rfl⟩ := hc_rep_of_mem h
  revert n; decide +kernel

/-- Twenty explicit automorphisms covering every one-vertex extension of a canonical set. -/
def hc_tab : List (List ℕ) :=
  [[0,1,2,3,4,5,6,7,8,9,10,11,12,13], [1,0,4,3,5,6,2,7,13,8,9,12,11,10],
    [0,3,2,1,5,4,6,7,8,11,10,9,13,12], [0,1,5,3,6,2,4,7,10,13,8,11,12,9],
    [0,2,1,6,4,5,3,8,7,12,10,11,9,13], [0,2,4,6,1,3,5,8,10,12,7,9,11,13],
    [0,2,3,6,5,4,1,8,7,13,10,9,11,12], [1,3,5,0,2,4,6,7,9,11,13,8,10,12],
    [1,2,5,4,3,0,6,13,9,8,7,11,10,12], [1,6,0,5,2,4,3,9,7,11,13,12,10,8],
    [1,6,2,5,0,3,4,9,13,11,7,10,12,8], [11,13,8,10,12,7,9,4,6,1,3,5,0,2],
    [11,13,12,10,8,9,7,4,3,1,6,0,5,2], [11,7,13,12,9,8,10,3,4,0,6,5,2,1],
    [1,2,3,4,5,6,0,13,7,8,9,10,11,12], [2,0,1,6,3,5,4,8,13,10,12,11,9,7],
    [13,8,7,12,10,11,9,2,1,6,4,5,3,0], [8,13,7,12,9,11,10,2,0,4,6,5,3,1],
    [8,13,9,12,7,10,11,2,6,4,0,3,5,1], [8,7,13,10,9,11,12,0,2,3,6,5,4,1]]

def hc_fn (k : Fin 20) : Fin 14 → Fin 14 := hc_ofList (hc_tab.getD k.val [])

theorem hc_fn_inj : ∀ k : Fin 20, ∀ a b : Fin 14, hc_fn k a = hc_fn k b → a = b := by
  decide +kernel

theorem hc_fn_adj : ∀ k : Fin 20, ∀ u v : Fin 14,
    hc_adjB (hc_fn k u) (hc_fn k v) = hc_adjB u v := by decide +kernel

theorem hc_fn_aut (k : Fin 20) : ∃ τ : Equiv.Perm (Fin 14), IsAut τ ∧ ⇑τ = hc_fn k := by
  have hinj : Function.Injective (hc_fn k) := fun a b h => hc_fn_inj k a b h
  exact ⟨Equiv.ofBijective (hc_fn k) ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩,
    hc_isAut_of fun u v => hc_fn_adj k u v, rfl⟩

/-- Witness table: row `n`, column `w` is the automorphism index for `insert w (hc_rep n)`. -/
def hc_witTab : List (List ℕ) :=
  [[0,1,9,7,10,8,14,19,17,13,18,12,11,16], [], [], [0,0,0,0,0,0,1], [], [0,0,0,0,0,2,1],
    [0,0,0,2,5,0,6], [], [], [0,0,0,0,15,0,4], [0,0,0,0,7,3,1], [0,0,0,0,0,3],
    [0,0,0,0,5,3,1,0,0,0,0,0,1], [0,0,9,2,10,0,0,0,0,0,0,12,11,13],
    [0,0,4,2,5,8,6,0,0,0,0,2,4,3]]

def hc_wit (n : Fin 15) (w : Fin 14) : Fin 20 :=
  Fin.ofNat 20 ((hc_witTab.getD n.val []).getD w.val 0)

theorem hc_check : ∀ n : Fin 15, ∀ w : Fin 14, w ∉ hc_rep n →
    hc_ind (insert w (hc_rep n)) →
    (insert w (hc_rep n)).image (hc_fn (hc_wit n w)) ∈ canonI := by decide +kernel

theorem hc_step (R : Finset (Fin 14)) (hR : R = ∅ ∨ R ∈ canonI) (w : Fin 14) (hw : w ∉ R)
    (hI : IsIndep (insert w R)) :
    ∃ τ : Equiv.Perm (Fin 14), IsAut τ ∧ (insert w R).image τ ∈ canonI := by
  obtain ⟨n, rfl⟩ : ∃ n : Fin 15, hc_rep n = R := by
    rcases hR with rfl | hR
    · exact ⟨0, rfl⟩
    · obtain ⟨n, -, h⟩ := hc_rep_of_mem hR; exact ⟨n, h⟩
  obtain ⟨τ, hτ, he⟩ := hc_fn_aut (hc_wit n w)
  exact ⟨τ, hτ, by rw [he]; exact hc_check n w hw (hc_ind_iff.mpr hI)⟩

theorem hc_class (I : Finset (Fin 14)) : IsIndep I →
    I = ∅ ∨ ∃ σ : Equiv.Perm (Fin 14), IsAut σ ∧ I.image σ ∈ canonI := by
  induction I using Finset.induction_on with
  | empty => intro _; exact Or.inl rfl
  | insert v J hv ih =>
    intro hI
    have hJ : IsIndep J := fun u hu w hw =>
      hI u (Finset.mem_insert_of_mem hu) w (Finset.mem_insert_of_mem hw)
    obtain ⟨σ, hσ, R, hR, hJR⟩ : ∃ σ : Equiv.Perm (Fin 14), IsAut σ ∧
        ∃ R, (R = ∅ ∨ R ∈ canonI) ∧ J.image σ = R := by
      rcases ih hJ with h | ⟨σ, hσ, hm⟩
      · exact ⟨1, isAut_one, ∅, Or.inl rfl, by simp [h]⟩
      · exact ⟨σ, hσ, _, Or.inr hm, rfl⟩
    have h1 : (insert v J).image σ = insert (σ v) R := by rw [Finset.image_insert, hJR]
    have h2 : σ v ∉ R := by rw [← hJR]; simpa using hv
    have h3 : IsIndep (insert (σ v) R) := by rw [← h1]; exact indep_image_aut hσ hI
    obtain ⟨τ, hτ, hm⟩ := hc_step R hR (σ v) h2 h3
    refine Or.inr ⟨τ * σ, isAut_mul hτ hσ, ?_⟩
    rw [Equiv.Perm.coe_mul, ← Finset.image_image, h1]; exact hm

/-- Every nonempty independent set is an automorphic image of a canonical one. -/
theorem indep_classification (I : Finset (Fin 14)) (hI : IsIndep I) (hne : I.Nonempty) :
    ∃ σ : Equiv.Perm (Fin 14), IsAut σ ∧ I.image σ ∈ canonI := by
  rcases hc_class I hI with h | h
  · exact absurd h hne.ne_empty
  · exact h

theorem indep_classification_card (I : Finset (Fin 14)) (hI : IsIndep I) (hne : I.Nonempty) :
    ∃ σ : Equiv.Perm (Fin 14), IsAut σ ∧ I.image σ ∈ canonI ∧ (I.image σ).card = I.card := by
  obtain ⟨σ, hσ, hm⟩ := indep_classification I hI hne
  exact ⟨σ, hσ, hm, Finset.card_image_of_injective _ σ.injective⟩

/-! ### Facts on the Heawood edge function used by the normalisation -/

theorem heawood_not_empty : ¬ HeawoodEdge (fun _ => false) := by
  rintro ⟨u, v, -, h, -⟩; exact Bool.false_ne_true h

theorem heawood_not_single (v : Fin 14) : ¬ HeawoodEdge (fun i => decide (i = v)) := by
  rw [heawoodEdge_iff_adj]
  rintro ⟨a, b, hab, ha, hb⟩
  simp only [decide_eq_true_eq] at ha hb
  subst ha; subst hb; exact adj_irrefl _ hab

theorem heawood_pair_iff (u v : Fin 14) :
    HeawoodEdge (fun i => decide (i = u) || decide (i = v)) ↔ Adj u v := by
  rw [heawoodEdge_iff_adj]
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd hab (adj_irrefl _)
    · exact hab
    · exact adj_symm hab
    · exact absurd hab (adj_irrefl _)
  · intro h; exact ⟨u, v, h, by simp, by simp⟩

theorem heawood_pair {u v : Fin 14} (h : Adj u v) :
    HeawoodEdge (fun i => decide (i = u) || decide (i = v)) := (heawood_pair_iff u v).mpr h

theorem heawood_essential (i : Fin 14) : ∃ x y : Fin 14 → Bool,
    (∀ k, k ≠ i → x k = y k) ∧ ¬ HeawoodEdge x ∧ HeawoodEdge y := by
  refine ⟨fun k => decide (k = hc_mate i), fun k => decide (k = i) || decide (k = hc_mate i),
    ?_, heawood_not_single _, heawood_pair (matching_adj.2 i).1⟩
  intro k hk; simp [hk]

/-! ## Heawood glue: official bridge, symmetry transport, budget -/

/-- `D` computes the official Heawood edge function at its last wire. -/
def Correct (D : Dag) : Prop :=
  ∀ x : Fin 14 → Bool, val D x (outW 14 D) = true ↔ HeawoodEdge x

/-- The official bridge: every `Monotone2` circuit for the Heawood edge function yields a
strict live constant-free binary DAG with at most as many gates. -/
theorem heawood_normalize (C : Circuit) (hmono : Monotone2 C)
    (hC : ∀ x : Fin 14 → Bool, C.eval (List.ofFn x) = true ↔ HeawoodEdge x) :
    ∃ D : Dag, StrictLive 14 D ∧ D.length ≤ C.size ∧ Correct D := by
  have h07 : Adj (0 : Fin 14) 7 := by decide
  obtain ⟨D, hD, hlen, hval⟩ := normalize_strictLive (n := 14) C hmono
    (by
      intro b
      cases b
      · exact ⟨_, by rw [Ne, Bool.not_eq_false]; exact (hC _).2 (heawood_pair h07)⟩
      · exact ⟨fun _ => false, fun h => heawood_not_empty ((hC _).1 h)⟩)
    (by
      intro i
      refine ⟨fun k => decide (k = i), fun h => heawood_not_single i ((hC _).1 ?_)⟩
      rw [h]; simp)
    (by
      intro i
      obtain ⟨x, y, hxy, hx, hy⟩ := heawood_essential i
      refine ⟨x, y, hxy, fun h => hx ((hC x).1 ?_)⟩
      rw [h]; exact (hC y).2 hy)
  exact ⟨D, hD, hlen, fun x => by rw [hval x]; exact hC x⟩

/-- The output of a correct DAG carries no singleton label. -/
theorem heawood_supp_out {D : Dag} (hD : Correct D) : supp 14 D (outW 14 D) = ∅ :=
  Finset.eq_empty_iff_forall_notMem.2
    (fun v hv => heawood_not_single v ((hD _).1 (mem_supp.1 hv)))

/-- Relabelling the inputs by a Heawood automorphism keeps every counted quantity. -/
theorem heawood_relabel (σ : Equiv.Perm (Fin 14)) (hσ : IsAut σ) {D : Dag}
    (h : StrictLive 14 D) (hD : Correct D) :
    StrictLive 14 (relabel σ D) ∧ Correct (relabel σ D) ∧
      (relabel σ D).length = D.length ∧
      totalSurplus 14 (relabel σ D) = totalSurplus 14 D ∧
      Bplus 14 (relabel σ D) = Bplus 14 D ∧ Bzero 14 (relabel σ D) = Bzero 14 D ∧
      eligSet 14 (relabel σ D) = (eligSet 14 D).image σ ∧
      ineligSet 14 (relabel σ D) = (ineligSet 14 D).image σ := by
  refine ⟨relabel_strictLive σ h, fun x => ?_, relabel_length σ D, relabel_totalSurplus σ D,
    relabel_Bplus σ h.1, relabel_Bzero σ h.1, relabel_eligSet σ h.1, relabel_ineligSet σ h.1⟩
  rw [relabel_out σ h.1 h.2.2 x, hD]
  exact heawoodEdge_aut σ hσ x

theorem inelig_card_add (n : ℕ) (D : Dag) : (ineligSet n D).card + (eligSet n D).card = n := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (eligSet n D))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem heawood_cover_iff_indep (D : Dag) :
    IsCover (eligSet 14 D) ↔ IsIndep (ineligSet 14 D) := by
  have h : Finset.univ \ ineligSet 14 D = eligSet 14 D := by simp [ineligSet]
  rw [indep_iff_cover_compl, h]

/-- Without loss of generality the ineligible set is one of the fourteen canonical sets. -/
theorem heawood_wlog {D : Dag} (h : StrictLive 14 D) (hD : Correct D)
    (hI : IsIndep (ineligSet 14 D)) (hne : (ineligSet 14 D).Nonempty) :
    ∃ D' : Dag, StrictLive 14 D' ∧ Correct D' ∧ D'.length = D.length ∧
      totalSurplus 14 D' = totalSurplus 14 D ∧ Bplus 14 D' = Bplus 14 D ∧
      Bzero 14 D' = Bzero 14 D ∧ (eligSet 14 D').card = (eligSet 14 D).card ∧
      ineligSet 14 D' ∈ canonI := by
  obtain ⟨σ, hσ, hmem⟩ := indep_classification _ hI hne
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := heawood_relabel σ hσ h hD
  refine ⟨relabel σ D, h1, h2, h3, h4, h5, h6, ?_, ?_⟩
  · rw [h7, Finset.card_image_of_injective _ σ.injective]
  · rw [h8]; exact hmem

/-- Fourteen live inputs: `B = s - 13`, in addition form. -/
theorem heawood_budget {D : Dag} (h : StrictLive 14 D) (hlen : D.length ≤ 26) :
    totalSurplus 14 D + 13 = D.length ∧ totalSurplus 14 D ≤ 13 := by
  have := surplus_identity h
  omega

/-- `7 ≤ p ≤ B_+ ≤ B ≤ 13` for at most 26 gates, given the pure first branches and the
vertex-cover property of the eligible set. -/
theorem heawood_p_bounds {D : Dag} (h : StrictLive 14 D) (hlen : D.length ≤ 26)
    (b : Fin 14 → ℕ) (hb : PureBranch 14 D b) (hcov : IsCover (eligSet 14 D)) :
    7 ≤ (eligSet 14 D).card ∧ (eligSet 14 D).card ≤ Bplus 14 D ∧
      Bplus 14 D ≤ totalSurplus 14 D ∧ totalSurplus 14 D ≤ 13 :=
  ⟨cover_card_ge_seven _ hcov, elig_le_Bplus h.1 b hb, Bplus_le_total 14 D,
    (heawood_budget h hlen).2⟩

/-- Under the same hypotheses some input is ineligible, and at most seven are. -/
theorem heawood_inelig_bounds {D : Dag} (h : StrictLive 14 D) (hlen : D.length ≤ 26)
    (b : Fin 14 → ℕ) (hb : PureBranch 14 D b) (hcov : IsCover (eligSet 14 D)) :
    (ineligSet 14 D).Nonempty ∧ (ineligSet 14 D).card ≤ 7 := by
  obtain ⟨h7, hp, hB, h13⟩ := heawood_p_bounds h hlen b hb hcov
  have hc := inelig_card_add 14 D
  exact ⟨Finset.card_pos.1 (by omega), by omega⟩

/-! ## Block D: semantic core, dominance, purity, consumers -/

/-- Edge function of a graph relation on an assignment. -/
def sem_Edge {n : ℕ} (G : Fin n → Fin n → Prop) (x : Fin n → Bool) : Prop :=
  ∃ u v : Fin n, G u v ∧ x u = true ∧ x v = true

/-- `D` computes the edge function of `G` at its last wire. -/
def sem_Comp (n : ℕ) (G : Fin n → Fin n → Prop) (D : Dag) : Prop :=
  ∀ x : Fin n → Bool, val D x (outW n D) = true ↔ sem_Edge G x

/-- Graph hypotheses: symmetric, irreflexive, separated neighbourhoods, and for every
vertex a neighbour different from any given vertex. -/
def sem_Gr {n : ℕ} (G : Fin n → Fin n → Prop) : Prop :=
  (∀ u v, G u v → G v u) ∧ (∀ u, ¬ G u u) ∧ (∀ v w, v ≠ w → ∃ z, G v z ∧ ¬ G w z) ∧
    (∀ u v, ∃ a, G u a ∧ a ≠ v)

/-- Reader step: the gate wire `b` reads the wire `a`. -/
def sem_step (n : ℕ) (D : Dag) (a b : ℕ) : Prop :=
  b < n + D.length ∧ n ≤ b ∧ (opA D (b - n) = a ∨ opB D (b - n) = a)

/-- The assignment with exactly `u` and `z` true. -/
def sem_two {n : ℕ} (u z : Fin n) : Fin n → Bool := fun i => decide (i = u) || decide (i = z)

/-- The assignment `x` with `v` switched on. -/
def sem_ins {n : ℕ} (v : Fin n) (x : Fin n → Bool) : Fin n → Bool := fun i => decide (i = v) || x i

/-- The indicator assignment of a finite set. -/
def sem_ind {n : ℕ} (A : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ A)

theorem sem_rtg_mono {α : Type} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (h _ _ hbc)

section SemCore

variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}

theorem sem_ins_agree (v : Fin n) (x : Fin n → Bool) : ∀ k, k ≠ v → x k = sem_ins v x k := by
  intro k hk; simp [sem_ins, hk]

theorem sem_ins_self (v : Fin n) (x : Fin n → Bool) : sem_ins v x v = true := by simp [sem_ins]

theorem sem_ins_ge (v : Fin n) (x : Fin n → Bool) : ∀ i, x i = true → sem_ins v x i = true := by
  intro i hi; simp [sem_ins, hi]

theorem sem_single_le {x : Fin n → Bool} {u : Fin n} (hu : x u = true) :
    ∀ i, single u i = true → x i = true := by
  intro i hi
  simp only [single, decide_eq_true_eq] at hi
  rw [hi]; exact hu

/-- A wire carrying `u` is true on every assignment containing `u`. -/
theorem sem_val_of_supp (hS : Strict n D) {u : Fin n} {w : ℕ} (hu : u ∈ supp n D w)
    {x : Fin n → Bool} (hx : x u = true) : val D x w = true :=
  val_mono hS (single u) x (sem_single_le hx) w (mem_supp.mp hu)

theorem sem_supp_lt {v : Fin n} {w : ℕ} (hv : v ∈ supp n D w) : w < n + D.length := by
  by_contra hc
  rw [supp_ge D w (by omega)] at hv
  exact Finset.notMem_empty v hv

theorem sem_supp_and (hS : Strict n D) {j : ℕ} (hj : j < D.length) (ht : tag D j = true) :
    supp n D (n + j) = supp n D (opA D j) ∩ supp n D (opB D j) := by
  rw [supp_gate hS j hj]; simp [ht]

theorem sem_supp_or (hS : Strict n D) {j : ℕ} (hj : j < D.length) (ht : tag D j = false) :
    supp n D (n + j) = supp n D (opA D j) ∪ supp n D (opB D j) := by
  rw [supp_gate hS j hj]; simp [ht]

theorem sem_supp_and_sub (hS : Strict n D) {j : ℕ} (hj : j < D.length) (ht : tag D j = true)
    (s : Bool) : supp n D (n + j) ⊆ supp n D (src D (j, s)) := by
  rw [sem_supp_and hS hj ht]
  cases s
  · rw [sb_src_false]; exact Finset.inter_subset_left
  · rw [sb_src_true]; exact Finset.inter_subset_right

theorem sem_src_lt (hS : Strict n D) {j : ℕ} (hj : j < D.length) (s : Bool) :
    src D (j, s) < n + j := by
  obtain ⟨ha, hb, -⟩ := hS j hj
  cases s
  · rw [sb_src_false]; exact ha
  · rw [sb_src_true]; exact hb

theorem sem_src_ne (hS : Strict n D) {j : ℕ} (hj : j < D.length) (s : Bool) :
    src D (j, s) ≠ src D (j, !s) := by
  obtain ⟨-, -, hne⟩ := hS j hj
  cases s
  · simpa [src] using hne
  · simpa [src] using hne.symm

theorem sem_step_src {j : ℕ} (hj : j < D.length) (s : Bool) :
    sem_step n D (src D (j, s)) (n + j) := by
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.add_sub_cancel_left]
  cases s
  · exact Or.inl (sb_src_false j).symm
  · exact Or.inr (sb_src_true j).symm

theorem sem_step_iff {a b : ℕ} : sem_step n D a b ↔
    ∃ j s, j < D.length ∧ b = n + j ∧ src D (j, s) = a := by
  constructor
  · rintro ⟨h1, h2, h3 | h3⟩
    · exact ⟨b - n, false, by omega, by omega, by rw [sb_src_false]; exact h3⟩
    · exact ⟨b - n, true, by omega, by omega, by rw [sb_src_true]; exact h3⟩
  · rintro ⟨j, s, hj, rfl, rfl⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.add_sub_cancel_left]
    cases s
    · exact Or.inl (sb_src_false j).symm
    · exact Or.inr (sb_src_true j).symm

theorem sem_step_lt (hS : Strict n D) {a b : ℕ} (h : sem_step n D a b) : a < b := by
  obtain ⟨h1, h2, h3⟩ := h
  have := hS (b - n) (by omega)
  omega

theorem sem_step_reader {a c : ℕ} (h : sem_step n D a c) : c - n ∈ readers D a := by
  unfold readers
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by have := h.1; have := h.2.1; omega, h.2.2⟩

theorem sem_step_fanout {a c : ℕ} (h : sem_step n D a c) : 1 ≤ fanout D a :=
  Finset.card_pos.mpr ⟨_, sem_step_reader h⟩

theorem sem_step_unique {a c c' : ℕ} (h1 : sem_step n D a c) (h2 : sem_step n D a c')
    (hf : fanout D a = 1) : c = c' := by
  have m1 := sem_step_reader h1
  have m2 := sem_step_reader h2
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (show (readers D a).card = 1 from hf)
  rw [hr, Finset.mem_singleton] at m1 m2
  have := h1.2.1
  have := h2.2.1
  omega

/-! ### Changed-value paths and dominance -/

/-- If two assignments differ only at `v` and change the wire `w`, a reader path of changed
wires leads from the input `v` to `w`. -/
theorem sem_changed_path (hS : Strict n D) (x y : Fin n → Bool) (v : Fin n)
    (hxy : ∀ k, k ≠ v → x k = y k) (w : ℕ) (hw : val D x w ≠ val D y w) :
    Relation.ReflTransGen (fun a b => sem_step n D a b ∧ val D x b ≠ val D y b) v.val w := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases hn : w < n
    · rw [val_input D x w hn, val_input D y w hn] at hw
      have hwv : (⟨w, hn⟩ : Fin n) = v := by
        by_contra hc; exact hw (hxy _ hc)
      rw [← hwv]
    · by_cases hlt : w < n + D.length
      · obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
        have hj : j < D.length := by omega
        obtain ⟨ha, hb, -⟩ := hS j hj
        have hg := hw
        rw [val_gate hS x j hj, val_gate hS y j hj] at hg
        by_cases h1 : val D x (opA D j) = val D y (opA D j)
        · have h2 : val D x (opB D j) ≠ val D y (opB D j) := by
            intro h2; apply hg; rw [h1, h2]
          exact Relation.ReflTransGen.tail (ih _ hb h2)
            ⟨⟨hlt, by omega, Or.inr (by rw [Nat.add_sub_cancel_left])⟩, hw⟩
        · exact Relation.ReflTransGen.tail (ih _ ha h1)
            ⟨⟨hlt, by omega, Or.inl (by rw [Nat.add_sub_cancel_left])⟩, hw⟩
      · exfalso; apply hw; rw [val_ge D x w (by omega), val_ge D y w (by omega)]

/-- `b` dominates the wire `v`: it is `v` itself or lies on every reader path from `v` to
the output. -/
def sem_Dom (n : ℕ) (D : Dag) (b v : ℕ) : Prop :=
  b = v ∨ ¬ Relation.ReflTransGen (fun a c => sem_step n D a c ∧ c ≠ b) v (outW n D)

/-- Assignments differing only at `v` and agreeing at a dominating wire agree at the output. -/
theorem sem_dom_eq (hS : Strict n D) (x y : Fin n → Bool) (v : Fin n)
    (hxy : ∀ k, k ≠ v → x k = y k) (b : ℕ) (hdom : sem_Dom n D b v.val)
    (hb : val D x b = val D y b) : val D x (outW n D) = val D y (outW n D) := by
  by_contra hne
  rcases hdom with rfl | hdom
  · rw [val_input D x _ v.isLt, val_input D y _ v.isLt] at hb
    have hxy2 : x = y := by
      funext k
      by_cases hk : k = v
      · rw [hk]; exact hb
      · exact hxy k hk
    exact hne (by rw [hxy2])
  · exact hdom (sem_rtg_mono
      (fun a c h => ⟨h.1, fun hc => h.2 (by rw [hc]; exact hb)⟩)
      (sem_changed_path hS x y v hxy _ hne))

/-- Reader paths through wires with exactly one reader. -/
def sem_Chain (n : ℕ) (D : Dag) (a b : ℕ) : Prop :=
  Relation.ReflTransGen (fun a c => sem_step n D a c ∧ fanout D a = 1) a b

/-- The end of a single-reader chain dominates its start. -/
theorem sem_chain_dom (hS : Strict n D) {v b : ℕ} (h : sem_Chain n D v b) :
    sem_Dom n D b v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | @head a c hstep _ ih =>
    by_cases hba : b = a
    · exact Or.inl hba
    · right
      intro hp
      rcases Relation.ReflTransGen.cases_head hp with heq | ⟨c', hs, hrest⟩
      · have h0 := fanout_eq_zero_of_ge hS a (by rw [heq]; unfold outW; omega)
        have h1 := hstep.2
        omega
      · have hcc : c = c' := sem_step_unique hstep.1 hs.1 hstep.2
        subst hcc
        rcases ih with rfl | ih
        · exact hs.2 rfl
        · exact ih hrest

/-- A carrier of `v` all of whose earlier carriers have at most one reader is reached from
the input `v` through single-reader carriers. -/
theorem sem_carrier_chain (hS : Strict n D) (v : Fin n) : ∀ w, v ∈ supp n D w →
    (∀ u, u < w → v ∈ supp n D u → fanout D u ≤ 1) → sem_Chain n D v.val w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hv hlow
    by_cases hn : w < n
    · have hs : supp n D w = {⟨w, hn⟩} := supp_input D ⟨w, hn⟩
      rw [hs, Finset.mem_singleton] at hv
      rw [hv]; exact Relation.ReflTransGen.refl
    · have hlt := sem_supp_lt hv
      obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
      have hj : j < D.length := by omega
      have key : ∀ s : Bool, v ∈ supp n D (src D (j, s)) → sem_Chain n D v.val (n + j) := by
        intro s hva
        have hstep : sem_step n D (src D (j, s)) (n + j) := sem_step_src hj s
        have hlt' := sem_src_lt hS hj s
        have h1 := sem_step_fanout hstep
        have h2 := hlow _ hlt' hva
        exact Relation.ReflTransGen.tail (ih _ hlt' hva (fun u hu => hlow u (by omega)))
          ⟨hstep, by omega⟩
      rw [supp_gate hS j hj] at hv
      split_ifs at hv with ht
      · exact key false (by rw [sb_src_false]; exact (Finset.mem_inter.mp hv).1)
      · rcases Finset.mem_union.mp hv with h1 | h1
        · exact key false (by rw [sb_src_false]; exact h1)
        · exact key true (by rw [sb_src_true]; exact h1)

theorem sem_single_no_edge (hG : sem_Gr G) (v : Fin n) : ¬ sem_Edge G (single v) := by
  rintro ⟨a, c, hac, ha, hc⟩
  simp only [single, decide_eq_true_eq] at ha hc
  rw [ha, hc] at hac
  exact hG.2.1 _ hac

theorem sem_two_edge {u v : Fin n} (huv : G u v) : sem_Edge G (sem_two u v) :=
  ⟨u, v, huv, by simp [sem_two], by simp [sem_two]⟩

/-- The output of a circuit for an edge function carries no singleton label. -/
theorem sem_supp_out (hG : sem_Gr G) (hC : sem_Comp n G D) : supp n D (outW n D) = ∅ :=
  Finset.eq_empty_iff_forall_notMem.2
    (fun v hv => sem_single_no_edge hG v ((hC _).1 (mem_supp.1 hv)))

/-- Dominator purity: a wire dominating the input `v` carries no other singleton label. -/
theorem sem_dom_pure (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D) (v : Fin n)
    (b : ℕ) (hdom : sem_Dom n D b v.val) : supp n D b ⊆ {v} := by
  intro u hu
  rw [Finset.mem_singleton]
  by_contra huv
  obtain ⟨hsym, hirr, hsep, -⟩ := hG
  obtain ⟨z, hvz, huz⟩ := hsep v u (Ne.symm huv)
  have hxb : val D (sem_two u z) b = true := sem_val_of_supp hS hu (by simp [sem_two])
  have hyb : val D (sem_ins v (sem_two u z)) b = true :=
    sem_val_of_supp hS hu (by simp [sem_ins, sem_two])
  have hout := sem_dom_eq hS _ _ v (sem_ins_agree v (sem_two u z)) b hdom (by rw [hxb, hyb])
  have h1 : ¬ sem_Edge G (sem_two u z) := by
    rintro ⟨a, c, hac, ha, hc⟩
    simp only [sem_two, Bool.or_eq_true, decide_eq_true_eq] at ha hc
    rcases ha with ha | ha <;> rcases hc with hc | hc <;> rw [ha, hc] at hac
    · exact hirr _ hac
    · exact huz hac
    · exact huz (hsym _ _ hac)
    · exact hirr _ hac
  have h2 : sem_Edge G (sem_ins v (sem_two u z)) :=
    ⟨v, z, hvz, sem_ins_self v _, by simp [sem_ins, sem_two]⟩
  have h3 := (hC _).mpr h2
  rw [← hout] at h3
  exact h1 ((hC _).mp h3)

/-- The first branching carrier of an eligible label: pure, and reached from the input
through single-reader wires. -/
theorem sem_first_branch (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D) (v : Fin n)
    (hv : v ∈ eligSet n D) :
    ∃ b, 2 ≤ fanout D b ∧ supp n D b = {v} ∧ sem_Chain n D v.val b := by
  classical
  have hex : ∃ w, 2 ≤ fanout D w ∧ v ∈ supp n D w := mem_eligSet.mp hv
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hch : sem_Chain n D v.val (Nat.find hex) :=
    sem_carrier_chain hS v _ h2 (fun u hu huv => by
      have := Nat.find_min hex hu
      by_contra hc
      exact this ⟨by omega, huv⟩)
  exact ⟨Nat.find hex, h1, Finset.Subset.antisymm
    (sem_dom_pure hG hS hC v _ (sem_chain_dom hS hch)) (Finset.singleton_subset_iff.mpr h2), hch⟩

/-- A choice of first branches: pure, branching, and on the single-reader chain. -/
def sem_FirstBranch (n : ℕ) (D : Dag) (b : Fin n → ℕ) : Prop :=
  ∀ v ∈ eligSet n D, 2 ≤ fanout D (b v) ∧ supp n D (b v) = {v} ∧ sem_Chain n D v.val (b v)

theorem sem_exists_firstBranch (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D) :
    ∃ b : Fin n → ℕ, sem_FirstBranch n D b := by
  classical
  have h : ∀ v : Fin n, ∃ b, v ∈ eligSet n D →
      2 ≤ fanout D b ∧ supp n D b = {v} ∧ sem_Chain n D v.val b := by
    intro v
    by_cases hv : v ∈ eligSet n D
    · obtain ⟨b, hb⟩ := sem_first_branch hG hS hC v hv
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose b hb using h
  exact ⟨b, fun v hv => hb v hv⟩

theorem sem_firstBranch_pure {b : Fin n → ℕ} (hb : sem_FirstBranch n D b) : PureBranch n D b :=
  fun v hv => ⟨(hb v hv).1, (hb v hv).2.1⟩

theorem sem_exists_pureBranch (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D) :
    ∃ b : Fin n → ℕ, PureBranch n D b := by
  obtain ⟨b, hb⟩ := sem_exists_firstBranch hG hS hC
  exact ⟨b, sem_firstBranch_pure hb⟩

/-! ### Ineligible labels -/

theorem sem_mem_inelig {v : Fin n} : v ∈ ineligSet n D ↔ v ∉ eligSet n D := by
  simp [ineligSet]

/-- Every carrier of an ineligible label is reached through single-reader wires. -/
theorem sem_inelig_chain (hS : Strict n D) {v : Fin n} (hv : v ∈ ineligSet n D) {w : ℕ}
    (hw : v ∈ supp n D w) : sem_Chain n D v.val w :=
  sem_carrier_chain hS v w hw (fun u _ hu => mem_ineligSet.mp hv u hu)

/-- Every carrier of an ineligible label is pure. -/
theorem sem_inelig_pure (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D) {v : Fin n}
    (hv : v ∈ ineligSet n D) {w : ℕ} (hw : v ∈ supp n D w) : supp n D w = {v} :=
  Finset.Subset.antisymm (sem_dom_pure hG hS hC v w (sem_chain_dom hS (sem_inelig_chain hS hv hw)))
    (Finset.singleton_subset_iff.mpr hw)

theorem sem_mem_carrier1 {v : Fin n} {w : ℕ} : w ∈ carrierT n D {v} ↔ v ∈ supp n D w := by
  simp only [carrierT, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, u, hu⟩
    rw [Finset.mem_inter, Finset.mem_singleton] at hu
    exact hu.2 ▸ hu.1
  · intro h
    exact ⟨sem_supp_lt h, v, Finset.mem_inter.mpr ⟨h, Finset.mem_singleton_self v⟩⟩

theorem sem_mem_exit1 {v : Fin n} {e : ℕ × Bool} : e ∈ exitArcs n D (carrierT n D {v}) ↔
    e.1 < D.length ∧ v ∈ supp n D (src D e) ∧ v ∉ supp n D (n + e.1) := by
  simp only [exitArcs, arcs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, and_true, sem_mem_carrier1]

theorem sem_inelig_surplus {v : Fin n} (hv : v ∈ ineligSet n D) :
    surplusOn D (carrierT n D {v}) = 0 := by
  unfold surplusOn
  refine Finset.sum_eq_zero (fun w hw => ?_)
  have := mem_ineligSet.mp hv w (sem_mem_carrier1.mp hw)
  omega

/-! ### Joint meeting of an edge -/

/-- Every edge `uv` has an AND gate true on `{u, v}`, carrying neither endpoint, whose two
operands carry `u` without `v` and `v` without `u`. -/
theorem sem_joint_meeting (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D)
    {u v : Fin n} (huv : G u v) :
    ∃ j, j < D.length ∧ tag D j = true ∧ val D (sem_two u v) (n + j) = true ∧
      u ∉ supp n D (n + j) ∧ v ∉ supp n D (n + j) ∧
      ∃ s : Bool, u ∈ supp n D (src D (j, s)) ∧ v ∉ supp n D (src D (j, s)) ∧
        v ∈ supp n D (src D (j, !s)) ∧ u ∉ supp n D (src D (j, !s)) := by
  classical
  have hex : ∃ w, val D (sem_two u v) w = true ∧ u ∉ supp n D w ∧ v ∉ supp n D w :=
    ⟨outW n D, (hC _).2 (sem_two_edge huv), by rw [sem_supp_out hG hC]; simp,
      by rw [sem_supp_out hG hC]; simp⟩
  obtain ⟨hw1, hw2, hw3⟩ := Nat.find_spec hex
  have hmin : ∀ a, a < Nat.find hex → val D (sem_two u v) a = true →
      u ∈ supp n D a ∨ v ∈ supp n D a := by
    intro a ha hva
    by_contra hc
    rw [not_or] at hc
    exact Nat.find_min hex ha ⟨hva, hc.1, hc.2⟩
  generalize Nat.find hex = w at hw1 hw2 hw3 hmin
  have hlt : w < n + D.length := by
    by_contra hc
    rw [val_ge D _ w (by omega)] at hw1
    exact Bool.false_ne_true hw1
  have hn : n ≤ w := by
    by_contra hc
    have hc' : w < n := by omega
    rw [val_input D _ w hc'] at hw1
    have hs : supp n D w = {⟨w, hc'⟩} := supp_input D ⟨w, hc'⟩
    rw [hs, Finset.mem_singleton] at hw2 hw3
    simp only [sem_two, Bool.or_eq_true, decide_eq_true_eq] at hw1
    rcases hw1 with h | h
    · exact hw2 h.symm
    · exact hw3 h.symm
  obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
  have hj : j < D.length := by omega
  obtain ⟨ha, hb, -⟩ := hS j hj
  have hval := hw1
  rw [val_gate hS _ j hj] at hw1
  rw [supp_gate hS j hj] at hw2 hw3
  cases ht : tag D j
  · exfalso
    rw [ht] at hw1 hw2 hw3
    simp only [gop_false, Bool.or_eq_true] at hw1
    simp only [Bool.false_eq_true, ite_false, Finset.mem_union, not_or] at hw2 hw3
    rcases hw1 with h | h
    · rcases hmin _ ha h with h' | h'
      · exact hw2.1 h'
      · exact hw3.1 h'
    · rcases hmin _ hb h with h' | h'
      · exact hw2.2 h'
      · exact hw3.2 h'
  · rw [ht] at hw1 hw2 hw3
    simp only [gop_true, Bool.and_eq_true] at hw1
    simp only [ite_true, Finset.mem_inter, not_and] at hw2 hw3
    have hsupp : u ∉ supp n D (n + j) ∧ v ∉ supp n D (n + j) := by
      rw [sem_supp_and hS hj ht]
      simp only [Finset.mem_inter, not_and]
      exact ⟨hw2, hw3⟩
    refine ⟨j, hj, ht, hval, hsupp.1, hsupp.2, ?_⟩
    rcases hmin _ ha hw1.1 with hA | hA
    · have hB : u ∉ supp n D (opB D j) := hw2 hA
      have hBv : v ∈ supp n D (opB D j) := (hmin _ hb hw1.2).resolve_left hB
      exact ⟨false, by simpa [src] using hA, by simpa [src] using fun h => hw3 h hBv,
        by simpa [src] using hBv, by simpa [src] using hB⟩
    · have hB : v ∉ supp n D (opB D j) := hw3 hA
      have hBu : u ∈ supp n D (opB D j) := (hmin _ hb hw1.2).resolve_right hB
      exact ⟨true, by simpa [src] using hBu, by simpa [src] using hB,
        by simpa [src] using hA, by simpa [src] using fun h => hw2 h hBu⟩

/-! ### The unique consumer of an ineligible label -/

/-- An ineligible label has one consuming position: an AND gate with empty support, a pure
operand on the label side, and every neighbour carried by the opposite operand. Its carrier
has no internal merge. -/
theorem sem_inelig_consumer (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D)
    {v : Fin n} (hv : v ∈ ineligSet n D) :
    ∃ e : ℕ × Bool, e.1 < D.length ∧ tag D e.1 = true ∧ supp n D (src D e) = {v} ∧
      supp n D (n + e.1) = ∅ ∧ (∀ a, G v a → a ∈ supp n D (src D (e.1, !e.2))) ∧
      exitArcs n D (carrierT n D {v}) = {e} ∧ merges n D (carrierT n D {v}) = ∅ := by
  have hS := h.1
  have hfl := carrier_flow_union h {v} (by rw [sem_supp_out hG hC]; simp)
  rw [sem_inelig_surplus hv, Finset.card_singleton] at hfl
  have hmeet : ∀ a, G v a → ∃ j s, j < D.length ∧ tag D j = true ∧
      (j, s) ∈ exitArcs n D (carrierT n D {v}) ∧ a ∈ supp n D (src D (j, !s)) := by
    intro a hva
    obtain ⟨j, hj, ht, -, hju, -, s, h1, -, h3, -⟩ := sem_joint_meeting hG hS hC hva
    exact ⟨j, s, hj, ht, sem_mem_exit1.mpr ⟨hj, h1, hju⟩, h3⟩
  obtain ⟨a0, ha0, -⟩ := hG.2.2.2 v v
  obtain ⟨j0, s0, hj0, ht0, hm0, -⟩ := hmeet a0 ha0
  have hcard : (exitArcs n D (carrierT n D {v})).card = 1 := by
    have := Finset.card_pos.mpr ⟨_, hm0⟩
    omega
  have hmer : merges n D (carrierT n D {v}) = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  rw [he, Finset.mem_singleton] at hm0
  subst hm0
  have hsrc : supp n D (src D (j0, s0)) = {v} :=
    sem_inelig_pure hG hS hC hv
      (sem_mem_exit1.mp (by rw [he]; exact Finset.mem_singleton_self _)).2.1
  have hnot : v ∉ supp n D (n + j0) :=
    (sem_mem_exit1.mp (by rw [he]; exact Finset.mem_singleton_self _)).2.2
  refine ⟨(j0, s0), hj0, ht0, hsrc, ?_, ?_, he, hmer⟩
  · refine Finset.eq_empty_of_forall_notMem (fun x hx => ?_)
    have hx2 := sem_supp_and_sub hS hj0 ht0 s0 hx
    rw [hsrc, Finset.mem_singleton] at hx2
    exact hnot (hx2 ▸ hx)
  · intro a hva
    obtain ⟨j, s, -, -, hm, ha⟩ := hmeet a hva
    rw [he, Finset.mem_singleton] at hm
    rw [Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ha

/-- Every gate carrying an ineligible label is an OR. -/
theorem sem_inelig_or (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D) {v : Fin n}
    (hv : v ∈ ineligSet n D) {j : ℕ} (hj : j < D.length) (hc : v ∈ supp n D (n + j)) :
    tag D j = false := by
  obtain ⟨e, -, -, -, -, -, -, hmer⟩ := sem_inelig_consumer hG h hC hv
  by_contra ht
  rw [Bool.not_eq_false] at ht
  have hc2 := hc
  rw [sem_supp_and h.1 hj ht, Finset.mem_inter] at hc2
  have : j ∈ merges n D (carrierT n D {v}) := by
    rw [merges, Finset.mem_filter, Finset.mem_range]
    exact ⟨hj, sem_mem_carrier1.mpr hc, sem_mem_carrier1.mpr hc2.1, sem_mem_carrier1.mpr hc2.2⟩
  rw [hmer] at this
  exact Finset.notMem_empty _ this

/-- The eligible labels form a vertex cover. -/
theorem sem_elig_cover (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D)
    {u v : Fin n} (huv : G u v) : u ∈ eligSet n D ∨ v ∈ eligSet n D := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨eu, -, -, -, -, hnu, hxu, -⟩ := sem_inelig_consumer hG h hC (sem_mem_inelig.mpr hc.1)
  obtain ⟨ev, -, -, hsv, -, -, hxv, -⟩ := sem_inelig_consumer hG h hC (sem_mem_inelig.mpr hc.2)
  obtain ⟨j, hj, -, -, hju, hjv, s, h1, -, h3, -⟩ := sem_joint_meeting hG h.1 hC huv
  have m1 : (j, s) ∈ exitArcs n D (carrierT n D {u}) := sem_mem_exit1.mpr ⟨hj, h1, hju⟩
  have m2 : (j, !s) ∈ exitArcs n D (carrierT n D {v}) := sem_mem_exit1.mpr ⟨hj, h3, hjv⟩
  rw [hxu, Finset.mem_singleton] at m1
  rw [hxv, Finset.mem_singleton] at m2
  subst m1
  subst m2
  obtain ⟨a, hua, hav⟩ := hG.2.2.2 u v
  have h5 : a ∈ supp n D (src D (j, !s)) := hnu a hua
  rw [hsv, Finset.mem_singleton] at h5
  exact hav h5

/-! ### Exposure and first productions of projected masks -/

theorem sem_ind_no_edge {A : Finset (Fin n)} (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ G a b) :
    ¬ sem_Edge G (sem_ind A) := by
  rintro ⟨a, c, hac, ha, hc⟩
  simp only [sem_ind, decide_eq_true_eq] at ha hc
  exact hA a ha c hc hac

/-- Exposure: for an independent set `A` and a label `x` with a neighbour in `A`, some AND
position consuming `x` has an operand whose whole singleton support misses `A`. -/
theorem sem_exposure (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D)
    (A : Finset (Fin n)) (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ G a b) (x : Fin n)
    (hnb : ∃ a ∈ A, G x a) :
    ∃ j s, j < D.length ∧ tag D j = true ∧ x ∈ supp n D (src D (j, s)) ∧
      x ∉ supp n D (n + j) ∧ Disjoint (supp n D (src D (j, s))) A := by
  by_contra hcon
  have hmask : ∀ j s, j < D.length → tag D j = true → x ∈ supp n D (src D (j, s)) →
      x ∉ supp n D (n + j) → val D (sem_ind A) (src D (j, s)) = true ∧
        val D (sem_ins x (sem_ind A)) (src D (j, s)) = true := by
    intro j s hj ht h1 h2
    have hnd : ¬ Disjoint (supp n D (src D (j, s))) A :=
      fun hd => hcon ⟨j, s, hj, ht, h1, h2, hd⟩
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨a, ha1, ha2⟩ := hnd
    exact ⟨sem_val_of_supp hS ha1 (by simp [sem_ind, ha2]),
      sem_val_of_supp hS ha1 (by simp [sem_ins, sem_ind, ha2])⟩
  have key : ∀ w, x ∉ supp n D w → val D (sem_ind A) w = val D (sem_ins x (sem_ind A)) w := by
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hw
      by_cases hn : w < n
      · rw [val_input D _ w hn, val_input D _ w hn]
        have hs : supp n D w = {⟨w, hn⟩} := supp_input D ⟨w, hn⟩
        rw [hs, Finset.mem_singleton] at hw
        exact sem_ins_agree x _ _ (fun hc => hw hc.symm)
      · by_cases hlt : w < n + D.length
        · obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
          have hj : j < D.length := by omega
          obtain ⟨ha, hb, -⟩ := hS j hj
          rw [val_gate hS _ j hj, val_gate hS _ j hj]
          cases ht : tag D j
          · rw [sem_supp_or hS hj ht, Finset.mem_union, not_or] at hw
            rw [ih _ ha hw.1, ih _ hb hw.2]
          · have hw2 := hw
            rw [sem_supp_and hS hj ht, Finset.mem_inter, not_and] at hw2
            by_cases hxa : x ∈ supp n D (opA D j)
            · have h1 := hmask j false hj ht (by rw [sb_src_false]; exact hxa) hw
              rw [sb_src_false] at h1
              rw [ih _ hb (hw2 hxa), h1.1, h1.2]
            · by_cases hxb : x ∈ supp n D (opB D j)
              · have h1 := hmask j true hj ht (by rw [sb_src_true]; exact hxb) hw
                rw [sb_src_true] at h1
                rw [ih _ ha hxa, h1.1, h1.2]
              · rw [ih _ ha hxa, ih _ hb hxb]
        · rw [val_ge D _ w (by omega), val_ge D _ w (by omega)]
  have hout := key (outW n D) (by rw [sem_supp_out hG hC]; exact Finset.notMem_empty x)
  obtain ⟨a, ha, hxa⟩ := hnb
  have h2 : sem_Edge G (sem_ins x (sem_ind A)) :=
    ⟨x, a, hxa, sem_ins_self x _, by simp [sem_ins, sem_ind, ha]⟩
  have h3 := (hC _).mpr h2
  rw [← hout] at h3
  exact sem_ind_no_edge hA ((hC _).mp h3)

/-- First production of a projected mask `M` with at least two labels: it happens at a
gate that is an internal merge of the union carrier of `T`. An AND has two strictly
larger parent masks; an OR has two nonempty strictly smaller parent masks with union `M`. -/
theorem sem_first_mask (hS : Strict n D) (T M : Finset (Fin n)) (hM : 2 ≤ M.card) (w : ℕ)
    (hw : supp n D w ∩ T = M) :
    ∃ j, j < D.length ∧ n + j ≤ w ∧ supp n D (n + j) ∩ T = M ∧
      j ∈ merges n D (carrierT n D T) ∧ (∀ u, u < n + j → supp n D u ∩ T ≠ M) ∧
      ((tag D j = true ∧ M ⊂ supp n D (opA D j) ∩ T ∧ M ⊂ supp n D (opB D j) ∩ T) ∨
        (tag D j = false ∧ supp n D (opA D j) ∩ T ⊂ M ∧ supp n D (opB D j) ∩ T ⊂ M ∧
          (supp n D (opA D j) ∩ T) ∪ (supp n D (opB D j) ∩ T) = M ∧
          (supp n D (opA D j) ∩ T).Nonempty ∧ (supp n D (opB D j) ∩ T).Nonempty)) := by
  classical
  have hex : ∃ u, supp n D u ∩ T = M := ⟨w, hw⟩
  have hle : Nat.find hex ≤ w := Nat.find_min' hex hw
  have hmin : ∀ u, u < Nat.find hex → supp n D u ∩ T ≠ M := fun u hu => Nat.find_min hex hu
  have hspec := Nat.find_spec hex
  generalize Nat.find hex = f at hle hmin hspec
  have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
  have hmem : ∀ {u : ℕ}, (supp n D u ∩ T).Nonempty → u ∈ carrierT n D T := by
    intro u hu
    obtain ⟨v, hv⟩ := hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (sem_supp_lt (Finset.mem_inter.mp hv).1), v, hv⟩
  have hflt : f < n + D.length := by
    obtain ⟨v, hv⟩ := hMne
    rw [← hspec] at hv
    exact sem_supp_lt (Finset.mem_inter.mp hv).1
  have hfn : n ≤ f := by
    by_contra hc
    have hc' : f < n := by omega
    have hs : supp n D f = {⟨f, hc'⟩} := supp_input D ⟨f, hc'⟩
    have h1 : M.card ≤ 1 := by
      rw [← hspec, hs]
      exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
    omega
  obtain ⟨j, rfl⟩ : ∃ j, f = n + j := ⟨f - n, by omega⟩
  have hj : j < D.length := by omega
  obtain ⟨ha, hb, -⟩ := hS j hj
  have hna := hmin _ ha
  have hnb := hmin _ hb
  refine ⟨j, hj, hle, hspec, ?_, hmin, ?_⟩
  · have hAB : (supp n D (opA D j) ∩ T).Nonempty ∧ (supp n D (opB D j) ∩ T).Nonempty := by
      cases ht : tag D j
      · rw [sem_supp_or hS hj ht, Finset.union_inter_distrib_right] at hspec
        constructor
        · rw [Finset.nonempty_iff_ne_empty]
          intro he
          rw [he, Finset.empty_union] at hspec
          exact hnb hspec
        · rw [Finset.nonempty_iff_ne_empty]
          intro he
          rw [he, Finset.union_empty] at hspec
          exact hna hspec
      · rw [sem_supp_and hS hj ht] at hspec
        obtain ⟨v, hv⟩ := hMne
        rw [← hspec] at hv
        simp only [Finset.mem_inter] at hv
        exact ⟨⟨v, Finset.mem_inter.mpr ⟨hv.1.1, hv.2⟩⟩, ⟨v, Finset.mem_inter.mpr ⟨hv.1.2, hv.2⟩⟩⟩
    rw [merges, Finset.mem_filter, Finset.mem_range]
    exact ⟨hj, hmem (by rw [hspec]; exact hMne), hmem hAB.1, hmem hAB.2⟩
  · cases ht : tag D j
    · right
      rw [sem_supp_or hS hj ht, Finset.union_inter_distrib_right] at hspec
      have hsa : supp n D (opA D j) ∩ T ⊆ M := by rw [← hspec]; exact Finset.subset_union_left
      have hsb : supp n D (opB D j) ∩ T ⊆ M := by rw [← hspec]; exact Finset.subset_union_right
      refine ⟨rfl, Finset.ssubset_iff_subset_ne.mpr ⟨hsa, hna⟩,
        Finset.ssubset_iff_subset_ne.mpr ⟨hsb, hnb⟩, hspec, ?_, ?_⟩
      · rw [Finset.nonempty_iff_ne_empty]
        intro he
        rw [he, Finset.empty_union] at hspec
        exact hnb hspec
      · rw [Finset.nonempty_iff_ne_empty]
        intro he
        rw [he, Finset.union_empty] at hspec
        exact hna hspec
    · left
      rw [sem_supp_and hS hj ht] at hspec
      have hsa : M ⊆ supp n D (opA D j) ∩ T := by
        rw [← hspec]
        intro v hv
        simp only [Finset.mem_inter] at hv ⊢
        exact ⟨hv.1.1, hv.2⟩
      have hsb : M ⊆ supp n D (opB D j) ∩ T := by
        rw [← hspec]
        intro v hv
        simp only [Finset.mem_inter] at hv ⊢
        exact ⟨hv.1.2, hv.2⟩
      exact ⟨rfl, Finset.ssubset_iff_subset_ne.mpr ⟨hsa, Ne.symm hna⟩,
        Finset.ssubset_iff_subset_ne.mpr ⟨hsb, Ne.symm hnb⟩⟩

end SemCore

/-! ### Heawood forms: the two hypotheses of Layer 1 -/

theorem sem_hw_second : ∀ u v : Fin 14, ∃ a, hc_adjB u a = true ∧ a ≠ v := by decide +kernel

theorem sem_heawood_gr : sem_Gr (fun u v : Fin 14 => Adj u v) :=
  ⟨fun _ _ => adj_symm, adj_irrefl, nbr_diff_exists, fun u v => by
    obtain ⟨a, h1, h2⟩ := sem_hw_second u v
    exact ⟨a, (hc_adjB_iff u a).mp h1, h2⟩⟩

theorem sem_heawood_comp {D : Dag} (hD : Correct D) : sem_Comp 14 (fun u v : Fin 14 => Adj u v) D :=
  fun x => (hD x).trans (heawoodEdge_iff_adj x)

/-- Every correct Heawood DAG has a pure first-branch choice. -/
theorem exists_pureBranch {D : Dag} (h : StrictLive 14 D) (hD : Correct D) :
    ∃ b : Fin 14 → ℕ, PureBranch 14 D b :=
  sem_exists_pureBranch sem_heawood_gr h.1 (sem_heawood_comp hD)

/-- The eligible labels of a correct Heawood DAG form a vertex cover. -/
theorem elig_isCover {D : Dag} (h : StrictLive 14 D) (hD : Correct D) :
    IsCover (eligSet 14 D) :=
  fun _ _ huv => sem_elig_cover sem_heawood_gr h (sem_heawood_comp hD) huv

/-- From an official circuit of size at most 26 to a canonical strict live DAG. -/
theorem heawood_wlog_canon (C : Circuit) (hmono : Monotone2 C)
    (hC : ∀ x : Fin 14 → Bool, C.eval (List.ofFn x) = true ↔ HeawoodEdge x)
    (hsize : C.size ≤ 26) :
    ∃ D : Dag, StrictLive 14 D ∧ Correct D ∧ D.length ≤ 26 ∧
      totalSurplus 14 D + 13 = D.length ∧ totalSurplus 14 D ≤ 13 ∧
      7 ≤ (eligSet 14 D).card ∧ (eligSet 14 D).card ≤ Bplus 14 D ∧
      Bplus 14 D ≤ totalSurplus 14 D ∧ ineligSet 14 D ∈ canonI := by
  obtain ⟨D0, h0, hlen0, hD0⟩ := heawood_normalize C hmono hC
  have hlen : D0.length ≤ 26 := by omega
  obtain ⟨b, hb⟩ := exists_pureBranch h0 hD0
  have hcov := elig_isCover h0 hD0
  obtain ⟨hne, -⟩ := heawood_inelig_bounds h0 hlen b hb hcov
  obtain ⟨D, h1, h2, h3, h4, h5, -, h7, h8⟩ :=
    heawood_wlog h0 hD0 ((heawood_cover_iff_indep D0).mp hcov) hne
  have hlen' : D.length ≤ 26 := by omega
  obtain ⟨b', hb'⟩ := exists_pureBranch h1 h2
  obtain ⟨p1, p2, p3, p4⟩ := heawood_p_bounds h1 hlen' b' hb' (elig_isCover h1 h2)
  exact ⟨D, h1, h2, hlen', (heawood_budget h1 hlen').1, p4, p1, p2, p3, h8⟩

/-! ### Signed consumption codes, cover-freeness, private positions -/

/-- The consumption code of `x`: the operand positions carrying `x` at gates that do not. -/
def sem_W (n : ℕ) (D : Dag) (x : Fin n) : Finset (ℕ × Bool) := exitArcs n D (carrierT n D {x})

/-- The opposite operand position at the same gate. -/
def sem_bar (e : ℕ × Bool) : ℕ × Bool := (e.1, !e.2)

section SemCodes

variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}

theorem sem_mem_W {x : Fin n} {e : ℕ × Bool} : e ∈ sem_W n D x ↔
    e.1 < D.length ∧ x ∈ supp n D (src D e) ∧ x ∉ supp n D (n + e.1) := sem_mem_exit1

theorem sem_bar_bar (e : ℕ × Bool) : sem_bar (sem_bar e) = e := by simp [sem_bar]

theorem sem_bar_ne (e : ℕ × Bool) : sem_bar e ≠ e := by
  intro h
  have h2 := congrArg Prod.snd h
  simp [sem_bar] at h2

theorem sem_same_gate {e f : ℕ × Bool} (h : e.1 = f.1) : f = e ∨ f = sem_bar e := by
  obtain ⟨j, s⟩ := e
  obtain ⟨k, t⟩ := f
  simp only at h
  subst h
  cases s <;> cases t <;> simp [sem_bar]

/-- A consuming gate is an AND. -/
theorem sem_W_and (hS : Strict n D) {x : Fin n} {e : ℕ × Bool} (he : e ∈ sem_W n D x) :
    tag D e.1 = true := by
  obtain ⟨hj, h1, h2⟩ := sem_mem_W.mp he
  by_contra ht
  rw [Bool.not_eq_true] at ht
  apply h2
  rw [sem_supp_or hS hj ht, Finset.mem_union]
  obtain ⟨j, s⟩ := e
  cases s
  · left; simpa [src] using h1
  · right; simpa [src] using h1

/-- Single-label flow: `|W_x| + M_x = 1 + B_x`. -/
theorem sem_flow1 (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D) (x : Fin n) :
    (sem_W n D x).card + (merges n D (carrierT n D {x})).card =
      1 + surplusOn D (carrierT n D {x}) := by
  have h1 := carrier_flow_union h {x} (by rw [sem_supp_out hG hC]; simp)
  rwa [Finset.card_singleton] at h1

/-- Every edge is met at opposite consumption positions. -/
theorem sem_edge_slots (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D) {x y : Fin n}
    (hxy : G x y) : ∃ e, e ∈ sem_W n D x ∧ sem_bar e ∈ sem_W n D y ∧
      y ∉ supp n D (src D e) ∧ x ∉ supp n D (src D (sem_bar e)) ∧
      val D (sem_two x y) (n + e.1) = true := by
  obtain ⟨j, hj, -, hval, hju, hjv, s, h1, h2, h3, h4⟩ := sem_joint_meeting hG hS hC hxy
  exact ⟨(j, s), sem_mem_W.mpr ⟨hj, h1, hju⟩, sem_mem_W.mpr ⟨hj, h3, hjv⟩, h2, h4, hval⟩

/-- Cover-freeness in operand form: if `a`, `b` are nonadjacent and `x` has a neighbour `y`
adjacent to neither, some position consuming `x` has an operand carrying neither `a` nor
`b`. The case `a = b` is allowed. -/
theorem sem_cover_free (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D)
    {x a b y : Fin n} (hab : ¬ G a b) (hxy : G x y) (hya : ¬ G y a) (hyb : ¬ G y b) :
    ∃ e, e ∈ sem_W n D x ∧ a ∉ supp n D (src D e) ∧ b ∉ supp n D (src D e) := by
  have hsym := hG.1
  have hirr := hG.2.1
  have hA : ∀ u ∈ ({a, b, y} : Finset (Fin n)), ∀ v ∈ ({a, b, y} : Finset (Fin n)),
      ¬ G u v := by
    intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv]
    · exact hirr a
    · exact hab
    · exact fun h => hya (hsym _ _ h)
    · exact fun h => hab (hsym _ _ h)
    · exact hirr b
    · exact fun h => hyb (hsym _ _ h)
    · exact hya
    · exact hyb
    · exact hirr y
  obtain ⟨j, s, hj, -, h1, h2, hd⟩ := sem_exposure hG hS hC {a, b, y} hA x ⟨y, by simp, hxy⟩
  exact ⟨(j, s), sem_mem_W.mpr ⟨hj, h1, h2⟩, fun h => Finset.disjoint_left.mp hd h (by simp),
    fun h => Finset.disjoint_left.mp hd h (by simp)⟩

/-- Antichain property in operand form. -/
theorem sem_antichain (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D) {x a : Fin n}
    (hxa : x ≠ a) : ∃ e, e ∈ sem_W n D x ∧ a ∉ supp n D (src D e) := by
  obtain ⟨z, hxz, haz⟩ := hG.2.2.1 x a hxa
  obtain ⟨e, he, h1, -⟩ := sem_cover_free hG hS hC (a := a) (b := a) (hG.2.1 a) hxz
    (fun h => haz (hG.1 _ _ h)) (fun h => haz (hG.1 _ _ h))
  exact ⟨e, he, h1⟩

/-- A necessary free AND: an eligible edge forces an AND gate with empty support, two
supported operands, true on the edge, none of whose operands carries an ineligible label. -/
theorem sem_free_empty (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D)
    {u v : Fin n} (huv : G u v) (hu : u ∈ eligSet n D) (hv : v ∈ eligSet n D) :
    ∃ j, j < D.length ∧ tag D j = true ∧ supp n D (n + j) = ∅ ∧
      (supp n D (opA D j)).Nonempty ∧ (supp n D (opB D j)).Nonempty ∧
      val D (sem_two u v) (n + j) = true ∧
      ∀ i ∈ ineligSet n D, i ∉ supp n D (opA D j) ∧ i ∉ supp n D (opB D j) := by
  classical
  have hS := h.1
  have hex : ∃ w, val D (sem_two u v) w = true ∧ supp n D w = ∅ :=
    ⟨outW n D, (hC _).2 (sem_two_edge huv), sem_supp_out hG hC⟩
  obtain ⟨hw1, hw2⟩ := Nat.find_spec hex
  have hmin : ∀ a, a < Nat.find hex → val D (sem_two u v) a = true → (supp n D a).Nonempty := by
    intro a ha hva
    rw [Finset.nonempty_iff_ne_empty]
    exact fun hc => Nat.find_min hex ha ⟨hva, hc⟩
  generalize Nat.find hex = w at hw1 hw2 hmin
  have hlt : w < n + D.length := by
    by_contra hc
    rw [val_ge D _ w (by omega)] at hw1
    exact Bool.false_ne_true hw1
  have hn : n ≤ w := by
    by_contra hc
    have hs : supp n D w = {⟨w, by omega⟩} := supp_input D ⟨w, by omega⟩
    rw [hs] at hw2
    exact Finset.singleton_ne_empty _ hw2
  obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
  have hj : j < D.length := by omega
  obtain ⟨ha, hb, -⟩ := hS j hj
  have hval := hw1
  rw [val_gate hS _ j hj] at hw1
  have hdead : ∀ w', w' < n + j → ∀ i ∈ ineligSet n D, i ∈ supp n D w' →
      val D (sem_two u v) w' = false := by
    intro w'
    induction w' using Nat.strong_induction_on with
    | _ w' ih =>
      intro hlt' i hi hiw
      have hpure := sem_inelig_pure hG hS hC hi hiw
      by_cases hn' : w' < n
      · have hs : supp n D w' = {⟨w', hn'⟩} := supp_input D ⟨w', hn'⟩
        rw [hs, Finset.mem_singleton] at hiw
        rw [val_input D _ w' hn', ← hiw]
        have hiu : i ≠ u := fun hc => (sem_mem_inelig.mp hi) (hc ▸ hu)
        have hiv : i ≠ v := fun hc => (sem_mem_inelig.mp hi) (hc ▸ hv)
        simp [sem_two, hiu, hiv]
      · obtain ⟨j', rfl⟩ : ∃ j', w' = n + j' := ⟨w' - n, by omega⟩
        have hj' : j' < D.length := by omega
        obtain ⟨ha', hb', -⟩ := hS j' hj'
        have ht' := sem_inelig_or hG h hC hi hj' hiw
        have hop : ∀ a, a < n + j' → supp n D a ⊆ {i} → val D (sem_two u v) a = false := by
          intro a hlt2 hsub
          by_cases hia : i ∈ supp n D a
          · exact ih a hlt2 (by omega) i hi hia
          · by_contra hc
            rw [Bool.not_eq_false] at hc
            obtain ⟨q, hq⟩ := hmin a (by omega) hc
            have := hsub hq
            rw [Finset.mem_singleton] at this
            exact hia (this ▸ hq)
        rw [sem_supp_or hS hj' ht'] at hpure
        rw [val_gate hS _ j' hj', ht', gop_false,
          hop _ ha' (by rw [← hpure]; exact Finset.subset_union_left),
          hop _ hb' (by rw [← hpure]; exact Finset.subset_union_right)]
        rfl
  cases ht : tag D j
  · exfalso
    rw [ht] at hw1
    simp only [gop_false, Bool.or_eq_true] at hw1
    rw [sem_supp_or hS hj ht, Finset.union_eq_empty] at hw2
    rcases hw1 with h1 | h1
    · have := hmin _ ha h1
      rw [hw2.1] at this
      exact Finset.not_nonempty_empty this
    · have := hmin _ hb h1
      rw [hw2.2] at this
      exact Finset.not_nonempty_empty this
  · rw [ht] at hw1
    simp only [gop_true, Bool.and_eq_true] at hw1
    refine ⟨j, hj, ht, hw2, hmin _ ha hw1.1, hmin _ hb hw1.2, hval, fun i hi => ⟨?_, ?_⟩⟩
    · intro hc
      have := hdead _ ha i hi hc
      rw [hw1.1] at this
      exact Bool.noConfusion this
    · intro hc
      have := hdead _ hb i hi hc
      rw [hw1.2] at this
      exact Bool.noConfusion this

end SemCodes

/-! ### Heawood forms of cover-freeness and the private-position lemma -/

theorem sem_hw_third : ∀ x a b : Fin 14, x ≠ a → x ≠ b → hc_adjB a b = false →
    ∃ y, hc_adjB x y = true ∧ hc_adjB y a = false ∧ hc_adjB y b = false := by decide +kernel

theorem sem_hw_two_nbrs : ∀ i x : Fin 14, ∃ r s, r ≠ s ∧ hc_adjB i r = true ∧
    hc_adjB i s = true ∧ r ≠ x ∧ s ≠ x := by decide +kernel

theorem sem_hw_common : ∀ r s t i : Fin 14, r ≠ s → hc_adjB i r = true → hc_adjB i s = true →
    hc_adjB t r = true → hc_adjB t s = true → t = i := by decide +kernel

theorem sem_adjB_false {u v : Fin 14} : hc_adjB u v = false ↔ ¬ Adj u v := by
  rw [← hc_adjB_iff, Bool.not_eq_true]

/-- Heawood cover-freeness: for `x` different from nonadjacent `a`, `b` (possibly equal),
some position consuming `x` has an operand carrying neither. -/
theorem sem_hw_cover_free {D : Dag} (h : StrictLive 14 D) (hD : Correct D) {x a b : Fin 14}
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : ¬ Adj a b) :
    ∃ e, e ∈ sem_W 14 D x ∧ a ∉ supp 14 D (src D e) ∧ b ∉ supp 14 D (src D e) := by
  obtain ⟨y, h1, h2, h3⟩ := sem_hw_third x a b hxa hxb (sem_adjB_false.mpr hab)
  exact sem_cover_free sem_heawood_gr h.1 (sem_heawood_comp hD) hab ((hc_adjB_iff x y).mp h1)
    (sem_adjB_false.mp h2) (sem_adjB_false.mp h3)

/-- The private-position lemma: if the code of `x` has at most two positions and contains
the position opposite the pure operand of an ineligible `i`, then it is that position
together with one position `Z` consuming no other label, at a gate assigned to no
ineligible label. -/
theorem sem_hw_private_slot {D : Dag} (h : StrictLive 14 D) (hD : Correct D) {i x : Fin 14}
    (hi : i ∈ ineligSet 14 D) (hxi : x ≠ i) {e : ℕ × Bool} (he : sem_W 14 D i = {e})
    (hY : sem_bar e ∈ sem_W 14 D x) (hc : (sem_W 14 D x).card ≤ 2) :
    ∃ Z, Z ≠ sem_bar e ∧ sem_W 14 D x = {sem_bar e, Z} ∧ (∀ t, t ≠ x → Z ∉ sem_W 14 D t) ∧
      ∀ i' ∈ ineligSet 14 D, ∀ e', sem_W 14 D i' = {e'} → Z.1 ≠ e'.1 := by
  have hG := sem_heawood_gr
  have hC := sem_heawood_comp hD
  have hS := h.1
  have hcons : ∀ i' ∈ ineligSet 14 D, ∀ e', sem_W 14 D i' = {e'} →
      supp 14 D (src D e') = {i'} ∧ supp 14 D (14 + e'.1) = ∅ ∧
        ∀ q, Adj i' q → q ∈ supp 14 D (src D (sem_bar e')) := by
    intro i' hi' e' he'
    obtain ⟨e0, -, -, hsrc0, hemp0, hnb0, hx0, -⟩ := sem_inelig_consumer hG h hC hi'
    have h1 : ({e'} : Finset (ℕ × Bool)) = {e0} := he'.symm.trans hx0
    have h2 : e' = e0 := Finset.singleton_injective h1
    subst h2
    exact ⟨hsrc0, hemp0, hnb0⟩
  obtain ⟨hsrc, -, hYn⟩ := hcons i hi e he
  obtain ⟨r, s, hrs, hir, his, hrx, hsx⟩ := sem_hw_two_nbrs i x
  rw [hc_adjB_iff] at hir his
  obtain ⟨Z, hZ, hZr⟩ := sem_antichain hG hS hC (x := x) (a := r) (Ne.symm hrx)
  have hZY : Z ≠ sem_bar e := by
    rintro rfl
    exact hZr (hYn r hir)
  have hW : sem_W 14 D x = {sem_bar e, Z} := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun f hf => ?_) ?_
    · rw [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact hY
      · exact hZ
    · rw [Finset.card_pair (Ne.symm hZY)]; exact hc
  have hpriv : ∀ t, t ≠ x → Z ∉ sem_W 14 D t := by
    intro t htx hZt
    have key : ∀ q, q ≠ x → q ∈ supp 14 D (src D (sem_bar e)) → Adj q t := by
      intro q hqx hq
      by_contra hqt
      obtain ⟨f, hf, h1, h2⟩ := sem_hw_cover_free h hD (x := x) (a := q) (b := t)
        (Ne.symm hqx) (Ne.symm htx) hqt
      rw [hW, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact h1 hq
      · exact h2 (sem_mem_W.mp hZt).2.1
    have hrt := adj_symm (key r hrx (hYn r hir))
    have hst := adj_symm (key s hsx (hYn s his))
    have hti : t = i := sem_hw_common r s t i hrs ((hc_adjB_iff _ _).mpr hir)
      ((hc_adjB_iff _ _).mpr his) ((hc_adjB_iff _ _).mpr hrt) ((hc_adjB_iff _ _).mpr hst)
    rw [hti, he, Finset.mem_singleton] at hZt
    have hx2 := (sem_mem_W.mp hZ).2.1
    rw [hZt, hsrc, Finset.mem_singleton] at hx2
    exact hxi hx2
  refine ⟨Z, hZY, hW, hpriv, ?_⟩
  intro i' hi' e' he' hgate
  obtain ⟨-, hemp', hYn'⟩ := hcons i' hi' e' he'
  have hxi' : x ≠ i' := by
    intro hc
    have h1 : (sem_W 14 D x).card = 2 := by rw [hW, Finset.card_pair (Ne.symm hZY)]
    rw [hc, he', Finset.card_singleton] at h1
    omega
  rcases sem_same_gate hgate.symm with h1 | h1
  · exact hpriv i' (Ne.symm hxi') (by rw [he', Finset.mem_singleton]; exact h1)
  · obtain ⟨r', s', hrs', hir', his', hrx', -⟩ := sem_hw_two_nbrs i' x
    rw [hc_adjB_iff] at hir'
    refine hpriv r' hrx' (sem_mem_W.mpr ⟨(sem_mem_W.mp hZ).1, ?_, ?_⟩)
    · rw [h1]; exact hYn' r' hir'
    · rw [hgate, hemp']; exact Finset.notMem_empty _

/-! ### Zero-merge carriers: single-reader arms and common terminals -/

theorem sem_rtg_comparable {α : Type} {R : α → α → Prop}
    (hfun : ∀ a a' b, R a b → R a' b → a = a') {u v c : α}
    (hu : Relation.ReflTransGen R u c) (hv : Relation.ReflTransGen R v c) :
    Relation.ReflTransGen R u v ∨ Relation.ReflTransGen R v u := by
  induction hu with
  | refl => exact Or.inr hv
  | tail hab hbc ih =>
    rcases Relation.ReflTransGen.cases_tail hv with h | ⟨b', hvb', hb'c⟩
    · left
      rw [← h]
      exact Relation.ReflTransGen.tail hab hbc
    · have hbb : b' = _ := hfun _ _ _ hb'c hbc
      rw [hbb] at hvb'
      exact ih hvb'

/-- A first-branch choice that is also the earliest branching carrier. -/
def sem_MinBranch (n : ℕ) (D : Dag) (b : Fin n → ℕ) : Prop :=
  ∀ v ∈ eligSet n D, 2 ≤ fanout D (b v) ∧ supp n D (b v) = {v} ∧ sem_Chain n D v.val (b v) ∧
    ∀ w, 2 ≤ fanout D w → v ∈ supp n D w → b v ≤ w

/-- Arm steps for a label set `X`: out of a single-reader wire, both ends carrying all of `X`. -/
def sem_Arm (n : ℕ) (D : Dag) (X : Finset (Fin n)) (a b : ℕ) : Prop :=
  sem_step n D a b ∧ fanout D a = 1 ∧ ∀ x ∈ X, x ∈ supp n D a ∧ x ∈ supp n D b

section SemArms

variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}

theorem sem_rtg_le (hS : Strict n D) {R : ℕ → ℕ → Prop} (hR : ∀ a b, R a b → sem_step n D a b)
    {a b : ℕ} (h : Relation.ReflTransGen R a b) : a ≤ b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hbc ih => exact le_trans ih (le_of_lt (sem_step_lt hS (hR _ _ hbc)))

theorem sem_exists_minBranch (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D) :
    ∃ b : Fin n → ℕ, sem_MinBranch n D b := by
  classical
  have h : ∀ v : Fin n, ∃ b, v ∈ eligSet n D →
      2 ≤ fanout D b ∧ supp n D b = {v} ∧ sem_Chain n D v.val b ∧
        ∀ w, 2 ≤ fanout D w → v ∈ supp n D w → b ≤ w := by
    intro v
    by_cases hv : v ∈ eligSet n D
    · have hex : ∃ w, 2 ≤ fanout D w ∧ v ∈ supp n D w := mem_eligSet.mp hv
      obtain ⟨h1, h2⟩ := Nat.find_spec hex
      have hch : sem_Chain n D v.val (Nat.find hex) :=
        sem_carrier_chain hS v _ h2 (fun u hu huv => by
          have := Nat.find_min hex hu
          by_contra hc
          exact this ⟨by omega, huv⟩)
      exact ⟨Nat.find hex, fun _ => ⟨h1, Finset.Subset.antisymm
        (sem_dom_pure hG hS hC v _ (sem_chain_dom hS hch)) (Finset.singleton_subset_iff.mpr h2),
        hch, fun w hw1 hw2 => Nat.find_min' hex ⟨hw1, hw2⟩⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose b hb using h
  exact ⟨b, fun v hv => hb v hv⟩

theorem sem_minBranch_first {b : Fin n → ℕ} (hb : sem_MinBranch n D b) : sem_FirstBranch n D b :=
  fun v hv => ⟨(hb v hv).1, (hb v hv).2.1, (hb v hv).2.2.1⟩

theorem sem_minBranch_pure {b : Fin n → ℕ} (hb : sem_MinBranch n D b) : PureBranch n D b :=
  fun v hv => ⟨(hb v hv).1, (hb v hv).2.1⟩

/-- With no internal merge in the carrier of `x`, a gate carrying `x` is an OR with exactly
one carrying operand. -/
theorem sem_zm_gate (hS : Strict n D) {x : Fin n} (hM : merges n D (carrierT n D {x}) = ∅)
    {j : ℕ} (hj : j < D.length) (hx : x ∈ supp n D (n + j)) :
    tag D j = false ∧ ¬ (x ∈ supp n D (opA D j) ∧ x ∈ supp n D (opB D j)) := by
  have hnot : ¬ (x ∈ supp n D (opA D j) ∧ x ∈ supp n D (opB D j)) := by
    intro hc
    have hm : j ∈ merges n D (carrierT n D {x}) := by
      rw [merges, Finset.mem_filter, Finset.mem_range]
      exact ⟨hj, sem_mem_carrier1.mpr hx, sem_mem_carrier1.mpr hc.1, sem_mem_carrier1.mpr hc.2⟩
    rw [hM] at hm
    exact Finset.notMem_empty _ hm
  refine ⟨?_, hnot⟩
  by_contra ht
  rw [Bool.not_eq_false] at ht
  rw [sem_supp_and hS hj ht, Finset.mem_inter] at hx
  exact hnot hx

/-- The code count of one label: `|W_x| + M_x = 1 + [x eligible] +` residual units on `x`. -/
theorem sem_code_count (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D)
    (b : Fin n → ℕ) (hb : PureBranch n D b) (x : Fin n) :
    (sem_W n D x).card + (merges n D (carrierT n D {x})).card =
      1 + (({x} : Finset (Fin n)) ∩ eligSet n D).card +
        ((residualUnits n D b).filter (fun u => x ∈ supp n D u.1)).card := by
  have h1 := sem_flow1 hG h hC x
  have h2 := surplus_carrierT_eq h.1 b hb {x}
  have h3 : (residualUnits n D b).filter (fun u => (supp n D u.1 ∩ {x}).Nonempty) =
      (residualUnits n D b).filter (fun u => x ∈ supp n D u.1) := by
    refine Finset.filter_congr (fun u _ => ?_)
    constructor
    · rintro ⟨y, hy⟩
      rw [Finset.mem_inter, Finset.mem_singleton] at hy
      exact hy.2 ▸ hy.1
    · intro hx
      exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_singleton_self x⟩⟩
  rw [h3] at h2
  omega

/-- Descent along single-reader carriers: from a wire `c` carrying all of `X`, when the
carriers of the labels of `X` have no merge and no branching from `c` on, an arm leads to
the source of a position consuming every label of `X`. -/
theorem sem_descent (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D)
    (X : Finset (Fin n)) (hX : X.Nonempty)
    (hM : ∀ x ∈ X, merges n D (carrierT n D {x}) = ∅) :
    ∀ c, (∀ x ∈ X, x ∈ supp n D c) →
      (∀ x ∈ X, ∀ w, c ≤ w → x ∈ supp n D w → fanout D w ≤ 1) →
      ∃ e : ℕ × Bool, (∀ x ∈ X, e ∈ sem_W n D x) ∧
        Relation.ReflTransGen (sem_Arm n D X) c (src D e) := by
  classical
  have hS := h.1
  obtain ⟨x0, hx0⟩ := hX
  intro c
  generalize hk : n + D.length - c = k
  induction k using Nat.strong_induction_on generalizing c with
  | _ k ih =>
    intro hc hlow
    have hclt := sem_supp_lt (hc x0 hx0)
    have hcne : c ≠ outW n D := by
      intro he
      have := hc x0 hx0
      rw [he, sem_supp_out hG hC] at this
      exact Finset.notMem_empty _ this
    have hf1 : 1 ≤ fanout D c := h.2.1 c (by unfold outW at hcne; omega)
    have hf : fanout D c = 1 := le_antisymm (hlow x0 hx0 c (le_refl c) (hc x0 hx0)) hf1
    obtain ⟨j, hjr⟩ := Finset.card_pos.mp hf1
    simp only [readers, Finset.mem_filter, Finset.mem_range] at hjr
    obtain ⟨hj, hop⟩ := hjr
    obtain ⟨s, hs⟩ : ∃ s : Bool, src D (j, s) = c := by
      rcases hop with h1 | h1
      · exact ⟨false, by rw [sb_src_false]; exact h1⟩
      · exact ⟨true, by rw [sb_src_true]; exact h1⟩
    have hcj : c < n + j := hs ▸ sem_src_lt hS hj s
    by_cases hcar : ∃ x1 ∈ X, x1 ∈ supp n D (n + j)
    · obtain ⟨x1, hx1, hx1c⟩ := hcar
      have ht := (sem_zm_gate hS (hM x1 hx1) hj hx1c).1
      have hall : ∀ x ∈ X, x ∈ supp n D (n + j) := by
        intro x hx
        rw [sem_supp_or hS hj ht, Finset.mem_union]
        rcases hop with h1 | h1
        · left; rw [h1]; exact hc x hx
        · right; rw [h1]; exact hc x hx
      obtain ⟨e, he1, he2⟩ := ih (n + D.length - (n + j)) (by omega) (n + j) rfl hall
        (fun x hx w hw => hlow x hx w (by omega))
      refine ⟨e, he1, Relation.ReflTransGen.head ⟨?_, hf, fun x hx => ⟨hc x hx, hall x hx⟩⟩ he2⟩
      rw [← hs]
      exact sem_step_src hj s
    · refine ⟨(j, s), fun x hx => sem_mem_W.mpr ⟨hj, ?_, fun hc2 => hcar ⟨x, hx, hc2⟩⟩, ?_⟩
      · rw [hs]; exact hc x hx
      · rw [hs]

/-- Two arms: a wire with two readers carrying all of `X`, after which no carrier of a label
of `X` branches or merges, leads to two positions at different gates consuming all of `X`. -/
theorem sem_two_arms (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D)
    (X : Finset (Fin n)) (hX : X.Nonempty)
    (hM : ∀ x ∈ X, merges n D (carrierT n D {x}) = ∅) (r : ℕ)
    (hr : ∀ x ∈ X, x ∈ supp n D r) (hf : 2 ≤ fanout D r)
    (hlow : ∀ x ∈ X, ∀ w, r < w → x ∈ supp n D w → fanout D w ≤ 1) :
    ∃ P Q : ℕ × Bool, P.1 ≠ Q.1 ∧ ∀ x ∈ X, P ∈ sem_W n D x ∧ Q ∈ sem_W n D x := by
  classical
  have hS := h.1
  obtain ⟨x0, hx0⟩ := hX
  obtain ⟨j1, hj1, j2, hj2, hne⟩ := Finset.one_lt_card.mp (show 1 < (readers D r).card from hf)
  have hread : ∀ j ∈ readers D r, j < D.length ∧ r < n + j ∧ (opA D j = r ∨ opB D j = r) := by
    intro j hj
    simp only [readers, Finset.mem_filter, Finset.mem_range] at hj
    have := hS j hj.1
    exact ⟨hj.1, by omega, hj.2⟩
  have hterm : ∀ j ∈ readers D r, ∃ e : ℕ × Bool, (∀ x ∈ X, e ∈ sem_W n D x) ∧
      ((e.1 = j ∧ src D e = r) ∨ Relation.ReflTransGen (sem_Arm n D X) (n + j) (src D e)) := by
    intro j hj
    obtain ⟨hjl, hrj, hop⟩ := hread j hj
    obtain ⟨s, hs⟩ : ∃ s : Bool, src D (j, s) = r := by
      rcases hop with h1 | h1
      · exact ⟨false, by rw [sb_src_false]; exact h1⟩
      · exact ⟨true, by rw [sb_src_true]; exact h1⟩
    by_cases hcar : ∃ x1 ∈ X, x1 ∈ supp n D (n + j)
    · obtain ⟨x1, hx1, hx1c⟩ := hcar
      have ht := (sem_zm_gate hS (hM x1 hx1) hjl hx1c).1
      have hall : ∀ x ∈ X, x ∈ supp n D (n + j) := by
        intro x hx
        rw [sem_supp_or hS hjl ht, Finset.mem_union]
        rcases hop with h1 | h1
        · left; rw [h1]; exact hr x hx
        · right; rw [h1]; exact hr x hx
      obtain ⟨e, he1, he2⟩ := sem_descent hG h hC X ⟨x0, hx0⟩ hM (n + j) hall
        (fun x hx w hw => hlow x hx w (by omega))
      exact ⟨e, he1, Or.inr he2⟩
    · exact ⟨(j, s), fun x hx => sem_mem_W.mpr ⟨hjl, by rw [hs]; exact hr x hx,
        fun hc2 => hcar ⟨x, hx, hc2⟩⟩, Or.inl ⟨rfl, hs⟩⟩
  have hRstep : ∀ a b, sem_Arm n D X a b → sem_step n D a b := fun _ _ hab => hab.1
  have hfun : ∀ a a' b, sem_Arm n D X a b → sem_Arm n D X a' b → a = a' := by
    intro a a' b h1 h2
    by_contra hne2
    obtain ⟨hb1, hb2, hba⟩ := h1.1
    obtain ⟨-, -, hba'⟩ := h2.1
    have hjb : b - n < D.length := by omega
    have hcarb : x0 ∈ supp n D (n + (b - n)) := by
      rw [Nat.add_sub_cancel' hb2]; exact (h1.2.2 x0 hx0).2
    apply (sem_zm_gate hS (hM x0 hx0) hjb hcarb).2
    have ha := (h1.2.2 x0 hx0).1
    have ha' := (h2.2.2 x0 hx0).1
    rcases hba with e1 | e1 <;> rcases hba' with e2 | e2
    · exact absurd (e1.symm.trans e2) hne2
    · rw [e1, e2]; exact ⟨ha, ha'⟩
    · rw [e1, e2]; exact ⟨ha', ha⟩
    · exact absurd (e1.symm.trans e2) hne2
  have hcross : ∀ ja ∈ readers D r, ∀ jb ∈ readers D r, ja ≠ jb →
      ¬ Relation.ReflTransGen (sem_Arm n D X) (n + ja) (n + jb) := by
    intro ja hja jb hjb hab hp
    obtain ⟨hjla, hrja, -⟩ := hread ja hja
    obtain ⟨hjlb, hrjb, hopb⟩ := hread jb hjb
    rcases Relation.ReflTransGen.cases_tail hp with heq | ⟨u, hu1, hu2⟩
    · exact hab (by omega)
    · have hle := sem_rtg_le hS hRstep hu1
      have hur : u = r := by
        by_contra hur
        obtain ⟨-, -, hbu⟩ := hu2.1
        rw [Nat.add_sub_cancel_left] at hbu
        apply (sem_zm_gate hS (hM x0 hx0) hjlb (hu2.2.2 x0 hx0).2).2
        have hu := (hu2.2.2 x0 hx0).1
        have hrr := hr x0 hx0
        rcases hbu with e1 | e1 <;> rcases hopb with e2 | e2
        · exact absurd (e1.symm.trans e2) hur
        · rw [e1, e2]; exact ⟨hu, hrr⟩
        · rw [e1, e2]; exact ⟨hrr, hu⟩
        · exact absurd (e1.symm.trans e2) hur
      omega
  obtain ⟨P, hP1, hP2⟩ := hterm j1 hj1
  obtain ⟨Q, hQ1, hQ2⟩ := hterm j2 hj2
  refine ⟨P, Q, fun hPQ => ?_, fun x hx => ⟨hP1 x hx, hQ1 x hx⟩⟩
  have hsame : Q = P := by
    rcases sem_same_gate hPQ with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨hjP, hxP, hnP⟩ := sem_mem_W.mp (hP1 x0 hx0)
      have hxQ := (sem_mem_W.mp (hQ1 x0 hx0)).2.1
      rw [h1] at hxQ
      apply hnP
      rw [sem_supp_and hS hjP (sem_W_and hS (hP1 x0 hx0)), Finset.mem_inter]
      obtain ⟨j, s⟩ := P
      cases s
      · exact ⟨by simpa [src] using hxP, by simpa [src, sem_bar] using hxQ⟩
      · exact ⟨by simpa [src, sem_bar] using hxQ, by simpa [src] using hxP⟩
  rw [hsame] at hQ2
  obtain ⟨-, hrj1, -⟩ := hread j1 hj1
  obtain ⟨-, hrj2, -⟩ := hread j2 hj2
  rcases hP2 with ⟨hPa, hPb⟩ | hPp <;> rcases hQ2 with ⟨hQa, hQb⟩ | hQp
  · exact hne (hPa.symm.trans hQa)
  · have := sem_rtg_le hS hRstep hQp
    omega
  · have := sem_rtg_le hS hRstep hPp
    omega
  · rcases sem_rtg_comparable hfun hPp hQp with h1 | h1
    · exact hcross j1 hj1 j2 hj2 hne h1
    · exact hcross j2 hj2 j1 hj1 (Ne.symm hne) h1

/-- With exactly one residual unit, a label with three consumption positions is eligible,
has no carrier merge and no further consumption, and is carried by the residual wire. -/
theorem sem_saturated (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D)
    (b : Fin n → ℕ) (hb : PureBranch n D b) {u0 : Σ _ : ℕ, ℕ}
    (hres : residualUnits n D b = {u0}) {x : Fin n} (hsat : 3 ≤ (sem_W n D x).card) :
    (sem_W n D x).card = 3 ∧ merges n D (carrierT n D {x}) = ∅ ∧ x ∈ eligSet n D ∧
      x ∈ supp n D u0.1 := by
  have h1 := sem_code_count hG h hC b hb x
  have h2 : (({x} : Finset (Fin n)) ∩ eligSet n D).card ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
  have h3 := Finset.card_filter_le (residualUnits n D b) (fun u => x ∈ supp n D u.1)
  rw [hres, Finset.card_singleton] at h3
  rw [hres] at h1
  refine ⟨by omega, Finset.card_eq_zero.mp (by omega), ?_, ?_⟩
  · by_contra hx
    have h4 : ({x} : Finset (Fin n)) ∩ eligSet n D = ∅ := by
      rw [Finset.singleton_inter_of_notMem hx]
    rw [h4, Finset.card_empty] at h1
    omega
  · have h4 : 0 < (({u0} : Finset (Σ _ : ℕ, ℕ)).filter (fun u => x ∈ supp n D u.1)).card := by
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp h4
    rw [Finset.mem_filter, Finset.mem_singleton] at hu
    exact hu.1 ▸ hu.2

/-- Common terminals: with exactly one residual unit, the labels having three consumption
positions share two positions at different gates. -/
theorem sem_common_terminals (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D)
    (b : Fin n → ℕ) (hb : sem_MinBranch n D b) (hone : Bplus n D = (eligSet n D).card + 1)
    (X : Finset (Fin n)) (hX : X.Nonempty) (hsat : ∀ x ∈ X, 3 ≤ (sem_W n D x).card) :
    ∃ P Q : ℕ × Bool, P.1 ≠ Q.1 ∧ ∀ x ∈ X, P ∈ sem_W n D x ∧ Q ∈ sem_W n D x := by
  have hS := h.1
  have hbp := sem_minBranch_pure hb
  have hcard : (residualUnits n D b).card = 1 := by
    have := card_residual hS b hbp
    omega
  obtain ⟨u0, hres⟩ := Finset.card_eq_one.mp hcard
  have hu0 : u0 ∈ residualUnits n D b := by rw [hres]; exact Finset.mem_singleton_self _
  have hu0u : u0 ∈ units n D :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu0).1).1
  have hfr : 2 ≤ fanout D u0.1 := by
    have := (mem_units.mp hu0u).2
    omega
  refine sem_two_arms hG h hC X hX (fun x hx => (sem_saturated hG h hC b hbp hres (hsat x hx)).2.1)
    u0.1 (fun x hx => (sem_saturated hG h hC b hbp hres (hsat x hx)).2.2.2) hfr ?_
  intro x hx w hrw hxw
  obtain ⟨-, -, hxe, hxr⟩ := sem_saturated hG h hC b hbp hres (hsat x hx)
  by_contra hc
  have hw2 : 2 ≤ fanout D w := by omega
  have hwu : (⟨w, 0⟩ : Σ _ : ℕ, ℕ) ∈ unitsPlus n D := by
    rw [unitsPlus, Finset.mem_filter, mem_units]
    exact ⟨⟨sb_mem_inner.mpr (lt_of_fanout_pos hS (w := w) (by omega)), by show 0 + 1 < fanout D w; omega⟩,
      ⟨x, hxw⟩⟩
  by_cases hwr : (⟨w, 0⟩ : Σ _ : ℕ, ℕ) ∈ reservedUnits n D b
  · obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp hwr
    have hbv : b v = w := congrArg Sigma.fst hveq
    have hsv := (hb v hv).2.1
    rw [hbv] at hsv
    rw [hsv, Finset.mem_singleton] at hxw
    have hmin := (hb x hxe).2.2.2 u0.1 hfr hxr
    rw [hxw, hbv] at hmin
    omega
  · have hwres : (⟨w, 0⟩ : Σ _ : ℕ, ℕ) ∈ residualUnits n D b :=
      Finset.mem_sdiff.mpr ⟨hwu, hwr⟩
    rw [hres, Finset.mem_singleton] at hwres
    have : w = u0.1 := congrArg Sigma.fst hwres
    omega

end SemArms

/-! ### Unique paths, the factor lemma, exact neighbourhoods -/

theorem sem_all_but_one {α : Type} (J : Finset α) (P : α → Prop)
    (h : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → P i ∨ P j) :
    ∃ J' ⊆ J, J.card ≤ J'.card + 1 ∧ ∀ i ∈ J', P i := by
  classical
  refine ⟨J.filter P, Finset.filter_subset _ _, ?_, fun i hi => (Finset.mem_filter.mp hi).2⟩
  have h1 : (J.filter (fun i => ¬ P i)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    rcases h a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab with h1 | h1
    · exact (Finset.mem_filter.mp ha).2 h1
    · exact (Finset.mem_filter.mp hb).2 h1
  have h2 := Finset.card_filter_add_card_filter_not (s := J) P
  omega

section SemPaths

variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}

theorem sem_ind_single (a : Fin n) : sem_ind ({a} : Finset (Fin n)) = single a := by
  funext k; simp [sem_ind, single]

theorem sem_val_gate_src (hS : Strict n D) (x : Fin n → Bool) {j : ℕ} (hj : j < D.length)
    (s : Bool) : val D x (n + j) =
      gop (tag D j) (val D x (src D (j, s))) (val D x (src D (j, !s))) := by
  rw [val_gate hS x j hj]
  cases s
  · simp [src]
  · cases tag D j <;> simp [src, Bool.and_comm, Bool.or_comm]

/-- An edge of `{i} ∪ S` uses `i` or lies inside `S`. -/
theorem sem_ins_ind_edge (hG : sem_Gr G) {i : Fin n} {S : Finset (Fin n)}
    (h : sem_Edge G (sem_ins i (sem_ind S))) :
    (∃ a ∈ S, G i a) ∨ ∃ a ∈ S, ∃ b ∈ S, G a b := by
  obtain ⟨u, v, huv, hu, hv⟩ := h
  simp only [sem_ins, sem_ind, Bool.or_eq_true, decide_eq_true_eq] at hu hv
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · rw [hu, hv] at huv; exact absurd huv (hG.2.1 i)
  · rw [hu] at huv; exact Or.inl ⟨v, hv, huv⟩
  · rw [hv] at huv; exact Or.inl ⟨u, hu, hG.1 _ _ huv⟩
  · exact Or.inr ⟨u, hu, v, hv, huv⟩

/-- Dominance relative to a target wire `t` at or after the chain end. -/
theorem sem_chain_dom_at (hS : Strict n D) {v b t : ℕ} (h : sem_Chain n D v b) (hbt : b ≤ t) :
    b = v ∨ ¬ Relation.ReflTransGen (fun a c => sem_step n D a c ∧ c ≠ b) v t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | @head a c hstep hrest ih =>
    by_cases hba : b = a
    · exact Or.inl hba
    · right
      intro hp
      rcases Relation.ReflTransGen.cases_head hp with heq | ⟨c', hs, hrest'⟩
      · have h1 := sem_step_lt hS hstep.1
        have h2 := sem_rtg_le hS (fun _ _ hab => hab.1) hrest
        omega
      · have hcc : c = c' := sem_step_unique hstep.1 hs.1 hstep.2
        subst hcc
        rcases ih with rfl | ih
        · exact hs.2 rfl
        · exact ih hrest'

theorem sem_dom_eq_at (hS : Strict n D) (x y : Fin n → Bool) (v : Fin n)
    (hxy : ∀ k, k ≠ v → x k = y k) (b t : ℕ)
    (hdom : b = v.val ∨ ¬ Relation.ReflTransGen (fun a c => sem_step n D a c ∧ c ≠ b) v.val t)
    (hb : val D x b = val D y b) : val D x t = val D y t := by
  by_contra hne
  rcases hdom with rfl | hdom
  · rw [val_input D x _ v.isLt, val_input D y _ v.isLt] at hb
    have hxy2 : x = y := by
      funext k
      by_cases hk : k = v
      · rw [hk]; exact hb
      · exact hxy k hk
    exact hne (by rw [hxy2])
  · exact hdom (sem_rtg_mono
      (fun a c h => ⟨h.1, fun hc => h.2 (by rw [hc]; exact hb)⟩)
      (sem_changed_path hS x y v hxy _ hne))

/-- A reader path out of the start of a single-reader chain passes through its end, or ends
strictly inside the chain. -/
theorem sem_chain_fork (hS : Strict n D) {a c q : ℕ} (hc : sem_Chain n D a c)
    (hq : Relation.ReflTransGen (sem_step n D) a q) :
    Relation.ReflTransGen (sem_step n D) c q ∨ (sem_Chain n D q c ∧ q ≠ c) := by
  revert hq
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hq => Or.inl hq
  | @head a a' hstep hrest ih =>
    intro hq
    rcases Relation.ReflTransGen.cases_head hq with heq | ⟨a'', hs, hrest'⟩
    · right
      have h1 := sem_step_lt hS hstep.1
      have h2 := sem_rtg_le hS (fun _ _ hab => hab.1) hrest
      refine ⟨?_, by omega⟩
      rw [← heq]
      exact Relation.ReflTransGen.head hstep hrest
    · have hcc : a' = a'' := sem_step_unique hstep.1 hs hstep.2
      subst hcc
      exact ih hrest'

/-- The other operand of the reader of a single-reader chain wire does not depend on the
input at the start of the chain. -/
theorem sem_sibling_indep (hS : Strict n D) (v : Fin n) {j : ℕ} (hj : j < D.length) (s : Bool)
    (hch : sem_Chain n D v.val (src D (j, !s))) (hf : fanout D (src D (j, !s)) = 1)
    (x y : Fin n → Bool) (hxy : ∀ k, k ≠ v → x k = y k) :
    val D x (src D (j, s)) = val D y (src D (j, s)) := by
  by_contra hne
  have hp : Relation.ReflTransGen (sem_step n D) v.val (src D (j, s)) :=
    sem_rtg_mono (fun _ _ h => h.1) (sem_changed_path hS x y v hxy _ hne)
  have hstepc : sem_step n D (src D (j, !s)) (n + j) := sem_step_src hj (!s)
  have hstepq : sem_step n D (src D (j, s)) (n + j) := sem_step_src hj s
  have hlt1 := sem_src_lt hS hj s
  have hlt2 := sem_src_lt hS hj (!s)
  rcases sem_chain_fork hS hch hp with h1 | ⟨h1, h2⟩
  · rcases Relation.ReflTransGen.cases_head h1 with heq | ⟨c', hs, hrest⟩
    · exact sem_src_ne hS hj s heq.symm
    · have hcc : n + j = c' := sem_step_unique hstepc hs hf
      subst hcc
      have := sem_rtg_le hS (fun _ _ h => h) hrest
      omega
  · rcases Relation.ReflTransGen.cases_head h1 with heq | ⟨q', hs, hrest⟩
    · exact h2 heq
    · have hcc : n + j = q' := sem_step_unique hstepq hs.1 hs.2
      subst hcc
      have := sem_rtg_le hS (fun _ _ h => h.1) hrest
      omega

/-- A dominating wire separates a non-edge assignment from its edge extension by `v`. -/
theorem sem_dom_split (hS : Strict n D) (hC : sem_Comp n G D) (x : Fin n → Bool) (v : Fin n)
    (b : ℕ) (hdom : sem_Dom n D b v.val) (h0 : ¬ sem_Edge G x) (h1 : sem_Edge G (sem_ins v x)) :
    val D x b = false ∧ val D (sem_ins v x) b = true := by
  have hne : val D x b ≠ val D (sem_ins v x) b := by
    intro heq
    have h2 := sem_dom_eq hS x _ v (sem_ins_agree v x) b hdom heq
    exact h0 ((hC x).mp (by rw [h2]; exact (hC _).mpr h1))
  have hmono := val_mono hS x (sem_ins v x) (sem_ins_ge v x) b
  cases hx : val D x b
  · refine ⟨rfl, ?_⟩
    cases hy : val D (sem_ins v x) b
    · exact absurd (hx.trans hy.symm) hne
    · rfl
  · exact absurd (hx.trans (hmono hx).symm) hne

/-- The unique-path factor lemma: if a single-reader chain leads from the input `i` to `w`,
and on the labels of `Bs` the wire `w` behaves like `i AND (OR N)`, then some AND gate on
the chain has an operand whose support projected to `Bs` is exactly `N`. -/
theorem sem_factor (hS : Strict n D) (i : Fin n) (w : ℕ) (hch : sem_Chain n D i.val w)
    (Bs N : Finset (Fin n)) (hN : N ⊆ Bs)
    (h0 : val D (sem_ins i (sem_ind (Bs \ N))) w = false)
    (h1 : ∀ a ∈ N, val D (sem_ins i (sem_ind {a})) w = true)
    (hz : ∀ a ∈ N, val D (sem_ind {a}) w = false) :
    ∃ j s, j < D.length ∧ tag D j = true ∧ n + j ≤ w ∧
      sem_Chain n D i.val (src D (j, !s)) ∧ supp n D (src D (j, s)) ∩ Bs = N := by
  have hJ : ∀ c, sem_Chain n D i.val c → (val D (sem_ins i (sem_ind (Bs \ N))) c = true ∨
      ∃ j s, j < D.length ∧ tag D j = true ∧ n + j ≤ c ∧ sem_Chain n D i.val (src D (j, !s)) ∧
        fanout D (src D (j, !s)) = 1 ∧ val D (sem_ind (Bs \ N)) (src D (j, s)) = false) := by
    intro c hc
    induction hc with
    | refl => left; rw [val_input D _ _ i.isLt]; exact sem_ins_self i _
    | tail hab hbc ih =>
      obtain ⟨j, s, hj, rfl, rfl⟩ := sem_step_iff.mp hbc.1
      have hlt := sem_src_lt hS hj s
      rcases ih with hy | ⟨j', s', hj', ht', hle, hc', hf', hv'⟩
      · cases ht : tag D j
        · left
          rw [sem_val_gate_src hS _ hj s, ht, gop_false, hy]
          rfl
        · by_cases hq : val D (sem_ins i (sem_ind (Bs \ N))) (src D (j, !s)) = true
          · left
            rw [sem_val_gate_src hS _ hj s, ht, gop_true, hy, hq]
            rfl
          · right
            refine ⟨j, !s, hj, ht, le_refl _, by rw [Bool.not_not]; exact hab,
              by rw [Bool.not_not]; exact hbc.2, ?_⟩
            by_contra hc2
            rw [Bool.not_eq_false] at hc2
            exact hq (val_mono hS _ _ (sem_ins_ge i _) _ hc2)
      · right
        exact ⟨j', s', hj', ht', by omega, hc', hf', hv'⟩
  rcases hJ w hch with hy | ⟨j, s, hj, ht, hle, hc, hf, hv⟩
  · rw [h0] at hy
    exact absurd hy Bool.false_ne_true
  · refine ⟨j, s, hj, ht, hle, hc, ?_⟩
    have hchg : sem_Chain n D i.val (n + j) :=
      Relation.ReflTransGen.tail hc ⟨sem_step_src hj (!s), hf⟩
    ext a
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨ha1, ha2⟩
      by_contra haN
      have := sem_val_of_supp hS ha1 (x := sem_ind (Bs \ N))
        (by simp [sem_ind, ha2, haN])
      rw [hv] at this
      exact Bool.false_ne_true this
    · intro haN
      refine ⟨?_, hN haN⟩
      have hgne : val D (sem_ind {a}) (n + j) ≠ val D (sem_ins i (sem_ind {a})) (n + j) := by
        intro heq
        have h2 := sem_dom_eq_at hS _ _ i (sem_ins_agree i (sem_ind {a})) (n + j) w
          (sem_chain_dom_at hS hchg hle) heq
        rw [hz a haN, h1 a haN] at h2
        exact Bool.false_ne_true h2
      have hgy : val D (sem_ins i (sem_ind {a})) (n + j) = true := by
        by_contra hc2
        rw [Bool.not_eq_true] at hc2
        apply hgne
        rw [hc2]
        by_contra hc3
        rw [Bool.not_eq_false] at hc3
        rw [val_mono hS _ _ (sem_ins_ge i _) _ hc3] at hc2
        exact Bool.noConfusion hc2
      rw [sem_val_gate_src hS _ hj s, ht, gop_true, Bool.and_eq_true] at hgy
      have hind := sem_sibling_indep hS i hj s hc hf _ _ (sem_ins_agree i (sem_ind {a}))
      rw [hgy.1, sem_ind_single] at hind
      exact mem_supp.mpr hind

/-- Exact neighbourhood at a wire `w`: the conditions of the factor lemma in graph form. -/
theorem sem_exact_at (hS : Strict n D) (i : Fin n) (w : ℕ) (hch : sem_Chain n D i.val w)
    (Bs : Finset (Fin n))
    (h0 : ∀ S : Finset (Fin n), S ⊆ Bs → (∀ a ∈ S, ¬ G i a) →
      val D (sem_ins i (sem_ind S)) w = false)
    (h1 : ∀ a ∈ Bs, G i a →
      val D (sem_ins i (sem_ind {a})) w = true ∧ val D (sem_ind {a}) w = false) :
    ∃ j s, j < D.length ∧ tag D j = true ∧ n + j ≤ w ∧
      sem_Chain n D i.val (src D (j, !s)) ∧
      ∀ a ∈ Bs, (a ∈ supp n D (src D (j, s)) ↔ G i a) := by
  classical
  obtain ⟨j, s, hj, ht, hle, hc, hsupp⟩ := sem_factor hS i w hch Bs (Bs.filter (fun a => G i a))
    (Finset.filter_subset _ _)
    (h0 _ Finset.sdiff_subset (fun a ha hia => by
      rw [Finset.mem_sdiff, Finset.mem_filter] at ha
      exact ha.2 ⟨ha.1, hia⟩))
    (fun a ha => (h1 a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2).1)
    (fun a ha => (h1 a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2).2)
  refine ⟨j, s, hj, ht, hle, hc, fun a ha => ?_⟩
  constructor
  · intro has
    have : a ∈ supp n D (src D (j, s)) ∩ Bs := Finset.mem_inter.mpr ⟨has, ha⟩
    rw [hsupp, Finset.mem_filter] at this
    exact this.2
  · intro hia
    have : a ∈ Bs.filter (fun a => G i a) := Finset.mem_filter.mpr ⟨ha, hia⟩
    rw [← hsupp] at this
    exact (Finset.mem_inter.mp this).1

/-- The first branching wire reached from an ineligible input has empty support. -/
theorem sem_branch_empty (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D) {i : Fin n}
    (hi : i ∈ ineligSet n D) {b : ℕ} (hch : sem_Chain n D i.val b) (hf : 2 ≤ fanout D b) :
    supp n D b = ∅ := by
  have hsub := sem_dom_pure hG hS hC i b (sem_chain_dom hS hch)
  refine Finset.eq_empty_of_forall_notMem (fun x hx => ?_)
  have h1 := hsub hx
  rw [Finset.mem_singleton] at h1
  have h2 := mem_ineligSet.mp hi b (h1 ▸ hx)
  omega

/-- A reader path is a single-reader chain or meets a branching wire reached by one. -/
theorem sem_path_chain {a t : ℕ} (hp : Relation.ReflTransGen (sem_step n D) a t) :
    sem_Chain n D a t ∨ ∃ b, sem_Chain n D a b ∧ 2 ≤ fanout D b := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @head a a' hstep _ ih =>
    by_cases hf : fanout D a = 1
    · rcases ih with h1 | ⟨b, h1, h2⟩
      · exact Or.inl (Relation.ReflTransGen.head ⟨hstep, hf⟩ h1)
      · exact Or.inr ⟨b, Relation.ReflTransGen.head ⟨hstep, hf⟩ h1, h2⟩
    · have := sem_step_fanout hstep
      exact Or.inr ⟨a, Relation.ReflTransGen.refl, by omega⟩

/-- An ineligible input has a unique path to the output, or reaches an empty branch. -/
theorem sem_inelig_reach (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D)
    {i : Fin n} (hi : i ∈ ineligSet n D) :
    sem_Chain n D i.val (outW n D) ∨
      ∃ b, sem_Chain n D i.val b ∧ 2 ≤ fanout D b ∧ supp n D b = ∅ := by
  have hlt : i.val < n + D.length := by have := i.isLt; omega
  have hp : Relation.ReflTransGen (sem_step n D) i.val (outW n D) := live_reaches_out h i.val hlt
  rcases sem_path_chain hp with h1 | ⟨b, h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨b, h1, h2, sem_branch_empty hG h.1 hC hi h1 h2⟩

theorem sem_bzero_mem (hS : Strict n D) {b : ℕ} (hf : 2 ≤ fanout D b) (he : supp n D b = ∅) :
    b ∈ (inner n D).filter (fun w => ¬ (supp n D w).Nonempty) :=
  Finset.mem_filter.mpr ⟨sb_mem_inner.mpr (lt_of_fanout_pos hS (w := b) (by omega)),
    by rw [he]; exact Finset.not_nonempty_empty⟩

/-- Without empty-support surplus, every branching wire has nonempty support. -/
theorem sem_bzero_branch (hS : Strict n D) (hB0 : Bzero n D = 0) {b : ℕ} (hf : 2 ≤ fanout D b) :
    (supp n D b).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have h1 : fanout D b - 1 ≤ ∑ w ∈ (inner n D).filter (fun w => ¬ (supp n D w).Nonempty),
      (fanout D w - 1) :=
    Finset.single_le_sum (f := fun w => fanout D w - 1) (fun _ _ => Nat.zero_le _)
      (sem_bzero_mem hS hf hne)
  unfold Bzero surplusOn at hB0
  omega

/-- With at most one empty-support surplus unit there is at most one empty branch. -/
theorem sem_bzero_unique (hS : Strict n D) (hB0 : Bzero n D ≤ 1) {b b' : ℕ}
    (hf : 2 ≤ fanout D b) (he : supp n D b = ∅) (hf' : 2 ≤ fanout D b')
    (he' : supp n D b' = ∅) : b = b' := by
  by_contra hne
  have hsub : ({b, b'} : Finset ℕ) ⊆ (inner n D).filter (fun w => ¬ (supp n D w).Nonempty) := by
    intro c hc
    rw [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact sem_bzero_mem hS hf he
    · exact sem_bzero_mem hS hf' he'
  have h1 := Finset.sum_le_sum_of_subset (f := fun w => fanout D w - 1) hsub
  rw [Finset.sum_pair hne] at h1
  unfold Bzero surplusOn at hB0
  omega

/-- No empty branch: every wire reached from an ineligible input lies on its single-reader
chain; in particular the path to the output is unique. -/
theorem sem_noempty_unique (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D)
    (hB0 : Bzero n D = 0) {i : Fin n} (hi : i ∈ ineligSet n D) {w : ℕ}
    (hp : Relation.ReflTransGen (sem_step n D) i.val w) : sem_Chain n D i.val w := by
  rcases sem_path_chain hp with h1 | ⟨b, h1, h2⟩
  · exact h1
  · have h3 := sem_bzero_branch h.1 hB0 h2
    rw [sem_branch_empty hG h.1 hC hi h1 h2] at h3
    exact absurd h3 Finset.not_nonempty_empty

theorem sem_noempty_chain_out (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D)
    (hB0 : Bzero n D = 0) {i : Fin n} (hi : i ∈ ineligSet n D) :
    sem_Chain n D i.val (outW n D) :=
  sem_noempty_unique hG h hC hB0 hi
    (live_reaches_out h i.val (by have := i.isLt; omega))

/-- Exact neighbourhood from a unique path to the output: for an independent label set
`Bs`, some AND gate on the path of `i` has an operand whose support meets `Bs` exactly in
the neighbours of `i`. -/
theorem sem_exact_nbhd (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D)
    (Bs : Finset (Fin n)) (hBs : ∀ a ∈ Bs, ∀ b ∈ Bs, ¬ G a b) {i : Fin n}
    (hch : sem_Chain n D i.val (outW n D)) :
    ∃ j s, j < D.length ∧ tag D j = true ∧ sem_Chain n D i.val (src D (j, !s)) ∧
      ∀ a ∈ Bs, (a ∈ supp n D (src D (j, s)) ↔ G i a) := by
  obtain ⟨j, s, hj, ht, -, hc, hsupp⟩ := sem_exact_at (G := G) hS i (outW n D) hch Bs
    (fun S hS1 hS2 => by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      rcases sem_ins_ind_edge hG ((hC _).mp hc) with ⟨a, ha, hia⟩ | ⟨a, ha, b, hb, hab⟩
      · exact hS2 a ha hia
      · exact hBs a (hS1 ha) b (hS1 hb) hab)
    (fun a _ hia => by
      constructor
      · exact (hC _).mpr ⟨i, a, hia, sem_ins_self i _, by simp [sem_ins, sem_ind]⟩
      · by_contra hc
        rw [Bool.not_eq_false, sem_ind_single] at hc
        exact sem_single_no_edge hG a ((hC _).mp hc))
  exact ⟨j, s, hj, ht, hc, hsupp⟩

/-- Exact neighbourhood before a wire dominating two inputs: if the path from `i` to `w` is
unique, `w` also dominates `j`, and `j` has a neighbour in `Bs` that `i` lacks, then some
AND gate on the path of `i` has an operand meeting `Bs` exactly in the neighbours of `i`. -/
theorem sem_shared_exact (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D)
    (Bs : Finset (Fin n)) (hBs : ∀ a ∈ Bs, ∀ b ∈ Bs, ¬ G a b) {i j : Fin n} {w : ℕ}
    (hch : sem_Chain n D i.val w) (hdj : sem_Dom n D w j.val)
    (hnsub : ∃ a ∈ Bs, G j a ∧ ¬ G i a) :
    ∃ k s, k < D.length ∧ tag D k = true ∧ n + k ≤ w ∧
      sem_Chain n D i.val (src D (k, !s)) ∧
      ∀ a ∈ Bs, (a ∈ supp n D (src D (k, s)) ↔ G i a) := by
  classical
  have hX0 : ¬ sem_Edge G (sem_ins i (sem_ind (Bs.filter (fun a => ¬ G i a)))) := by
    intro hc
    rcases sem_ins_ind_edge hG hc with ⟨a, ha, hia⟩ | ⟨a, ha, b, hb, hab⟩
    · exact (Finset.mem_filter.mp ha).2 hia
    · exact hBs a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
  obtain ⟨a0, ha0, hja0, hia0⟩ := hnsub
  have hX1 : sem_Edge G (sem_ins j (sem_ins i (sem_ind (Bs.filter (fun a => ¬ G i a))))) :=
    ⟨j, a0, hja0, sem_ins_self j _, by simp [sem_ins, sem_ind, ha0, hia0]⟩
  have hwX := (sem_dom_split hS hC _ j w hdj hX0 hX1).1
  refine sem_exact_at hS i w hch Bs (fun S hS1 hS2 => ?_) (fun a _ hia => ?_)
  · by_contra hc
    rw [Bool.not_eq_false] at hc
    have hmono := val_mono hS (sem_ins i (sem_ind S))
      (sem_ins i (sem_ind (Bs.filter (fun a => ¬ G i a)))) (fun k hk => by
        simp only [sem_ins, sem_ind, Bool.or_eq_true, decide_eq_true_eq] at hk ⊢
        rcases hk with hk | hk
        · exact Or.inl hk
        · exact Or.inr (Finset.mem_filter.mpr ⟨hS1 hk, hS2 k hk⟩)) w hc
    rw [hwX] at hmono
    exact Bool.false_ne_true hmono
  · have h2 := sem_dom_split hS hC (sem_ind {a}) i w (sem_chain_dom hS hch)
      (by rw [sem_ind_single]; exact sem_single_no_edge hG a)
      ⟨i, a, hia, sem_ins_self i _, by simp [sem_ins, sem_ind]⟩
    exact ⟨h2.2, h2.1⟩

/-- One empty branch loses at most one exact neighbourhood: of two ineligible inputs with
incomparable neighbourhoods inside an independent set `Bs`, at least one has an AND gate on
its path with an operand meeting `Bs` exactly in its neighbours. -/
theorem sem_shared_empty (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D)
    (hB0 : Bzero n D ≤ 1) (Bs : Finset (Fin n)) (hBs : ∀ a ∈ Bs, ∀ b ∈ Bs, ¬ G a b)
    {i j : Fin n} (hi : i ∈ ineligSet n D) (hj : j ∈ ineligSet n D)
    (hji : ∃ a ∈ Bs, G j a ∧ ¬ G i a) :
    (∃ k s, k < D.length ∧ tag D k = true ∧ sem_Chain n D i.val (src D (k, !s)) ∧
        ∀ a ∈ Bs, (a ∈ supp n D (src D (k, s)) ↔ G i a)) ∨
      (∃ k s, k < D.length ∧ tag D k = true ∧ sem_Chain n D j.val (src D (k, !s)) ∧
        ∀ a ∈ Bs, (a ∈ supp n D (src D (k, s)) ↔ G j a)) := by
  have hS := h.1
  rcases sem_inelig_reach hG h hC hi with h1 | ⟨b, hb1, hb2, hb3⟩
  · exact Or.inl (sem_exact_nbhd hG hS hC Bs hBs h1)
  · rcases sem_inelig_reach hG h hC hj with h1 | ⟨b', hb1', hb2', hb3'⟩
    · exact Or.inr (sem_exact_nbhd hG hS hC Bs hBs h1)
    · have hbb : b' = b := sem_bzero_unique hS hB0 hb2' hb3' hb2 hb3
      rw [hbb] at hb1'
      obtain ⟨k, s, hk, ht, -, hc, hsupp⟩ := sem_shared_exact hG hS hC Bs hBs hb1
        (sem_chain_dom hS hb1') hji
      exact Or.inl ⟨k, s, hk, ht, hc, hsupp⟩

/-- Full support of the assigned operand: if every gate reached from the consumer of an
ineligible `i` is an OR, the operand opposite the pure one carries exactly the neighbours. -/
theorem sem_full_support (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D)
    {i : Fin n} (hi : i ∈ ineligSet n D) {e : ℕ × Bool} (he : sem_W n D i = {e})
    (hor : ∀ j, Relation.ReflTransGen (sem_step n D) (n + e.1) (n + j) → j ≠ e.1 →
      tag D j = false) :
    ∀ t, t ∈ supp n D (src D (sem_bar e)) ↔ G i t := by
  have hS := h.1
  obtain ⟨e0, hj0, ht0, hsrc0, hemp0, hnb0, hx0, -⟩ := sem_inelig_consumer hG h hC hi
  have hee : e = e0 := Finset.singleton_injective (he.symm.trans hx0)
  subst hee
  obtain ⟨g, s⟩ := e
  intro t
  refine ⟨fun ht => ?_, fun ht => hnb0 t ht⟩
  by_contra hnt
  have hgate : val D (sem_two i t) (n + g) = true := by
    rw [sem_val_gate_src hS _ hj0 s, ht0, gop_true, Bool.and_eq_true]
    exact ⟨sem_val_of_supp hS (by rw [hsrc0]; exact Finset.mem_singleton_self i)
      (by simp [sem_two]), sem_val_of_supp hS ht (by simp [sem_two])⟩
  have hall : ∀ c, Relation.ReflTransGen (sem_step n D) (n + g) c →
      val D (sem_two i t) c = true := by
    intro c hc
    induction hc with
    | refl => exact hgate
    | tail hab hbc ih =>
      obtain ⟨j, s', hj, rfl, rfl⟩ := sem_step_iff.mp hbc
      have hne : j ≠ g := by
        have := sem_rtg_le hS (fun _ _ h => h) hab
        have := sem_src_lt hS hj s'
        omega
      rw [sem_val_gate_src hS _ hj s', hor j (Relation.ReflTransGen.tail hab hbc) hne,
        gop_false, ih]
      rfl
  have hout := hall _ (live_reaches_out h (n + g) (by omega))
  obtain ⟨u, v, huv, hu, hv⟩ := (hC _).mp hout
  simp only [sem_two, Bool.or_eq_true, decide_eq_true_eq] at hu hv
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at huv
  · exact hG.2.1 _ huv
  · exact hnt huv
  · exact hnt (hG.1 _ _ huv)
  · exact hG.2.1 _ huv

end SemPaths

/-! ### Heawood forms of the exact-neighbourhood lemmas -/

/-- The side of the bipartition opposite to `i`. -/
def sem_hw_opp (i : Fin 14) : Finset (Fin 14) :=
  Finset.univ.filter (fun a => decide (a.val < 7) ≠ decide (i.val < 7))

/-- The neighbourhood of `i`. -/
def sem_hw_nb (i : Fin 14) : Finset (Fin 14) := Finset.univ.filter (fun a => Adj i a)

theorem sem_hw_sides : ∀ a b : Fin 14, hc_adjB a b = true →
    decide (a.val < 7) ≠ decide (b.val < 7) := by decide +kernel

theorem sem_hw_opp_indep (i : Fin 14) : ∀ a ∈ sem_hw_opp i, ∀ b ∈ sem_hw_opp i, ¬ Adj a b := by
  intro a ha b hb hab
  simp only [sem_hw_opp, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have h1 := sem_hw_sides a b ((hc_adjB_iff a b).mpr hab)
  cases h2 : decide (a.val < 7) <;> cases h3 : decide (b.val < 7) <;>
    cases h4 : decide (i.val < 7) <;> simp_all

theorem sem_hw_nb_opp {i a : Fin 14} (h : Adj i a) : a ∈ sem_hw_opp i := by
  simp only [sem_hw_opp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (sem_hw_sides i a ((hc_adjB_iff i a).mpr h)).symm

theorem sem_hw_mask {D : Dag} {i : Fin 14} {q : ℕ}
    (h : ∀ a ∈ sem_hw_opp i, (a ∈ supp 14 D q ↔ Adj i a)) :
    supp 14 D q ∩ sem_hw_opp i = sem_hw_nb i := by
  ext a
  simp only [Finset.mem_inter, sem_hw_nb, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact (h a h2).mp h1
  · intro h1; exact ⟨(h a (sem_hw_nb_opp h1)).mpr h1, sem_hw_nb_opp h1⟩

/-- No empty branch: every ineligible Heawood input has an AND gate on its unique path with
an operand whose support on the opposite side is exactly its neighbourhood. -/
theorem sem_hw_exact_nbhd {D : Dag} (h : StrictLive 14 D) (hD : Correct D)
    (hB0 : Bzero 14 D = 0) {i : Fin 14} (hi : i ∈ ineligSet 14 D) :
    ∃ j s, j < D.length ∧ tag D j = true ∧ sem_Chain 14 D i.val (src D (j, !s)) ∧
      supp 14 D (src D (j, s)) ∩ sem_hw_opp i = sem_hw_nb i := by
  obtain ⟨j, s, hj, ht, hc, hsupp⟩ := sem_exact_nbhd sem_heawood_gr h.1 (sem_heawood_comp hD)
    (sem_hw_opp i) (sem_hw_opp_indep i)
    (sem_noempty_chain_out sem_heawood_gr h (sem_heawood_comp hD) hB0 hi)
  exact ⟨j, s, hj, ht, hc, sem_hw_mask hsupp⟩

/-- At most one empty-support surplus unit: of two distinct ineligible Heawood inputs on
the same side, at least one has its exact neighbourhood on an operand of its path. -/
theorem sem_hw_shared_empty {D : Dag} (h : StrictLive 14 D) (hD : Correct D)
    (hB0 : Bzero 14 D ≤ 1) {i j : Fin 14} (hi : i ∈ ineligSet 14 D) (hj : j ∈ ineligSet 14 D)
    (hij : i ≠ j) (hside : decide (i.val < 7) = decide (j.val < 7)) :
    (∃ k s, k < D.length ∧ tag D k = true ∧ sem_Chain 14 D i.val (src D (k, !s)) ∧
        supp 14 D (src D (k, s)) ∩ sem_hw_opp i = sem_hw_nb i) ∨
      (∃ k s, k < D.length ∧ tag D k = true ∧ sem_Chain 14 D j.val (src D (k, !s)) ∧
        supp 14 D (src D (k, s)) ∩ sem_hw_opp j = sem_hw_nb j) := by
  have hopp : sem_hw_opp j = sem_hw_opp i := by unfold sem_hw_opp; rw [hside]
  obtain ⟨a, hja, hia⟩ := nbr_diff_exists j i (Ne.symm hij)
  rcases sem_shared_empty sem_heawood_gr h (sem_heawood_comp hD) hB0 (sem_hw_opp i)
    (sem_hw_opp_indep i) hi hj ⟨a, hopp ▸ sem_hw_nb_opp hja, hja, hia⟩ with
    ⟨k, s, hk, ht, hc, hsupp⟩ | ⟨k, s, hk, ht, hc, hsupp⟩
  · exact Or.inl ⟨k, s, hk, ht, hc, sem_hw_mask hsupp⟩
  · exact Or.inr ⟨k, s, hk, ht, hc,
      sem_hw_mask (fun a ha => hsupp a (by rw [← hopp]; exact ha))⟩

/-! ### Difference carriers: surplus, the first joint carrier, two exits -/

section SemDiff

variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}

theorem sem_mem_diff {x y : Fin n} {w : ℕ} :
    w ∈ carrierDiff n D x y ↔ x ∈ supp n D w ∧ y ∉ supp n D w := by
  simp only [carrierDiff, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨sem_supp_lt h.1, h⟩⟩

theorem sem_mem_exit_diff {x y : Fin n} {e : ℕ × Bool} :
    e ∈ exitArcs n D (carrierDiff n D x y) ↔ e.1 < D.length ∧
      (x ∈ supp n D (src D e) ∧ y ∉ supp n D (src D e)) ∧
      ¬ (x ∈ supp n D (n + e.1) ∧ y ∉ supp n D (n + e.1)) := by
  simp only [exitArcs, arcs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, and_true, sem_mem_diff]

/-- `B_K = 1 +` the residual units carrying `x` without `y`, for the carrier of an eligible
`x` without `y`. -/
theorem sem_surplus_diff (hS : Strict n D) (b : Fin n → ℕ) (hb : PureBranch n D b)
    {x y : Fin n} (hxy : x ≠ y) (hx : x ∈ eligSet n D) :
    surplusOn D (carrierDiff n D x y) = 1 + ((residualUnits n D b).filter
      (fun u => x ∈ supp n D u.1 ∧ y ∉ supp n D u.1)).card := by
  have h1 : surplusOn D (carrierDiff n D x y) =
      ((units n D).filter (fun u => x ∈ supp n D u.1 ∧ y ∉ supp n D u.1)).card := by
    rw [sb_card_units_filter n D (fun w => x ∈ supp n D w ∧ y ∉ supp n D w)]
    symm
    refine Finset.sum_subset (fun w hw => ?_) (fun w hw hnot => ?_)
    · rw [Finset.mem_filter] at hw
      exact sem_mem_diff.mpr hw.2
    · have hni : w ∉ inner n D := fun hc => hnot (Finset.mem_filter.mpr ⟨hc, sem_mem_diff.mp hw⟩)
      rw [sb_mem_inner] at hni
      simp [fanout_eq_zero_of_ge hS w (by omega)]
  have h2 : (units n D).filter (fun u => x ∈ supp n D u.1 ∧ y ∉ supp n D u.1) =
      {(⟨b x, 0⟩ : Σ _ : ℕ, ℕ)} ∪ (residualUnits n D b).filter
        (fun u => x ∈ supp n D u.1 ∧ y ∉ supp n D u.1) := by
    ext u
    have hsub := reserved_subset hS b hb
    simp only [residualUnits, unitsPlus, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_singleton]
    constructor
    · intro hu
      by_cases hr : u ∈ reservedUnits n D b
      · left
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
        have hxv := hu.2.1
        rw [(hb v hv).2, Finset.mem_singleton] at hxv
        rw [hxv]
      · exact Or.inr ⟨⟨⟨hu.1, ⟨x, hu.2.1⟩⟩, hr⟩, hu.2⟩
    · rintro (rfl | hu)
      · have hbx := hb x hx
        refine ⟨(Finset.mem_filter.mp (hsub (Finset.mem_image.mpr ⟨x, hx, rfl⟩))).1, ?_, ?_⟩
        · rw [hbx.2]; exact Finset.mem_singleton_self x
        · rw [hbx.2, Finset.mem_singleton]; exact fun hc => hxy hc.symm
      · exact ⟨hu.1.1.1, hu.2⟩
  have h3 : (⟨b x, 0⟩ : Σ _ : ℕ, ℕ) ∉ (residualUnits n D b).filter
      (fun u => x ∈ supp n D u.1 ∧ y ∉ supp n D u.1) := by
    intro hc
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).2 (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  rw [h1, h2, Finset.singleton_union, Finset.card_insert_of_notMem h3]
  omega

/-- The first joint carrier of two labels is an OR whose operands carry one label each. -/
theorem sem_first_joint (hS : Strict n D) {x y : Fin n} (hxy : x ≠ y) {w : ℕ}
    (hw : x ∈ supp n D w ∧ y ∈ supp n D w) :
    ∃ j s, j < D.length ∧ tag D j = false ∧ x ∈ supp n D (n + j) ∧ y ∈ supp n D (n + j) ∧
      x ∈ supp n D (src D (j, s)) ∧ y ∉ supp n D (src D (j, s)) ∧
      y ∈ supp n D (src D (j, !s)) ∧ x ∉ supp n D (src D (j, !s)) := by
  classical
  have hex : ∃ u, x ∈ supp n D u ∧ y ∈ supp n D u := ⟨w, hw⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hmin : ∀ u, u < Nat.find hex → ¬ (x ∈ supp n D u ∧ y ∈ supp n D u) :=
    fun u hu => Nat.find_min hex hu
  generalize Nat.find hex = f at h1 h2 hmin
  have hlt := sem_supp_lt h1
  have hn : n ≤ f := by
    by_contra hc
    have hs : supp n D f = {⟨f, by omega⟩} := supp_input D ⟨f, by omega⟩
    rw [hs, Finset.mem_singleton] at h1 h2
    exact hxy (h1.trans h2.symm)
  obtain ⟨j, rfl⟩ : ∃ j, f = n + j := ⟨f - n, by omega⟩
  have hj : j < D.length := by omega
  obtain ⟨ha, hb, -⟩ := hS j hj
  have hna := hmin _ ha
  have hnb := hmin _ hb
  cases ht : tag D j
  · have h1' := h1
    have h2' := h2
    rw [sem_supp_or hS hj ht, Finset.mem_union] at h1' h2'
    refine ⟨j, ?_⟩
    rcases h1' with hxa | hxb
    · have hya : y ∉ supp n D (opA D j) := fun hc => hna ⟨hxa, hc⟩
      have hyb : y ∈ supp n D (opB D j) := h2'.resolve_left hya
      exact ⟨false, hj, ht, h1, h2, by simpa [src] using hxa, by simpa [src] using hya,
        by simpa [src] using hyb, by simpa [src] using fun hc => hnb ⟨hc, hyb⟩⟩
    · have hyb : y ∉ supp n D (opB D j) := fun hc => hnb ⟨hxb, hc⟩
      have hya : y ∈ supp n D (opA D j) := h2'.resolve_right hyb
      exact ⟨true, hj, ht, h1, h2, by simpa [src] using hxb, by simpa [src] using hyb,
        by simpa [src] using hya, by simpa [src] using fun hc => hna ⟨hc, hya⟩⟩
  · exfalso
    rw [sem_supp_and hS hj ht, Finset.mem_inter] at h1 h2
    exact hna ⟨h1.1, h2.1⟩

/-- Depletion set-up: if every residual unit carrying the eligible `x` also carries `c`, a
joint carrier of `x` and `c` exists, and `x` has a neighbour `z` not adjacent to `c`, then
the carrier of `x` without `c` has surplus one, no merge, exactly two exits, and one of the
exits enters an OR gate carrying `c`. -/
theorem sem_diff_two_exits (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D)
    (b : Fin n → ℕ) (hb : PureBranch n D b) {x c z : Fin n} (hxc : x ≠ c)
    (hx : x ∈ eligSet n D)
    (hres : ∀ u ∈ residualUnits n D b, x ∈ supp n D u.1 → c ∈ supp n D u.1)
    {w : ℕ} (hw : x ∈ supp n D w ∧ c ∈ supp n D w) (hxz : G x z) (hcz : ¬ G c z) :
    surplusOn D (carrierDiff n D x c) = 1 ∧ merges n D (carrierDiff n D x c) = ∅ ∧
      (exitArcs n D (carrierDiff n D x c)).card = 2 ∧
      ∃ e ∈ exitArcs n D (carrierDiff n D x c), tag D e.1 = false ∧ c ∈ supp n D (n + e.1) := by
  have hS := h.1
  have hsur : surplusOn D (carrierDiff n D x c) = 1 := by
    rw [sem_surplus_diff hS b hb hxc hx, Finset.filter_eq_empty_iff.mpr
      (fun u hu hc => hc.2 (hres u hu hc.1)), Finset.card_empty]
  have hfl := carrier_flow_diff h x c hxc
    (by rw [sem_supp_out hG hC]; exact Finset.notMem_empty x)
  rw [hsur] at hfl
  obtain ⟨j1, s1, hj1, ht1, hx1, hc1, hxs1, hcs1, -, -⟩ := sem_first_joint hS hxc hw
  have he1 : (j1, s1) ∈ exitArcs n D (carrierDiff n D x c) :=
    sem_mem_exit_diff.mpr ⟨hj1, ⟨hxs1, hcs1⟩, fun hc => hc.2 hc1⟩
  have hA : ∀ u ∈ ({c, z} : Finset (Fin n)), ∀ v ∈ ({c, z} : Finset (Fin n)), ¬ G u v := by
    intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
    · exact hG.2.1 c
    · exact hcz
    · exact fun hc => hcz (hG.1 _ _ hc)
    · exact hG.2.1 z
  obtain ⟨j2, s2, hj2, -, hx2, hn2, hd2⟩ := sem_exposure hG hS hC {c, z} hA x ⟨z, by simp, hxz⟩
  have he2 : (j2, s2) ∈ exitArcs n D (carrierDiff n D x c) :=
    sem_mem_exit_diff.mpr ⟨hj2, ⟨hx2, fun hc => Finset.disjoint_left.mp hd2 hc (by simp)⟩,
      fun hc => hn2 hc.1⟩
  have hne : (j1, s1) ≠ (j2, s2) := by
    intro heq
    rw [Prod.mk.injEq] at heq
    exact hn2 (heq.1 ▸ hx1)
  have h2 : 2 ≤ (exitArcs n D (carrierDiff n D x c)).card :=
    Finset.one_lt_card.mpr ⟨_, he1, _, he2, hne⟩
  exact ⟨hsur, Finset.card_eq_zero.mp (by omega), by omega, (j1, s1), he1, ht1, hc1⟩

/-- On the unique path of an input, every AND sibling carries every neighbour. -/
theorem sem_and_sibling_nbrs (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D)
    {i : Fin n} {j : ℕ} (hj : j < D.length) (s : Bool) (ht : tag D j = true)
    (hch : sem_Chain n D i.val (src D (j, !s))) (hf : fanout D (src D (j, !s)) = 1)
    (hout : n + j ≤ outW n D) {a : Fin n} (hia : G i a) : a ∈ supp n D (src D (j, s)) := by
  have hchg : sem_Chain n D i.val (n + j) :=
    Relation.ReflTransGen.tail hch ⟨sem_step_src hj (!s), hf⟩
  have hx0 : val D (single a) (outW n D) = false := by
    by_contra hc
    rw [Bool.not_eq_false] at hc
    exact sem_single_no_edge hG a ((hC _).mp hc)
  have hy1 : val D (sem_ins i (single a)) (outW n D) = true :=
    (hC _).mpr ⟨i, a, hia, sem_ins_self i _, by simp [sem_ins, single]⟩
  have hgy : val D (sem_ins i (single a)) (n + j) = true := by
    by_contra hc2
    rw [Bool.not_eq_true] at hc2
    have hgx : val D (single a) (n + j) = false := by
      by_contra hc3
      rw [Bool.not_eq_false] at hc3
      rw [val_mono hS _ _ (sem_ins_ge i _) _ hc3] at hc2
      exact Bool.noConfusion hc2
    have h2 := sem_dom_eq_at hS _ _ i (sem_ins_agree i (single a)) (n + j) (outW n D)
      (sem_chain_dom_at hS hchg hout) (hgx.trans hc2.symm)
    rw [hx0, hy1] at h2
    exact Bool.false_ne_true h2
  rw [sem_val_gate_src hS _ hj s, ht, gop_true, Bool.and_eq_true] at hgy
  have hind := sem_sibling_indep hS i hj s hch hf _ _ (sem_ins_agree i (single a))
  rw [hgy.1] at hind
  exact mem_supp.mpr hind

end SemDiff

/-! ## Block F: support-mask charging and witness costs -/

/-- `M` occurs as the exact mask, projected onto `P`, of some wire. -/
def sup_Occ (n : ℕ) (D : Dag) (P M : Finset (Fin n)) : Prop := ∃ w, supp n D w ∩ P = M

/-- Internal merges of the union carrier of `P` whose output mask has at least two labels. -/
def sup_big (n : ℕ) (D : Dag) (P : Finset (Fin n)) : Finset ℕ :=
  (merges n D (carrierT n D P)).filter (fun j => 2 ≤ (supp n D (n + j) ∩ P).card)

/-- Witness position for the loss of `f`: an AND position consuming `f` whose operand mask
lies inside `U` and has at most two labels. -/
def sup_Wit (n : ℕ) (D : Dag) (P U : Finset (Fin n)) (f : Fin n) (e : ℕ × Bool) : Prop :=
  e.1 < D.length ∧ tag D e.1 = true ∧ f ∈ P ∧ f ∈ supp n D (src D e) ∧
    f ∉ supp n D (n + e.1) ∧ supp n D (src D e) ∩ P ⊆ U ∧ (supp n D (src D e) ∩ P).card ≤ 2

/-- The cost unit of a witness position: its boundary arc when the output mask is empty,
its gate otherwise. -/
def sup_cost (n : ℕ) (D : Dag) (P : Finset (Fin n)) (e : ℕ × Bool) : (ℕ × Bool) ⊕ ℕ :=
  if supp n D (n + e.1) ∩ P = ∅ then Sum.inl e else Sum.inr e.1

/-- Admissible witness costs: exits whose operand mask has at most two labels, or merges
with a singleton output mask. -/
def sup_CostOK (n : ℕ) (D : Dag) (P : Finset (Fin n)) (c : (ℕ × Bool) ⊕ ℕ) : Prop :=
  Sum.elim (fun e => e ∈ exitArcs n D (carrierT n D P) ∧ (supp n D (src D e) ∩ P).card ≤ 2)
    (fun j => j ∈ merges n D (carrierT n D P) ∧ (supp n D (n + j) ∩ P).card = 1) c

section SupMask

variable {n : ℕ} {D : Dag}

theorem sup_occ_wire (P : Finset (Fin n)) (w : ℕ) : sup_Occ n D P (supp n D w ∩ P) := ⟨w, rfl⟩

theorem sup_occ_sub {P M : Finset (Fin n)} (h : sup_Occ n D P M) : M ⊆ P := by
  obtain ⟨w, rfl⟩ := h
  exact Finset.inter_subset_right

theorem sup_mem_carrier {P : Finset (Fin n)} {w : ℕ} :
    w ∈ carrierT n D P ↔ (supp n D w ∩ P).Nonempty := by
  simp only [carrierT, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    obtain ⟨v, hv⟩ := h
    exact ⟨sem_supp_lt (Finset.mem_inter.mp hv).1, v, hv⟩

/-! ### First productions are big merges -/

/-- Every occurring mask with at least two labels is the output mask of a big merge. -/
theorem sup_occ_big (hS : Strict n D) {P M : Finset (Fin n)} (hM : 2 ≤ M.card)
    (h : sup_Occ n D P M) : ∃ j ∈ sup_big n D P, supp n D (n + j) ∩ P = M := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨j, -, -, hj, hmer, -, -⟩ := sem_first_mask hS P M hM w hw
  exact ⟨j, Finset.mem_filter.mpr ⟨hmer, by rw [hj]; exact hM⟩, hj⟩

/-- A finite family of occurring masks with at least two labels needs as many big merges. -/
theorem sup_card_le_big (hS : Strict n D) (P : Finset (Fin n)) (F : Finset (Finset (Fin n)))
    (hF : ∀ M ∈ F, 2 ≤ M.card ∧ sup_Occ n D P M) : F.card ≤ (sup_big n D P).card := by
  have hsub : F ⊆ (sup_big n D P).image (fun j => supp n D (n + j) ∩ P) := by
    intro M hM
    obtain ⟨j, hj, hjM⟩ := sup_occ_big hS (hF M hM).1 (hF M hM).2
    exact Finset.mem_image.mpr ⟨j, hj, hjM⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-! ### The charging theorem for triples meeting in at most one label -/

/-- First production of an occurring triple: an occurring pair inside it, an occurring
four-set around it, or two different occurring five-sets around it. -/
theorem sup_triple_parent (hS : Strict n D) {P T : Finset (Fin n)} (hP : P.card ≤ 7)
    (hT : T.card = 3) (h : sup_Occ n D P T) :
    (∃ A, sup_Occ n D P A ∧ A.card = 2 ∧ A ⊆ T) ∨
      (∃ A, sup_Occ n D P A ∧ A.card = 4 ∧ T ⊆ A) ∨
      (∃ A B, A ≠ B ∧ sup_Occ n D P A ∧ sup_Occ n D P B ∧ A.card = 5 ∧ B.card = 5 ∧
        T ⊆ A ∧ T ⊆ B ∧ A ∩ B = T) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨j, hj, -, hjT, -, -, hpar⟩ := sem_first_mask hS P T (by omega) w hw
  have hoA : sup_Occ n D P (supp n D (opA D j) ∩ P) := sup_occ_wire P _
  have hoB : sup_Occ n D P (supp n D (opB D j) ∩ P) := sup_occ_wire P _
  rcases hpar with ⟨ht, hA, hB⟩ | ⟨-, hA, hB, hun, -, -⟩
  · have hAB : (supp n D (opA D j) ∩ P) ∩ (supp n D (opB D j) ∩ P) = T := by
      rw [← hjT, sem_supp_and hS hj ht]
      ext v
      simp only [Finset.mem_inter]
      tauto
    generalize supp n D (opA D j) ∩ P = A at hoA hA hAB
    generalize supp n D (opB D j) ∩ P = B at hoB hB hAB
    have hcA := Finset.card_lt_card hA
    have hcB := Finset.card_lt_card hB
    have hu : (A ∪ B).card ≤ 7 :=
      (Finset.card_le_card (Finset.union_subset (sup_occ_sub hoA) (sup_occ_sub hoB))).trans hP
    have hie := Finset.card_union_add_card_inter A B
    rw [hAB] at hie
    by_cases h4 : A.card = 4
    · exact Or.inr (Or.inl ⟨A, hoA, h4, hA.subset⟩)
    by_cases h4' : B.card = 4
    · exact Or.inr (Or.inl ⟨B, hoB, h4', hB.subset⟩)
    refine Or.inr (Or.inr ⟨A, B, ?_, hoA, hoB, by omega, by omega, hA.subset, hB.subset, hAB⟩)
    intro hEq
    rw [hEq, Finset.inter_self] at hAB
    rw [hAB] at hcB
    omega
  · generalize supp n D (opA D j) ∩ P = A at hoA hA hun
    generalize supp n D (opB D j) ∩ P = B at hoB hB hun
    have hcA := Finset.card_lt_card hA
    have hcB := Finset.card_lt_card hB
    have hc := Finset.card_union_le A B
    rw [hun] at hc
    by_cases h2 : A.card = 2
    · exact Or.inl ⟨A, hoA, h2, hA.subset⟩
    · exact Or.inl ⟨B, hoB, by omega, hB.subset⟩

/-- Six-label form (stars of a K4 on six secant labels): the first production of an
occurring triple has an occurring pair inside it or an occurring four-set around it. -/
theorem sup_triple_parent_six (hS : Strict n D) {P T : Finset (Fin n)} (hP : P.card ≤ 6)
    (hT : T.card = 3) (h : sup_Occ n D P T) :
    (∃ A, sup_Occ n D P A ∧ A.card = 2 ∧ A ⊆ T) ∨
      (∃ A, sup_Occ n D P A ∧ A.card = 4 ∧ T ⊆ A) := by
  rcases sup_triple_parent hS (by omega) hT h with h2 | h4 |
    ⟨A, B, -, hoA, hoB, hcA, hcB, -, -, hAB⟩
  · exact Or.inl h2
  · exact Or.inr h4
  · exfalso
    have hu := (Finset.card_le_card
      (Finset.union_subset (sup_occ_sub hoA) (sup_occ_sub hoB))).trans hP
    have hie := Finset.card_union_add_card_inter A B
    rw [hAB] at hie
    omega

theorem sup_pair_unique {T T' A : Finset (Fin n)} (hA : A.card = 2) (h1 : A ⊆ T)
    (h2 : A ⊆ T') (hint : T ≠ T' → (T ∩ T').card ≤ 1) : T = T' := by
  by_contra hne
  have h3 := Finset.card_le_card (Finset.subset_inter h1 h2)
  have h4 := hint hne
  omega

theorem sup_four_unique {T T' A : Finset (Fin n)} (hT : T.card = 3) (hT' : T'.card = 3)
    (hA : A.card = 4) (h1 : T ⊆ A) (h2 : T' ⊆ A) (hint : T ≠ T' → (T ∩ T').card ≤ 1) :
    T = T' := by
  by_contra hne
  have h3 := Finset.card_le_card (Finset.union_subset h1 h2)
  have h4 := Finset.card_union_add_card_inter T T'
  have h5 := hint hne
  omega

theorem sup_five_cap {T1 T2 T3 A : Finset (Fin n)} (h1 : T1.card = 3) (h2 : T2.card = 3)
    (h3 : T3.card = 3) (hA : A.card ≤ 5) (s1 : T1 ⊆ A) (s2 : T2 ⊆ A) (s3 : T3 ⊆ A)
    (i12 : (T1 ∩ T2).card ≤ 1) (i13 : (T1 ∩ T3).card ≤ 1) (i23 : (T2 ∩ T3).card ≤ 1) :
    False := by
  have hu := Finset.card_le_card (Finset.union_subset (Finset.union_subset s1 s2) s3)
  have e1 := Finset.card_union_add_card_inter T1 T2
  have e2 := Finset.card_union_add_card_inter (T1 ∪ T2) T3
  have e3 : ((T1 ∪ T2) ∩ T3).card ≤ (T1 ∩ T3).card + (T2 ∩ T3).card := by
    rw [Finset.union_inter_distrib_right]
    exact Finset.card_union_le _ _
  omega

/-- Auxiliary masks: a family `L` of occurring triples pairwise meeting in at most one label,
on at most seven labels, has at least as many occurring auxiliary masks, each a pair inside
a target or a set of four or five labels. Doubled integer charges: two per pair or four-set,
one per five-set. -/
theorem sup_aux_exists (hS : Strict n D) {P : Finset (Fin n)} (hP : P.card ≤ 7)
    (L : Finset (Finset (Fin n))) (h3 : ∀ T ∈ L, T.card = 3 ∧ sup_Occ n D P T)
    (hint : ∀ T ∈ L, ∀ T' ∈ L, T ≠ T' → (T ∩ T').card ≤ 1) :
    ∃ Aux : Finset (Finset (Fin n)), L.card ≤ Aux.card ∧ ∀ A ∈ Aux, sup_Occ n D P A ∧
      ((A.card = 2 ∧ ∃ T ∈ L, A ⊆ T) ∨ A.card = 4 ∨ A.card = 5) := by
  classical
  refine ⟨P.powerset.filter (fun A => sup_Occ n D P A ∧
      ((A.card = 2 ∧ ∃ T ∈ L, A ⊆ T) ∨ A.card = 4 ∨ A.card = 5)), ?_,
    fun A hA => (Finset.mem_filter.mp hA).2⟩
  generalize hAux : P.powerset.filter (fun A => sup_Occ n D P A ∧
      ((A.card = 2 ∧ ∃ T ∈ L, A ⊆ T) ∨ A.card = 4 ∨ A.card = 5)) = Aux
  have hmem : ∀ A, sup_Occ n D P A →
      ((A.card = 2 ∧ ∃ T ∈ L, A ⊆ T) ∨ A.card = 4 ∨ A.card = 5) → A ∈ Aux := by
    intro A h1 h2
    rw [← hAux]
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (sup_occ_sub h1), h1, h2⟩
  have hprop : ∀ A ∈ Aux, (A.card = 2 ∧ ∃ T ∈ L, A ⊆ T) ∨ A.card = 4 ∨ A.card = 5 := by
    intro A hA
    rw [← hAux] at hA
    exact (Finset.mem_filter.mp hA).2.2
  have hrow : ∀ T ∈ L, 2 ≤ ∑ A ∈ Aux,
      (if A.card = 5 then (if T ⊆ A then 1 else 0) else (if A ⊆ T ∨ T ⊆ A then 2 else 0)) := by
    intro T hT
    rcases sup_triple_parent hS hP (h3 T hT).1 (h3 T hT).2 with
      ⟨A, ho, hc, hs⟩ | ⟨A, ho, hc, hs⟩ | ⟨A, B, hne, hoA, hoB, hcA, hcB, hsA, hsB, -⟩
    · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (hmem A ho (Or.inl ⟨hc, T, hT, hs⟩)))
      simp [hc, hs]
    · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (hmem A ho (Or.inr (Or.inl hc))))
      simp [hc, hs]
    · have hsub : ({A, B} : Finset (Finset (Fin n))) ⊆ Aux := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hmem _ hoA (Or.inr (Or.inr hcA))
        · exact hmem _ hoB (Or.inr (Or.inr hcB))
      refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
      rw [Finset.sum_pair hne]
      simp [hcA, hcB, hsA, hsB]
  have hcol : ∀ A ∈ Aux, ∑ T ∈ L,
      (if A.card = 5 then (if T ⊆ A then 1 else 0) else (if A ⊆ T ∨ T ⊆ A then 2 else 0)) ≤ 2 := by
    intro A hA
    by_cases h5 : A.card = 5
    · have hsum : ∑ T ∈ L, (if A.card = 5 then (if T ⊆ A then 1 else 0)
          else (if A ⊆ T ∨ T ⊆ A then 2 else 0)) = (L.filter (fun T => T ⊆ A)).card := by
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl (fun T _ => by simp [h5])
      rw [hsum]
      by_contra hgt
      obtain ⟨T1, T2, T3, m1, m2, m3, n12, n13, n23⟩ :=
        Finset.two_lt_card_iff.mp (show 2 < (L.filter (fun T => T ⊆ A)).card by omega)
      rw [Finset.mem_filter] at m1 m2 m3
      exact sup_five_cap (h3 _ m1.1).1 (h3 _ m2.1).1 (h3 _ m3.1).1 h5.le m1.2 m2.2 m3.2
        (hint _ m1.1 _ m2.1 n12) (hint _ m1.1 _ m3.1 n13) (hint _ m2.1 _ m3.1 n23)
    · have hsum : ∑ T ∈ L, (if A.card = 5 then (if T ⊆ A then 1 else 0)
          else (if A ⊆ T ∨ T ⊆ A then 2 else 0)) =
          2 * (L.filter (fun T => A ⊆ T ∨ T ⊆ A)).card := by
        rw [Finset.card_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun T _ => by simp [h5])
      rw [hsum]
      have hle : (L.filter (fun T => A ⊆ T ∨ T ⊆ A)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro T hT T' hT'
        rw [Finset.mem_filter] at hT hT'
        have c3 := (h3 T hT.1).1
        have c3' := (h3 T' hT'.1).1
        rcases hprop A hA with ⟨h2, -⟩ | h4 | h5'
        · have e1 : A ⊆ T := hT.2.resolve_right (fun h => by
            have := Finset.card_le_card h; omega)
          have e2 : A ⊆ T' := hT'.2.resolve_right (fun h => by
            have := Finset.card_le_card h; omega)
          exact sup_pair_unique h2 e1 e2 (hint T hT.1 T' hT'.1)
        · have e1 : T ⊆ A := hT.2.resolve_left (fun h => by
            have := Finset.card_le_card h; omega)
          have e2 : T' ⊆ A := hT'.2.resolve_left (fun h => by
            have := Finset.card_le_card h; omega)
          exact sup_four_unique c3 c3' h4 e1 e2 (hint T hT.1 T' hT'.1)
        · exact absurd h5' h5
      omega
  have h1 := Finset.card_nsmul_le_sum L _ 2 hrow
  have h2 := Finset.sum_le_card_nsmul Aux _ 2 hcol
  rw [Finset.sum_comm] at h1
  simp only [smul_eq_mul] at h1 h2
  omega

/-- The charging theorem: `m` occurring triples pairwise meeting in at most one label, on at
most seven labels, give `2 * m` big merges; further occurring masks outside the charged
classes (not a target, not of size four or five, and if a pair then inside no target) are
counted on top. -/
theorem sup_charge (hS : Strict n D) {P : Finset (Fin n)} (hP : P.card ≤ 7)
    (L : Finset (Finset (Fin n))) (h3 : ∀ T ∈ L, T.card = 3 ∧ sup_Occ n D P T)
    (hint : ∀ T ∈ L, ∀ T' ∈ L, T ≠ T' → (T ∩ T').card ≤ 1)
    (X : Finset (Finset (Fin n)))
    (hX : ∀ M ∈ X, sup_Occ n D P M ∧ 2 ≤ M.card ∧ M ∉ L ∧ M.card ≠ 4 ∧ M.card ≠ 5 ∧
      (M.card = 2 → ∀ T ∈ L, ¬ M ⊆ T)) :
    2 * L.card + X.card ≤ (sup_big n D P).card := by
  classical
  obtain ⟨Aux, hcard, hAux⟩ := sup_aux_exists hS hP L h3 hint
  have hd1 : Disjoint L Aux := by
    rw [Finset.disjoint_left]
    intro T hT hTA
    have := (h3 T hT).1
    rcases (hAux T hTA).2 with ⟨h, -⟩ | h | h <;> omega
  have hd2 : Disjoint (L ∪ Aux) X := by
    rw [Finset.disjoint_left]
    intro M hM hMX
    obtain ⟨-, -, hnL, hn4, hn5, hno⟩ := hX M hMX
    rcases Finset.mem_union.mp hM with h | h
    · exact hnL h
    · rcases (hAux M h).2 with ⟨h2, T, hT, hs⟩ | h4 | h5
      · exact hno h2 T hT hs
      · exact hn4 h4
      · exact hn5 h5
  have hle := sup_card_le_big hS P ((L ∪ Aux) ∪ X) (by
    intro M hM
    rcases Finset.mem_union.mp hM with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact ⟨by have := (h3 M h).1; omega, (h3 M h).2⟩
      · refine ⟨?_, (hAux M h).1⟩
        rcases (hAux M h).2 with ⟨h, -⟩ | h | h <;> omega
    · exact ⟨(hX M h).2.1, (hX M h).1⟩)
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hle
  omega

/-! ### Witness positions for missing masks -/

/-- A witness for the loss of `f ∈ U`, from exposure on an independent set containing
`P \ U`: `U` has at most two labels, or is a triple that occurs on no wire. -/
theorem sup_wit_exists {G : Fin n → Fin n → Prop} (hG : sem_Gr G) (hS : Strict n D)
    (hC : sem_Comp n G D) {P U X : Finset (Fin n)} (hUP : U ⊆ P)
    (hU : U.card ≤ 2 ∨ (U.card = 3 ∧ ¬ sup_Occ n D P U))
    (hX : ∀ a ∈ X, ∀ b ∈ X, ¬ G a b) (hPX : P \ U ⊆ X) {f : Fin n} (hf : f ∈ U)
    (hnb : ∃ a ∈ X, G f a) : ∃ e, sup_Wit n D P U f e := by
  obtain ⟨j, s, hj, ht, h1, h2, hd⟩ := sem_exposure hG hS hC X hX f hnb
  have hsub : supp n D (src D (j, s)) ∩ P ⊆ U := by
    intro v hv
    rw [Finset.mem_inter] at hv
    by_contra hvU
    exact Finset.disjoint_left.mp hd hv.1 (hPX (Finset.mem_sdiff.mpr ⟨hv.2, hvU⟩))
  refine ⟨(j, s), hj, ht, hUP hf, h1, h2, hsub, ?_⟩
  rcases hU with hU | ⟨hU3, hmiss⟩
  · exact (Finset.card_le_card hsub).trans hU
  · have hne : supp n D (src D (j, s)) ∩ P ≠ U := fun h => hmiss ⟨_, h⟩
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    omega

/-- The output mask of a witness gate lies in the operand mask without the lost label. -/
theorem sup_wit_out (hS : Strict n D) {P U : Finset (Fin n)} {f : Fin n} {e : ℕ × Bool}
    (h : sup_Wit n D P U f e) :
    supp n D (n + e.1) ∩ P ⊆ (supp n D (src D e) ∩ P).erase f := by
  obtain ⟨hj, ht, -, -, h2, -, -⟩ := h
  intro v hv
  rw [Finset.mem_inter] at hv
  rw [Finset.mem_erase, Finset.mem_inter]
  exact ⟨fun hvf => h2 (hvf ▸ hv.1), sem_supp_and_sub hS hj ht e.2 hv.1, hv.2⟩

/-- When no pair inside `U` containing `f` occurs, the witness operand mask is `{f}`. -/
theorem sup_wit_single {P U : Finset (Fin n)} {f : Fin n} {e : ℕ × Bool}
    (h : sup_Wit n D P U f e)
    (hno : ∀ M, M ⊆ U → M.card = 2 → f ∈ M → ¬ sup_Occ n D P M) :
    supp n D (src D e) ∩ P = {f} := by
  obtain ⟨-, -, hfP, h1, -, hsub, hc⟩ := h
  have hfm : f ∈ supp n D (src D e) ∩ P := Finset.mem_inter.mpr ⟨h1, hfP⟩
  have hc2 : (supp n D (src D e) ∩ P).card ≠ 2 :=
    fun h2 => hno _ hsub h2 hfm (sup_occ_wire P _)
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hfm)
    (by rw [Finset.card_singleton]; omega)).symm

theorem sup_cost_inl {P : Finset (Fin n)} {e e0 : ℕ × Bool}
    (h : sup_cost n D P e = Sum.inl e0) : e = e0 ∧ supp n D (n + e.1) ∩ P = ∅ := by
  unfold sup_cost at h
  split_ifs at h with h0
  exact ⟨Sum.inl.inj h, h0⟩

theorem sup_cost_inr {P : Finset (Fin n)} {e : ℕ × Bool} {j : ℕ}
    (h : sup_cost n D P e = Sum.inr j) : e.1 = j ∧ (supp n D (n + e.1) ∩ P).Nonempty := by
  unfold sup_cost at h
  split_ifs at h with h0
  exact ⟨Sum.inr.inj h, Finset.nonempty_iff_ne_empty.mpr h0⟩

/-- The cost of a witness is admissible: an exit of the carrier of `P` with operand mask of
at most two labels, or a merge of that carrier with a singleton output mask. -/
theorem sup_cost_ok (hS : Strict n D) {P U : Finset (Fin n)} {f : Fin n} {e : ℕ × Bool}
    (h : sup_Wit n D P U f e) : sup_CostOK n D P (sup_cost n D P e) := by
  have hout := sup_wit_out hS h
  obtain ⟨hj, ht, hfP, h1, -, -, hc⟩ := h
  have hfm : f ∈ supp n D (src D e) ∩ P := Finset.mem_inter.mpr ⟨h1, hfP⟩
  unfold sup_cost
  split_ifs with h0
  · show e ∈ exitArcs n D (carrierT n D P) ∧ (supp n D (src D e) ∩ P).card ≤ 2
    refine ⟨?_, hc⟩
    rw [exitArcs, Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_univ _⟩,
      sup_mem_carrier.mpr ⟨f, hfm⟩, ?_⟩
    rw [sup_mem_carrier, h0]
    exact Finset.not_nonempty_empty
  · show e.1 ∈ merges n D (carrierT n D P) ∧ (supp n D (n + e.1) ∩ P).card = 1
    have hne : (supp n D (n + e.1) ∩ P).Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
    have hle := Finset.card_le_card hout
    rw [Finset.card_erase_of_mem hfm] at hle
    have hpos := Finset.card_pos.mpr hne
    refine ⟨?_, by omega⟩
    obtain ⟨v, hv⟩ := hne
    rw [Finset.mem_inter] at hv
    have hA := sem_supp_and_sub hS hj ht false hv.1
    have hB := sem_supp_and_sub hS hj ht true hv.1
    rw [sb_src_false] at hA
    rw [sb_src_true] at hB
    rw [merges, Finset.mem_filter, Finset.mem_range]
    exact ⟨hj, sup_mem_carrier.mpr ⟨v, Finset.mem_inter.mpr hv⟩,
      sup_mem_carrier.mpr ⟨v, Finset.mem_inter.mpr ⟨hA, hv.2⟩⟩,
      sup_mem_carrier.mpr ⟨v, Finset.mem_inter.mpr ⟨hB, hv.2⟩⟩⟩

/-- Two witnesses at the same position with nonempty output mask lose the same label. -/
theorem sup_wit_same_pos (hS : Strict n D) {P U U' : Finset (Fin n)} {f f' : Fin n}
    {e : ℕ × Bool} (h : sup_Wit n D P U f e) (h' : sup_Wit n D P U' f' e)
    (hne : (supp n D (n + e.1) ∩ P).Nonempty) : f = f' := by
  by_contra hff
  obtain ⟨q, hq⟩ := hne
  have h1 := sup_wit_out hS h hq
  have h2 := sup_wit_out hS h' hq
  rw [Finset.mem_erase] at h1 h2
  have hsub : ({q, f, f'} : Finset (Fin n)) ⊆ supp n D (src D e) ∩ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx <;> rw [hx]
    · exact h1.2
    · exact Finset.mem_inter.mpr ⟨h.2.2.2.1, h.2.2.1⟩
    · exact Finset.mem_inter.mpr ⟨h'.2.2.2.1, h'.2.2.1⟩
  have hc := Finset.card_le_card hsub
  have h3 : ({q, f, f'} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hff]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h1.1, h2.1⟩
  have := h.2.2.2.2.2.2
  omega

/-- Witnesses confined to disjoint label sets have different costs. -/
theorem sup_cost_ne_of_disjoint (hS : Strict n D) {P U U' : Finset (Fin n)} {f f' : Fin n}
    {e e' : ℕ × Bool} (h : sup_Wit n D P U f e) (h' : sup_Wit n D P U' f' e')
    (hd : Disjoint U U') : sup_cost n D P e ≠ sup_cost n D P e' := by
  intro heq
  have hfm : f ∈ supp n D (src D e) ∩ P := Finset.mem_inter.mpr ⟨h.2.2.2.1, h.2.2.1⟩
  by_cases h0 : supp n D (n + e.1) ∩ P = ∅
  · have hc : sup_cost n D P e = Sum.inl e := by simp [sup_cost, h0]
    rw [hc] at heq
    have he := (sup_cost_inl heq.symm).1
    subst he
    exact Finset.disjoint_left.mp hd (h.2.2.2.2.2.1 hfm) (h'.2.2.2.2.2.1 hfm)
  · have hc : sup_cost n D P e = Sum.inr e.1 := by simp [sup_cost, h0]
    rw [hc] at heq
    have he := (sup_cost_inr heq.symm).1
    obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    have q1 := Finset.mem_of_mem_erase (sup_wit_out hS h hq)
    rw [← he] at hq
    have q2 := Finset.mem_of_mem_erase (sup_wit_out hS h' hq)
    exact Finset.disjoint_left.mp hd (h.2.2.2.2.2.1 q1) (h'.2.2.2.2.2.1 q2)

/-- A witness whose operand mask is the singleton of its label shares its cost with no
witness of another label. -/
theorem sup_cost_ne_of_single (hS : Strict n D) {P U U' : Finset (Fin n)} {f f' : Fin n}
    {e e' : ℕ × Bool} (h : sup_Wit n D P U f e) (h' : sup_Wit n D P U' f' e')
    (hs : supp n D (src D e) ∩ P = {f}) (hff : f ≠ f') :
    sup_cost n D P e ≠ sup_cost n D P e' := by
  intro heq
  have h0 : supp n D (n + e.1) ∩ P = ∅ := by
    have hout := sup_wit_out hS h
    rw [hs, Finset.erase_singleton] at hout
    exact Finset.subset_empty.mp hout
  have hc : sup_cost n D P e = Sum.inl e := by simp [sup_cost, h0]
  rw [hc] at heq
  have he := (sup_cost_inl heq.symm).1
  subst he
  have hm : f' ∈ supp n D (src D e') ∩ P := Finset.mem_inter.mpr ⟨h'.2.2.2.1, h'.2.2.1⟩
  rw [hs, Finset.mem_singleton] at hm
  exact hff hm.symm

/-- Fibre bound: one cost unit witnesses at most two labels, also across different sets. -/
theorem sup_fibre_le (hS : Strict n D) {P : Finset (Fin n)} (Lab : Finset (Fin n))
    (U : Fin n → Finset (Fin n)) (wit : Fin n → ℕ × Bool)
    (hwit : ∀ f ∈ Lab, sup_Wit n D P (U f) f (wit f)) (c : (ℕ × Bool) ⊕ ℕ) :
    (Lab.filter (fun f => sup_cost n D P (wit f) = c)).card ≤ 2 := by
  rcases c with e0 | j0
  · by_cases hne : (Lab.filter (fun f => sup_cost n D P (wit f) = Sum.inl e0)).Nonempty
    · obtain ⟨f0, hf0⟩ := hne
      rw [Finset.mem_filter] at hf0
      have hcard := (hwit f0 hf0.1).2.2.2.2.2.2
      rw [(sup_cost_inl hf0.2).1] at hcard
      refine le_trans (Finset.card_le_card ?_) hcard
      intro f hf
      rw [Finset.mem_filter] at hf
      have hw := hwit f hf.1
      rw [(sup_cost_inl hf.2).1] at hw
      exact Finset.mem_inter.mpr ⟨hw.2.2.2.1, hw.2.2.1⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      simp
  · have hinj : Set.InjOn (fun f => (wit f).2)
        (Lab.filter (fun f => sup_cost n D P (wit f) = Sum.inr j0) : Set (Fin n)) := by
      intro f hf f' hf' hs
      rw [Finset.mem_coe, Finset.mem_filter] at hf hf'
      obtain ⟨h1, hn1⟩ := sup_cost_inr hf.2
      obtain ⟨h1', -⟩ := sup_cost_inr hf'.2
      have hee : wit f = wit f' := Prod.ext (h1.trans h1'.symm) hs
      have hw' := hwit f' hf'.1
      rw [← hee] at hw'
      exact sup_wit_same_pos hS (hwit f hf.1) hw' hn1
    have hle := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset Bool))
      (fun f => (wit f).2) (fun _ _ => Finset.mem_univ _) hinj
    simpa using hle

/-- `k` witnessed labels need at least `k / 2` distinct cost units, in doubled form. -/
theorem sup_wit_card (hS : Strict n D) {P : Finset (Fin n)} (Lab : Finset (Fin n))
    (U : Fin n → Finset (Fin n)) (wit : Fin n → ℕ × Bool)
    (hwit : ∀ f ∈ Lab, sup_Wit n D P (U f) f (wit f)) :
    Lab.card ≤ 2 * (Lab.image (fun f => sup_cost n D P (wit f))).card :=
  Finset.card_le_mul_card_image Lab 2 (fun c _ => sup_fibre_le hS Lab U wit hwit c)

/-- Sharpened form: labels whose witness operand mask is their own singleton need one cost
unit each, shared with no other label. -/
theorem sup_wit_card_single (hS : Strict n D) {P : Finset (Fin n)} (Lab S : Finset (Fin n))
    (U : Fin n → Finset (Fin n)) (wit : Fin n → ℕ × Bool)
    (hwit : ∀ f ∈ Lab, sup_Wit n D P (U f) f (wit f)) (hSL : S ⊆ Lab)
    (hsing : ∀ f ∈ S, supp n D (src D (wit f)) ∩ P = {f}) :
    2 * S.card + (Lab \ S).card ≤
      2 * (Lab.image (fun f => sup_cost n D P (wit f))).card := by
  have h1 : (S.image (fun f => sup_cost n D P (wit f))).card = S.card :=
    Finset.card_image_of_injOn (fun f hf f' hf' heq => by
      by_contra hne
      exact sup_cost_ne_of_single hS (hwit f (hSL hf)) (hwit f' (hSL hf')) (hsing f hf) hne heq)
  have h2 := sup_wit_card hS (Lab \ S) U wit (fun f hf => hwit f (Finset.mem_sdiff.mp hf).1)
  have hd : Disjoint (S.image (fun f => sup_cost n D P (wit f)))
      ((Lab \ S).image (fun f => sup_cost n D P (wit f))) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc1
    obtain ⟨f', hf', heq⟩ := Finset.mem_image.mp hc2
    rw [Finset.mem_sdiff] at hf'
    exact sup_cost_ne_of_single hS (hwit f (hSL hf)) (hwit f' hf'.1) (hsing f hf)
      (fun h => hf'.2 (h ▸ hf)) heq.symm
  have h3 : (S.image (fun f => sup_cost n D P (wit f)) ∪
      (Lab \ S).image (fun f => sup_cost n D P (wit f))).card ≤
      (Lab.image (fun f => sup_cost n D P (wit f))).card :=
    Finset.card_le_card (Finset.union_subset (Finset.image_subset_image hSL)
      (Finset.image_subset_image Finset.sdiff_subset))
  rw [Finset.card_union_of_disjoint hd, h1] at h3
  omega

/-! ### The three disjoint charge classes -/

/-- Big merges, exits with operand mask of at least three labels, and admissible witness
costs are pairwise disjoint charges against `e_P + M_P`. -/
theorem sup_master (P : Finset (Fin n)) (E : Finset (ℕ × Bool))
    (hE : ∀ e ∈ E, e ∈ exitArcs n D (carrierT n D P) ∧ 3 ≤ (supp n D (src D e) ∩ P).card)
    (C : Finset ((ℕ × Bool) ⊕ ℕ)) (hC : ∀ c ∈ C, sup_CostOK n D P c) :
    (sup_big n D P).card + E.card + C.card ≤
      (exitArcs n D (carrierT n D P)).card + (merges n D (carrierT n D P)).card := by
  have hl : ∀ e ∈ C.toLeft, e ∈ exitArcs n D (carrierT n D P) ∧
      (supp n D (src D e) ∩ P).card ≤ 2 := fun e he => hC _ (Finset.mem_toLeft.mp he)
  have hr : ∀ j ∈ C.toRight, j ∈ merges n D (carrierT n D P) ∧
      (supp n D (n + j) ∩ P).card = 1 := fun j hj => hC _ (Finset.mem_toRight.mp hj)
  have h1 : E.card + C.toLeft.card ≤ (exitArcs n D (carrierT n D P)).card := by
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card (fun e he => ?_)
      rcases Finset.mem_union.mp he with h | h
      · exact (hE e h).1
      · exact (hl e h).1
    · rw [Finset.disjoint_left]
      intro e h1 h2
      have a := (hE e h1).2
      have b := (hl e h2).2
      omega
  have h2 : (sup_big n D P).card + C.toRight.card ≤ (merges n D (carrierT n D P)).card := by
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card (fun j hj => ?_)
      rcases Finset.mem_union.mp hj with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (hr j h).1
    · rw [Finset.disjoint_left]
      intro j h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (hr j h2).2
      omega
  have h3 := Finset.card_toLeft_add_card_toRight (u := C)
  omega

/-- Counting form: big merges and large-mask exits, doubled, plus two for every label of
`S` (singleton witness masks) and one for every other witnessed label, against twice
`e_P + M_P`. Take `S = ∅` when no singleton witness is known. -/
theorem sup_count (hS : Strict n D) (P : Finset (Fin n)) (E : Finset (ℕ × Bool))
    (hE : ∀ e ∈ E, e ∈ exitArcs n D (carrierT n D P) ∧ 3 ≤ (supp n D (src D e) ∩ P).card)
    (Lab S : Finset (Fin n)) (U : Fin n → Finset (Fin n)) (wit : Fin n → ℕ × Bool)
    (hwit : ∀ f ∈ Lab, sup_Wit n D P (U f) f (wit f)) (hSL : S ⊆ Lab)
    (hsing : ∀ f ∈ S, supp n D (src D (wit f)) ∩ P = {f}) :
    2 * ((sup_big n D P).card + E.card) + 2 * S.card + (Lab \ S).card ≤
      2 * ((exitArcs n D (carrierT n D P)).card + (merges n D (carrierT n D P)).card) := by
  have h1 := sup_wit_card_single hS Lab S U wit hwit hSL hsing
  have h2 := sup_master P E hE (Lab.image (fun f => sup_cost n D P (wit f))) (by
    intro c hc
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc
    exact sup_cost_ok hS (hwit f hf))
  omega

/-- Assigned exits: ineligible labels with at least three neighbours in `P` give distinct
boundary arcs of the carrier of `P` whose operand masks have at least three labels. -/
theorem sup_assigned_exits {G : Fin n → Fin n → Prop} (hG : sem_Gr G) (h : StrictLive n D)
    (hC : sem_Comp n G D) (P I : Finset (Fin n))
    (hI : ∀ i ∈ I, i ∈ ineligSet n D ∧
      ∃ N : Finset (Fin n), N ⊆ P ∧ 3 ≤ N.card ∧ ∀ a ∈ N, G i a) :
    ∃ E : Finset (ℕ × Bool), E.card = I.card ∧ ∀ e ∈ E,
      e ∈ exitArcs n D (carrierT n D P) ∧ 3 ≤ (supp n D (src D e) ∩ P).card := by
  classical
  have hex : ∀ i : Fin n, ∃ e : ℕ × Bool, i ∈ I → e.1 < D.length ∧
      supp n D (src D e) = {i} ∧ supp n D (n + e.1) = ∅ ∧
      ∀ a, G i a → a ∈ supp n D (src D (e.1, !e.2)) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨e, h1, -, h3, h4, h5, -, -⟩ := sem_inelig_consumer hG h hC (hI i hi).1
      exact ⟨e, fun _ => ⟨h1, h3, h4, h5⟩⟩
    · exact ⟨(0, false), fun hc => absurd hc hi⟩
  choose g hg using hex
  refine ⟨I.image (fun i => ((g i).1, !(g i).2)), ?_, ?_⟩
  · refine Finset.card_image_of_injOn (fun i hi i' hi' heq => ?_)
    rw [Prod.mk.injEq, Bool.not_inj_iff] at heq
    have he : g i = g i' := Prod.ext heq.1 heq.2
    have h1 := (hg i hi).2.1
    rw [he, (hg i' hi').2.1] at h1
    exact (Finset.singleton_injective h1).symm
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hj, -, hout, hnb⟩ := hg i hi
    obtain ⟨N, hNP, hN3, hNG⟩ := (hI i hi).2
    have hsub : N ⊆ supp n D (src D ((g i).1, !(g i).2)) ∩ P :=
      fun a ha => Finset.mem_inter.mpr ⟨hnb a (hNG a ha), hNP ha⟩
    have hc := Finset.card_le_card hsub
    refine ⟨?_, by omega⟩
    rw [exitArcs, Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_univ _⟩,
      sup_mem_carrier.mpr (Finset.card_pos.mp (by omega)), ?_⟩
    rw [sup_mem_carrier, hout, Finset.empty_inter]
    exact Finset.not_nonempty_empty

end SupMask

/-- Heawood: projected neighbourhoods of two distinct vertices share at most one label. -/
theorem sup_hw_inter (u v : Fin 14) (h : u ≠ v) (P : Finset (Fin 14)) :
    ((Finset.univ.filter (fun z => Adj u z) ∩ P) ∩
      (Finset.univ.filter (fun z => Adj v z) ∩ P)).card ≤ 1 := by
  refine le_trans (Finset.card_le_card (fun z hz => ?_)) (common_nbr_le_one u v h)
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz.1.1, hz.2.1⟩

/-! ## Block E (part): the subdivided K4 and its two surplus bounds -/

/-- Boolean adjacency of the subdivided K4: original vertices 0..3, and the edge-vertices
4..9 for the pairs 01, 02, 03, 12, 13, 23. -/
def k4_adjB (u v : Fin 10) : Bool :=
  (([112, 400, 672, 832, 3, 5, 9, 6, 10, 12] : List ℕ).getD u.val 0).testBit v.val

/-- Adjacency of the subdivided K4. -/
abbrev k4_Adj (u v : Fin 10) : Prop := k4_adjB u v = true

theorem k4_gr : sem_Gr k4_Adj :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

section K4Generic

variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}

theorem k4_mem_carrier {T : Finset (Fin n)} {w : ℕ} :
    w ∈ carrierT n D T ↔ (supp n D w ∩ T).Nonempty := by
  simp only [carrierT, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨v, hv⟩
  exact sem_supp_lt (Finset.mem_inter.mp hv).1

theorem k4_mem_exit {T : Finset (Fin n)} {e : ℕ × Bool} : e ∈ exitArcs n D (carrierT n D T) ↔
    e.1 < D.length ∧ (supp n D (src D e) ∩ T).Nonempty ∧
      ¬ (supp n D (n + e.1) ∩ T).Nonempty := by
  simp only [exitArcs, arcs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, and_true, k4_mem_carrier]

/-- A system of assigned positions: for every ineligible label `i` an operand position of
a gate with empty support whose operand carries every neighbour of `i` and whose opposite
operand is `i`-pure; distinct ineligible labels get distinct positions. -/
def k4_Pos (n : ℕ) (G : Fin n → Fin n → Prop) (D : Dag) (pos : Fin n → ℕ × Bool) : Prop :=
  (∀ i ∈ ineligSet n D, (pos i).1 < D.length ∧ supp n D (n + (pos i).1) = ∅ ∧
    (∀ a, G i a → a ∈ supp n D (src D (pos i))) ∧
    supp n D (src D ((pos i).1, !(pos i).2)) = {i}) ∧
  ∀ i ∈ ineligSet n D, ∀ i' ∈ ineligSet n D, pos i = pos i' → i = i'

theorem k4_assigned (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D) :
    ∃ pos : Fin n → ℕ × Bool, k4_Pos n G D pos := by
  classical
  have hex : ∀ i : Fin n, ∃ e : ℕ × Bool, i ∈ ineligSet n D → (e.1 < D.length ∧
      supp n D (n + e.1) = ∅ ∧ (∀ a, G i a → a ∈ supp n D (src D e)) ∧
      supp n D (src D (e.1, !e.2)) = {i}) := by
    intro i
    by_cases hi : i ∈ ineligSet n D
    · obtain ⟨e, h1, -, h3, h4, h5, -, -⟩ := sem_inelig_consumer hG h hC hi
      exact ⟨(e.1, !e.2), fun _ => ⟨h1, h4, h5, by simpa using h3⟩⟩
    · exact ⟨(0, false), fun hc => absurd hc hi⟩
  choose pos hpos using hex
  refine ⟨pos, hpos, fun i hi i' hi' he => ?_⟩
  have h1 := (hpos i hi).2.2.2
  rw [he, (hpos i' hi').2.2.2] at h1
  exact (Finset.singleton_injective h1).symm

/-- The assigned position of `i` is an exit of every union carrier meeting a neighbour. -/
theorem k4_pos_exit {pos : Fin n → ℕ × Bool} (hpos : k4_Pos n G D pos) {i a : Fin n}
    {T : Finset (Fin n)} (hi : i ∈ ineligSet n D) (hia : G i a) (haT : a ∈ T) :
    pos i ∈ exitArcs n D (carrierT n D T) := by
  obtain ⟨h1, h2, h3, -⟩ := hpos.1 i hi
  rw [k4_mem_exit]
  refine ⟨h1, ⟨a, Finset.mem_inter.mpr ⟨h3 a hia, haT⟩⟩, ?_⟩
  rw [h2, Finset.empty_inter]
  exact Finset.not_nonempty_empty

theorem k4_exits_ge {pos : Fin n → ℕ × Bool} (hpos : k4_Pos n G D pos) (T J : Finset (Fin n))
    (hJ : ∀ i ∈ J, i ∈ ineligSet n D ∧ ∃ a ∈ T, G i a) :
    J.image pos ⊆ exitArcs n D (carrierT n D T) ∧ (J.image pos).card = J.card := by
  constructor
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hi1, a, haT, hia⟩ := hJ i hi
    exact k4_pos_exit hpos hi1 hia haT
  · exact Finset.card_image_of_injOn
      (fun i hi i' hi' he => hpos.2 i (hJ i hi).1 i' (hJ i' hi').1 he)

/-- Flow budget of a union carrier: exits plus merges plus `p` is at most `2|T| + B_+`. -/
theorem k4_budget (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D) (b : Fin n → ℕ)
    (hb : PureBranch n D b) (T : Finset (Fin n)) :
    (exitArcs n D (carrierT n D T)).card + (merges n D (carrierT n D T)).card +
      (eligSet n D).card ≤ 2 * T.card + Bplus n D := by
  have h1 := carrier_flow_union h T (by rw [sem_supp_out hG hC, Finset.empty_inter])
  have h2 := surplus_carrierT_le h.1 b hb T
  have h3 := Finset.card_le_card (Finset.inter_subset_left : T ∩ eligSet n D ⊆ T)
  omega

/-- A projected mask with two labels is produced at an internal merge. -/
theorem k4_mask_gate (hS : Strict n D) (T : Finset (Fin n)) (w : ℕ)
    (h2 : 2 ≤ (supp n D w ∩ T).card) :
    ∃ j ∈ merges n D (carrierT n D T), supp n D (n + j) ∩ T = supp n D w ∩ T := by
  obtain ⟨j, -, -, h3, h4, -, -⟩ := sem_first_mask hS T _ h2 w rfl
  exact ⟨j, h4, h3⟩

/-- Two wires carrying two different pairs of a three-label set force two merges. -/
theorem k4_pair_merges (hS : Strict n D) {T : Finset (Fin n)} (hT : T.card = 3)
    {a b c : Fin n} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {w1 w2 : ℕ} (h1a : a ∈ supp n D w1) (h1b : b ∈ supp n D w1)
    (h2a : a ∈ supp n D w2) (h2c : c ∈ supp n D w2) :
    2 ≤ (merges n D (carrierT n D T)).card := by
  have m1a : a ∈ supp n D w1 ∩ T := Finset.mem_inter.mpr ⟨h1a, ha⟩
  have m1b : b ∈ supp n D w1 ∩ T := Finset.mem_inter.mpr ⟨h1b, hb⟩
  have m2a : a ∈ supp n D w2 ∩ T := Finset.mem_inter.mpr ⟨h2a, ha⟩
  have m2c : c ∈ supp n D w2 ∩ T := Finset.mem_inter.mpr ⟨h2c, hc⟩
  have c1 : 2 ≤ (supp n D w1 ∩ T).card := Finset.one_lt_card.mpr ⟨a, m1a, b, m1b, hab⟩
  have c2 : 2 ≤ (supp n D w2 ∩ T).card := Finset.one_lt_card.mpr ⟨a, m2a, c, m2c, hac⟩
  obtain ⟨j1, hj1, e1⟩ := k4_mask_gate hS T w1 c1
  by_cases heq : supp n D w1 ∩ T = supp n D w2 ∩ T
  · have hfull : supp n D w1 ∩ T = T := by
      refine Finset.eq_of_subset_of_card_le Finset.inter_subset_right ?_
      rw [hT]
      exact Finset.two_lt_card.mpr
        ⟨a, m1a, b, m1b, c, by rw [heq]; exact m2c, hab, hac, hbc⟩
    obtain ⟨j, -, -, h3, h4, -, hcase⟩ := sem_first_mask hS T T (by omega) w1 hfull
    rcases hcase with ⟨-, hA, -⟩ | ⟨-, hA, hB, hU, -, -⟩
    · exact absurd rfl (Finset.ssubset_of_ssubset_of_subset hA Finset.inter_subset_right).ne
    · have hcard : 3 ≤ (supp n D (opA D j) ∩ T).card + (supp n D (opB D j) ∩ T).card := by
        have := Finset.card_union_le (supp n D (opA D j) ∩ T) (supp n D (opB D j) ∩ T)
        rw [hU, hT] at this
        exact this
      have key : ∀ w, supp n D w ∩ T ⊂ T → 2 ≤ (supp n D w ∩ T).card →
          2 ≤ (merges n D (carrierT n D T)).card := by
        intro w hss hc2
        obtain ⟨j', hj', e'⟩ := k4_mask_gate hS T w hc2
        refine Finset.one_lt_card.mpr ⟨j, h4, j', hj', fun hjj => ?_⟩
        rw [hjj, e'] at h3
        exact hss.ne h3
      by_cases hc2 : 2 ≤ (supp n D (opA D j) ∩ T).card
      · exact key _ hA hc2
      · exact key _ hB (by omega)
  · obtain ⟨j2, hj2, e2⟩ := k4_mask_gate hS T w2 c2
    exact Finset.one_lt_card.mpr ⟨j1, hj1, j2, hj2, fun hjj => heq (by rw [← e1, ← e2, hjj])⟩

/-- A label with two ineligible neighbours and a third neighbour is consumed at three
positions. -/
theorem k4_three_cons (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D)
    {pos : Fin n → ℕ × Bool} (hpos : k4_Pos n G D pos) {u i1 i2 i3 : Fin n}
    (h1 : i1 ∈ ineligSet n D) (h2 : i2 ∈ ineligSet n D) (h12 : i1 ≠ i2) (h13 : i1 ≠ i3)
    (h23 : i2 ≠ i3) (a1 : G u i1) (a2 : G u i2) (a3 : G u i3) :
    3 ≤ (exitArcs n D (carrierT n D {u})).card := by
  have hu := Finset.mem_singleton_self u
  have m1 := k4_pos_exit hpos h1 (hG.1 _ _ a1) hu
  have m2 := k4_pos_exit hpos h2 (hG.1 _ _ a2) hu
  have hne12 : pos i1 ≠ pos i2 := fun he => h12 (hpos.2 i1 h1 i2 h2 he)
  by_cases h3 : i3 ∈ ineligSet n D
  · exact Finset.two_lt_card.mpr ⟨_, m1, _, m2, _, k4_pos_exit hpos h3 (hG.1 _ _ a3) hu, hne12,
      fun he => h13 (hpos.2 i1 h1 i3 h3 he), fun he => h23 (hpos.2 i2 h2 i3 h3 he)⟩
  · obtain ⟨j, hj, -, -, hju, -, s, s1, -, s3, -⟩ := sem_joint_meeting hG h.1 hC a3
    have m3 : (j, s) ∈ exitArcs n D (carrierT n D {u}) := sem_mem_exit1.mpr ⟨hj, s1, hju⟩
    have key : ∀ i ∈ ineligSet n D, i ≠ i3 → pos i ≠ (j, s) := by
      intro i hi hne he
      have h4 : supp n D (src D (j, !s)) = {i} := by
        have := (hpos.1 i hi).2.2.2
        rw [he] at this
        exact this
      rw [h4, Finset.mem_singleton] at s3
      exact hne s3.symm
    exact Finset.two_lt_card.mpr ⟨_, m1, _, m2, _, m3, hne12, key i1 h1 h13, key i2 h2 h23⟩

/-- Flow for an arbitrary wire set below the output: exits plus merges equal roots plus
surplus, a root being an input or a gate without an operand in the set. -/
theorem k4_flow (h : StrictLive n D) (K : Finset ℕ) (hK : K ⊆ inner n D) :
    (exitArcs n D K).card + (merges n D K).card =
      (K.filter (fun w => w < n ∨ (opA D (w - n) ∉ K ∧ opB D (w - n) ∉ K))).card +
        surplusOn D K := by
  obtain ⟨hS, hL, -⟩ := h
  have hKlt : ∀ w ∈ K, w + 1 < n + D.length := fun w hw => sb_mem_inner.mp (hK hw)
  have h1 : surplusOn D K + K.card = ((arcs D).filter (fun e => src D e ∈ K)).card := by
    rw [← sb_sum_fanout_eq hS, sb_surplus_add_card (fun w hw => hL w (hKlt w hw))]
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (arcs D).filter (fun e => src D e ∈ K)) (fun e : ℕ × Bool => n + e.1 ∈ K)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have h3 : ((arcs D).filter (fun e => src D e ∈ K ∧ n + e.1 ∈ K)).card =
      ((Finset.range D.length).filter
        (fun j => n + j ∈ K ∧ (opA D j ∈ K ∨ opB D j ∈ K))).card + (merges n D K).card := by
    rw [sb_card_arcs_filter, merges, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [sb_src_false, sb_src_true]
    by_cases hj2 : n + j ∈ K <;> by_cases ha : opA D j ∈ K <;> by_cases hb : opB D j ∈ K <;>
      simp_all
  have h4 : K.card =
      (K.filter (fun w => w < n ∨ (opA D (w - n) ∉ K ∧ opB D (w - n) ∉ K))).card +
      ((Finset.range D.length).filter
        (fun j => n + j ∈ K ∧ (opA D j ∈ K ∨ opB D j ∈ K))).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := K)
      (fun w => w < n ∨ (opA D (w - n) ∉ K ∧ opB D (w - n) ∉ K))]
    congr 1
    have himg : K.filter (fun w => ¬ (w < n ∨ (opA D (w - n) ∉ K ∧ opB D (w - n) ∉ K))) =
        ((Finset.range D.length).filter
          (fun j => n + j ∈ K ∧ (opA D j ∈ K ∨ opB D j ∈ K))).image (fun j => n + j) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hw, hn⟩
        have := hKlt w hw
        rw [not_or] at hn
        exact ⟨w - n, ⟨by omega, by rwa [Nat.add_sub_cancel' (by omega)], by tauto⟩, by omega⟩
      · rintro ⟨j, ⟨-, hj, hop⟩, rfl⟩
        refine ⟨hj, ?_⟩
        rw [Nat.add_sub_cancel_left]
        intro hc
        rcases hc with hc | hc
        · omega
        · tauto
    rw [himg, Finset.card_image_of_injective _ (add_right_injective n)]
  unfold exitArcs
  omega

/-- Wires carrying both `u` and `t`. -/
def k4_joint (n : ℕ) (D : Dag) (u t : Fin n) : Finset ℕ :=
  (Finset.range (n + D.length)).filter (fun w => u ∈ supp n D w ∧ t ∈ supp n D w)

theorem k4_mem_joint {u t : Fin n} {w : ℕ} :
    w ∈ k4_joint n D u t ↔ u ∈ supp n D w ∧ t ∈ supp n D w := by
  simp only [k4_joint, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  exact fun h => sem_supp_lt h.1

theorem k4_or_sub (hS : Strict n D) {j : ℕ} (hj : j < D.length) (ht : tag D j = false)
    (s : Bool) : supp n D (src D (j, s)) ⊆ supp n D (n + j) := by
  rw [sem_supp_or hS hj ht]
  cases s
  · rw [sb_src_false]; exact Finset.subset_union_left
  · rw [sb_src_true]; exact Finset.subset_union_right

/-- Common terminals: two labels whose carriers have no internal merge and which share a
branching carrier wire are consumed together at two distinct positions. -/
theorem k4_joint_exits (hG : sem_Gr G) (h : StrictLive n D) (hC : sem_Comp n G D)
    {u t : Fin n} (mu : merges n D (carrierT n D {u}) = ∅)
    (mt : merges n D (carrierT n D {t}) = ∅) {r : ℕ} (hru : u ∈ supp n D r)
    (hrt : t ∈ supp n D r) (hfan : 2 ≤ fanout D r) :
    ∃ e1 e2 : ℕ × Bool, e1 ≠ e2 ∧ e1 ∈ exitArcs n D (carrierT n D {u}) ∧
      e1 ∈ exitArcs n D (carrierT n D {t}) ∧ e2 ∈ exitArcs n D (carrierT n D {u}) ∧
      e2 ∈ exitArcs n D (carrierT n D {t}) := by
  have hS := h.1
  have hsub : k4_joint n D u t ⊆ inner n D := by
    intro w hw
    rw [k4_mem_joint] at hw
    rw [sb_mem_inner]
    have hlt := sem_supp_lt hw.1
    by_contra hc
    have hw2 : w = outW n D := by unfold outW; omega
    rw [hw2, sem_supp_out hG hC] at hw
    exact Finset.notMem_empty u hw.1
  have hrJ : r ∈ k4_joint n D u t := k4_mem_joint.mpr ⟨hru, hrt⟩
  have hfl := k4_flow h _ hsub
  have hM : merges n D (k4_joint n D u t) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem (fun j hj => ?_)
    rw [merges, Finset.mem_filter, Finset.mem_range] at hj
    have : j ∈ merges n D (carrierT n D {u}) := by
      rw [merges, Finset.mem_filter, Finset.mem_range]
      exact ⟨hj.1, sem_mem_carrier1.mpr (k4_mem_joint.mp hj.2.1).1,
        sem_mem_carrier1.mpr (k4_mem_joint.mp hj.2.2.1).1,
        sem_mem_carrier1.mpr (k4_mem_joint.mp hj.2.2.2).1⟩
    rw [mu] at this
    exact Finset.notMem_empty _ this
  have hroot : 1 ≤ ((k4_joint n D u t).filter (fun w => w < n ∨
      (opA D (w - n) ∉ k4_joint n D u t ∧ opB D (w - n) ∉ k4_joint n D u t))).card := by
    have hne : (k4_joint n D u t).Nonempty := ⟨r, hrJ⟩
    have hm := Finset.min'_mem _ hne
    refine Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hm, ?_⟩⟩
    by_cases hmn : (k4_joint n D u t).min' hne < n
    · exact Or.inl hmn
    · right
      have hlt := sem_supp_lt (k4_mem_joint.mp hm).1
      have hs := hS ((k4_joint n D u t).min' hne - n) (by omega)
      constructor
      · intro hc
        have := Finset.min'_le _ _ hc
        omega
      · intro hc
        have := Finset.min'_le _ _ hc
        omega
  have hsur : 1 ≤ surplusOn D (k4_joint n D u t) := by
    have := Finset.single_le_sum (f := fun w => fanout D w - 1) (fun _ _ => Nat.zero_le _) hrJ
    unfold surplusOn
    have h2 : 1 ≤ fanout D r - 1 := by omega
    exact h2.trans this
  rw [hM, Finset.card_empty] at hfl
  obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.mp (by omega :
    1 < (exitArcs n D (k4_joint n D u t)).card)
  have hexit : ∀ e ∈ exitArcs n D (k4_joint n D u t),
      e ∈ exitArcs n D (carrierT n D {u}) ∧ e ∈ exitArcs n D (carrierT n D {t}) := by
    intro e he
    simp only [exitArcs, arcs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_univ, and_true, k4_mem_joint] at he
    obtain ⟨hj, ⟨hsu, hst⟩, hnot⟩ := he
    have aux : ∀ x y : Fin n, merges n D (carrierT n D {x}) = ∅ → y ∈ supp n D (src D e) →
        y ∉ supp n D (n + e.1) → x ∉ supp n D (n + e.1) := by
      intro x y mx hy hyn hx
      cases ht : tag D e.1
      · exact hyn (k4_or_sub hS hj ht e.2 hy)
      · have hx2 := hx
        rw [sem_supp_and hS hj ht, Finset.mem_inter] at hx2
        have : e.1 ∈ merges n D (carrierT n D {x}) := by
          rw [merges, Finset.mem_filter, Finset.mem_range]
          exact ⟨hj, sem_mem_carrier1.mpr hx, sem_mem_carrier1.mpr hx2.1,
            sem_mem_carrier1.mpr hx2.2⟩
        rw [mx] at this
        exact Finset.notMem_empty _ this
    have hu : u ∉ supp n D (n + e.1) := fun hx => aux u t mu hst (fun hy => hnot ⟨hx, hy⟩) hx
    have ht : t ∉ supp n D (n + e.1) := fun hx => aux t u mt hsu (fun hy => hnot ⟨hy, hx⟩) hx
    exact ⟨sem_mem_exit1.mpr ⟨hj, hsu, hu⟩, sem_mem_exit1.mpr ⟨hj, hst, ht⟩⟩
  exact ⟨e1, e2, hne, (hexit e1 he1).1, (hexit e1 he1).2, (hexit e2 he2).1, (hexit e2 he2).2⟩

end K4Generic
end PEqualNP.Outside.L_meta_971_aux

namespace Geometry17245
set_option maxRecDepth 20000
set_option maxHeartbeats 0
abbrev V := Fin 26
abbrev R := Fin 26
abbrev L := Fin 13
abbrev K := Fin 39
def adj : Array Nat := #[0x416000,0x220a000,0x3104000,0x1882000,0x2c40000,0x1620000,0xb10000,0x588000,0x2c4000,0x162000,0x20b0000,0x1058000,0x82c000,0x20b,0x1105,0x1882,0xc41,0x1620,0xb10,0x588,0x2c4,0x162,0xb1,0x1058,0x82c,0x416]
def G (u v : V) := ((adj[u.val]?).getD 0).testBit v.val = true
instance (u v : V) : Decidable (G u v) := by unfold G; infer_instance
def left (u : V) := u.val < 13
instance (v : V) : Decidable (left v) := by unfold left; infer_instance

structure Valid (f : V → V) : Prop where
  inj : Function.Injective f
  side : ∀ v, left (f v) ↔ left v
  adj : ∀ u v, G (f u) (f v) ↔ G u v

theorem validId : Valid id := ⟨fun _ _ h => h,fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩
theorem validComp {f g : V → V} (hf : Valid f) (hg : Valid g) : Valid (g ∘ f) :=
  ⟨hg.inj.comp hf.inj,fun v => (hg.side (f v)).trans (hf.side v),
   fun u v => (hg.adj (f u) (f v)).trans (hf.adj u v)⟩
def maps : Array Nat := #[0x338bdab49ca307b9ac5a928398a418820,0x317b56939460f7372062d4941cc520c41,0x2f6ad2728c1ee6e7010316a4a0e629062,0x2d5a4e5183dcdce2e20818b5250731483,0x2b49ca307b9b9c5ec31040c5a928398a4,0x2939460f73738bdaa41882062d4941cc5,0x2728c1ee6e717b568520c410316a4a0e6,0x25183dcdce2f6ad266290620818b52507,0x2307b9b9c5ed5a4e47314831040c5a928,0x20f73738bdab49ca28398a41882062d49,0x1ee6e717b56939460941cc520c410316a,0x1cdce2f6ad2728c1ea4a0e6290620818b,0x1b9c5ed5a4e5183dcb52507314831040c,0x2f48bb1593f369c1aa3902b4144c49860,0x2d3836f48bb1593f2b4144c4986051c81,0x2b27e6d3836f48bb0c4986051c815a0a2,0x291762b27e6d3836e051c815a0a2624c3,0x2706de91762b27e6c15a0a2624c3028e4,0x24fcda706de91762a2624c3028e40ad05,0x22ec564fcda706de83028e40ad0513126,0x20dbd22ec564fcda640ad051312618147,0x1f9b4e0dbd22ec5645131261814720568,0x1d8ac9f9b4e0dbd226181472056828989,0x1b7a45d8ac9f9b4e07205682898930c0a,0x3369c1b7a45d8ac9e82898930c0a3902b,0x31593f369c1b7a45c930c0a3902b4144c,0x235cc2987ceee959a443067588ca09520,0x214c3e7774acd8d7254808860ceb11941,0x1f3bba566c6b985306504a90110c19d62,0x1d2b3635cc2987cee7588ca0952022183,0x1b1ae614c3e7774ac860ceb119412a404,0x330a61f3bba566c6a90110c19d6232825,0x30f9ddd2b3635cc28a09520221833ac46,0x2ee959b1ae614c3e6b119412a40443067,0x2cd8d730a61f3bba4c19d623282548088,0x2b98530f9ddd2b3620221833ac46504a9,0x2987ceee959b1ae6012a40443067588ca,0x27774acd8d730a61e2328254808860ceb,0x2566c6b98530f9ddc33ac46504a90110c]
def action (k : K) (i : V) : V := Fin.ofNat 26 ((((maps[k.val]?).getD 0) >>> (5*i.val)) % 32)
def GoodMap (k : K) := (∀u v:V,action k u=action k v → u=v) ∧
    (∀v : V,left (action k v) ↔ left v) ∧ ∀u v:V,G (action k u) (action k v) ↔ G u v
instance (k : K) : Decidable (GoodMap k) := by unfold GoodMap; infer_instance
theorem aut0 : GoodMap 0 := by decide +kernel
theorem aut1 : GoodMap 1 := by decide +kernel
theorem aut2 : GoodMap 2 := by decide +kernel
theorem aut3 : GoodMap 3 := by decide +kernel
theorem aut4 : GoodMap 4 := by decide +kernel
theorem aut5 : GoodMap 5 := by decide +kernel
theorem aut6 : GoodMap 6 := by decide +kernel
theorem aut7 : GoodMap 7 := by decide +kernel
theorem aut8 : GoodMap 8 := by decide +kernel
theorem aut9 : GoodMap 9 := by decide +kernel
theorem aut10 : GoodMap 10 := by decide +kernel
theorem aut11 : GoodMap 11 := by decide +kernel
theorem aut12 : GoodMap 12 := by decide +kernel
theorem aut13 : GoodMap 13 := by decide +kernel
theorem aut14 : GoodMap 14 := by decide +kernel
theorem aut15 : GoodMap 15 := by decide +kernel
theorem aut16 : GoodMap 16 := by decide +kernel
theorem aut17 : GoodMap 17 := by decide +kernel
theorem aut18 : GoodMap 18 := by decide +kernel
theorem aut19 : GoodMap 19 := by decide +kernel
theorem aut20 : GoodMap 20 := by decide +kernel
theorem aut21 : GoodMap 21 := by decide +kernel
theorem aut22 : GoodMap 22 := by decide +kernel
theorem aut23 : GoodMap 23 := by decide +kernel
theorem aut24 : GoodMap 24 := by decide +kernel
theorem aut25 : GoodMap 25 := by decide +kernel
theorem aut26 : GoodMap 26 := by decide +kernel
theorem aut27 : GoodMap 27 := by decide +kernel
theorem aut28 : GoodMap 28 := by decide +kernel
theorem aut29 : GoodMap 29 := by decide +kernel
theorem aut30 : GoodMap 30 := by decide +kernel
theorem aut31 : GoodMap 31 := by decide +kernel
theorem aut32 : GoodMap 32 := by decide +kernel
theorem aut33 : GoodMap 33 := by decide +kernel
theorem aut34 : GoodMap 34 := by decide +kernel
theorem aut35 : GoodMap 35 := by decide +kernel
theorem aut36 : GoodMap 36 := by decide +kernel
theorem aut37 : GoodMap 37 := by decide +kernel
theorem aut38 : GoodMap 38 := by decide +kernel
theorem ok (k : K) : GoodMap k := by
  fin_cases k
  · exact aut0
  · exact aut1
  · exact aut2
  · exact aut3
  · exact aut4
  · exact aut5
  · exact aut6
  · exact aut7
  · exact aut8
  · exact aut9
  · exact aut10
  · exact aut11
  · exact aut12
  · exact aut13
  · exact aut14
  · exact aut15
  · exact aut16
  · exact aut17
  · exact aut18
  · exact aut19
  · exact aut20
  · exact aut21
  · exact aut22
  · exact aut23
  · exact aut24
  · exact aut25
  · exact aut26
  · exact aut27
  · exact aut28
  · exact aut29
  · exact aut30
  · exact aut31
  · exact aut32
  · exact aut33
  · exact aut34
  · exact aut35
  · exact aut36
  · exact aut37
  · exact aut38
theorem actionValid (k : K) : Valid (action k) := by
  obtain ⟨inj,side,adj⟩ := ok k
  exact ⟨fun x y h => inj x y h,side,adj⟩
noncomputable def perm (k : K) : V ≃ V :=
  Equiv.ofBijective (action k) ⟨(actionValid k).inj,Finite.injective_iff_surjective.mp (actionValid k).inj⟩
def zoneData : Array Nat := #[0x1fff,0x3df4,0x6cf0,0xa574,0xe470,0x160b0,0x1a134,0x268d0,0x2a154,0x32194,0x3a114,0x4a464,0x4e460,0x530a4,0x8e070,0xa6850,0xaa054,0xca064,0x10a530,0x10e430,0x11a130,0x143420,0x19e030,0x2ba014,0xefa004,0x3ffe000]
def switches : Array Nat := #[0x34,0x37,0x3a,0x3d,0x40,0x36,0x39,0x3c,0x3f,0x35,0x38,0x3b,0x3e,0x34,0x4e,0x75,0x68,0x67,0x82,0x8f,0x9a,0x8d,0x5b,0x74,0x80,0x5a,0x4e,0x4e,0x9c,0xc3,0x12a,0xf7,0x208,0x15b,0x1c5,0xd0,0x16c,0xf5,0xa8,0x75,0x9c,0x75,0xea,0x138,0x1ad,0x1c7,0x2d1,0x346,0x215,0x205,0x143,0xcf,0x9c,0x9c,0x9c,0x35a,0x38c,0x1d4,0x222,0x2e5,0x3a0,0x367,0x38e,0x191,0x366,0xc3,0xc3,0x35a,0xc3,0x37b,0x38b,0x35a,0x35a,0x37b,0x3df,0x38b,0x37b,0x38b,0xea,0x35a,0xea,0xea,0x186,0x380,0x1ee,0x31f,0x381,0x3a5,0x248,0x36d,0x37f,0x12a,0x12a,0x38c,0x37b,0x12a,0x365,0x262,0x3a2,0x1ec,0x398,0x371,0x1f6,0x1e0,0x138,0x38c,0x138,0x186,0x138,0x373,0x270,0x36d,0x381,0x2fe,0x3a5,0x27b,0x38a,0x175,0x37b,0x186,0x175,0x175,0x397,0x381,0x36d,0x19c,0x3a5,0x1aa,0x2ab,0x364,0x186,0x3b8,0x186,0x186,0x186,0x3be,0x381,0x36d,0x381,0x3a5,0x3a5,0x36d,0x3b9,0x1ad,0x1d4,0x1ad,0x380,0x373,0x1ad,0x2a4,0x38e,0x399,0x22f,0x27d,0x367,0x366,0x1d4,0x1d4,0x1d4,0x3b5,0x3bf,0x1d4,0x366,0x38e,0x3c0,0x367,0x38e,0x367,0x366,0x1fb,0x38b,0x380,0x1fb,0x397,0x1fb,0x23c,0x3a6,0x286,0x374,0x30b,0x395,0x25f,0x222,0x222,0x222,0x35a,0x38c,0x366,0x222,0x35a,0x3b8,0x3bf,0x3b5,0x38c,0x366,0x262,0x262,0x38c,0x3b8,0x262,0x3bf,0x262,0x3a2,0x3a2,0x398,0x3bd,0x38c,0x398,0x270,0x38c,0x270,0x381,0x270,0x373,0x270,0x3b8,0x381,0x373,0x3be,0x38c,0x3bf,0x2a4,0x366,0x2a4,0x380,0x373,0x2a4,0x2a4,0x3b5,0x3be,0x373,0x380,0x3bf,0x366,0x2d1,0x2e5,0x2d1,0x31f,0x36d,0x38e,0x35a,0x2d1,0x3a0,0x388,0x30a,0x2f8,0x37f,0x2e5,0x2e5,0x2e5,0x35a,0x3b8,0x38e,0x35a,0x2e5,0x3a0,0x3c0,0x38e,0x3a0,0x3b5,0x31f,0x35a,0x31f,0x31f,0x36d,0x3b5,0x35a,0x31f,0x3b8,0x3b9,0x37f,0x36d,0x37f,0x348,0x38e,0x38e,0x3a6,0x3df,0x348,0x3a6,0x348,0x386,0x386,0x38e,0x386,0x3a6,0x35a,0x35a,0x35a,0x35a,0x3b8,0x3b5,0x35a,0x35a,0x3b8,0x3df,0x3b5,0x3b8,0x3b5,0x381,0x3b8,0x381,0x381,0x381,0x3be,0x381,0x3b8,0x381,0x3be,0x3be,0x3b8,0x3df,0x3be,0x3df,0x3be,0x3be,0x3be,0x3be,0x3be,0x3df,0x3be,0x3be,0x3be,0x3df,0x3df,0x3df,0x3df,0x3df,0x3df,0x3df,0x3df,0x3df,0x3df,0x3df,0x3df,0x3df,0x3df,0x3df]
def members (m : Nat) : Finset V := Finset.univ.filter fun x => m.testBit x.val
def zone (r : R) : Finset V := members ((zoneData[r.val]?).getD 0)
def line (x : L) : V := ⟨13+x.val,by omega⟩
def changeID (r : R) (x : L) := (switches[r.val*13+x.val]?).getD 0
def nextR (r : R) (x : L) : R := Fin.ofNat 26 (changeID r x / 39)
def label (r : R) (x : L) : K := Fin.ofNat 39 (changeID r x % 39)
def stored (r : R) (v : V) : Bool := ((zoneData[r.val]?).getD 0).testBit v.val
theorem memZone (r : R) (v : V) : v ∈ zone r ↔ stored r v = true := by simp [zone,members,stored]

def transOK (r : R) (x : L) (v : V) : Bool :=
  !(v == line x || (stored r v && !(decide (left v) && decide (G v (line x))))) ||
    stored (nextR r x) (action (label r x) v)
theorem tr0 : ∀ x : L, ∀ v : V, transOK 0 x v = true := by decide +kernel
theorem tr1 : ∀ x : L, ∀ v : V, transOK 1 x v = true := by decide +kernel
theorem tr2 : ∀ x : L, ∀ v : V, transOK 2 x v = true := by decide +kernel
theorem tr3 : ∀ x : L, ∀ v : V, transOK 3 x v = true := by decide +kernel
theorem tr4 : ∀ x : L, ∀ v : V, transOK 4 x v = true := by decide +kernel
theorem tr5 : ∀ x : L, ∀ v : V, transOK 5 x v = true := by decide +kernel
theorem tr6 : ∀ x : L, ∀ v : V, transOK 6 x v = true := by decide +kernel
theorem tr7 : ∀ x : L, ∀ v : V, transOK 7 x v = true := by decide +kernel
theorem tr8 : ∀ x : L, ∀ v : V, transOK 8 x v = true := by decide +kernel
theorem tr9 : ∀ x : L, ∀ v : V, transOK 9 x v = true := by decide +kernel
theorem tr10 : ∀ x : L, ∀ v : V, transOK 10 x v = true := by decide +kernel
theorem tr11 : ∀ x : L, ∀ v : V, transOK 11 x v = true := by decide +kernel
theorem tr12 : ∀ x : L, ∀ v : V, transOK 12 x v = true := by decide +kernel
theorem tr13 : ∀ x : L, ∀ v : V, transOK 13 x v = true := by decide +kernel
theorem tr14 : ∀ x : L, ∀ v : V, transOK 14 x v = true := by decide +kernel
theorem tr15 : ∀ x : L, ∀ v : V, transOK 15 x v = true := by decide +kernel
theorem tr16 : ∀ x : L, ∀ v : V, transOK 16 x v = true := by decide +kernel
theorem tr17 : ∀ x : L, ∀ v : V, transOK 17 x v = true := by decide +kernel
theorem tr18 : ∀ x : L, ∀ v : V, transOK 18 x v = true := by decide +kernel
theorem tr19 : ∀ x : L, ∀ v : V, transOK 19 x v = true := by decide +kernel
theorem tr20 : ∀ x : L, ∀ v : V, transOK 20 x v = true := by decide +kernel
theorem tr21 : ∀ x : L, ∀ v : V, transOK 21 x v = true := by decide +kernel
theorem tr22 : ∀ x : L, ∀ v : V, transOK 22 x v = true := by decide +kernel
theorem tr23 : ∀ x : L, ∀ v : V, transOK 23 x v = true := by decide +kernel
theorem tr24 : ∀ x : L, ∀ v : V, transOK 24 x v = true := by decide +kernel
theorem tr25 : ∀ x : L, ∀ v : V, transOK 25 x v = true := by decide +kernel
theorem transitions (r : R) (x : L) (v : V) :
    v = line x ∨ (v ∈ zone r ∧ ¬ (left v ∧ G v (line x))) →
    action (label r x) v ∈ zone (nextR r x) := by
  intro h
  have ok : transOK r x v = true := by
    fin_cases r
    · exact tr0 x v
    · exact tr1 x v
    · exact tr2 x v
    · exact tr3 x v
    · exact tr4 x v
    · exact tr5 x v
    · exact tr6 x v
    · exact tr7 x v
    · exact tr8 x v
    · exact tr9 x v
    · exact tr10 x v
    · exact tr11 x v
    · exact tr12 x v
    · exact tr13 x v
    · exact tr14 x v
    · exact tr15 x v
    · exact tr16 x v
    · exact tr17 x v
    · exact tr18 x v
    · exact tr19 x v
    · exact tr20 x v
    · exact tr21 x v
    · exact tr22 x v
    · exact tr23 x v
    · exact tr24 x v
    · exact tr25 x v
  apply (memZone _ _).mpr
  have premise : (v == line x || (stored r v && !(decide (left v) && decide (G v (line x))))) = true := by
    rcases h with h | ⟨h,h2⟩
    · simp [h]
    · by_cases hl : left v
      · have hg : ¬G v (line x) := fun g => h2 ⟨hl,g⟩
        simp [(memZone r v).mp h,hl,hg]
      · simp [(memZone r v).mp h,hl]
  simpa only [transOK,premise,Bool.not_true,Bool.false_or] using ok

theorem starts : ∀ v : V, left v → stored 0 v = true := by decide +kernel
def Envelope (I : Finset V) := ∃ r : R, ∃ e : V ≃ V, Valid e ∧ ∀ v∈I,e v∈zone r
theorem build (P Q : Finset V) (pts : ∀v∈P,left v) (ls : ∀v∈Q,¬left v)
    (none : ∀a∈P,∀b∈Q,¬G a b) : Envelope (P ∪ Q) := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    refine ⟨0,Equiv.refl V,validId,?_⟩
    intro v hv
    exact (memZone _ _).mpr (starts v (pts v (by simpa using hv)))
  | @insert w Q hw ih =>
    obtain ⟨r,e,good,env⟩ := ih (fun v hv => ls v (Finset.mem_insert_of_mem hv))
      (fun a ha b hb => none a ha b (Finset.mem_insert_of_mem hb))
    have right : ¬left (e w) := fun hl => ls w (Finset.mem_insert_self _ _) ((good.side _).mp hl)
    have low : 13≤(e w).val := by simpa [left] using right
    let l : L := ⟨(e w).val-13,by have := (e w).isLt; omega⟩
    have el : e w = line l := Fin.ext (by dsimp [line,l]; omega)
    let k := label r l
    refine ⟨nextR r l,e.trans (perm k), @validComp (fun x => e x) (action k) good (actionValid k),?_⟩
    intro v hv
    change action (label r l) (e v) ∈ zone (nextR r l)
    apply transitions
    rcases Finset.mem_union.mp hv with pv | qv
    · right
      refine ⟨env v (Finset.mem_union_left _ pv),?_⟩
      rintro ⟨_,a⟩
      exact none v pv w (Finset.mem_insert_self _ _) ((good.adj v w).mp (by simpa only [el] using a))
    · rcases Finset.mem_insert.mp qv with h | q
      · subst v
        exact Or.inl el
      · exact Or.inr ⟨env v (Finset.mem_union_right _ q),fun hh =>
          ls v (Finset.mem_insert_of_mem q) ((good.side v).mp hh.1)⟩

theorem envelope {I : Finset V} (ind : ∀i∈I,∀j∈I,¬G i j) : Envelope I := by
  classical
  let P := I.filter left
  let Q := I.filter fun v => ¬left v
  have union : P∪Q=I := by ext i; simp [P,Q]; tauto
  rw [←union]
  exact build P Q (fun _ h => (Finset.mem_filter.mp h).2)
    (fun _ h => (Finset.mem_filter.mp h).2)
    (fun _ h _ h' => ind _ (Finset.mem_filter.mp h).1 _ (Finset.mem_filter.mp h').1)

end Geometry17245



namespace PEqualNP.Outside.L_meta_971_aux
variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}
theorem partial_exits (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D)
    {pos : Fin n → ℕ × Bool} (hpos : k4_Pos n G D pos) (T J H : Finset (Fin n))
    (A : Fin n → Finset (Fin n))
    (incl : H ⊆ T) (hJ : ∀ i ∈ J, i ∈ ineligSet n D ∧ (∃ a ∈ T, G i a) ∧ ∀ f ∈ H, ∃ a ∈ A f, G i a)
    (hA : ∀ f ∈ H, (∀ a ∈ A f, ∀ b ∈ A f, ¬ G a b) ∧ T.erase f ⊆ A f ∧ ∃ a ∈ A f, G f a) :
    J.card + H.card ≤ (exitArcs n D (carrierT n D T)).card := by
  classical
  obtain ⟨hsub, hcard⟩ := k4_exits_ge hpos T J (fun i hi => ⟨(hJ i hi).1, (hJ i hi).2.1⟩)
  have hex : ∀ f ∈ H, ∃ e : ℕ × Bool, e.1 < D.length ∧ tag D e.1 = true ∧
      f ∈ supp n D (src D e) ∧ f ∉ supp n D (n + e.1) ∧ Disjoint (supp n D (src D e)) (A f) := by
    intro f hf
    obtain ⟨j, s, h1, h2, h4, h5, h6⟩ := sem_exposure hG hS hC (A f) (hA f hf).1 f (hA f hf).2.2
    exact ⟨(j, s), h1, h2, h4, h5, h6⟩
  choose! w hw using hex
  have hinj : Set.InjOn w H := by
    intro f hf g hg hfg
    by_contra hne
    exact Finset.disjoint_left.1 (hw f hf).2.2.2.2 (hfg ▸ (hw g hg).2.2.1)
      ((hA f hf).2.1 (Finset.mem_erase.2 ⟨fun h => hne h.symm, incl hg⟩))
  have hdis : Disjoint (J.image pos) (H.image w) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he1
    obtain ⟨f, hf, hfe⟩ := Finset.mem_image.1 he2
    obtain ⟨a, ha, hia⟩ := (hJ i hi).2.2 f hf
    exact Finset.disjoint_left.1 (hw f hf).2.2.2.2
      (hfe ▸ (hpos.1 i (hJ i hi).1).2.2.1 a hia) ha
  have hsub2 : H.image w ⊆ exitArcs n D (carrierT n D T) := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨h1, h2, h4, h5, h6⟩ := hw f hf
    refine k4_mem_exit.2 ⟨h1, ⟨f, Finset.mem_inter.2 ⟨h4, incl hf⟩⟩, ?_⟩
    rintro ⟨g, hg⟩
    rw [Finset.mem_inter] at hg
    have hgs : g ∈ supp n D (src D (w f)) := sem_supp_and_sub hS h1 h2 (w f).2 hg.1
    exact Finset.disjoint_left.1 h6 hgs
      ((hA f hf).2.1 (Finset.mem_erase.2 ⟨fun h => h5 (h ▸ hg.1), hg.2⟩))
  have := Finset.card_le_card (Finset.union_subset hsub hsub2)
  rw [Finset.card_union_of_disjoint hdis, hcard, Finset.card_image_of_injOn hinj] at this
  exact this


end PEqualNP.Outside.L_meta_971_aux
namespace Merge9800
open PEqualNP.Outside.L_meta_971_aux
variable {n : ℕ} {D : Dag}

theorem step (hS : Strict n D) {P : Finset (Fin n)} {x : Fin n} (hx : x∉P)
    {w : ℕ} (xw : x∈supp n D w) (pw : (supp n D w ∩ P).Nonempty) :
    (merges n D (carrierT n D P)).card < (merges n D (carrierT n D (insert x P))).card := by
  classical
  let mixed (v : ℕ) := x∈supp n D v ∧ (supp n D v ∩ P).Nonempty
  have existsMixed : ∃v,mixed v := ⟨w,xw,pw⟩
  have spec := Nat.find_spec existsMixed
  have minimal : ∀ v, v < Nat.find existsMixed → ¬mixed v := fun v hv => Nat.find_min existsMixed hv
  generalize Nat.find existsMixed = q at spec minimal
  obtain ⟨qx,qp⟩ := spec
  have qbound := sem_supp_lt qx
  have qlarge : n≤q := by
    by_contra! h
    have hinput : supp n D q = {⟨q,h⟩} := supp_input D ⟨q,h⟩
    obtain ⟨p,hp⟩ := qp
    obtain ⟨pm,pp⟩ := Finset.mem_inter.mp hp
    rw [hinput,Finset.mem_singleton] at pm qx
    exact hx ((qx.trans pm.symm).symm ▸ pp)
  obtain ⟨j,rfl⟩ : ∃j,q=n+j := ⟨q-n,by omega⟩
  have hj : j<D.length := by omega
  obtain ⟨al,bl,-⟩ := hS j hj
  obtain ⟨y,hy⟩ := qp
  obtain ⟨qy,yp⟩ := Finset.mem_inter.mp hy
  have lift {v : ℕ} (hv : v∈carrierT n D P) : v∈carrierT n D (insert x P) := by
    obtain ⟨a,ha⟩ := k4_mem_carrier.mp hv
    obtain ⟨am,ap⟩ := Finset.mem_inter.mp ha
    exact k4_mem_carrier.mpr ⟨a,Finset.mem_inter.mpr ⟨am,Finset.mem_insert_of_mem ap⟩⟩
  have sub : merges n D (carrierT n D P) ⊆ merges n D (carrierT n D (insert x P)) := by
    intro k hk
    obtain ⟨hr,out,oa,ob⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hr,lift out,lift oa,lift ob⟩
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)
  intro eqm
  have consume (a b : ℕ) (ha : a<n+j) (hb : b<n+j)
      (xa : x∈supp n D a) (yb : y∈supp n D b) :
      a∈carrierT n D (insert x P) ∧ b∈carrierT n D (insert x P) ∧ a∉carrierT n D P := by
    exact ⟨k4_mem_carrier.mpr ⟨x,Finset.mem_inter.mpr ⟨xa,Finset.mem_insert_self _ _⟩⟩,
      k4_mem_carrier.mpr ⟨y,Finset.mem_inter.mpr ⟨yb,Finset.mem_insert_of_mem yp⟩⟩,
      fun hp => minimal a ha ⟨xa,k4_mem_carrier.mp hp⟩⟩
  have out : n+j ∈ carrierT n D (insert x P) := k4_mem_carrier.mpr
    ⟨x,Finset.mem_inter.mpr ⟨qx,Finset.mem_insert_self _ _⟩⟩
  have joined (aa : opA D j∈carrierT n D (insert x P)) (bb : opB D j∈carrierT n D (insert x P)) :
      opA D j∈carrierT n D P ∧ opB D j∈carrierT n D P := by
    have hk : j∈merges n D (carrierT n D (insert x P)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,out,aa,bb⟩
    rw [←eqm] at hk
    exact (Finset.mem_filter.mp hk).2.2
  cases ht : tag D j
  · rw [sem_supp_or hS hj ht,Finset.mem_union] at qx qy
    rcases qx with xa|xb <;> rcases qy with ya|yb
    · exact minimal _ al ⟨xa,y,Finset.mem_inter.mpr ⟨ya,yp⟩⟩
    · obtain ⟨a,b,na⟩ := consume _ _ al bl xa yb
      exact na (joined a b).1
    · obtain ⟨b,a,nb⟩ := consume _ _ bl al xb ya
      exact nb (joined a b).2
    · exact minimal _ bl ⟨xb,y,Finset.mem_inter.mpr ⟨yb,yp⟩⟩
  · rw [sem_supp_and hS hj ht,Finset.mem_inter] at qx qy
    exact minimal _ al ⟨qx.1,y,Finset.mem_inter.mpr ⟨qy.1,yp⟩⟩

theorem support_price (hS : Strict n D) (P : Finset (Fin n)) (w : ℕ) (h : P ⊆ supp n D w) :
    P.card ≤ (merges n D (carrierT n D P)).card+1 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P hx ih =>
    have sub : P ⊆ supp n D w := fun v hv => h (Finset.mem_insert_of_mem hv)
    by_cases ne : P.Nonempty
    · obtain ⟨y,hy⟩ := ne
      have more := step hS hx (h (Finset.mem_insert_self _ _)) ⟨y,Finset.mem_inter.mpr ⟨sub hy,hy⟩⟩
      have prev := ih sub
      rw [Finset.card_insert_of_notMem hx]
      omega
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      simp [empty]
end Merge9800

namespace Mixed17245
open Geometry17245 PEqualNP.Outside.L_meta_971_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def nbr (v : V) := Finset.univ.filter fun i => G v i

def Data (Z T U H : Finset V) (A : V → Finset V) : Prop :=
  H ⊆ T ∧ (∀i∈Z,i∉U → (∃a∈T,G i a) ∧ ∀ f∈H,∃a∈A f,G i a) ∧
  ∀ f∈H, (∀ a∈A f,∀ b∈A f,¬G a b) ∧ T.erase f ⊆ A f ∧ ∃ a∈A f,G f a
def every (S : Finset V) (f : V → Bool) : Bool :=
  (List.finRange 26).all fun i => if i∈S then f i else true
def someIn (S : Finset V) (f : V → Bool) : Bool :=
  (List.finRange 26).any fun i => decide (i∈S) && f i
theorem every_true (S : Finset V) (f : V → Bool) :
    every S f=true ↔ ∀i∈S,f i=true := by
  simp [every,List.all_eq_true]
  constructor
  · intro h i hi
    exact (h i).resolve_left (not_not_intro hi)
  · intro h i
    by_cases hi : i∈S
    · exact Or.inr (h i hi)
    · exact Or.inl hi
theorem someIn_true (S : Finset V) (f : V → Bool) :
    someIn S f=true ↔ ∃i∈S,f i=true := by
  simp [someIn,List.any_eq_true]

def verifies (Z T U H : Finset V) (A : V → Finset V) : Bool :=
  every H (fun f => decide (f∈T)) &&
  (every Z (fun i => if i∈U then true else
    someIn T (fun a => decide (G i a)) &&
    every H (fun f => someIn (A f) (fun a => decide (G i a)))) &&
   every H (fun f => every (A f) (fun a => every (A f) (fun b => !(decide (G a b)))) &&
     (every (T.erase f) (fun a => decide (a∈A f)) && someIn (A f) (fun a => decide (G f a)))))

theorem verifies_sound {Z T U H : Finset V} {A : V → Finset V} (h : verifies Z T U H A = true) :
    Data Z T U H A := by
  simp only [verifies,Bool.and_eq_true,every_true,someIn_true] at h
  obtain ⟨sub,cover,expose⟩ := h
  refine ⟨fun i hi => of_decide_eq_true (sub i hi),?_,?_⟩
  · intro i hi hu
    have h0 := cover i hi
    simp only [hu,if_false,Bool.and_eq_true,every_true,someIn_true,decide_eq_true_eq] at h0
    exact h0
  · intro f hf
    have h0 := expose f hf
    simp at h0
    refine ⟨h0.1,?_,h0.2.2⟩
    intro v hv
    obtain ⟨hne,ht⟩ := Finset.mem_erase.mp hv
    exact h0.2.1 v hne ht

inductive Good (k : ℕ) : Finset V → Prop where
 | done (Z T U H : Finset V) (A : V → Finset V) (data : Data Z T U H A)
     (price : U.card+2*T.card ≤ k+H.card) : Good k Z
 | pivot (Z T U H : Finset V) (A : V → Finset V) (z : V) (data : Data Z T U H A)
     (price : U.card+2*T.card+1 ≤ k+H.card+(nbr z ∩ T).card)
     (child : Good k (Z.erase z)) : Good k Z

theorem merges_mono {D : Dag} {T P : Finset V} (h : P ⊆ T) :
    merges 26 D (carrierT 26 D P) ⊆ merges 26 D (carrierT 26 D T) := by
  have lift {w : ℕ} (hw : w∈carrierT 26 D P) : w∈carrierT 26 D T := by
    obtain ⟨v,hv⟩ := k4_mem_carrier.mp hw
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hv
    exact k4_mem_carrier.mpr ⟨v,Finset.mem_inter.mpr ⟨a,h b⟩⟩
  intro j hj
  obtain ⟨hr,out,a,b⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hr,lift out,lift a,lift b⟩

theorem charge {D : Dag} (hG : sem_Gr G) (live : StrictLive 26 D) (sem : sem_Comp 26 G D)
    {Z T U H : Finset V} {A : V → Finset V} (inc : ineligSet 26 D ⊆ Z) (dat : Data Z T U H A) :
    51+Bzero 26 D+H.card+(merges 26 D (carrierT 26 D T)).card ≤ D.length+U.card+2*T.card := by
  classical
  let I := ineligSet 26 D
  let E := eligSet 26 D
  have total : I.card+E.card=26 := by
    simpa [I,ineligSet,E] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)
  obtain ⟨pos,hp⟩ := k4_assigned hG live sem
  obtain ⟨b,hb⟩ := sem_exists_pureBranch hG live.1 sem
  have bal := k4_budget hG live sem b hb T
  change _+_+E.card≤_ at bal
  have ex := partial_exits hG live.1 sem hp T (I \ U) H A dat.1 (by
    intro i hi
    obtain ⟨hi,hu⟩ := Finset.mem_sdiff.mp hi
    exact ⟨hi,dat.2.1 i (inc hi) hu⟩) dat.2.2
  have ij : I ⊆ (I \ U) ∪ U := by
    intro i hi
    by_cases hu : i∈U
    · exact Finset.mem_union_right _ hu
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hu⟩)
  have si := (Finset.card_le_card ij).trans (Finset.card_union_le _ _)
  have raw := surplus_identity live
  have plus := totalSurplus_split 26 D
  omega

theorem panelBound {k : ℕ} {Z : Finset V} {D : Dag} (hG : sem_Gr G) (live : StrictLive 26 D)
    (sem : sem_Comp 26 G D) (inc : ineligSet 26 D ⊆ Z) (valid : Good k Z) : 51+Bzero 26 D≤D.length+k := by
  classical
  induction valid with
  | done Z T U H A dat price =>
    have c := charge hG live sem inc dat
    omega
  | pivot Z T U H A z dat price child ih =>
    by_cases hz : z∈ineligSet 26 D
    · have c := charge hG live sem inc dat
      obtain ⟨pos,hp⟩ := k4_assigned hG live sem
      have prop : nbr z ∩ T ⊆ supp 26 D (src D (pos z)) := by
        intro a ha
        exact (hp.1 z hz).2.2.1 a (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
      have m := Merge9800.support_price live.1 (nbr z ∩ T) (src D (pos z)) prop
      have incl := Finset.card_le_card (merges_mono (D:=D) (Finset.inter_subset_right : nbr z ∩ T ⊆ T))
      omega
    · exact ih (fun i hi => Finset.mem_erase.mpr ⟨fun e => hz (e ▸ hi),inc hi⟩)
def zdata : Array Nat := #[0xc470,0x160b0,0x18134,0x248d0,0x28154,0x30194,0x38114,0x48464,0x4c460,0x510a4,0x8c070,0xa4850,0xa8054,0xc8064,0x102530,0x10c430,0x118130,0x143420,0xe470,0x1a134,0x268d0,0x2a154,0x32194,0x3a114,0x4a464,0x4e460,0x530a4,0x8e070,0xa6850,0xaa054,0xca064,0x10a530,0x10e430,0x11a130,0x19c030,0x2b8014,0xef8,0x25f4,0x6cf0,0xa574,0x19e030,0x2ba014,0xaf8004,0x1df0000,0xefa,0x2df4,0xef8004,0x1df4000,0xefe,0x3df4,0xefa004,0x1dfc000,0xffe,0x1ffc000,0x1ffe,0x3ffc000,0x1fff,0x3ffe000]
def tdata : Array Nat := #[0x1000,0x1,0x800,0x1000,0x1000,0x400,0x400,0x800,0x100,0x800,0x80,0x100,0x80,0x80,0x200,0x4,0x40,0x200,0x3,0x3,0x201,0x202,0x201,0x3,0x202,0x3,0x201,0x3,0x9,0xa,0xa,0x82,0x3,0x3,0x80,0x400,0x30000,0x180000,0x10001,0x200002,0x3,0x3,0x140,0x18,0xa000,0x50000,0x30,0x5,0x3100000,0x2c000,0xb,0x1880,0x2c0000,0x160,0x82c000,0x416,0x416000,0x20b]
def udata : Array Nat := #[0x470,0xb0,0x134,0x8d0,0x154,0x194,0x8114,0x464,0x8460,0x10a4,0x4070,0x20850,0x20054,0x40064,0x530,0x8430,0x8130,0x1420,0x470,0x134,0x8d0,0x154,0x194,0x20114,0x464,0x40460,0x10a4,0x80070,0x20850,0x20054,0x40064,0x530,0x100430,0x100130,0x14030,0x208014,0x98,0x2030,0xb0,0x414,0x180030,0xa0014,0x28004,0x130000,0x470,0x20a4,0x98004,0x8e0000,0x0,0x2050,0x60004,0x0,0x4,0x8000,0x0,0x0,0x0,0x0]
def hdata : Array Nat := #[0x1000,0x1,0x800,0x1000,0x1000,0x400,0x400,0x800,0x100,0x800,0x80,0x100,0x80,0x80,0x200,0x4,0x40,0x200,0x3,0x3,0x201,0x202,0x201,0x3,0x202,0x3,0x201,0x3,0x9,0xa,0xa,0x82,0x3,0x3,0x80,0x400,0x30000,0x180000,0x10001,0x200002,0x3,0x3,0x140,0x18,0xa000,0x50000,0x30,0x5,0x0,0x2c000,0xb,0x0,0x0,0x0,0x4000,0x2,0x0,0x0]
def adata : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x209df,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x401f4e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x414ef,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x877d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4efa,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x81a77,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x81a77,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x113be,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x81a77,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x877d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x101d3b,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x414ef,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x101d3b,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x101d3b,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x209df,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10017d3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x201e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x209df,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x113be,0x201e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4efa,0x201e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x113be,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x414ef,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x201e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x414ef,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4efa,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x414ef,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4efa,0x201e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x201e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x209df,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x113be,0x201e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4efa,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x209df,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x113be,0x201e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x113be,0x0,0x0,0x800fa7,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x201e9d,0x0,0x800fa7,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x201e9d,0x0,0x800fa7,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x201e9d,0x0,0x0,0x0,0x0,0x0,0x81a77,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x113be,0x201e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4efa,0x201e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x401f4e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2001be9,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x128119,0x213094,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11403a,0x94232,0x0,0x0,0x0,0x0,0x0,0x113be,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x128119,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x201e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3409a,0x0,0x0,0x0,0x0,0x401f4e,0x201e9d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4efa,0x2001be9,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x101d3b,0x0,0x4efa,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3df4,0x2001be9,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xa8055,0x0,0x93034,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x16000b,0x0,0x41420a,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2001be9,0x10017d3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3df4,0x0,0x2001be9,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x328019,0x13401a,0x0,0x21c218,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4efa,0x2001be9,0x0,0x10017d3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3df4,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def zset (i : Nat) := members ((zdata[i]?).getD 0)
def tset (i : Nat) := members ((tdata[i]?).getD 0)
def uset (i : Nat) := members ((udata[i]?).getD 0)
def hset (i : Nat) := members ((hdata[i]?).getD 0)
def aset (i : Nat) (f : V) := members ((adata[i*26+f.val]?).getD 0)
theorem nd0 : Data (zset 0) (tset 0) (uset 0) (hset 0) (aset 0) := verifies_sound (by decide +kernel)
theorem ng0 : Good 5 (zset 0) := .done _ _ _ _ _ nd0 (by decide +kernel)
theorem nd1 : Data (zset 1) (tset 1) (uset 1) (hset 1) (aset 1) := verifies_sound (by decide +kernel)
theorem ng1 : Good 5 (zset 1) := .done _ _ _ _ _ nd1 (by decide +kernel)
theorem nd2 : Data (zset 2) (tset 2) (uset 2) (hset 2) (aset 2) := verifies_sound (by decide +kernel)
theorem ng2 : Good 5 (zset 2) := .done _ _ _ _ _ nd2 (by decide +kernel)
theorem nd3 : Data (zset 3) (tset 3) (uset 3) (hset 3) (aset 3) := verifies_sound (by decide +kernel)
theorem ng3 : Good 5 (zset 3) := .done _ _ _ _ _ nd3 (by decide +kernel)
theorem nd4 : Data (zset 4) (tset 4) (uset 4) (hset 4) (aset 4) := verifies_sound (by decide +kernel)
theorem ng4 : Good 5 (zset 4) := .done _ _ _ _ _ nd4 (by decide +kernel)
theorem nd5 : Data (zset 5) (tset 5) (uset 5) (hset 5) (aset 5) := verifies_sound (by decide +kernel)
theorem ng5 : Good 5 (zset 5) := .done _ _ _ _ _ nd5 (by decide +kernel)
theorem nd6 : Data (zset 6) (tset 6) (uset 6) (hset 6) (aset 6) := verifies_sound (by decide +kernel)
theorem ng6 : Good 5 (zset 6) := .done _ _ _ _ _ nd6 (by decide +kernel)
theorem nd7 : Data (zset 7) (tset 7) (uset 7) (hset 7) (aset 7) := verifies_sound (by decide +kernel)
theorem ng7 : Good 5 (zset 7) := .done _ _ _ _ _ nd7 (by decide +kernel)
theorem nd8 : Data (zset 8) (tset 8) (uset 8) (hset 8) (aset 8) := verifies_sound (by decide +kernel)
theorem ng8 : Good 5 (zset 8) := .done _ _ _ _ _ nd8 (by decide +kernel)
theorem nd9 : Data (zset 9) (tset 9) (uset 9) (hset 9) (aset 9) := verifies_sound (by decide +kernel)
theorem ng9 : Good 5 (zset 9) := .done _ _ _ _ _ nd9 (by decide +kernel)
theorem nd10 : Data (zset 10) (tset 10) (uset 10) (hset 10) (aset 10) := verifies_sound (by decide +kernel)
theorem ng10 : Good 5 (zset 10) := .done _ _ _ _ _ nd10 (by decide +kernel)
theorem nd11 : Data (zset 11) (tset 11) (uset 11) (hset 11) (aset 11) := verifies_sound (by decide +kernel)
theorem ng11 : Good 5 (zset 11) := .done _ _ _ _ _ nd11 (by decide +kernel)
theorem nd12 : Data (zset 12) (tset 12) (uset 12) (hset 12) (aset 12) := verifies_sound (by decide +kernel)
theorem ng12 : Good 5 (zset 12) := .done _ _ _ _ _ nd12 (by decide +kernel)
theorem nd13 : Data (zset 13) (tset 13) (uset 13) (hset 13) (aset 13) := verifies_sound (by decide +kernel)
theorem ng13 : Good 5 (zset 13) := .done _ _ _ _ _ nd13 (by decide +kernel)
theorem nd14 : Data (zset 14) (tset 14) (uset 14) (hset 14) (aset 14) := verifies_sound (by decide +kernel)
theorem ng14 : Good 5 (zset 14) := .done _ _ _ _ _ nd14 (by decide +kernel)
theorem nd15 : Data (zset 15) (tset 15) (uset 15) (hset 15) (aset 15) := verifies_sound (by decide +kernel)
theorem ng15 : Good 5 (zset 15) := .done _ _ _ _ _ nd15 (by decide +kernel)
theorem nd16 : Data (zset 16) (tset 16) (uset 16) (hset 16) (aset 16) := verifies_sound (by decide +kernel)
theorem ng16 : Good 5 (zset 16) := .done _ _ _ _ _ nd16 (by decide +kernel)
theorem nd17 : Data (zset 17) (tset 17) (uset 17) (hset 17) (aset 17) := verifies_sound (by decide +kernel)
theorem ng17 : Good 5 (zset 17) := .done _ _ _ _ _ nd17 (by decide +kernel)
theorem nd18 : Data (zset 18) (tset 18) (uset 18) (hset 18) (aset 18) := verifies_sound (by decide +kernel)
theorem ng18 : Good 5 (zset 18) := by
  have eq : (zset 18).erase 13=zset 0 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd18 (by decide +kernel) (eq.symm ▸ ng0)
theorem nd19 : Data (zset 19) (tset 19) (uset 19) (hset 19) (aset 19) := verifies_sound (by decide +kernel)
theorem ng19 : Good 5 (zset 19) := by
  have eq : (zset 19).erase 13=zset 2 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd19 (by decide +kernel) (eq.symm ▸ ng2)
theorem nd20 : Data (zset 20) (tset 20) (uset 20) (hset 20) (aset 20) := verifies_sound (by decide +kernel)
theorem ng20 : Good 5 (zset 20) := by
  have eq : (zset 20).erase 13=zset 3 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd20 (by decide +kernel) (eq.symm ▸ ng3)
theorem nd21 : Data (zset 21) (tset 21) (uset 21) (hset 21) (aset 21) := verifies_sound (by decide +kernel)
theorem ng21 : Good 5 (zset 21) := by
  have eq : (zset 21).erase 13=zset 4 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd21 (by decide +kernel) (eq.symm ▸ ng4)
theorem nd22 : Data (zset 22) (tset 22) (uset 22) (hset 22) (aset 22) := verifies_sound (by decide +kernel)
theorem ng22 : Good 5 (zset 22) := by
  have eq : (zset 22).erase 13=zset 5 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd22 (by decide +kernel) (eq.symm ▸ ng5)
theorem nd23 : Data (zset 23) (tset 23) (uset 23) (hset 23) (aset 23) := verifies_sound (by decide +kernel)
theorem ng23 : Good 5 (zset 23) := by
  have eq : (zset 23).erase 13=zset 6 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd23 (by decide +kernel) (eq.symm ▸ ng6)
theorem nd24 : Data (zset 24) (tset 24) (uset 24) (hset 24) (aset 24) := verifies_sound (by decide +kernel)
theorem ng24 : Good 5 (zset 24) := by
  have eq : (zset 24).erase 13=zset 7 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd24 (by decide +kernel) (eq.symm ▸ ng7)
theorem nd25 : Data (zset 25) (tset 25) (uset 25) (hset 25) (aset 25) := verifies_sound (by decide +kernel)
theorem ng25 : Good 5 (zset 25) := by
  have eq : (zset 25).erase 13=zset 8 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd25 (by decide +kernel) (eq.symm ▸ ng8)
theorem nd26 : Data (zset 26) (tset 26) (uset 26) (hset 26) (aset 26) := verifies_sound (by decide +kernel)
theorem ng26 : Good 5 (zset 26) := by
  have eq : (zset 26).erase 13=zset 9 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd26 (by decide +kernel) (eq.symm ▸ ng9)
theorem nd27 : Data (zset 27) (tset 27) (uset 27) (hset 27) (aset 27) := verifies_sound (by decide +kernel)
theorem ng27 : Good 5 (zset 27) := by
  have eq : (zset 27).erase 13=zset 10 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd27 (by decide +kernel) (eq.symm ▸ ng10)
theorem nd28 : Data (zset 28) (tset 28) (uset 28) (hset 28) (aset 28) := verifies_sound (by decide +kernel)
theorem ng28 : Good 5 (zset 28) := by
  have eq : (zset 28).erase 13=zset 11 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd28 (by decide +kernel) (eq.symm ▸ ng11)
theorem nd29 : Data (zset 29) (tset 29) (uset 29) (hset 29) (aset 29) := verifies_sound (by decide +kernel)
theorem ng29 : Good 5 (zset 29) := by
  have eq : (zset 29).erase 13=zset 12 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd29 (by decide +kernel) (eq.symm ▸ ng12)
theorem nd30 : Data (zset 30) (tset 30) (uset 30) (hset 30) (aset 30) := verifies_sound (by decide +kernel)
theorem ng30 : Good 5 (zset 30) := by
  have eq : (zset 30).erase 13=zset 13 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd30 (by decide +kernel) (eq.symm ▸ ng13)
theorem nd31 : Data (zset 31) (tset 31) (uset 31) (hset 31) (aset 31) := verifies_sound (by decide +kernel)
theorem ng31 : Good 5 (zset 31) := by
  have eq : (zset 31).erase 15=zset 14 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 nd31 (by decide +kernel) (eq.symm ▸ ng14)
theorem nd32 : Data (zset 32) (tset 32) (uset 32) (hset 32) (aset 32) := verifies_sound (by decide +kernel)
theorem ng32 : Good 5 (zset 32) := by
  have eq : (zset 32).erase 13=zset 15 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd32 (by decide +kernel) (eq.symm ▸ ng15)
theorem nd33 : Data (zset 33) (tset 33) (uset 33) (hset 33) (aset 33) := verifies_sound (by decide +kernel)
theorem ng33 : Good 5 (zset 33) := by
  have eq : (zset 33).erase 13=zset 16 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd33 (by decide +kernel) (eq.symm ▸ ng16)
theorem nd34 : Data (zset 34) (tset 34) (uset 34) (hset 34) (aset 34) := verifies_sound (by decide +kernel)
theorem ng34 : Good 5 (zset 34) := .done _ _ _ _ _ nd34 (by decide +kernel)
theorem nd35 : Data (zset 35) (tset 35) (uset 35) (hset 35) (aset 35) := verifies_sound (by decide +kernel)
theorem ng35 : Good 5 (zset 35) := .done _ _ _ _ _ nd35 (by decide +kernel)
theorem nd36 : Data (zset 36) (tset 36) (uset 36) (hset 36) (aset 36) := verifies_sound (by decide +kernel)
theorem ng36 : Good 5 (zset 36) := .done _ _ _ _ _ nd36 (by decide +kernel)
theorem nd37 : Data (zset 37) (tset 37) (uset 37) (hset 37) (aset 37) := verifies_sound (by decide +kernel)
theorem ng37 : Good 5 (zset 37) := .done _ _ _ _ _ nd37 (by decide +kernel)
theorem nd38 : Data (zset 38) (tset 38) (uset 38) (hset 38) (aset 38) := verifies_sound (by decide +kernel)
theorem ng38 : Good 5 (zset 38) := .done _ _ _ _ _ nd38 (by decide +kernel)
theorem nd39 : Data (zset 39) (tset 39) (uset 39) (hset 39) (aset 39) := verifies_sound (by decide +kernel)
theorem ng39 : Good 5 (zset 39) := .done _ _ _ _ _ nd39 (by decide +kernel)
theorem nd40 : Data (zset 40) (tset 40) (uset 40) (hset 40) (aset 40) := verifies_sound (by decide +kernel)
theorem ng40 : Good 5 (zset 40) := by
  have eq : (zset 40).erase 13=zset 34 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd40 (by decide +kernel) (eq.symm ▸ ng34)
theorem nd41 : Data (zset 41) (tset 41) (uset 41) (hset 41) (aset 41) := verifies_sound (by decide +kernel)
theorem ng41 : Good 5 (zset 41) := by
  have eq : (zset 41).erase 13=zset 35 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd41 (by decide +kernel) (eq.symm ▸ ng35)
theorem nd42 : Data (zset 42) (tset 42) (uset 42) (hset 42) (aset 42) := verifies_sound (by decide +kernel)
theorem ng42 : Good 5 (zset 42) := .done _ _ _ _ _ nd42 (by decide +kernel)
theorem nd43 : Data (zset 43) (tset 43) (uset 43) (hset 43) (aset 43) := verifies_sound (by decide +kernel)
theorem ng43 : Good 5 (zset 43) := .done _ _ _ _ _ nd43 (by decide +kernel)
theorem nd44 : Data (zset 44) (tset 44) (uset 44) (hset 44) (aset 44) := verifies_sound (by decide +kernel)
theorem ng44 : Good 5 (zset 44) := by
  have eq : (zset 44).erase 1=zset 36 := by decide +kernel
  exact .pivot _ _ _ _ _ 1 nd44 (by decide +kernel) (eq.symm ▸ ng36)
theorem nd45 : Data (zset 45) (tset 45) (uset 45) (hset 45) (aset 45) := verifies_sound (by decide +kernel)
theorem ng45 : Good 5 (zset 45) := by
  have eq : (zset 45).erase 11=zset 37 := by decide +kernel
  exact .pivot _ _ _ _ _ 11 nd45 (by decide +kernel) (eq.symm ▸ ng37)
theorem nd46 : Data (zset 46) (tset 46) (uset 46) (hset 46) (aset 46) := verifies_sound (by decide +kernel)
theorem ng46 : Good 5 (zset 46) := by
  have eq : (zset 46).erase 22=zset 42 := by decide +kernel
  exact .pivot _ _ _ _ _ 22 nd46 (by decide +kernel) (eq.symm ▸ ng42)
theorem nd47 : Data (zset 47) (tset 47) (uset 47) (hset 47) (aset 47) := verifies_sound (by decide +kernel)
theorem ng47 : Good 5 (zset 47) := by
  have eq : (zset 47).erase 14=zset 43 := by decide +kernel
  exact .pivot _ _ _ _ _ 14 nd47 (by decide +kernel) (eq.symm ▸ ng43)
theorem nd48 : Data (zset 48) (tset 48) (uset 48) (hset 48) (aset 48) := verifies_sound (by decide +kernel)
theorem ng48 : Good 5 (zset 48) := by
  have eq : (zset 48).erase 2=zset 44 := by decide +kernel
  exact .pivot _ _ _ _ _ 2 nd48 (by decide +kernel) (eq.symm ▸ ng44)
theorem nd49 : Data (zset 49) (tset 49) (uset 49) (hset 49) (aset 49) := verifies_sound (by decide +kernel)
theorem ng49 : Good 5 (zset 49) := by
  have eq : (zset 49).erase 12=zset 45 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 nd49 (by decide +kernel) (eq.symm ▸ ng45)
theorem nd50 : Data (zset 50) (tset 50) (uset 50) (hset 50) (aset 50) := verifies_sound (by decide +kernel)
theorem ng50 : Good 5 (zset 50) := by
  have eq : (zset 50).erase 13=zset 46 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd50 (by decide +kernel) (eq.symm ▸ ng46)
theorem nd51 : Data (zset 51) (tset 51) (uset 51) (hset 51) (aset 51) := verifies_sound (by decide +kernel)
theorem ng51 : Good 5 (zset 51) := by
  have eq : (zset 51).erase 15=zset 47 := by decide +kernel
  exact .pivot _ _ _ _ _ 15 nd51 (by decide +kernel) (eq.symm ▸ ng47)
theorem nd52 : Data (zset 52) (tset 52) (uset 52) (hset 52) (aset 52) := verifies_sound (by decide +kernel)
theorem ng52 : Good 5 (zset 52) := by
  have eq : (zset 52).erase 8=zset 48 := by decide +kernel
  exact .pivot _ _ _ _ _ 8 nd52 (by decide +kernel) (eq.symm ▸ ng48)
theorem nd53 : Data (zset 53) (tset 53) (uset 53) (hset 53) (aset 53) := verifies_sound (by decide +kernel)
theorem ng53 : Good 5 (zset 53) := by
  have eq : (zset 53).erase 21=zset 51 := by decide +kernel
  exact .pivot _ _ _ _ _ 21 nd53 (by decide +kernel) (eq.symm ▸ ng51)
theorem nd54 : Data (zset 54) (tset 54) (uset 54) (hset 54) (aset 54) := verifies_sound (by decide +kernel)
theorem ng54 : Good 5 (zset 54) := by
  have eq : (zset 54).erase 12=zset 52 := by decide +kernel
  exact .pivot _ _ _ _ _ 12 nd54 (by decide +kernel) (eq.symm ▸ ng52)
theorem nd55 : Data (zset 55) (tset 55) (uset 55) (hset 55) (aset 55) := verifies_sound (by decide +kernel)
theorem ng55 : Good 5 (zset 55) := by
  have eq : (zset 55).erase 25=zset 53 := by decide +kernel
  exact .pivot _ _ _ _ _ 25 nd55 (by decide +kernel) (eq.symm ▸ ng53)
theorem nd56 : Data (zset 56) (tset 56) (uset 56) (hset 56) (aset 56) := verifies_sound (by decide +kernel)
theorem ng56 : Good 5 (zset 56) := by
  have eq : (zset 56).erase 0=zset 54 := by decide +kernel
  exact .pivot _ _ _ _ _ 0 nd56 (by decide +kernel) (eq.symm ▸ ng54)
theorem nd57 : Data (zset 57) (tset 57) (uset 57) (hset 57) (aset 57) := verifies_sound (by decide +kernel)
theorem ng57 : Good 5 (zset 57) := by
  have eq : (zset 57).erase 13=zset 55 := by decide +kernel
  exact .pivot _ _ _ _ _ 13 nd57 (by decide +kernel) (eq.symm ▸ ng55)
theorem allPanels (r : R) : Good 5 (zone r) := by
  fin_cases r
  · have e : zone 0=zset 56 := by decide +kernel
    exact e.symm ▸ ng56
  · have e : zone 1=zset 49 := by decide +kernel
    exact e.symm ▸ ng49
  · have e : zone 2=zset 38 := by decide +kernel
    exact e.symm ▸ ng38
  · have e : zone 3=zset 39 := by decide +kernel
    exact e.symm ▸ ng39
  · have e : zone 4=zset 18 := by decide +kernel
    exact e.symm ▸ ng18
  · have e : zone 5=zset 1 := by decide +kernel
    exact e.symm ▸ ng1
  · have e : zone 6=zset 19 := by decide +kernel
    exact e.symm ▸ ng19
  · have e : zone 7=zset 20 := by decide +kernel
    exact e.symm ▸ ng20
  · have e : zone 8=zset 21 := by decide +kernel
    exact e.symm ▸ ng21
  · have e : zone 9=zset 22 := by decide +kernel
    exact e.symm ▸ ng22
  · have e : zone 10=zset 23 := by decide +kernel
    exact e.symm ▸ ng23
  · have e : zone 11=zset 24 := by decide +kernel
    exact e.symm ▸ ng24
  · have e : zone 12=zset 25 := by decide +kernel
    exact e.symm ▸ ng25
  · have e : zone 13=zset 26 := by decide +kernel
    exact e.symm ▸ ng26
  · have e : zone 14=zset 27 := by decide +kernel
    exact e.symm ▸ ng27
  · have e : zone 15=zset 28 := by decide +kernel
    exact e.symm ▸ ng28
  · have e : zone 16=zset 29 := by decide +kernel
    exact e.symm ▸ ng29
  · have e : zone 17=zset 30 := by decide +kernel
    exact e.symm ▸ ng30
  · have e : zone 18=zset 31 := by decide +kernel
    exact e.symm ▸ ng31
  · have e : zone 19=zset 32 := by decide +kernel
    exact e.symm ▸ ng32
  · have e : zone 20=zset 33 := by decide +kernel
    exact e.symm ▸ ng33
  · have e : zone 21=zset 17 := by decide +kernel
    exact e.symm ▸ ng17
  · have e : zone 22=zset 40 := by decide +kernel
    exact e.symm ▸ ng40
  · have e : zone 23=zset 41 := by decide +kernel
    exact e.symm ▸ ng41
  · have e : zone 24=zset 50 := by decide +kernel
    exact e.symm ▸ ng50
  · have e : zone 25=zset 57 := by decide +kernel
    exact e.symm ▸ ng57
theorem core (hG : sem_Gr G) {D : Dag} (h : StrictLive 26 D) (hc : sem_Comp 26 G D)
    (ind : ∀ i∈ineligSet 26 D, ∀ j∈ineligSet 26 D, ¬G i j) : 46+Bzero 26 D≤D.length := by
  classical
  obtain ⟨r,e,valid,sub⟩ := envelope ind
  have hrel : sem_Comp 26 G (relabel e D) := by
    intro x
    rw [relabel_out e h.1 h.2.2 x, hc]
    unfold sem_Edge
    constructor
    · rintro ⟨u,v,huv,hu,hv⟩
      exact ⟨e u,e v,(valid.adj u v).mpr huv,hu,hv⟩
    · rintro ⟨u,v,huv,hu,hv⟩
      exact ⟨e.symm u,e.symm v,(valid.adj _ _).mp (by simpa using huv),
        by simpa using hu,by simpa using hv⟩
  have inc : ineligSet 26 (relabel e D) ⊆ zone r := by
    rw [relabel_ineligSet e h.1]
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact sub i hi
  have result := panelBound hG (relabel_strictLive e h) hrel inc (allPanels r)
  rw [relabel_length,relabel_Bzero e h.1] at result
  omega
theorem lowerSem (hG : sem_Gr G)
    (C : Circuit) (hm : Monotone2 C) (correct : ∀ x : V → Bool,
      C.eval (List.ofFn x)=true ↔ sem_Edge G x) : 46≤C.size := by
  classical
  have single (i : V) : ¬ sem_Edge G (fun k => decide (k=i)) := by
    rintro ⟨u,v,edge,hu,hv⟩
    have eu : u=i := of_decide_eq_true hu
    have ev : v=i := of_decide_eq_true hv
    subst u
    subst v
    exact hG.2.1 i edge
  have extra (i : V) : ∃ j, G i j ∧ j≠i := hG.2.2.2 i i
  have hit {i j : V} (edge : G i j) :
      sem_Edge G (fun v => decide (v=i ∨ v=j)) := ⟨i,j,edge,by simp,by simp⟩
  obtain ⟨D,ld,lim,simulation⟩ := normalize_strictLive (n:=26) C hm
    (by
      intro b
      cases b
      · obtain ⟨v,edge,-⟩ := extra 0
        exact ⟨_,by rw [Ne,Bool.not_eq_false]; exact (correct _).mpr (hit edge)⟩
      · exact ⟨fun _ => false,fun e => by
          obtain ⟨u,v,_,h,_⟩ := (correct _).mp e
          contradiction⟩)
    (by
      intro i
      refine ⟨fun k => decide (k=i),fun h => single i ((correct _).mp ?_)⟩
      rw [h]
      simp)
    (by
      intro i
      obtain ⟨j,edge,diff⟩ := extra i
      refine ⟨fun k => decide (k=j),fun k => decide (k=i ∨ k=j),?_,?_⟩
      · intro k hk
        simp [hk]
      · intro same
        apply single j
        exact (correct _).mp (same.trans ((correct _).mpr (hit edge))))
  have sem : sem_Comp 26 G D := fun x => by rw [simulation x]; exact correct x
  have ind : ∀i∈ineligSet 26 D,∀j∈ineligSet 26 D,¬G i j := by
    intro i hi j hj ed
    exact (sem_elig_cover hG ld sem ed).elim (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).2
  have enriched := core hG ld sem ind
  omega

theorem regular : sem_Gr G := by unfold sem_Gr; decide +kernel
end Mixed17245


namespace PlaneOrdered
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

theorem ordered (n : ℕ) (D : Circuit) (h : PEqualNP.TopForm.IsAO2 n D) (w : ℕ) :
    Monotone (fun x : Fin n → Bool => (D.wires (List.ofFn x)).getD w false) := by
  let C : Circuit := ⟨D.gates,w⟩
  have hm : PEqualNP.MetaComplexity.Monotone2 C := by
    intro g hg
    exact ⟨h.1 g hg,by have eq := h.2.2 g hg; omega⟩
  intro x y hxy
  apply Bool.le_iff_imp.mpr
  exact cmono C hm n x y hxy

end PlaneOrdered

namespace Promise17245
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev V := Fin 13
abbrev W := Fin 26
def Inc (p l : V) := (p.val+l.val)%13 ∈ ([0,1,3,9] : List Nat)
instance (p l : V) : Decidable (Inc p l) := by unfold Inc; infer_instance
def vec (X Y : Finset V) (i : W) : Bool :=
  if i.val<13 then decide (Fin.ofNat 13 i.val∈X) else decide (Fin.ofNat 13 i.val∈Y)
def off (X : Finset V) := Finset.univ.filter fun l => ∀p∈X,¬Inc p l
def read (C : Circuit) (o : List Nat) (x : W → Bool) :=
  GateOp.or.eval (o.map fun k => (C.wires (List.ofFn x)).getD k false)
def Tests (C : Circuit) (o : List Nat) : Prop :=
  (∀p l : V,Inc p l → read C o (vec {p} {l})=true) ∧
   ∀S : Finset V,S.card≤3 → read C o (vec S (off S))=false ∧ read C o (vec (off S) S)=false
def Hit (X Y : Finset V) := ∃p∈X,∃l∈Y,Inc p l
theorem four : ∀ S : Finset V, S.card=4 → (off S).card≤3 := by
  set_option maxRecDepth 20000 in
    set_option maxHeartbeats 0 in
      decide +kernel
theorem small (X Y : Finset V) (hn : ¬Hit X Y) : X.card≤3 ∨ Y.card≤3 := by
  by_cases hx : X.card≤3
  · exact Or.inl hx
  right
  obtain ⟨S,sub,hs⟩ := Finset.exists_subset_card_eq (show 4≤X.card by omega)
  have incl : Y ⊆ off S := by
    intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun p hp h => hn ⟨p,sub hp,l,hl,h⟩⟩
  exact (Finset.card_le_card incl).trans (four S hs)

theorem read_mono (C : Circuit) (hm : Monotone2 C) (o : List Nat) {x y : W → Bool} (hxy : x≤y) :
    read C o x=true → read C o y=true := by
  simp only [read,GateOp.eval,List.any_map,List.any_eq_true,Function.comp,id]
  rintro ⟨k,hk,h⟩
  let D : Circuit := ⟨C.gates,k⟩
  have mD : Monotone2 D := hm
  exact ⟨k,hk,PlaneOrdered.cmono D mD 26 x y hxy h⟩
theorem inclVec {A B X Y : Finset V} (ha : A⊆X) (hb : B⊆Y) : vec A B ≤ vec X Y := by
  intro i
  apply Bool.le_iff_imp.mpr
  unfold vec
  split <;> simp only [decide_eq_true_eq]
  · exact fun h => ha h
  · exact fun h => hb h
theorem decodes {C : Circuit} {o : List Nat} (hm : Monotone2 C) (ht : Tests C o)
    (X Y : Finset V) : read C o (vec X Y)=true ↔ Hit X Y := by
  constructor
  · intro f
    by_contra no
    rcases small X Y no with px|ly
    · have incl : Y ⊆ off X := fun l hl => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,fun p hp h => no ⟨p,hp,l,hl,h⟩⟩
      have lit := read_mono C hm o (inclVec (A:=X) subset_rfl incl) f
      rw [(ht.2 X px).1] at lit
      contradiction
    · have incl : X ⊆ off Y := by
        intro p hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun l hl hi => no ⟨p,hp,l,hl,?_⟩⟩
        simpa only [Inc,Nat.add_comm] using hi
      have lit := read_mono C hm o (inclVec (B:=Y) incl subset_rfl) f
      rw [(ht.2 Y ly).2] at lit
      contradiction
  · rintro ⟨p,hp,l,hl,edge⟩
    exact read_mono C hm o (inclVec (Finset.singleton_subset_iff.mpr hp) (Finset.singleton_subset_iff.mpr hl)) (ht.1 p l edge)
def pts (x : W → Bool) := Finset.univ.filter fun p : V => x (Fin.castAdd 13 p)=true
def lns (x : W → Bool) := Finset.univ.filter fun l : V => x (Fin.natAdd 13 l)=true
theorem rebuild (x : W → Bool) : vec (pts x) (lns x)=x := by
  funext i
  unfold vec
  split <;> rename_i hi
  · have eq : Fin.castAdd 13 (Fin.ofNat 13 i.val) = i := Fin.ext (by change i.val%13=i.val; omega)
    simp [pts]
    exact congrArg x eq
  · have eq : Fin.natAdd 13 (Fin.ofNat 13 i.val) = i := Fin.ext (by change 13+i.val%13=i.val; have := i.isLt; omega)
    simp only [lns,Finset.mem_filter,Finset.mem_univ,true_and,eq]
    cases x i <;> rfl
theorem exact_eval {C : Circuit} {o : List Nat} (hm : Monotone2 C) (ht : Tests C o) (x : W → Bool) :
    read C o x=true ↔ ∃p l : V,Inc p l ∧ x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true := by
  have d := decodes hm ht (pts x) (lns x)
  rw [rebuild] at d
  rw [d]
  constructor
  · rintro ⟨p,hp,l,hl,ed⟩
    exact ⟨p,l,ed,(Finset.mem_filter.mp hp).2,(Finset.mem_filter.mp hl).2⟩
  · rintro ⟨p,l,ed,hp,hl⟩
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,ed⟩

def finish (C : Circuit) (o : List Nat) : Circuit :=
  ⟨C.gates++[⟨GateOp.or,o⟩],26+C.size⟩
theorem finish_size (C : Circuit) (o : List Nat) : (finish C o).size=C.size+1 := by
  simp [finish,Circuit.size]
theorem finish_mono {C : Circuit} (hm : Monotone2 C) {o : List Nat} (small : o.length≤2) :
    Monotone2 (finish C o) := by
  intro g hg
  change g∈C.gates++[⟨GateOp.or,o⟩] at hg
  rcases List.mem_append.mp hg with old|new
  · exact hm g old
  · obtain rfl := List.mem_singleton.mp new
    exact ⟨Or.inr rfl,small⟩
theorem finish_eval (C : Circuit) (o : List Nat) (x : W → Bool) :
    (finish C o).eval (List.ofFn x)=read C o x := by
  let u := PlaneOrdered.wf C.gates (List.ofFn x)
  have sz : u.length=26+C.size := by simp [u,PlaneOrdered.wf_len,Circuit.size]
  change (PlaneOrdered.wf (C.gates++[⟨GateOp.or,o⟩]) (List.ofFn x)).getD (26+C.size) false=_
  unfold PlaneOrdered.wf
  rw [List.foldl_append]
  change (u++[GateOp.or.eval (o.map fun k => u.getD k false)]).getD (26+C.size) false=_
  rw [←sz,PlaneOrdered.getD_snoc_eq]
  rfl
end Promise17245

namespace Physical17245
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_971_aux
open Promise17245
abbrev G := Geometry17245.G
theorem flags : ∀p l : Fin 13, Inc p l → G (Fin.castAdd 13 p) (Fin.natAdd 13 l) := by decide +kernel
theorem endpoints : ∀a b : W,G a b → ∃p l : V,Inc p l ∧
    ((a=Fin.castAdd 13 p ∧ b=Fin.natAdd 13 l) ∨
     (b=Fin.castAdd 13 p ∧ a=Fin.natAdd 13 l)) := by decide +kernel
theorem completed {C : Circuit} {o : List Nat} (hm : Monotone2 C) (ht : Tests C o) (x : W → Bool) :
    (finish C o).eval (List.ofFn x)=true ↔ sem_Edge G x := by
  rw [finish_eval,exact_eval hm ht]
  constructor
  · rintro ⟨p,l,ed,hp,hl⟩
    exact ⟨_,_,flags p l ed,hp,hl⟩
  · rintro ⟨a,b,ed,ha,hb⟩
    obtain ⟨p,l,flag,orr⟩ := endpoints a b ed
    rcases orr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨p,l,flag,ha,hb⟩
    · exact ⟨p,l,flag,hb,ha⟩
theorem lower {C : Circuit} {o : List Nat} (hm : Monotone2 C) (bound : o.length≤2) (ht : Tests C o) :
   45≤C.size := by
  have q := Mixed17245.lowerSem Mixed17245.regular (finish C o) (finish_mono hm bound) (completed hm ht)
  rw [finish_size] at q
  omega
end Physical17245

namespace PEqualNP.Outside.L_meta_971_aux
variable {n : ℕ} {D : Dag}
theorem cold_factor (hS : Strict n D) (i : Fin n) (w : ℕ) (hch : sem_Chain n D i.val w)
    (Bs N : Finset (Fin n)) (hN : N ⊆ Bs)
    (h0 : val D (sem_ins i (sem_ind (Bs \ N))) w = false)
    (h1 : ∀ a ∈ N, val D (sem_ins i (sem_ind {a})) w = true)
    (hz : ∀ a ∈ N, val D (sem_ind {a}) w = false) :
    ∃ j s, j < D.length ∧ tag D j = true ∧ n + j ≤ w ∧
      sem_Chain n D i.val (src D (j, !s)) ∧ val D (sem_ind (Bs \ N)) (src D (j,s)) = false ∧ supp n D (src D (j, s)) ∩ Bs = N := by
  have hJ : ∀ c, sem_Chain n D i.val c → (val D (sem_ins i (sem_ind (Bs \ N))) c = true ∨
      ∃ j s, j < D.length ∧ tag D j = true ∧ n + j ≤ c ∧ sem_Chain n D i.val (src D (j, !s)) ∧
        fanout D (src D (j, !s)) = 1 ∧ val D (sem_ind (Bs \ N)) (src D (j, s)) = false) := by
    intro c hc
    induction hc with
    | refl => left; rw [val_input D _ _ i.isLt]; exact sem_ins_self i _
    | tail hab hbc ih =>
      obtain ⟨j, s, hj, rfl, rfl⟩ := sem_step_iff.mp hbc.1
      have hlt := sem_src_lt hS hj s
      rcases ih with hy | ⟨j', s', hj', ht', hle, hc', hf', hv'⟩
      · cases ht : tag D j
        · left
          rw [sem_val_gate_src hS _ hj s, ht, gop_false, hy]
          rfl
        · by_cases hq : val D (sem_ins i (sem_ind (Bs \ N))) (src D (j, !s)) = true
          · left
            rw [sem_val_gate_src hS _ hj s, ht, gop_true, hy, hq]
            rfl
          · right
            refine ⟨j, !s, hj, ht, le_refl _, by rw [Bool.not_not]; exact hab,
              by rw [Bool.not_not]; exact hbc.2, ?_⟩
            by_contra hc2
            rw [Bool.not_eq_false] at hc2
            exact hq (val_mono hS _ _ (sem_ins_ge i _) _ hc2)
      · right
        exact ⟨j', s', hj', ht', by omega, hc', hf', hv'⟩
  rcases hJ w hch with hy | ⟨j, s, hj, ht, hle, hc, hf, hv⟩
  · rw [h0] at hy
    exact absurd hy Bool.false_ne_true
  · refine ⟨j, s, hj, ht, hle, hc, hv, ?_⟩
    have hchg : sem_Chain n D i.val (n + j) :=
      Relation.ReflTransGen.tail hc ⟨sem_step_src hj (!s), hf⟩
    ext a
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨ha1, ha2⟩
      by_contra haN
      have := sem_val_of_supp hS ha1 (x := sem_ind (Bs \ N))
        (by simp [sem_ind, ha2, haN])
      rw [hv] at this
      exact Bool.false_ne_true this
    · intro haN
      refine ⟨?_, hN haN⟩
      have hgne : val D (sem_ind {a}) (n + j) ≠ val D (sem_ins i (sem_ind {a})) (n + j) := by
        intro heq
        have h2 := sem_dom_eq_at hS _ _ i (sem_ins_agree i (sem_ind {a})) (n + j) w
          (sem_chain_dom_at hS hchg hle) heq
        rw [hz a haN, h1 a haN] at h2
        exact Bool.false_ne_true h2
      have hgy : val D (sem_ins i (sem_ind {a})) (n + j) = true := by
        by_contra hc2
        rw [Bool.not_eq_true] at hc2
        apply hgne
        rw [hc2]
        by_contra hc3
        rw [Bool.not_eq_false] at hc3
        rw [val_mono hS _ _ (sem_ins_ge i _) _ hc3] at hc2
        exact Bool.noConfusion hc2
      rw [sem_val_gate_src hS _ hj s, ht, gop_true, Bool.and_eq_true] at hgy
      have hind := sem_sibling_indep hS i hj s hc hf _ _ (sem_ins_agree i (sem_ind {a}))
      rw [hgy.1, sem_ind_single] at hind
      exact mem_supp.mpr hind


end PEqualNP.Outside.L_meta_971_aux
namespace PEqualNP.Outside.L_meta_971_aux
variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}
noncomputable def slice (G : Fin n → Fin n → Prop) (Bs : Finset (Fin n)) (i : Fin n) : Finset (Fin n) := by
  classical exact Bs.filter fun a => G i a
theorem mem_slice {Bs : Finset (Fin n)} {i a : Fin n} : a∈slice G Bs i ↔ a∈Bs ∧ G i a := by classical simp [slice]

theorem cold_at (hS : Strict n D) (i : Fin n) (w : ℕ) (hch : sem_Chain n D i.val w)
    (Bs : Finset (Fin n))
    (h0 : ∀ S : Finset (Fin n), S ⊆ Bs → (∀ a ∈ S, ¬ G i a) →
      val D (sem_ins i (sem_ind S)) w = false)
    (h1 : ∀ a ∈ Bs, G i a →
      val D (sem_ins i (sem_ind {a})) w = true ∧ val D (sem_ind {a}) w = false) :
    ∃ j s, j < D.length ∧ tag D j = true ∧ n + j ≤ w ∧
      sem_Chain n D i.val (src D (j, !s)) ∧
      val D (sem_ind (Bs \ (slice G Bs i))) (src D (j,s)) = false ∧
      ∀ a ∈ Bs, (a ∈ supp n D (src D (j, s)) ↔ G i a) := by
  classical
  obtain ⟨j, s, hj, ht, hle, hc, hv, hsupp⟩ := cold_factor hS i w hch Bs (Bs.filter (fun a => G i a))
    (Finset.filter_subset _ _)
    (h0 _ Finset.sdiff_subset (fun a ha hia => by
      rw [Finset.mem_sdiff, Finset.mem_filter] at ha
      exact ha.2 ⟨ha.1, hia⟩))
    (fun a ha => (h1 a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2).1)
    (fun a ha => (h1 a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2).2)
  refine ⟨j, s, hj, ht, hle, hc, by simpa only [slice] using hv, fun a ha => ?_⟩
  constructor
  · intro has
    have : a ∈ supp n D (src D (j, s)) ∩ Bs := Finset.mem_inter.mpr ⟨has, ha⟩
    rw [hsupp, Finset.mem_filter] at this
    exact this.2
  · intro hia
    have : a ∈ Bs.filter (fun a => G i a) := Finset.mem_filter.mpr ⟨ha, hia⟩
    rw [← hsupp] at this
    exact (Finset.mem_inter.mp this).1

theorem cold_shared (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D)
    (Bs : Finset (Fin n)) (hBs : ∀ a ∈ Bs, ∀ b ∈ Bs, ¬ G a b) {i j : Fin n} {w : ℕ}
    (hch : sem_Chain n D i.val w) (hdj : sem_Dom n D w j.val)
    (hnsub : ∃ a ∈ Bs, G j a ∧ ¬ G i a) :
    ∃ k s, k < D.length ∧ tag D k = true ∧ n + k ≤ w ∧
      sem_Chain n D i.val (src D (k, !s)) ∧
      val D (sem_ind (Bs \ (slice G Bs i))) (src D (k,s)) = false ∧
      ∀ a ∈ Bs, (a ∈ supp n D (src D (k, s)) ↔ G i a) := by
  classical
  have hX0 : ¬ sem_Edge G (sem_ins i (sem_ind (Bs.filter (fun a => ¬ G i a)))) := by
    intro hc
    rcases sem_ins_ind_edge hG hc with ⟨a, ha, hia⟩ | ⟨a, ha, b, hb, hab⟩
    · exact (Finset.mem_filter.mp ha).2 hia
    · exact hBs a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
  obtain ⟨a0, ha0, hja0, hia0⟩ := hnsub
  have hX1 : sem_Edge G (sem_ins j (sem_ins i (sem_ind (Bs.filter (fun a => ¬ G i a))))) :=
    ⟨j, a0, hja0, sem_ins_self j _, by simp [sem_ins, sem_ind, ha0, hia0]⟩
  have hwX := (sem_dom_split hS hC _ j w hdj hX0 hX1).1
  refine cold_at hS i w hch Bs (fun S hS1 hS2 => ?_) (fun a _ hia => ?_)
  · by_contra hc
    rw [Bool.not_eq_false] at hc
    have hmono := val_mono hS (sem_ins i (sem_ind S))
      (sem_ins i (sem_ind (Bs.filter (fun a => ¬ G i a)))) (fun k hk => by
        simp only [sem_ins, sem_ind, Bool.or_eq_true, decide_eq_true_eq] at hk ⊢
        rcases hk with hk | hk
        · exact Or.inl hk
        · exact Or.inr (Finset.mem_filter.mpr ⟨hS1 hk, hS2 k hk⟩)) w hc
    rw [hwX] at hmono
    exact Bool.false_ne_true hmono
  · have h2 := sem_dom_split hS hC (sem_ind {a}) i w (sem_chain_dom hS hch)
      (by rw [sem_ind_single]; exact sem_single_no_edge hG a)
      ⟨i, a, hia, sem_ins_self i _, by simp [sem_ins, sem_ind]⟩
    exact ⟨h2.2, h2.1⟩


end PEqualNP.Outside.L_meta_971_aux
namespace Exposure17245
set_option maxHeartbeats 0
set_option maxRecDepth 20000
open PEqualNP.Outside.L_meta_971_aux
variable {n : ℕ} {D : Dag}
abbrev Test (n : ℕ) := Fin n → Bool
def sees (D : Dag) (row : Fin n → Test n) (a : Fin n) (w : ℕ) := val D (row a) w = true
instance (D : Dag) (row : Fin n → Test n) (a : Fin n) (w : ℕ) : Decidable (sees D row a w) := by unfold sees; infer_instance
def credits (D : Dag) (row : Fin n → Test n) (off : Test n) (P : Finset (Fin n)) :=
  (Finset.range D.length).filter fun j => tag D j = false ∧ val D off (n+j) = false ∧
    ∃ a∈P, sees D row a (opA D j) ∧ ∃ b∈P, a≠b ∧ sees D row b (opB D j)

theorem exposure_step (hs : Strict n D) (row : Fin n → Test n) (off : Test n)
    (inputs : ∀ (i a b : Fin n), off i=false → row a i=true → row b i=true → a=b)
    {P : Finset (Fin n)} {x : Fin n} (hx : x∉P) {w : ℕ} (cold : val D off w=false)
    (sx : sees D row x w) (someP : ∃y∈P,sees D row y w) :
    (credits D row off P).card < (credits D row off (insert x P)).card := by
  classical
  let joint (v : ℕ) := val D off v=false ∧ sees D row x v ∧ ∃y∈P,sees D row y v
  have ex : ∃v, joint v := ⟨w,cold,sx,someP⟩
  have spec := Nat.find_spec ex
  have minimal : ∀ v, v < Nat.find ex → ¬joint v := fun v hv => Nat.find_min ex hv
  generalize Nat.find ex = q at spec minimal
  obtain ⟨cq,xq,y,yp,yq⟩ := spec
  have qlarge : n≤q := by
    by_contra! h
    change val D (row x) q = true at xq
    change val D (row y) q = true at yq
    rw [val_input D _ q h] at cq xq yq
    exact hx ((inputs ⟨q,h⟩ x y cq xq yq).symm ▸ yp)
  have qsmall : q < n+D.length := by
    by_contra! hr
    change val D (row x) q = true at xq
    rw [val_ge D _ q hr] at xq
    contradiction
  obtain ⟨j,rfl⟩ : ∃j,q=n+j := ⟨q-n,by omega⟩
  have hj : j<D.length := by omega
  obtain ⟨al,bl,-⟩ := hs j hj
  have sub : credits D row off P ⊆ credits D row off (insert x P) := by
    intro k hk
    obtain ⟨kr,kt,kc,a,ap,sa,b,bp,ab,sb⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨kr,kt,kc,a,Finset.mem_insert_of_mem ap,sa,
      b,Finset.mem_insert_of_mem bp,ab,sb⟩
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)
  intro eqm
  change val D (row x) (n+j) = true at xq
  change val D (row y) (n+j) = true at yq
  have xy : x≠y := fun h => hx (h ▸ yp)
  have xr : x∈insert x P := Finset.mem_insert_self _ _
  have yr : y∈insert x P := Finset.mem_insert_of_mem yp
  cases ht : tag D j
  · rw [val_gate hs _ j hj,ht,gop_false,Bool.or_eq_true] at xq yq
    have parts : val D off (opA D j)=false ∧ val D off (opB D j)=false := by
      simpa [val_gate hs _ j hj,ht,gop_false] using cq
    have contradictionAt (now : j∈credits D row off (insert x P)) :
        (∃a∈P,sees D row a (opA D j)) ∧ (∃b∈P,sees D row b (opB D j)) := by
      rw [←eqm] at now
      obtain ⟨_,_,_,a,ap,sa,b,bp,_,sb⟩ := Finset.mem_filter.mp now
      exact ⟨⟨a,ap,sa⟩,⟨b,bp,sb⟩⟩
    rcases xq with xa|xb <;> rcases yq with ya|yb
    · exact minimal _ al ⟨parts.1,xa,y,yp,ya⟩
    · have opp := contradictionAt (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,ht,cq,x,xr,xa,y,yr,xy,yb⟩)
      exact minimal _ al ⟨parts.1,xa,opp.1⟩
    · have opp := contradictionAt (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,ht,cq,y,yr,ya,x,xr,xy.symm,xb⟩)
      exact minimal _ bl ⟨parts.2,xb,opp.2⟩
    · exact minimal _ bl ⟨parts.2,xb,y,yp,yb⟩
  · rw [val_gate hs _ j hj,ht,gop_true,Bool.and_eq_true] at xq yq
    by_cases first : val D off (opA D j)=false
    · exact minimal _ al ⟨first,xq.1,y,yp,yq.1⟩
    · have second : val D off (opB D j)=false := by
        cases hA : val D off (opA D j) <;> simp_all [val_gate hs off j hj,ht,gop_true]
      exact minimal _ bl ⟨second,xq.2,y,yp,yq.2⟩

theorem exposure_price (hs : Strict n D) (row : Fin n → Test n) (off : Test n)
    (inputs : ∀ (i a b : Fin n), off i=false → row a i=true → row b i=true → a=b)
    (P : Finset (Fin n)) (w : ℕ) (cold : val D off w=false) (seen : ∀a∈P,sees D row a w) :
    P.card ≤ (credits D row off P).card+1 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P hx ih =>
    have sub (v) (hv : v∈P) := seen v (Finset.mem_insert_of_mem hv)
    by_cases ne : P.Nonempty
    · obtain ⟨y,hy⟩ := ne
      have more := exposure_step hs row off inputs hx cold (seen x (Finset.mem_insert_self _ _)) ⟨y,hy,sub y hy⟩
      have prev := ih sub
      rw [Finset.card_insert_of_notMem hx]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
      simp

open Geometry17245
def lines : Finset V := Finset.univ.filter fun (i : V) => (13 : Nat) ≤ i.val
def neighborhood (l : V) : Finset V := Finset.univ.filter fun v => G l v
def pts : Finset V := Finset.univ.filter fun (i : V) => i.val < (13 : Nat)
def outer (l : V) : Test 26 := sem_ind (pts \ neighborhood l)
def pointsOn : Test 26 := fun i => decide (i.val<13)
def withLine (l : V) : Test 26 := fun i => pointsOn i || decide (i=l)
def bankFees (D : Dag) (l : V) := credits D single (outer l) (neighborhood l)
def outputFees (D : Dag) := credits D withLine pointsOn lines
def conjunctions (D : Dag) := (Finset.range D.length).filter fun j => tag D j=true

def Bank (D : Dag) : Prop :=
  ∀ l∈lines, ∃ w, val D (outer l) w=false ∧ ∀v∈neighborhood l, sees D single v w

theorem graphData : lines.card = 13 ∧
   (∀l∈lines, (neighborhood l).card=4) ∧
   (∀l∈lines,∀i∈neighborhood l,pointsOn i=true) ∧
   (∀ l∈lines, ∀ m∈lines, l≠m → ∀a∈neighborhood l,∀b∈neighborhood l,
     a∈neighborhood m → b∈neighborhood m → a=b) ∧
   (∀ u v : V,G u v → ¬(pointsOn u=true ∧ pointsOn v=true)) ∧
   (∀l∈lines,∃p, G p l ∧ pointsOn p=true) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have isSmall : ∀l m : V,l≠m → (neighborhood l ∩ neighborhood m).card≤1 := by decide +kernel
    intro l _ m _ ne a ha b hb ham hbm
    exact Finset.card_le_one.mp (isSmall l m ne) a (Finset.mem_inter.mpr ⟨ha,ham⟩) b
      (Finset.mem_inter.mpr ⟨hb,hbm⟩)
  · decide +kernel
  · decide +kernel

theorem credit_rows {row : V → Test 26} {off : Test 26} {P : Finset V}
    {D : Dag} (hs : Strict 26 D) {j : ℕ} (hj : j∈credits D row off P) :
    j<D.length ∧ tag D j=false ∧ val D off (26+j)=false ∧
      ∃a∈P, ∃b∈P, a≠b ∧ sees D row a (26+j) ∧ sees D row b (26+j) := by
  obtain ⟨bound,ht,hc,a,ha,sa,b,hb,ab,sb⟩ := Finset.mem_filter.mp hj
  have lim := Finset.mem_range.mp bound
  refine ⟨lim,ht,hc,a,ha,b,hb,ab,?_,?_⟩
  · unfold sees at *
    rw [val_gate hs _ j lim,ht,gop_false,sa]
    rfl
  · unfold sees at *
    rw [val_gate hs _ j lim,ht,gop_false,sb]
    simp

theorem supported {D : Dag} (hs : Strict 26 D) {l v : V} {w : ℕ}
    (hv : v∈pts) (cold : val D (outer l) w=false) (seen : sees D single v w) : v∈neighborhood l := by
  by_contra no
  have hot : outer l v=true := by simp [outer,sem_ind,hv,no]
  have lit := val_mono hs (single v) (outer l) (sem_single_le hot) w seen
  rw [cold] at lit
  contradiction

theorem chainData : pts.card=13 ∧ (∀ l∈lines, neighborhood l ⊆ pts) ∧
    (∀p∈pts,∃l∈lines,G p l) ∧ (∀l∈lines,∃p∈pts,G l p) ∧
    (∀ l∈lines, ¬ sem_Edge G (sem_ins l (outer l)) ∧ ∀p∈neighborhood l,
      sem_Edge G (sem_ins l (sem_ind {p})) ∧ ¬sem_Edge G (sem_ind {p})) := by
  unfold sem_Edge
  decide +kernel

theorem line_chain {D : Dag} (hg : sem_Gr G) (h : StrictLive 26 D) (hc : sem_Comp 26 G D)
    {l : V} (hl : l∈lines) (chain : sem_Chain 26 D l.val (outW 26 D)) :
    ∃ w, val D (outer l) w=false ∧ ∀v∈neighborhood l,sees D single v w := by
  obtain ⟨-,incl,_,_,tests⟩ := chainData
  obtain ⟨neg,pos⟩ := tests l hl
  have off : val D (sem_ins l (outer l)) (outW 26 D)=false := by
    cases v : val D (sem_ins l (outer l)) (outW 26 D) with
    | false => rfl
    | true => exact False.elim (neg ((hc _).mp v))
  obtain ⟨j,s,-,-,-,-,cold,mask⟩ := cold_factor h.1 l _ chain
    pts (neighborhood l) (incl l hl) off (fun a ha => (hc _).mpr (pos a ha).1) (by
      intro a ha
      cases v : val D (sem_ind {a}) (outW 26 D) with
      | false => rfl
      | true => exact False.elim ((pos a ha).2 ((hc _).mp v)))
  refine ⟨_,cold,?_⟩
  intro p hp
  rw [←mask] at hp
  exact mem_supp.mp (Finset.mem_inter.mp hp).1


def Ready (D : Dag) (l : V) : Prop := ∃ w, val D (outer l) w=false ∧
    ∀v∈neighborhood l,sees D single v w
noncomputable def absent (J : Finset V) (D : Dag) : Finset V := by classical exact J.filter (fun l => ¬Ready D l)
theorem absent_mem {D : Dag} {J : Finset V} {l : V} : l∈absent J D ↔ l∈J ∧ ¬Ready D l := by classical simp [absent]

theorem incomparable : ∀ l∈lines,∀m∈lines,l≠m → ∃ a∈pts,G m a ∧ ¬G l a := by decide +kernel
theorem independent : ∀ a∈pts,∀ b∈pts,¬G a b := by decide +kernel

theorem loss {D : Dag} (hg : sem_Gr G) (h : StrictLive 26 D) (hc : sem_Comp 26 G D)
    {J : Finset V} (side : J ⊆ lines) (mode : J ⊆ ineligSet 26 D) : (absent J D).card ≤ Bzero 26 D := by
  classical
  have hub : ∀ l∈absent J D, ∃ w, sem_Chain 26 D l.val w ∧ 2≤fanout D w ∧ supp 26 D w=∅ := by
    intro l hl
    obtain ⟨inside,miss⟩ := absent_mem.mp hl
    rcases sem_inelig_reach hg h hc (mode inside) with chain|q
    · exact (miss (line_chain hg h hc (side inside) chain)).elim
    · exact q
  choose! w hw using hub
  have inj : Set.InjOn w (↑(absent J D)) := by
    intro l hl m hm eqw
    by_contra ne
    obtain ⟨inside,miss⟩ := absent_mem.mp hl
    obtain ⟨ch,-⟩ := hw l hl
    obtain ⟨cm,-⟩ := hw m hm
    rw [←eqw] at cm
    obtain ⟨j,t,_,_,_,_,cold,hit⟩ := cold_shared hg h.1 hc pts independent ch
      (sem_chain_dom h.1 cm) (incomparable l (side inside) m (side (absent_mem.mp hm).1) ne)
    have eq : slice G pts l = neighborhood l := by
      ext a
      rw [mem_slice]
      constructor
      · intro ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha.2⟩
      · intro ha
        exact ⟨chainData.2.1 l (side inside) ha,(Finset.mem_filter.mp ha).2⟩
    apply miss
    refine ⟨src D (j,t),?_,?_⟩
    · simpa only [outer,eq] using cold
    · intro a ha
      exact mem_supp.mp ((hit a (chainData.2.1 l (side inside) ha)).mpr (Finset.mem_filter.mp ha).2)
  let Z := (absent J D).image w
  have sub : Z ⊆ (inner 26 D).filter (fun v => ¬ (supp 26 D v).Nonempty) := by
    intro v hv
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hv
    exact sem_bzero_mem h.1 (hw l hl).2.1 (hw l hl).2.2
  have sum : Z.card ≤ Bzero 26 D := by
    calc Z.card = ∑ _v ∈ Z, 1 := by simp
         _ ≤ ∑ v ∈ Z, (fanout D v - 1) := by
           apply Finset.sum_le_sum
           intro v hv
           obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hv
           have fan := (hw l hl).2.1
           omega
         _ ≤ Bzero 26 D := Finset.sum_le_sum_of_subset sub
  simpa only [Z,Finset.card_image_of_injOn inj] using sum
theorem bank_subset {D : Dag} (hs : Strict 26 D) (L : Finset V) (sub : L ⊆ lines) (bank : ∀ l∈L,Ready D l) : 3*L.card≤(L.biUnion (bankFees D)).card := by
  classical
  obtain ⟨nlines,degree,left,linear,offGraph,hotGraph⟩ := graphData
  have separate : ∀ l∈L,∀ m∈L,l≠m → Disjoint (bankFees D l) (bankFees D m) := by
    intro l hl m hm ne
    rw [Finset.disjoint_left]
    intro j jl jm
    obtain ⟨_,_,_,a,ha,b,hb,ab,sa,sb⟩ := credit_rows hs jl
    have cold := (credit_rows hs jm).2.2.1
    have pa : a∈pts := Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true (left l (sub hl) a ha)⟩
    have pb : b∈pts := Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true (left l (sub hl) b hb)⟩
    exact ab (linear l (sub hl) m (sub hm) ne a ha b hb (supported hs pa cold sa) (supported hs pb cold sb))
  have bankFour (l : V) (hl : l∈L) : 3 ≤ (bankFees D l).card := by
    obtain ⟨w,cold,seen⟩ := bank l hl
    have amount := exposure_price hs single (outer l) (by
      intro i a b _ ha hb
      simp [single] at ha hb
      exact ha.symm.trans hb) (neighborhood l) w cold seen
    rw [degree l (sub hl)] at amount
    change 3≤(credits D single (outer l) (neighborhood l)).card
    omega
  let B := L.biUnion (bankFees D)
  have bankTotal : 3*L.card≤B.card := by
    change 3*L.card ≤ (L.biUnion (bankFees D)).card
    rw [Finset.card_biUnion (by intro i hi j hj hne; exact separate i hi j hj hne)]
    have bound := Finset.sum_le_sum bankFour
    simpa [Nat.mul_comm] using bound
  exact bankTotal


theorem pure_charge {D : Dag} (hg : sem_Gr G) (h : StrictLive 26 D) (hc : sem_Comp 26 G D)
    (pure : ineligSet 26 D ⊆ lines) : 25+3*(ineligSet 26 D).card ≤ D.length + 2*Bzero 26 D := by
  classical
  let I := ineligSet 26 D
  let L := I \ absent I D
  have subL : L ⊆ lines := fun _ hv => pure (Finset.mem_sdiff.mp hv).1
  have bank : ∀l∈L,Ready D l := by
    intro l hl
    obtain ⟨mem,notin⟩ := Finset.mem_sdiff.mp hl
    by_contra neg
    exact notin (absent_mem.mpr ⟨mem,neg⟩)
  have dis : (absent I D).card ≤ Bzero 26 D := loss hg h hc pure (show I ⊆ ineligSet 26 D from subset_rfl)
  have toll := Finset.card_sdiff_add_card_eq_card (show absent I D ⊆ I from fun _ hv => (absent_mem.mp hv).1)
  change L.card+_=I.card at toll
  obtain ⟨pcount,pin,_,nbl,-⟩ := chainData
  have total : I.card + (eligSet 26 D).card = 26 := by
    simpa [I,ineligSet] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (eligSet 26 D))
  obtain ⟨pos,hp⟩ := k4_assigned hg h hc
  obtain ⟨b,hb⟩ := sem_exists_pureBranch hg h.1 hc
  have slot := k4_exits_ge hp pts I (fun l hl => ⟨hl,nbl _ (pure hl)⟩)
  have nex := Finset.card_le_card slot.1
  rw [slot.2] at nex
  have sub : L.biUnion (bankFees D) ⊆ merges 26 D (carrierT 26 D pts) := by
    intro j hj
    obtain ⟨l,hl,jl⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨hr,tag,_,a,ha,sa,b,hb,_,sb⟩ := Finset.mem_filter.mp jl
    have ja := Finset.mem_range.mp hr
    have keep {v : V} {w : ℕ} (hv : v∈neighborhood l) (sw : sees D single v w) : w∈carrierT 26 D pts :=
      k4_mem_carrier.mpr ⟨v,Finset.mem_inter.mpr ⟨mem_supp.mpr sw,pin l (subL hl) hv⟩⟩
    have aa : sees D single a (26+j) := by
      unfold sees at *
      rw [val_gate h.1 _ j ja,tag,gop_false,sa]
      rfl
    exact Finset.mem_filter.mpr ⟨hr,keep ha aa,keep ha sa,keep hb sb⟩
  have mergeCost := (bank_subset h.1 L subL bank).trans (Finset.card_le_card sub)
  have budget := k4_budget hg h hc b hb pts
  rw [pcount] at budget
  have raw := surplus_identity h
  have parts := totalSurplus_split 26 D
  change 25+3*I.card ≤ _
  have eabs : (absent (ineligSet 26 D) D).card=(absent I D).card := rfl
  have totalI : I.card=(I.image pos).card := slot.2.symm
  omega

end Exposure17245

namespace Exposure17245
open PEqualNP.Outside.L_meta_971_aux Geometry17245 Mixed17245
/-- The selected neighbors of distinct ready lines charge disjoint physical merge gates,
even when the carrier T contains points and lines and is smaller than the full shore. -/
theorem selected_bank {D : Dag} (hs : Strict 26 D) (T L : Finset V) (line : L⊆lines)
    (ready : ∀ l∈L, Ready D l) :
    ∑ l∈L,((neighborhood l∩T).card-1) ≤ (merges 26 D (carrierT 26 D T)).card := by
  classical
  let C (l : V) := credits D single (outer l) (neighborhood l∩T)
  have sub (l : V) : C l ⊆ bankFees D l := by
    intro j h
    obtain ⟨hr,flag,cold,a,ha,left,b,hb,ab,right⟩:=Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hr,flag,cold,a,(Finset.mem_inter.mp ha).1,left,b,(Finset.mem_inter.mp hb).1,ab,right⟩
  have sep : ∀l∈L,∀m∈L,l≠m → Disjoint (C l) (C m) := by
    intro l hl m hm ne
    apply Finset.disjoint_left.mpr
    intro j jl jm
    obtain ⟨_,_,_,a,ha,b,hb,ab,sa,sb⟩:=credit_rows hs (sub l jl)
    have cold:=(credit_rows hs (sub m jm)).2.2.1
    have pa : a∈pts:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true (graphData.2.2.1 l (line hl) a ha)⟩
    have pb : b∈pts:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true (graphData.2.2.1 l (line hl) b hb)⟩
    exact ab (graphData.2.2.2.1 l (line hl) m (line hm) ne a ha b hb (supported hs pa cold sa) (supported hs pb cold sb))
  have bound (l : V) (hl : l∈L) : (neighborhood l∩T).card-1≤(C l).card := by
    obtain ⟨w,cold,lit⟩:=ready l hl
    have q:=exposure_price hs single (outer l) (by intro i a b _ ha hb; simp [single] at ha hb; exact ha.symm.trans hb)
      (neighborhood l∩T) w cold (fun a ha=>lit a (Finset.mem_inter.mp ha).1)
    change (neighborhood l∩T).card≤(C l).card+1 at q
    omega
  have merge : L.biUnion C ⊆ merges 26 D (carrierT 26 D T) := by
    intro j hj
    obtain ⟨l,_,h⟩:=Finset.mem_biUnion.mp hj
    obtain ⟨hr,tag,_,a,ha,sa,b,hb,_,sb⟩:=Finset.mem_filter.mp h
    have ja:=Finset.mem_range.mp hr
    have keep {v : V} {w : Nat} (hv : v∈neighborhood l∩T) (sw : sees D single v w) : w∈carrierT 26 D T :=
      k4_mem_carrier.mpr ⟨v,Finset.mem_inter.mpr ⟨mem_supp.mpr sw,(Finset.mem_inter.mp hv).2⟩⟩
    have hot : sees D single a (26+j) := by unfold sees at *; rw [val_gate hs _ j ja,tag,gop_false,sa];rfl
    exact Finset.mem_filter.mpr ⟨hr,keep ha hot,keep ha sa,keep hb sb⟩
  have le:=Finset.card_le_card merge
  rw [Finset.card_biUnion (by intro l hl m hm ne; exact sep l hl m hm ne)] at le
  exact (Finset.sum_le_sum bound).trans le
end Exposure17245
namespace Mirror18948

set_option maxHeartbeats 0
set_option maxRecDepth 20000
open PEqualNP.Outside.L_meta_971_aux
variable {n : ℕ} {D : Dag}
abbrev Test (n : ℕ) := Fin n → Bool
def sees (D : Dag) (row : Fin n → Test n) (a : Fin n) (w : ℕ) := val D (row a) w = true
instance (D : Dag) (row : Fin n → Test n) (a : Fin n) (w : ℕ) : Decidable (sees D row a w) := by unfold sees; infer_instance
def credits (D : Dag) (row : Fin n → Test n) (off : Test n) (P : Finset (Fin n)) :=
  (Finset.range D.length).filter fun j => tag D j = false ∧ val D off (n+j) = false ∧
    ∃ a∈P, sees D row a (opA D j) ∧ ∃ b∈P, a≠b ∧ sees D row b (opB D j)

theorem exposure_step (hs : Strict n D) (row : Fin n → Test n) (off : Test n)
    (inputs : ∀ (i a b : Fin n), off i=false → row a i=true → row b i=true → a=b)
    {P : Finset (Fin n)} {x : Fin n} (hx : x∉P) {w : ℕ} (cold : val D off w=false)
    (sx : sees D row x w) (someP : ∃y∈P,sees D row y w) :
    (credits D row off P).card < (credits D row off (insert x P)).card := by
  classical
  let joint (v : ℕ) := val D off v=false ∧ sees D row x v ∧ ∃y∈P,sees D row y v
  have ex : ∃v, joint v := ⟨w,cold,sx,someP⟩
  have spec := Nat.find_spec ex
  have minimal : ∀ v, v < Nat.find ex → ¬joint v := fun v hv => Nat.find_min ex hv
  generalize Nat.find ex = q at spec minimal
  obtain ⟨cq,xq,y,yp,yq⟩ := spec
  have qlarge : n≤q := by
    by_contra! h
    change val D (row x) q = true at xq
    change val D (row y) q = true at yq
    rw [val_input D _ q h] at cq xq yq
    exact hx ((inputs ⟨q,h⟩ x y cq xq yq).symm ▸ yp)
  have qsmall : q < n+D.length := by
    by_contra! hr
    change val D (row x) q = true at xq
    rw [val_ge D _ q hr] at xq
    contradiction
  obtain ⟨j,rfl⟩ : ∃j,q=n+j := ⟨q-n,by omega⟩
  have hj : j<D.length := by omega
  obtain ⟨al,bl,-⟩ := hs j hj
  have sub : credits D row off P ⊆ credits D row off (insert x P) := by
    intro k hk
    obtain ⟨kr,kt,kc,a,ap,sa,b,bp,ab,sb⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨kr,kt,kc,a,Finset.mem_insert_of_mem ap,sa,
      b,Finset.mem_insert_of_mem bp,ab,sb⟩
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)
  intro eqm
  change val D (row x) (n+j) = true at xq
  change val D (row y) (n+j) = true at yq
  have xy : x≠y := fun h => hx (h ▸ yp)
  have xr : x∈insert x P := Finset.mem_insert_self _ _
  have yr : y∈insert x P := Finset.mem_insert_of_mem yp
  cases ht : tag D j
  · rw [val_gate hs _ j hj,ht,gop_false,Bool.or_eq_true] at xq yq
    have parts : val D off (opA D j)=false ∧ val D off (opB D j)=false := by
      simpa [val_gate hs _ j hj,ht,gop_false] using cq
    have contradictionAt (now : j∈credits D row off (insert x P)) :
        (∃a∈P,sees D row a (opA D j)) ∧ (∃b∈P,sees D row b (opB D j)) := by
      rw [←eqm] at now
      obtain ⟨_,_,_,a,ap,sa,b,bp,_,sb⟩ := Finset.mem_filter.mp now
      exact ⟨⟨a,ap,sa⟩,⟨b,bp,sb⟩⟩
    rcases xq with xa|xb <;> rcases yq with ya|yb
    · exact minimal _ al ⟨parts.1,xa,y,yp,ya⟩
    · have opp := contradictionAt (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,ht,cq,x,xr,xa,y,yr,xy,yb⟩)
      exact minimal _ al ⟨parts.1,xa,opp.1⟩
    · have opp := contradictionAt (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,ht,cq,y,yr,ya,x,xr,xy.symm,xb⟩)
      exact minimal _ bl ⟨parts.2,xb,opp.2⟩
    · exact minimal _ bl ⟨parts.2,xb,y,yp,yb⟩
  · rw [val_gate hs _ j hj,ht,gop_true,Bool.and_eq_true] at xq yq
    by_cases first : val D off (opA D j)=false
    · exact minimal _ al ⟨first,xq.1,y,yp,yq.1⟩
    · have second : val D off (opB D j)=false := by
        cases hA : val D off (opA D j) <;> simp_all [val_gate hs off j hj,ht,gop_true]
      exact minimal _ bl ⟨second,xq.2,y,yp,yq.2⟩

theorem exposure_price (hs : Strict n D) (row : Fin n → Test n) (off : Test n)
    (inputs : ∀ (i a b : Fin n), off i=false → row a i=true → row b i=true → a=b)
    (P : Finset (Fin n)) (w : ℕ) (cold : val D off w=false) (seen : ∀a∈P,sees D row a w) :
    P.card ≤ (credits D row off P).card+1 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P hx ih =>
    have sub (v) (hv : v∈P) := seen v (Finset.mem_insert_of_mem hv)
    by_cases ne : P.Nonempty
    · obtain ⟨y,hy⟩ := ne
      have more := exposure_step hs row off inputs hx cold (seen x (Finset.mem_insert_self _ _)) ⟨y,hy,sub y hy⟩
      have prev := ih sub
      rw [Finset.card_insert_of_notMem hx]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
      simp

open Geometry17245
def lines : Finset V := Finset.univ.filter fun (i : V) => i.val < (13 : Nat)
def neighborhood (l : V) : Finset V := Finset.univ.filter fun v => G l v
def pts : Finset V := Finset.univ.filter fun (i : V) => (13 : Nat) ≤ i.val
def outer (l : V) : Test 26 := sem_ind (pts \ neighborhood l)
def pointsOn : Test 26 := fun (i : Fin 26) => decide ((13 : Nat) ≤ i.val)
def withLine (l : V) : Test 26 := fun i => pointsOn i || decide (i=l)
def bankFees (D : Dag) (l : V) := credits D single (outer l) (neighborhood l)
def outputFees (D : Dag) := credits D withLine pointsOn lines
def conjunctions (D : Dag) := (Finset.range D.length).filter fun j => tag D j=true

def Bank (D : Dag) : Prop :=
  ∀ l∈lines, ∃ w, val D (outer l) w=false ∧ ∀v∈neighborhood l, sees D single v w

theorem graphData : lines.card = 13 ∧
   (∀l∈lines, (neighborhood l).card=4) ∧
   (∀l∈lines,∀i∈neighborhood l,pointsOn i=true) ∧
   (∀ l∈lines, ∀ m∈lines, l≠m → ∀a∈neighborhood l,∀b∈neighborhood l,
     a∈neighborhood m → b∈neighborhood m → a=b) ∧
   (∀ u v : V,G u v → ¬(pointsOn u=true ∧ pointsOn v=true)) ∧
   (∀l∈lines,∃p, G p l ∧ pointsOn p=true) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have isSmall : ∀l m : V,l≠m → (neighborhood l ∩ neighborhood m).card≤1 := by decide +kernel
    intro l _ m _ ne a ha b hb ham hbm
    exact Finset.card_le_one.mp (isSmall l m ne) a (Finset.mem_inter.mpr ⟨ha,ham⟩) b
      (Finset.mem_inter.mpr ⟨hb,hbm⟩)
  · decide +kernel
  · decide +kernel

theorem credit_rows {row : V → Test 26} {off : Test 26} {P : Finset V}
    {D : Dag} (hs : Strict 26 D) {j : ℕ} (hj : j∈credits D row off P) :
    j<D.length ∧ tag D j=false ∧ val D off (26+j)=false ∧
      ∃a∈P, ∃b∈P, a≠b ∧ sees D row a (26+j) ∧ sees D row b (26+j) := by
  obtain ⟨bound,ht,hc,a,ha,sa,b,hb,ab,sb⟩ := Finset.mem_filter.mp hj
  have lim := Finset.mem_range.mp bound
  refine ⟨lim,ht,hc,a,ha,b,hb,ab,?_,?_⟩
  · unfold sees at *
    rw [val_gate hs _ j lim,ht,gop_false,sa]
    rfl
  · unfold sees at *
    rw [val_gate hs _ j lim,ht,gop_false,sb]
    simp

theorem supported {D : Dag} (hs : Strict 26 D) {l v : V} {w : ℕ}
    (hv : v∈pts) (cold : val D (outer l) w=false) (seen : sees D single v w) : v∈neighborhood l := by
  by_contra no
  have hot : outer l v=true := by simp [outer,sem_ind,hv,no]
  have lit := val_mono hs (single v) (outer l) (sem_single_le hot) w seen
  rw [cold] at lit
  contradiction

theorem chainData : pts.card=13 ∧ (∀ l∈lines, neighborhood l ⊆ pts) ∧
    (∀p∈pts,∃l∈lines,G p l) ∧ (∀l∈lines,∃p∈pts,G l p) ∧
    (∀ l∈lines, ¬ sem_Edge G (sem_ins l (outer l)) ∧ ∀p∈neighborhood l,
      sem_Edge G (sem_ins l (sem_ind {p})) ∧ ¬sem_Edge G (sem_ind {p})) := by
  unfold sem_Edge
  decide +kernel

theorem line_chain {D : Dag} (hg : sem_Gr G) (h : StrictLive 26 D) (hc : sem_Comp 26 G D)
    {l : V} (hl : l∈lines) (chain : sem_Chain 26 D l.val (outW 26 D)) :
    ∃ w, val D (outer l) w=false ∧ ∀v∈neighborhood l,sees D single v w := by
  obtain ⟨-,incl,_,_,tests⟩ := chainData
  obtain ⟨neg,pos⟩ := tests l hl
  have off : val D (sem_ins l (outer l)) (outW 26 D)=false := by
    cases v : val D (sem_ins l (outer l)) (outW 26 D) with
    | false => rfl
    | true => exact False.elim (neg ((hc _).mp v))
  obtain ⟨j,s,-,-,-,-,cold,mask⟩ := cold_factor h.1 l _ chain
    pts (neighborhood l) (incl l hl) off (fun a ha => (hc _).mpr (pos a ha).1) (by
      intro a ha
      cases v : val D (sem_ind {a}) (outW 26 D) with
      | false => rfl
      | true => exact False.elim ((pos a ha).2 ((hc _).mp v)))
  refine ⟨_,cold,?_⟩
  intro p hp
  rw [←mask] at hp
  exact mem_supp.mp (Finset.mem_inter.mp hp).1


def Ready (D : Dag) (l : V) : Prop := ∃ w, val D (outer l) w=false ∧
    ∀v∈neighborhood l,sees D single v w
noncomputable def absent (J : Finset V) (D : Dag) : Finset V := by classical exact J.filter (fun l => ¬Ready D l)
theorem absent_mem {D : Dag} {J : Finset V} {l : V} : l∈absent J D ↔ l∈J ∧ ¬Ready D l := by classical simp [absent]

theorem incomparable : ∀ l∈lines,∀m∈lines,l≠m → ∃ a∈pts,G m a ∧ ¬G l a := by decide +kernel
theorem independent : ∀ a∈pts,∀ b∈pts,¬G a b := by decide +kernel

theorem loss {D : Dag} (hg : sem_Gr G) (h : StrictLive 26 D) (hc : sem_Comp 26 G D)
    {J : Finset V} (side : J ⊆ lines) (mode : J ⊆ ineligSet 26 D) : (absent J D).card ≤ Bzero 26 D := by
  classical
  have hub : ∀ l∈absent J D, ∃ w, sem_Chain 26 D l.val w ∧ 2≤fanout D w ∧ supp 26 D w=∅ := by
    intro l hl
    obtain ⟨inside,miss⟩ := absent_mem.mp hl
    rcases sem_inelig_reach hg h hc (mode inside) with chain|q
    · exact (miss (line_chain hg h hc (side inside) chain)).elim
    · exact q
  choose! w hw using hub
  have inj : Set.InjOn w (↑(absent J D)) := by
    intro l hl m hm eqw
    by_contra ne
    obtain ⟨inside,miss⟩ := absent_mem.mp hl
    obtain ⟨ch,-⟩ := hw l hl
    obtain ⟨cm,-⟩ := hw m hm
    rw [←eqw] at cm
    obtain ⟨j,t,_,_,_,_,cold,hit⟩ := cold_shared hg h.1 hc pts independent ch
      (sem_chain_dom h.1 cm) (incomparable l (side inside) m (side (absent_mem.mp hm).1) ne)
    have eq : slice G pts l = neighborhood l := by
      ext a
      rw [mem_slice]
      constructor
      · intro ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha.2⟩
      · intro ha
        exact ⟨chainData.2.1 l (side inside) ha,(Finset.mem_filter.mp ha).2⟩
    apply miss
    refine ⟨src D (j,t),?_,?_⟩
    · simpa only [outer,eq] using cold
    · intro a ha
      exact mem_supp.mp ((hit a (chainData.2.1 l (side inside) ha)).mpr (Finset.mem_filter.mp ha).2)
  let Z := (absent J D).image w
  have sub : Z ⊆ (inner 26 D).filter (fun v => ¬ (supp 26 D v).Nonempty) := by
    intro v hv
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hv
    exact sem_bzero_mem h.1 (hw l hl).2.1 (hw l hl).2.2
  have sum : Z.card ≤ Bzero 26 D := by
    calc Z.card = ∑ _v ∈ Z, 1 := by simp
         _ ≤ ∑ v ∈ Z, (fanout D v - 1) := by
           apply Finset.sum_le_sum
           intro v hv
           obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hv
           have fan := (hw l hl).2.1
           omega
         _ ≤ Bzero 26 D := Finset.sum_le_sum_of_subset sub
  simpa only [Z,Finset.card_image_of_injOn inj] using sum
theorem bank_subset {D : Dag} (hs : Strict 26 D) (L : Finset V) (sub : L ⊆ lines) (bank : ∀ l∈L,Ready D l) : 3*L.card≤(L.biUnion (bankFees D)).card := by
  classical
  obtain ⟨nlines,degree,left,linear,offGraph,hotGraph⟩ := graphData
  have separate : ∀ l∈L,∀ m∈L,l≠m → Disjoint (bankFees D l) (bankFees D m) := by
    intro l hl m hm ne
    rw [Finset.disjoint_left]
    intro j jl jm
    obtain ⟨_,_,_,a,ha,b,hb,ab,sa,sb⟩ := credit_rows hs jl
    have cold := (credit_rows hs jm).2.2.1
    have pa : a∈pts := Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true (left l (sub hl) a ha)⟩
    have pb : b∈pts := Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true (left l (sub hl) b hb)⟩
    exact ab (linear l (sub hl) m (sub hm) ne a ha b hb (supported hs pa cold sa) (supported hs pb cold sb))
  have bankFour (l : V) (hl : l∈L) : 3 ≤ (bankFees D l).card := by
    obtain ⟨w,cold,seen⟩ := bank l hl
    have amount := exposure_price hs single (outer l) (by
      intro i a b _ ha hb
      simp [single] at ha hb
      exact ha.symm.trans hb) (neighborhood l) w cold seen
    rw [degree l (sub hl)] at amount
    change 3≤(credits D single (outer l) (neighborhood l)).card
    omega
  let B := L.biUnion (bankFees D)
  have bankTotal : 3*L.card≤B.card := by
    change 3*L.card ≤ (L.biUnion (bankFees D)).card
    rw [Finset.card_biUnion (by intro i hi j hj hne; exact separate i hi j hj hne)]
    have bound := Finset.sum_le_sum bankFour
    simpa [Nat.mul_comm] using bound
  exact bankTotal


theorem pure_charge {D : Dag} (hg : sem_Gr G) (h : StrictLive 26 D) (hc : sem_Comp 26 G D)
    (pure : ineligSet 26 D ⊆ lines) : 25+3*(ineligSet 26 D).card ≤ D.length + 2*Bzero 26 D := by
  classical
  let I := ineligSet 26 D
  let L := I \ absent I D
  have subL : L ⊆ lines := fun _ hv => pure (Finset.mem_sdiff.mp hv).1
  have bank : ∀l∈L,Ready D l := by
    intro l hl
    obtain ⟨mem,notin⟩ := Finset.mem_sdiff.mp hl
    by_contra neg
    exact notin (absent_mem.mpr ⟨mem,neg⟩)
  have dis : (absent I D).card ≤ Bzero 26 D := loss hg h hc pure (show I ⊆ ineligSet 26 D from subset_rfl)
  have toll := Finset.card_sdiff_add_card_eq_card (show absent I D ⊆ I from fun _ hv => (absent_mem.mp hv).1)
  change L.card+_=I.card at toll
  obtain ⟨pcount,pin,_,nbl,-⟩ := chainData
  have total : I.card + (eligSet 26 D).card = 26 := by
    simpa [I,ineligSet] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (eligSet 26 D))
  obtain ⟨pos,hp⟩ := k4_assigned hg h hc
  obtain ⟨b,hb⟩ := sem_exists_pureBranch hg h.1 hc
  have slot := k4_exits_ge hp pts I (fun l hl => ⟨hl,nbl _ (pure hl)⟩)
  have nex := Finset.card_le_card slot.1
  rw [slot.2] at nex
  have sub : L.biUnion (bankFees D) ⊆ merges 26 D (carrierT 26 D pts) := by
    intro j hj
    obtain ⟨l,hl,jl⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨hr,tag,_,a,ha,sa,b,hb,_,sb⟩ := Finset.mem_filter.mp jl
    have ja := Finset.mem_range.mp hr
    have keep {v : V} {w : ℕ} (hv : v∈neighborhood l) (sw : sees D single v w) : w∈carrierT 26 D pts :=
      k4_mem_carrier.mpr ⟨v,Finset.mem_inter.mpr ⟨mem_supp.mpr sw,pin l (subL hl) hv⟩⟩
    have aa : sees D single a (26+j) := by
      unfold sees at *
      rw [val_gate h.1 _ j ja,tag,gop_false,sa]
      rfl
    exact Finset.mem_filter.mpr ⟨hr,keep ha aa,keep ha sa,keep hb sb⟩
  have mergeCost := (bank_subset h.1 L subL bank).trans (Finset.card_le_card sub)
  have budget := k4_budget hg h hc b hb pts
  rw [pcount] at budget
  have raw := surplus_identity h
  have parts := totalSurplus_split 26 D
  change 25+3*I.card ≤ _
  have eabs : (absent (ineligSet 26 D) D).card=(absent I D).card := rfl
  have totalI : I.card=(I.image pos).card := slot.2.symm
  omega

end Mirror18948
namespace Mirror18948
open PEqualNP.Outside.L_meta_971_aux Geometry17245 Mixed17245
/-- The selected neighbors of distinct ready lines charge disjoint physical merge gates,
even when the carrier T contains points and lines and is smaller than the full shore. -/
theorem selected_bank {D : Dag} (hs : Strict 26 D) (T L : Finset V) (line : L⊆lines)
    (ready : ∀ l∈L, Ready D l) :
    ∑ l∈L,((neighborhood l∩T).card-1) ≤ (merges 26 D (carrierT 26 D T)).card := by
  classical
  let C (l : V) := credits D single (outer l) (neighborhood l∩T)
  have sub (l : V) : C l ⊆ bankFees D l := by
    intro j h
    obtain ⟨hr,flag,cold,a,ha,left,b,hb,ab,right⟩:=Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hr,flag,cold,a,(Finset.mem_inter.mp ha).1,left,b,(Finset.mem_inter.mp hb).1,ab,right⟩
  have sep : ∀l∈L,∀m∈L,l≠m → Disjoint (C l) (C m) := by
    intro l hl m hm ne
    apply Finset.disjoint_left.mpr
    intro j jl jm
    obtain ⟨_,_,_,a,ha,b,hb,ab,sa,sb⟩:=credit_rows hs (sub l jl)
    have cold:=(credit_rows hs (sub m jm)).2.2.1
    have pa : a∈pts:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true (graphData.2.2.1 l (line hl) a ha)⟩
    have pb : b∈pts:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true (graphData.2.2.1 l (line hl) b hb)⟩
    exact ab (graphData.2.2.2.1 l (line hl) m (line hm) ne a ha b hb (supported hs pa cold sa) (supported hs pb cold sb))
  have bound (l : V) (hl : l∈L) : (neighborhood l∩T).card-1≤(C l).card := by
    obtain ⟨w,cold,lit⟩:=ready l hl
    have q:=exposure_price hs single (outer l) (by intro i a b _ ha hb; simp [single] at ha hb; exact ha.symm.trans hb)
      (neighborhood l∩T) w cold (fun a ha=>lit a (Finset.mem_inter.mp ha).1)
    change (neighborhood l∩T).card≤(C l).card+1 at q
    omega
  have merge : L.biUnion C ⊆ merges 26 D (carrierT 26 D T) := by
    intro j hj
    obtain ⟨l,_,h⟩:=Finset.mem_biUnion.mp hj
    obtain ⟨hr,tag,_,a,ha,sa,b,hb,_,sb⟩:=Finset.mem_filter.mp h
    have ja:=Finset.mem_range.mp hr
    have keep {v : V} {w : Nat} (hv : v∈neighborhood l∩T) (sw : sees D single v w) : w∈carrierT 26 D T :=
      k4_mem_carrier.mpr ⟨v,Finset.mem_inter.mpr ⟨mem_supp.mpr sw,(Finset.mem_inter.mp hv).2⟩⟩
    have hot : sees D single a (26+j) := by unfold sees at *; rw [val_gate hs _ j ja,tag,gop_false,sa];rfl
    exact Finset.mem_filter.mpr ⟨hr,keep ha hot,keep ha sa,keep hb sb⟩
  have le:=Finset.card_le_card merge
  rw [Finset.card_biUnion (by intro l hl m hm ne; exact sep l hl m hm ne)] at le
  exact (Finset.sum_le_sum bound).trans le
end Mirror18948
namespace Price18948
open Geometry17245 Mixed17245 PEqualNP.Outside.L_meta_971_aux
abbrev Unit := (Σ _ : Nat,Nat)
def paid (D : Dag) (b : V→Nat) (T : Finset V) :=
  ((residualUnits 26 D b).filter (fun u=>(supp 26 D u.1 ∩ T).Nonempty)).card

theorem residual_size (D : Dag) (h : StrictLive 26 D) (b : V→Nat) (hb : PureBranch 26 D b) :
  (residualUnits 26 D b).card+51+Bzero 26 D = D.length+(ineligSet 26 D).card := by
  have p:=card_residual h.1 b hb
  have q:=surplus_identity h
  have s:=totalSurplus_split 26 D
  have card : (ineligSet 26 D).card+(eligSet 26 D).card=26 := by
    simpa [ineligSet] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (eligSet 26 D))
  omega

theorem flow {D : Dag} (h : StrictLive 26 D) (co : sem_Comp 26 G D) (b : V→Nat) (hb : PureBranch 26 D b)
    (T : Finset V) : (exitArcs 26 D (carrierT 26 D T)).card+(merges 26 D (carrierT 26 D T)).card=
      T.card+(T \ ineligSet 26 D).card+paid D b T := by
  have rhs:=surplus_carrierT_eq h.1 b hb T
  have eq : T∩eligSet 26 D=T \ ineligSet 26 D := by ext x; simp [ineligSet]
  rw [carrier_flow_union h T (by rw [sem_supp_out regular co,Finset.empty_inter]),rhs,eq]
  simp [paid,Nat.add_assoc]

def CompPrice (I T L : Finset V) (r m : Nat) :=
  ∀ Q∈(I∩L).powerset,Q.card≤r → m≤∑ z∈((I∩L)\Q),((nbr z∩T).card-1)
def GoodPrice (I T : Finset V) (r m : Nat) := (∃ z∈I,m+1≤(nbr z∩T).card) ∨
    CompPrice I T Exposure17245.lines r m ∨ CompPrice I T Mirror18948.lines r m

theorem charged {D : Dag} (h : StrictLive 26 D) (co : sem_Comp 26 G D) {I T : Finset V} (eq : ineligSet 26 D=I)
    {r m : Nat} (empty : Bzero 26 D≤r) (data : GoodPrice I T r m) : m≤(merges 26 D (carrierT 26 D T)).card := by
  classical
  rcases data with ⟨z,hz,bound⟩|forward|back
  · obtain ⟨pos,hp⟩:=k4_assigned regular h co
    have sub : nbr z∩T⊆supp 26 D (src D (pos z)) := fun a ha=> (hp.1 z (eq ▸ hz)).2.2.1 a (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
    have c:=Merge9800.support_price h.1 _ _ sub
    have i:=Finset.card_le_card (merges_mono (D:=D) (Finset.inter_subset_right : nbr z∩T⊆T))
    omega
  · let J:=I∩Exposure17245.lines
    let Q:=Exposure17245.absent J D
    have le : Q⊆J := fun l hl=>(Exposure17245.absent_mem.mp hl).1
    have low:=Exposure17245.loss regular h co (Finset.inter_subset_right : J⊆_) (eq ▸ (Finset.inter_subset_left : J⊆I))
    apply (forward Q (Finset.mem_powerset.mpr le) (low.trans empty)).trans
    apply Exposure17245.selected_bank h.1 T _ (Finset.sdiff_subset.trans Finset.inter_subset_right)
    intro l hl
    by_contra no
    exact (Finset.mem_sdiff.mp hl).2 (Exposure17245.absent_mem.mpr ⟨(Finset.mem_sdiff.mp hl).1,no⟩)
  · let J:=I∩Mirror18948.lines
    let Q:=Mirror18948.absent J D
    have le : Q⊆J := fun l hl=>(Mirror18948.absent_mem.mp hl).1
    have low:=Mirror18948.loss regular h co (Finset.inter_subset_right : J⊆_) (eq ▸ (Finset.inter_subset_left : J⊆I))
    apply (back Q (Finset.mem_powerset.mpr le) (low.trans empty)).trans
    apply Mirror18948.selected_bank h.1 T _ (Finset.sdiff_subset.trans Finset.inter_subset_right)
    intro l hl
    by_contra no
    exact (Finset.mem_sdiff.mp hl).2 (Mirror18948.absent_mem.mpr ⟨(Finset.mem_sdiff.mp hl).1,no⟩)

theorem exits {D : Dag} (h : StrictLive 26 D) (co : sem_Comp 26 G D) {I T U H : Finset V} {A : V→Finset V}
    (eq : ineligSet 26 D=I) (data : Data I T U H A) : (I\U).card+H.card≤(exitArcs 26 D (carrierT 26 D T)).card := by
  obtain ⟨pos,hp⟩:=k4_assigned regular h co
  apply partial_exits regular h.1 co hp T _ H A data.1 _ data.2.2
  intro i hi
  have hq:=Finset.mem_sdiff.mp hi
  exact ⟨eq ▸ hq.1,data.2.1 i hq.1 hq.2⟩

/-- A table row yields both lower bounds on the number of residual carriers meeting T. -/
theorem physical (D : Dag) (h : StrictLive 26 D) (co : sem_Comp 26 G D) (b : V→Nat) (hb : PureBranch 26 D b)
    {I T U H : Finset V} {A : V→Finset V} {r ex m : Nat} (eq : ineligSet 26 D=I) (empty : Bzero 26 D≤r)
    (data : Data I T U H A) (cost : ex≤(I\U).card+H.card) (mp : GoodPrice I T r m) :
    ex+m≤T.card+(T\I).card+paid D b T ∧ ∀ w : Nat,ex+((supp 26 D w∩T).card-1)≤T.card+(T\I).card+paid D b T := by
  have exle:=cost.trans (exits h co eq data)
  have merge:=charged h co eq empty mp
  have f:=flow h co b hb T
  rw [eq] at f
  refine ⟨by omega,?_⟩
  intro w
  have p:=Merge9800.support_price h.1 (supp 26 D w∩T) w Finset.inter_subset_left
  have i:=Finset.card_le_card (merges_mono (D:=D) (Finset.inter_subset_right : supp 26 D w∩T⊆T))
  omega
end Price18948
namespace Grant18948.Orbit54
open Geometry17245
abbrev R54 := Fin 54
abbrev A54 := Fin 192
def repWords : Array Nat := #[0x0,0x1,0x3,0x7,0xb,0xf,0x1d,0x1f,0x3f,0x4f,0x5f,0x7f,0xb1,0xb3,0xb7,0xbf,0xcf,0xdf,0xff,0x1df,0x1f3,0x1f7,0x1ff,0x2ff,0x3ff,0x77d,0x77f,0x7ff,0xfff,0x1fff,0x2004,0x2014,0x2034,0x2074,0x20b0,0x20b4,0x20f4,0x2174,0x21f4,0x2574,0x25f4,0x2df4,0x3df4,0x6030,0x6050,0x6070,0x60b0,0x60f0,0x6470,0x64f0,0x6cf0,0xe070,0xe470,0x160b0]
def permWords : Array Nat := #[0x338bdab49ca307b9ac5a928398a418820,0x1b9c5ed5a4e5183dcb52507314831040c,0x1cdce2f6ad2728c1ea4a0e6290620818b,0x2566c6b98530f9ddc33ac46504a90110c,0x1d2b3635cc2987cee7588ca0952022183,0x3369c1b7a45d8ac9e82898930c0a3902b,0x27774acd8d730a61e2328254808860ceb,0x1f3bba566c6b985306504a90110c19d62,0x255a46d38370fcbae20ac6051ca93208c,0x31593f369c1b7a45c930c0a3902b4144c,0x1d8ac9f9b4e0dbd226181472056828989,0x276acaf48bb306bf010284c4988829c6b,0x317b56939460f7372062d4941cc520c41,0x18b525073148310419c5ed5a4e5183dcd,0x16a4a0e6290620818dce2f6ad2728c1ee,0x14941cc520c410316e6e717b56939460f,0x67588ca0952022192b3635cc2987ceee,0xeb119412a4044306e959b1ae614c3e77,0xa839126181626054f7620dbd2569d639,0x46504a90110c19d73bba566c6b98530f,0x14619d20220412ad98ae5d2b3693bc22f,0x4158c0a3952641192ad2369c1b87e5d7,0x126181472056828998ac9f9b4e0dbd22e,0xa90110c19d6232830a61f3bba566c6b9,0x2062d4941cc520c57b56939460f73738,0xc5a928398a418838bdab49ca307b9b9,0x33595b0f9de30a35c9329833aca440440,0x235cc2987ceee959a443067588ca09520,0x2d3836f48bb1593f2b4144c4986051c81,0x24f8b6b8bd3369c1ca390461942962d00,0x238cc1f5a4e4dbd9c41a5073056a11580,0x2f4c3635cce567c1cb3910a0952311980,0x2349c2b27e6eec36c3130815a0ca3a4a0,0x2f48bb1593f369c1aa3902b4144c49860,0x334bda78ac9ed8ba0c4856828ce430940,0x2f58ba54c3e6dcc2ca08ceb1250c29880,0x2f87ba9394736ab6012914941c4c58cc0,0x2f2ad2369c1b87e5c158c0a3952641182,0x147205682898930c17a45d8ac9f9b4e0d,0x8860ceb119412a411ae614c3e7774acd,0x1882a56232883380369df30a6251ab9ed,0x8b60c48398a05243185ab49bb177cb2d,0x14b104e6291894006e946f6ad1f9c426d,0xa22010b51d8930c37a45f3849d6ce2ad,0x1b68d270ac9f9bbb0c20568328e928062,0x3377b7128d670a59c7329054ac6161040,0x3109b5d28ded5a3f273148c4a00352c41,0x217c3dd49ca39b55a5229283898b19801,0x2d3be614c4a3573dac4152b1194419c01,0x31793dd3b4235a3729315403a18b20c41,0x1d795691b4e0dc3f2b181472a4c823041,0x1f89dab2bd22ecc1aa13126220a71ac20,0x2f18524f9d5b8b3b2028c283ad2653082,0x2d383a4f8b6b8bd3261942962d0051c82,0x1d57de936c616c4b2b2814919ccc0a044,0x2f3852cd8d5ee9632b43025480e650c82,0x3156de917ce1275b2042d47624c309444,0x1cd7df10ac672a5b274a14532c6c08044,0x1b77e6d38d654861cb3250551c8160c02,0x2ce8e3307d693936e941cc15a84560083,0x1b3952d7ac5f9861cb50585310e940c02,0x2f38ba4d83eb4b63253982b0250c50c82,0x3148d6ee95a0f9e5aa3ac04430c548861,0x3147ca2e9c1b7ae6c130c0a4312b388a4,0x3149deae7b6128e6ca4ac01620c3388a4,0x3157c9d16c277a5b2730d404b10b09444,0x336762b2852337ddac3a9265a0a201023,0x2d9ae1d27c69385da651d2c5a04509003,0x2d79bdd2c5235865aa315225a18719001,0x1b1ae614c3e7774ac860ceb119412a404,0x330b5eb174a987cda758928614c402823,0x20fcced2ac697761a261925410ea0ac03,0x2b49ca307b9b9c5ec31040c5a928398a4,0x30f9de30a35d9acac808809329833aca4,0x2b994e2dbba14c3ecb1180c1a548204a7,0x2b79b9f4c4a36cc1aa2152b11d8819820,0x3389c1f4bc656ab9a82912c31d6a18820,0x2f9ac2727d22ec59a5131275a14609060,0x319bce2e9360fad2c60ac0943143208a7,0x2edb65f384ab48e1c54990b51c2400d82,0x30e6ddf9b4e3595209415472058300966,0x317a66d383a4f8b6a962d0051c8230ca1,0x295ce2307bad395da441c0c5a8a209923,0x1aecd656c3e778c28a60ceb2910110126,0x2adbd22f9c24eb67040216a3b126184a2,0x1d86da349c2b27e6e15a0ca3a4a018984,0x2f6ad2728c1ee6e7010316a4a0e629062,0x297ce270939b17d6c1624085a862218e5,0x319b55ae945f09d2e752d894002520866,0x2f0b667474a2fc55a55b12811d4401861,0x338ab6f48be7093ac85a8ec4986128880,0x2cec5650a466fbb72361d4932d0510081,0x32dc524f9ba30b56e5029883ad2218486,0x30e83ef4b4a359e5aa415243998b00861,0x28e6c5f984af59e2c34188b50589008e5,0x1aea4ab0c46777db2760d455990910024,0x2986ca0e9c5f6ae6e129d8a40169188c4,0x2d7a4f1983dae8caa96002b50867310a8,0x28e946f99b5f6862ab01c2351189408c5,0x335a62cf83a33936e94298059ca230483,0x335c52ed8ba1393ecb4280c48cc228487,0x2d3c55d4bc65983dab5112c3090519c01,0x299b4e0e93e2dae2e50a58b40147208c3,0x2b3b62f27c5b983a805052c590653a0c2,0x2d4be713849cd8beac4810b50c4431ca1,0x1b6cd70e93e349c2ea3a58b408a120066,0x1cf6da77cc298946a9588ca20ce00b105,0x250cd9af9ddd5a6222321833840452d25,0x2ee959b1ae614c3e6b119412a40443067,0x237c5a4f9d730a39a2328283ac851b120,0x24dbd9d1c660fad2660ad422b0041a507,0x30fada906c67774b2860d49018e50ac44,0x1b775b388c254acde83256a2888060c27,0x1b285b31c3af3ad1e640d822a8805a427,0x1b185ab49bb177cb2b60c48398a052424,0x33395a91addedc41cb185862a4e442840,0x1b175ab2bc313cd1e250d66220a062427,0x3148da79955f0bb9ac32c28228e548860,0x2cd8d730a61f3bba4c19d623282548088,0x1b985af58ba54c3e6b1250c2988050467,0x1b3759f794291ce2a2524cb230e040c25,0x2997daee6ce51862ab5250303087088c5,0x32e959b49de117e2ab628c33a40440825,0x2d9c55b7a45f3849cb51d8930c2511008,0x2f4cda70749f16d7014b168028e411865,0x317adb2d8464f74e8862d2a0048530c47,0x20ec3eedcca33ada854292408d8b100c7,0x272bb695ce2307bacc5a8a209923220e0,0x33584dcdbc656c3e8b2912c1810a30447,0x278cc1ed74655b5e842a12c0056a10ce6,0x297b4f1593db1743206242b414672184a,0x26ec5e35a35f684b2b01c293158312144,0x293766169622dbbeac1a4ab2014241cc1,0x32fb5dcd9ca30c56855a9281818438446,0x2d0be66daca387ba8c5952808d44300e2,0x26fabaf4cca30c59a55a9241198809c60,0x2f8cdaad74a2f84e8a5b128004a410cc7,0x251bdab47e7109b5c352c41398a462500,0x1d1956d7a4f1983dab50867310a84b001,0x211a56d395f0f765a262c6441ca64a801,0x2987dab994e2dbba0c1a548204a7588c0,0x311bb6957ce50cd9c452d070992361440,0x1d69d70d7ca37cc28a2312b08ca838046,0x319bce14b36357ba4c095203994320968,0x2706de91762b27e6c15a0a2624c3028e4,0x1d1c660fad2726dec34a0e60ad422b004,0x1d9acad87cef1851a6530675948808809,0x2f67471983eb49c9a83982b508ac01069,0x28e85e39b55f3961ab41c252298600923,0x2f97c676aba14c49ab1180829d4c09069,0x257c3e369c1d5a65a23200a3958b19121,0x9329833aca44045595b0f9de30a35d9,0x1232b0c15a888380569cb307d6f1c368e,0x120399612894c40c9374738abe14b3657,0x6151d60221862a451addd2b41f3cb714,0x202a0433998b5249183ef49e1d5b3732,0x60289893ad0a3049584e4fa45d8b36f9,0x61218a0531075a4527cdd185ab7cb714,0x315cd2f67ba129c5aa42c0c390c209469,0x332a61f68ba13adda64280c29d6249023,0x2d1a4e1593f37761a26102b4194749403,0x338bc9ee9da11ad1a62a8074316418829,0x2d5cde117ca93761a241d2b628c409403,0x248d68384a4530d1cdaaf9cb0da3a17,0xc1a548204a7588d87dab994e2dbba14,0x2f595a349e70d7c1cb08c4a3a4a441980,0x2f6856396d3137c9cb38c490a8a601188,0x2b8bd3369c1d27c5ac5a00a3904619429,0x1d5ce2d27d23784daa33127590a20a003,0x24fcda98ade6e8c1aa62066288e40ad20,0x2f195b0fa66b09b9a8518223aca44b060,0x333bd9f1c4a8eac1a64092b2b0e41a820,0x2997da58acef08b9ac518682ac8708920,0x2f685279755f1c49ab2b028128e601069,0x298bd62e9c2cf965a459c0a430a618921,0x2b4c5a77cc5ed941cb4858a20ce511900,0x2f495a758e5eec41ab1302a2a0e449860,0x272a5af58bf30c39a25a82c298874a060,0x219a5ed3c564f6c5c90ad0519c861280c,0x213bd2d9c55f2745ac42c25110e61a809,0x230b5693762ef965a45b06241cc502921,0x620818b5250731495a4e5183dcdce2f6,0x1280818b30c47510b99d31783dcdaca36,0x6c4804650507590b27ceb9851cd8df16,0x22fada97ce270939a85a862218e50b120,0x2efac311cd2569b9a839122515660b060,0x292ac3119ddf6cb5c121d835156642440,0x10b03029508e3290d6c4e998b5ee84ab7,0x12b00c48504ac390d67c6b99bb0d84a97,0x12700d022854c598907c735c3a6db5257,0x640044c3a548598b094e347bb2db5f15,0x3359c28f946f6c35c32918959cca40440]
def table : Array Nat := #[0x641060105c105810541050104c104810441040103c103810341030102c102810241020101c101810141010100c1008100410001,0xb1e0ade0a9e00000a5e0a1e09de099e095e0000035e00000000090208c208820842080207c207820742070206c2068200020001,0xe5f0e1f000000000ddf0d9f0d5f0d1f000000000000000003030cc30c8308440c430c030bc30b830b430004000300020002,0xe20000000000000106010200fe0000000000000000003050b060b050f8506850f460f060ec60e850005000300030003,0x12a2000012621222000000000000000011c50cc51185114c11050c050bc510c510850004000500040004,0x13a30fe30000000000000000030713471307128d0c4712c9000910c700070005000500050005,0x162100000000000015e1000015a1000000001547150914c91489144907c9140913c700060006000600070006,0x15e400000000000000000308170a16ce168e108a164a000a000800070007000700070007,0x30b108f10cf168f108b000f000b000800080008000800080008,0x18a518650000000000000000180a0bca17ca178e174a00100009160a000a0009000900090009,0x19e60000000000000000030f1991194f190f18d10011000a000b000a000a000a000a000a,0x3121a521a12169214520012000b000b000b000b000b000b000b,0x154d1b8d088d1b4d1b0d000c1acd000c000c1a8d068d000d000c,0x1d0e0cce1cce1c8e1c4e000d1c0e000d000d1bce000e000d000d,0x1e0f1dcf1d941d4f068f000e1c0f000e000e000f000e000e000e,0x1f1206951ed51e951e52000f0012000f000f000f000f000f000f,0x20e720a7000000000000000020510bd120111fd41f91001000101f5100110010001000100010,0x20a8000000000000000021520c130c122115001300110011001200110011001100110011,0x3161a561ed60017001600120012001200120012001200120012,0x20a9000000000000000021d61d9921961fd6001300130013001600130013001300130013,0x22d50cd522952255001400140014001400142215001500140014,0x235723160f170dd7001500150015001500150016001500150015,0x3181d9a1ed80018001600160016001600160016001600160016,0x1698239814d80017001800170017001700170017001700170017,0x31b0ddb001b0018001800180018001800180018001800180018,0x246a00000000241a23da001900190019011a00190019001900190019001a0019,0x241b109b001a001a001a001b001a001a001a001a001a001a001a,0x115c001c001b001b001b001b001b001b001b001b001b001b001b,0x1d001c001c001c001c001c001c001c001c001c001c001c001c,0x1d001d001d001d001d001d001d001d001d001d001d001d001d,0x275f271f26df0000269f265f261f25df061f0000001e259f255f131f00000f9f251f24df249f001f0000001e00000000,0x1eeb0000292c0000096c28ec28ab0000001f28a02860282200000fa027e027a00020001f0000001f00000000,0x29ad00000000296d28ad0000002014a110a310e300000fa100230021002000200000002000000000,0x11b000000000000028b00000002124a52a2529e50000002500240021002100210000002100000000,0x1cee0000002e00221b630ce32ae300002aa300222a63002200220000002300000000,0x2bef0000000000232ba52b642b2400000fa500230024002300230000002300000000,0x242c662c2629e60000002600240024002400240000002400000000,0x2cb10000002524a610a600270000002500260025002500250000002500000000,0x262d282ce800280000002600260026002600260000002600000000,0x28320000002711a810a800270000002700280027002700270000002700000000,0x282829002900280000002800280028002800280000002800000000,0x29002a002900290000002900290029002900290000002900000000,0x2a002a002a002a0000002a002a002a002a002a0000002a00000000,0x2ded2dad000000002d6e2d6d002b002b000006ad2aad00000000002e002d002b002b0000000000000000,0x2fad00000000000000002f6d00002f2d00002eed002c002c00002ead2e6d000000002e2d002c002d002c0000000000000000,0x22730000000000000033002d002d00002270003000000000002f002d002d002d0000000000000000,0x350000002e002e000006af2aaf00000000002e002f002e002e0000000000000000,0x2f002f00002271003100000000002f002f002f002f0000000000000000,0x340030003000002ff100300000000000310030003000300000000000000000,0x3100310000003200310000000000310031003100310000000000000000,0x3200320000003200320000000000320032003200320000000000000000,0x2d740000000000000033003300330000000000340000000000000033003300330000000000000000,0x34003400340000000000340000000000000034003400340000000000000000,0x350000003500350000000000000000000000350000003500350000000000000000]
def mask (r : R54) := (repWords[r.val]?).getD 0
def rep (r : R54) := members (mask r)
def fn (k : A54) (v : V) : V := Fin.ofNat 26 ((((permWords[k.val]?).getD 0) >>> (5*v.val)) % 32)
def cell (r : R54) (v : V) := (((table[r.val]?).getD 0) >>> (16*v.val)) % 65536
def nxt (r : R54) (v : V) : R54 := Fin.ofNat 54 (cell r v % 64)
def lab (r : R54) (v : V) : A54 := Fin.ofNat 192 (cell r v / 64)
def Auto (f : V → V) := ∀ u v, G (f u) (f v) ↔ G u v
def Good (k : A54) := (∀ u v : V, fn k u = fn k v → u = v) ∧ Auto (fn k)
instance (k : A54) : Decidable (Good k) := by unfold Good Auto; infer_instance
theorem good0 : Good 0 := by decide +kernel
theorem good1 : Good 1 := by decide +kernel
theorem good2 : Good 2 := by decide +kernel
theorem good3 : Good 3 := by decide +kernel
theorem good4 : Good 4 := by decide +kernel
theorem good5 : Good 5 := by decide +kernel
theorem good6 : Good 6 := by decide +kernel
theorem good7 : Good 7 := by decide +kernel
theorem good8 : Good 8 := by decide +kernel
theorem good9 : Good 9 := by decide +kernel
theorem good10 : Good 10 := by decide +kernel
theorem good11 : Good 11 := by decide +kernel
theorem good12 : Good 12 := by decide +kernel
theorem good13 : Good 13 := by decide +kernel
theorem good14 : Good 14 := by decide +kernel
theorem good15 : Good 15 := by decide +kernel
theorem good16 : Good 16 := by decide +kernel
theorem good17 : Good 17 := by decide +kernel
theorem good18 : Good 18 := by decide +kernel
theorem good19 : Good 19 := by decide +kernel
theorem good20 : Good 20 := by decide +kernel
theorem good21 : Good 21 := by decide +kernel
theorem good22 : Good 22 := by decide +kernel
theorem good23 : Good 23 := by decide +kernel
theorem good24 : Good 24 := by decide +kernel
theorem good25 : Good 25 := by decide +kernel
theorem good26 : Good 26 := by decide +kernel
theorem good27 : Good 27 := by decide +kernel
theorem good28 : Good 28 := by decide +kernel
theorem good29 : Good 29 := by decide +kernel
theorem good30 : Good 30 := by decide +kernel
theorem good31 : Good 31 := by decide +kernel
theorem good32 : Good 32 := by decide +kernel
theorem good33 : Good 33 := by decide +kernel
theorem good34 : Good 34 := by decide +kernel
theorem good35 : Good 35 := by decide +kernel
theorem good36 : Good 36 := by decide +kernel
theorem good37 : Good 37 := by decide +kernel
theorem good38 : Good 38 := by decide +kernel
theorem good39 : Good 39 := by decide +kernel
theorem good40 : Good 40 := by decide +kernel
theorem good41 : Good 41 := by decide +kernel
theorem good42 : Good 42 := by decide +kernel
theorem good43 : Good 43 := by decide +kernel
theorem good44 : Good 44 := by decide +kernel
theorem good45 : Good 45 := by decide +kernel
theorem good46 : Good 46 := by decide +kernel
theorem good47 : Good 47 := by decide +kernel
theorem good48 : Good 48 := by decide +kernel
theorem good49 : Good 49 := by decide +kernel
theorem good50 : Good 50 := by decide +kernel
theorem good51 : Good 51 := by decide +kernel
theorem good52 : Good 52 := by decide +kernel
theorem good53 : Good 53 := by decide +kernel
theorem good54 : Good 54 := by decide +kernel
theorem good55 : Good 55 := by decide +kernel
theorem good56 : Good 56 := by decide +kernel
theorem good57 : Good 57 := by decide +kernel
theorem good58 : Good 58 := by decide +kernel
theorem good59 : Good 59 := by decide +kernel
theorem good60 : Good 60 := by decide +kernel
theorem good61 : Good 61 := by decide +kernel
theorem good62 : Good 62 := by decide +kernel
theorem good63 : Good 63 := by decide +kernel
theorem good64 : Good 64 := by decide +kernel
theorem good65 : Good 65 := by decide +kernel
theorem good66 : Good 66 := by decide +kernel
theorem good67 : Good 67 := by decide +kernel
theorem good68 : Good 68 := by decide +kernel
theorem good69 : Good 69 := by decide +kernel
theorem good70 : Good 70 := by decide +kernel
theorem good71 : Good 71 := by decide +kernel
theorem good72 : Good 72 := by decide +kernel
theorem good73 : Good 73 := by decide +kernel
theorem good74 : Good 74 := by decide +kernel
theorem good75 : Good 75 := by decide +kernel
theorem good76 : Good 76 := by decide +kernel
theorem good77 : Good 77 := by decide +kernel
theorem good78 : Good 78 := by decide +kernel
theorem good79 : Good 79 := by decide +kernel
theorem good80 : Good 80 := by decide +kernel
theorem good81 : Good 81 := by decide +kernel
theorem good82 : Good 82 := by decide +kernel
theorem good83 : Good 83 := by decide +kernel
theorem good84 : Good 84 := by decide +kernel
theorem good85 : Good 85 := by decide +kernel
theorem good86 : Good 86 := by decide +kernel
theorem good87 : Good 87 := by decide +kernel
theorem good88 : Good 88 := by decide +kernel
theorem good89 : Good 89 := by decide +kernel
theorem good90 : Good 90 := by decide +kernel
theorem good91 : Good 91 := by decide +kernel
theorem good92 : Good 92 := by decide +kernel
theorem good93 : Good 93 := by decide +kernel
theorem good94 : Good 94 := by decide +kernel
theorem good95 : Good 95 := by decide +kernel
theorem good96 : Good 96 := by decide +kernel
theorem good97 : Good 97 := by decide +kernel
theorem good98 : Good 98 := by decide +kernel
theorem good99 : Good 99 := by decide +kernel
theorem good100 : Good 100 := by decide +kernel
theorem good101 : Good 101 := by decide +kernel
theorem good102 : Good 102 := by decide +kernel
theorem good103 : Good 103 := by decide +kernel
theorem good104 : Good 104 := by decide +kernel
theorem good105 : Good 105 := by decide +kernel
theorem good106 : Good 106 := by decide +kernel
theorem good107 : Good 107 := by decide +kernel
theorem good108 : Good 108 := by decide +kernel
theorem good109 : Good 109 := by decide +kernel
theorem good110 : Good 110 := by decide +kernel
theorem good111 : Good 111 := by decide +kernel
theorem good112 : Good 112 := by decide +kernel
theorem good113 : Good 113 := by decide +kernel
theorem good114 : Good 114 := by decide +kernel
theorem good115 : Good 115 := by decide +kernel
theorem good116 : Good 116 := by decide +kernel
theorem good117 : Good 117 := by decide +kernel
theorem good118 : Good 118 := by decide +kernel
theorem good119 : Good 119 := by decide +kernel
theorem good120 : Good 120 := by decide +kernel
theorem good121 : Good 121 := by decide +kernel
theorem good122 : Good 122 := by decide +kernel
theorem good123 : Good 123 := by decide +kernel
theorem good124 : Good 124 := by decide +kernel
theorem good125 : Good 125 := by decide +kernel
theorem good126 : Good 126 := by decide +kernel
theorem good127 : Good 127 := by decide +kernel
theorem good128 : Good 128 := by decide +kernel
theorem good129 : Good 129 := by decide +kernel
theorem good130 : Good 130 := by decide +kernel
theorem good131 : Good 131 := by decide +kernel
theorem good132 : Good 132 := by decide +kernel
theorem good133 : Good 133 := by decide +kernel
theorem good134 : Good 134 := by decide +kernel
theorem good135 : Good 135 := by decide +kernel
theorem good136 : Good 136 := by decide +kernel
theorem good137 : Good 137 := by decide +kernel
theorem good138 : Good 138 := by decide +kernel
theorem good139 : Good 139 := by decide +kernel
theorem good140 : Good 140 := by decide +kernel
theorem good141 : Good 141 := by decide +kernel
theorem good142 : Good 142 := by decide +kernel
theorem good143 : Good 143 := by decide +kernel
theorem good144 : Good 144 := by decide +kernel
theorem good145 : Good 145 := by decide +kernel
theorem good146 : Good 146 := by decide +kernel
theorem good147 : Good 147 := by decide +kernel
theorem good148 : Good 148 := by decide +kernel
theorem good149 : Good 149 := by decide +kernel
theorem good150 : Good 150 := by decide +kernel
theorem good151 : Good 151 := by decide +kernel
theorem good152 : Good 152 := by decide +kernel
theorem good153 : Good 153 := by decide +kernel
theorem good154 : Good 154 := by decide +kernel
theorem good155 : Good 155 := by decide +kernel
theorem good156 : Good 156 := by decide +kernel
theorem good157 : Good 157 := by decide +kernel
theorem good158 : Good 158 := by decide +kernel
theorem good159 : Good 159 := by decide +kernel
theorem good160 : Good 160 := by decide +kernel
theorem good161 : Good 161 := by decide +kernel
theorem good162 : Good 162 := by decide +kernel
theorem good163 : Good 163 := by decide +kernel
theorem good164 : Good 164 := by decide +kernel
theorem good165 : Good 165 := by decide +kernel
theorem good166 : Good 166 := by decide +kernel
theorem good167 : Good 167 := by decide +kernel
theorem good168 : Good 168 := by decide +kernel
theorem good169 : Good 169 := by decide +kernel
theorem good170 : Good 170 := by decide +kernel
theorem good171 : Good 171 := by decide +kernel
theorem good172 : Good 172 := by decide +kernel
theorem good173 : Good 173 := by decide +kernel
theorem good174 : Good 174 := by decide +kernel
theorem good175 : Good 175 := by decide +kernel
theorem good176 : Good 176 := by decide +kernel
theorem good177 : Good 177 := by decide +kernel
theorem good178 : Good 178 := by decide +kernel
theorem good179 : Good 179 := by decide +kernel
theorem good180 : Good 180 := by decide +kernel
theorem good181 : Good 181 := by decide +kernel
theorem good182 : Good 182 := by decide +kernel
theorem good183 : Good 183 := by decide +kernel
theorem good184 : Good 184 := by decide +kernel
theorem good185 : Good 185 := by decide +kernel
theorem good186 : Good 186 := by decide +kernel
theorem good187 : Good 187 := by decide +kernel
theorem good188 : Good 188 := by decide +kernel
theorem good189 : Good 189 := by decide +kernel
theorem good190 : Good 190 := by decide +kernel
theorem good191 : Good 191 := by decide +kernel
theorem allGood (k : A54) : Good k := by
  fin_cases k
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good8
  · exact good9
  · exact good10
  · exact good11
  · exact good12
  · exact good13
  · exact good14
  · exact good15
  · exact good16
  · exact good17
  · exact good18
  · exact good19
  · exact good20
  · exact good21
  · exact good22
  · exact good23
  · exact good24
  · exact good25
  · exact good26
  · exact good27
  · exact good28
  · exact good29
  · exact good30
  · exact good31
  · exact good32
  · exact good33
  · exact good34
  · exact good35
  · exact good36
  · exact good37
  · exact good38
  · exact good39
  · exact good40
  · exact good41
  · exact good42
  · exact good43
  · exact good44
  · exact good45
  · exact good46
  · exact good47
  · exact good48
  · exact good49
  · exact good50
  · exact good51
  · exact good52
  · exact good53
  · exact good54
  · exact good55
  · exact good56
  · exact good57
  · exact good58
  · exact good59
  · exact good60
  · exact good61
  · exact good62
  · exact good63
  · exact good64
  · exact good65
  · exact good66
  · exact good67
  · exact good68
  · exact good69
  · exact good70
  · exact good71
  · exact good72
  · exact good73
  · exact good74
  · exact good75
  · exact good76
  · exact good77
  · exact good78
  · exact good79
  · exact good80
  · exact good81
  · exact good82
  · exact good83
  · exact good84
  · exact good85
  · exact good86
  · exact good87
  · exact good88
  · exact good89
  · exact good90
  · exact good91
  · exact good92
  · exact good93
  · exact good94
  · exact good95
  · exact good96
  · exact good97
  · exact good98
  · exact good99
  · exact good100
  · exact good101
  · exact good102
  · exact good103
  · exact good104
  · exact good105
  · exact good106
  · exact good107
  · exact good108
  · exact good109
  · exact good110
  · exact good111
  · exact good112
  · exact good113
  · exact good114
  · exact good115
  · exact good116
  · exact good117
  · exact good118
  · exact good119
  · exact good120
  · exact good121
  · exact good122
  · exact good123
  · exact good124
  · exact good125
  · exact good126
  · exact good127
  · exact good128
  · exact good129
  · exact good130
  · exact good131
  · exact good132
  · exact good133
  · exact good134
  · exact good135
  · exact good136
  · exact good137
  · exact good138
  · exact good139
  · exact good140
  · exact good141
  · exact good142
  · exact good143
  · exact good144
  · exact good145
  · exact good146
  · exact good147
  · exact good148
  · exact good149
  · exact good150
  · exact good151
  · exact good152
  · exact good153
  · exact good154
  · exact good155
  · exact good156
  · exact good157
  · exact good158
  · exact good159
  · exact good160
  · exact good161
  · exact good162
  · exact good163
  · exact good164
  · exact good165
  · exact good166
  · exact good167
  · exact good168
  · exact good169
  · exact good170
  · exact good171
  · exact good172
  · exact good173
  · exact good174
  · exact good175
  · exact good176
  · exact good177
  · exact good178
  · exact good179
  · exact good180
  · exact good181
  · exact good182
  · exact good183
  · exact good184
  · exact good185
  · exact good186
  · exact good187
  · exact good188
  · exact good189
  · exact good190
  · exact good191
noncomputable def perm54 (k : A54) : V ≃ V :=
  Equiv.ofBijective (fn k) ⟨(allGood k).1,Finite.injective_iff_surjective.mp (allGood k).1⟩
def Step (r : R54) := ∀ x : V, (∀ v : V, (mask r).testBit v.val = true → ¬G x v) →
  ∀ v : V, ((mask r).testBit v.val = true ∨ v = x) ↔
    (mask (nxt r x)).testBit (fn (lab r x) v).val = true
instance (r : R54) : Decidable (Step r) := by unfold Step; infer_instance
theorem step0 : Step 0 := by decide +kernel
theorem step1 : Step 1 := by decide +kernel
theorem step2 : Step 2 := by decide +kernel
theorem step3 : Step 3 := by decide +kernel
theorem step4 : Step 4 := by decide +kernel
theorem step5 : Step 5 := by decide +kernel
theorem step6 : Step 6 := by decide +kernel
theorem step7 : Step 7 := by decide +kernel
theorem step8 : Step 8 := by decide +kernel
theorem step9 : Step 9 := by decide +kernel
theorem step10 : Step 10 := by decide +kernel
theorem step11 : Step 11 := by decide +kernel
theorem step12 : Step 12 := by decide +kernel
theorem step13 : Step 13 := by decide +kernel
theorem step14 : Step 14 := by decide +kernel
theorem step15 : Step 15 := by decide +kernel
theorem step16 : Step 16 := by decide +kernel
theorem step17 : Step 17 := by decide +kernel
theorem step18 : Step 18 := by decide +kernel
theorem step19 : Step 19 := by decide +kernel
theorem step20 : Step 20 := by decide +kernel
theorem step21 : Step 21 := by decide +kernel
theorem step22 : Step 22 := by decide +kernel
theorem step23 : Step 23 := by decide +kernel
theorem step24 : Step 24 := by decide +kernel
theorem step25 : Step 25 := by decide +kernel
theorem step26 : Step 26 := by decide +kernel
theorem step27 : Step 27 := by decide +kernel
theorem step28 : Step 28 := by decide +kernel
theorem step29 : Step 29 := by decide +kernel
theorem step30 : Step 30 := by decide +kernel
theorem step31 : Step 31 := by decide +kernel
theorem step32 : Step 32 := by decide +kernel
theorem step33 : Step 33 := by decide +kernel
theorem step34 : Step 34 := by decide +kernel
theorem step35 : Step 35 := by decide +kernel
theorem step36 : Step 36 := by decide +kernel
theorem step37 : Step 37 := by decide +kernel
theorem step38 : Step 38 := by decide +kernel
theorem step39 : Step 39 := by decide +kernel
theorem step40 : Step 40 := by decide +kernel
theorem step41 : Step 41 := by decide +kernel
theorem step42 : Step 42 := by decide +kernel
theorem step43 : Step 43 := by decide +kernel
theorem step44 : Step 44 := by decide +kernel
theorem step45 : Step 45 := by decide +kernel
theorem step46 : Step 46 := by decide +kernel
theorem step47 : Step 47 := by decide +kernel
theorem step48 : Step 48 := by decide +kernel
theorem step49 : Step 49 := by decide +kernel
theorem step50 : Step 50 := by decide +kernel
theorem step51 : Step 51 := by decide +kernel
theorem step52 : Step 52 := by decide +kernel
theorem step53 : Step 53 := by decide +kernel
theorem allSteps (r : R54) : Step r := by
  fin_cases r
  · exact step0
  · exact step1
  · exact step2
  · exact step3
  · exact step4
  · exact step5
  · exact step6
  · exact step7
  · exact step8
  · exact step9
  · exact step10
  · exact step11
  · exact step12
  · exact step13
  · exact step14
  · exact step15
  · exact step16
  · exact step17
  · exact step18
  · exact step19
  · exact step20
  · exact step21
  · exact step22
  · exact step23
  · exact step24
  · exact step25
  · exact step26
  · exact step27
  · exact step28
  · exact step29
  · exact step30
  · exact step31
  · exact step32
  · exact step33
  · exact step34
  · exact step35
  · exact step36
  · exact step37
  · exact step38
  · exact step39
  · exact step40
  · exact step41
  · exact step42
  · exact step43
  · exact step44
  · exact step45
  · exact step46
  · exact step47
  · exact step48
  · exact step49
  · exact step50
  · exact step51
  · exact step52
  · exact step53
theorem orbit (I : Finset V) (hind : ∀ a ∈ I, ∀ b ∈ I, ¬G a b) :
    ∃ r : R54, ∃ e : V ≃ V, Auto e ∧ I.image e = rep r := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨0, Equiv.refl V, fun _ _ => Iff.rfl, ?_⟩
    have hz : rep 0 = ∅ := by decide +kernel
    simp [hz]
  | @insert x I hx ih =>
    obtain ⟨r,e,hg,he⟩ := ih (fun a ha b hb =>
      hind a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
    let y := e x
    have free : ∀ v : V, (mask r).testBit v.val = true → ¬G y v := by
      intro v hv
      have m : v ∈ rep r := by simpa [rep,members] using hv
      rw [← he] at m
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp m
      exact fun ha => hind x (Finset.mem_insert_self _ _) u (Finset.mem_insert_of_mem hu) ((hg x u).mp ha)
    let k := lab r y
    let f := perm54 k
    have eqStep (v : V) : v ∈ insert y (rep r) ↔ f v ∈ rep (nxt r y) := by
      have point := allSteps r y free v
      change v ∈ insert y (rep r) ↔ fn (lab r y) v ∈ rep (nxt r y)
      simpa only [Finset.mem_insert,rep,members,Finset.mem_filter,Finset.mem_univ,true_and,or_comm] using point
    refine ⟨nxt r y, e.trans f, fun u v => ((allGood k).2 (e u) (e v)).trans (hg u v), ?_⟩
    ext v
    constructor
    · intro hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      apply (eqStep (e u)).mp
      rcases Finset.mem_insert.mp hu with eq | mem
      · subst u; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rw [← he]
        exact Finset.mem_image.mpr ⟨u,mem,rfl⟩
    · intro hv
      obtain ⟨b,rfl⟩ := f.surjective v
      have d := (eqStep b).mpr hv
      rcases Finset.mem_insert.mp d with eq | mem
      · subst b
        exact Finset.mem_image.mpr ⟨x,Finset.mem_insert_self _ _,rfl⟩
      · rw [← he] at mem
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp mem
        exact Finset.mem_image.mpr ⟨u,Finset.mem_insert_of_mem hu,rfl⟩

end Grant18948.Orbit54
namespace Grant18948.Orbit54
open Geometry17245 PEqualNP.Outside.L_meta_971_aux

theorem transfer {P : Dag → Prop}
    (invariant : ∀ (e : V ≃ V), Auto e → ∀ D, StrictLive 26 D → P (relabel e D) → P D)
    (atRep : ∀ (r : R54) (D : Dag), StrictLive 26 D → sem_Comp 26 G D →
      ineligSet 26 D = rep r → P D)
    {D : Dag} (live : StrictLive 26 D) (sem : sem_Comp 26 G D)
    (ind : ∀ i ∈ ineligSet 26 D, ∀ j ∈ ineligSet 26 D, ¬G i j) : P D := by
  obtain ⟨r,e,hg,hi⟩ := orbit _ ind
  apply invariant e hg D live
  apply atRep r _ (relabel_strictLive e live)
  · intro x
    rw [relabel_out e live.1 live.2.2 x, sem]
    unfold sem_Edge
    constructor
    · rintro ⟨u,v,huv,hu,hv⟩
      exact ⟨e u,e v,(hg u v).mpr huv,hu,hv⟩
    · rintro ⟨u,v,huv,hu,hv⟩
      exact ⟨e.symm u,e.symm v,(hg _ _).mp (by simpa using huv),
        by simpa using hu,by simpa using hv⟩
  · rw [relabel_ineligSet e live.1]
    exact hi

end Grant18948.Orbit54
namespace PEqualNP.Outside.L_meta_18948.SixSupport

abbrev V := Fin 26
structure Row where
  sites : List V
  delta : Nat
  ex : Nat
deriving DecidableEq

def tests : List Row := [⟨[0,1],2,5⟩,
  ⟨[0,12],2,5⟩,
  ⟨[1,12],2,5⟩,
  ⟨[0,1,12],3,6⟩,
  ⟨[21],1,3⟩,
  ⟨[1,21],2,6⟩,
  ⟨[0,12,21],3,8⟩,
  ⟨[22],1,3⟩,
  ⟨[0,22],2,6⟩,
  ⟨[12,21,22],3,8⟩,
  ⟨[23],1,3⟩,
  ⟨[12,23],2,6⟩,
  ⟨[0,21,23],3,8⟩,
  ⟨[1,22,23],3,8⟩]

def one (b : Bool) : Nat := if b then 1 else 0
abbrev hit (a b c : Nat) : Nat := (if 0<a then 1 else 0)+(if 0<b then 1 else 0)+(if 0<c then 1 else 0)
abbrev good (n d e a b c : Nat) : Prop :=
  d ≤ hit a b c ∧ e+(a-1)≤2*n+hit a b c ∧ e+(b-1)≤2*n+hit a b c ∧ e+(c-1)≤2*n+hit a b c

def count (W : Finset V) (xs : List V) : Nat := (W ∩ xs.toFinset).card

private theorem count_cons (W : Finset V) (a : V) (xs : List V) (ha : a ∉ xs) :
    count W (a::xs) = one (decide (a ∈ W)) + count W xs := by
  by_cases hw : a ∈ W
  · have eq : W ∩ (a::xs).toFinset = insert a (W ∩ xs.toFinset) := by
      ext k
      simp only [List.toFinset_cons,Finset.mem_inter,Finset.mem_insert]
      constructor
      · rintro ⟨hk,e|hin⟩
        · exact Or.inl e
        · exact Or.inr ⟨hk,hin⟩
      · rintro (rfl|⟨hk,hin⟩)
        · exact ⟨hw,Or.inl rfl⟩
        · exact ⟨hk,Or.inr hin⟩
    have ne : a ∉ W ∩ xs.toFinset := by simp [ha]
    unfold count
    rw [eq,Finset.card_insert_of_notMem ne]
    simp [hw,one,Nat.add_comm]
  · have eq : W ∩ (a::xs).toFinset = W ∩ xs.toFinset := by
      ext k
      simp only [List.toFinset_cons,Finset.mem_inter,Finset.mem_insert]
      constructor
      · rintro ⟨hk,rfl|hin⟩
        · exact (hw hk).elim
        · exact ⟨hk,hin⟩
      · exact fun ⟨hk,hin⟩ => ⟨hk,Or.inr hin⟩
    unfold count
    rw [eq]
    simp [hw,one]

private theorem count_nil (W : Finset V) : count W []=0 := by simp [count]

private theorem core1d1e3 : ∀ p0v0 p1v0 p2v0 : Bool,
    good 1 1 3 (one p0v0) (one p1v0) (one p2v0) →
    ((p0v0 || p1v0 || p2v0)) = true := by decide +kernel

private theorem core2d2e5 : ∀ p0v0 p0v1 p1v0 p1v1 p2v0 p2v1 : Bool,
    good 2 2 5 (one p0v0 + one p0v1) (one p1v0 + one p1v1) (one p2v0 + one p2v1) →
    ((p0v0 || p0v1 || p1v0 || p1v1) && (p0v0 || p0v1 || p2v0 || p2v1) && (p1v0 || p1v1 || p2v0 || p2v1)) = true := by decide +kernel

private theorem core2d2e6 : ∀ p0v0 p0v1 p1v0 p1v1 p2v0 p2v1 : Bool,
    good 2 2 6 (one p0v0 + one p0v1) (one p1v0 + one p1v1) (one p2v0 + one p2v1) →
    ((p0v0 || p0v1 || p1v0 || p1v1) && (p0v0 || p0v1 || p2v0 || p2v1) && (p1v0 || p1v1 || p2v0 || p2v1) && (!p0v0 || !p0v1 || p1v0 || p1v1) && (!p0v0 || !p0v1 || p2v0 || p2v1) && (!p1v0 || !p1v1 || p0v0 || p0v1) && (!p1v0 || !p1v1 || p2v0 || p2v1) && (!p2v0 || !p2v1 || p0v0 || p0v1) && (!p2v0 || !p2v1 || p1v0 || p1v1)) = true := by decide +kernel

private theorem core3d3e6 : ∀ p0v0 p0v1 p0v2 p1v0 p1v1 p1v2 p2v0 p2v1 p2v2 : Bool,
    good 3 3 6 (one p0v0 + one p0v1 + one p0v2) (one p1v0 + one p1v1 + one p1v2) (one p2v0 + one p2v1 + one p2v2) →
    ((p0v0 || p0v1 || p0v2) && (p1v0 || p1v1 || p1v2) && (p2v0 || p2v1 || p2v2)) = true := by decide +kernel

private theorem core3d3e8 : ∀ p0v0 p0v1 p0v2 p1v0 p1v1 p1v2 p2v0 p2v1 p2v2 : Bool,
    good 3 3 8 (one p0v0 + one p0v1 + one p0v2) (one p1v0 + one p1v1 + one p1v2) (one p2v0 + one p2v1 + one p2v2) →
    ((p0v0 || p0v1 || p0v2) && (p1v0 || p1v1 || p1v2) && (p2v0 || p2v1 || p2v2) && (!p0v0 || !p0v1 || !p0v2) && (!p1v0 || !p1v1 || !p1v2) && (!p2v0 || !p2v1 || !p2v2)) = true := by decide +kernel

private theorem splitBoolean (b : Bool) : b=false ∨ b=true := by cases b <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem incompatible (p0v0 p0v1 p0v12 p0v21 p0v22 p0v23 p1v0 p1v1 p1v12 p1v21 p1v22 p1v23 p2v0 p2v1 p2v12 p2v21 p2v22 p2v23 : Bool)
    (h0 : ((p0v0 || p0v1 || p1v0 || p1v1) && (p0v0 || p0v1 || p2v0 || p2v1) && (p1v0 || p1v1 || p2v0 || p2v1)) = true)
    (h1 : ((p0v0 || p0v12 || p1v0 || p1v12) && (p0v0 || p0v12 || p2v0 || p2v12) && (p1v0 || p1v12 || p2v0 || p2v12)) = true)
    (h2 : ((p0v1 || p0v12 || p1v1 || p1v12) && (p0v1 || p0v12 || p2v1 || p2v12) && (p1v1 || p1v12 || p2v1 || p2v12)) = true)
    (h3 : ((p0v0 || p0v1 || p0v12) && (p1v0 || p1v1 || p1v12) && (p2v0 || p2v1 || p2v12)) = true)
    (h4 : ((p0v21 || p1v21 || p2v21)) = true)
    (h5 : ((p0v1 || p0v21 || p1v1 || p1v21) && (p0v1 || p0v21 || p2v1 || p2v21) && (p1v1 || p1v21 || p2v1 || p2v21) && (!p0v1 || !p0v21 || p1v1 || p1v21) && (!p0v1 || !p0v21 || p2v1 || p2v21) && (!p1v1 || !p1v21 || p0v1 || p0v21) && (!p1v1 || !p1v21 || p2v1 || p2v21) && (!p2v1 || !p2v21 || p0v1 || p0v21) && (!p2v1 || !p2v21 || p1v1 || p1v21)) = true)
    (h6 : ((p0v0 || p0v12 || p0v21) && (p1v0 || p1v12 || p1v21) && (p2v0 || p2v12 || p2v21) && (!p0v0 || !p0v12 || !p0v21) && (!p1v0 || !p1v12 || !p1v21) && (!p2v0 || !p2v12 || !p2v21)) = true)
    (h7 : ((p0v22 || p1v22 || p2v22)) = true)
    (h8 : ((p0v0 || p0v22 || p1v0 || p1v22) && (p0v0 || p0v22 || p2v0 || p2v22) && (p1v0 || p1v22 || p2v0 || p2v22) && (!p0v0 || !p0v22 || p1v0 || p1v22) && (!p0v0 || !p0v22 || p2v0 || p2v22) && (!p1v0 || !p1v22 || p0v0 || p0v22) && (!p1v0 || !p1v22 || p2v0 || p2v22) && (!p2v0 || !p2v22 || p0v0 || p0v22) && (!p2v0 || !p2v22 || p1v0 || p1v22)) = true)
    (h9 : ((p0v12 || p0v21 || p0v22) && (p1v12 || p1v21 || p1v22) && (p2v12 || p2v21 || p2v22) && (!p0v12 || !p0v21 || !p0v22) && (!p1v12 || !p1v21 || !p1v22) && (!p2v12 || !p2v21 || !p2v22)) = true)
    (h10 : ((p0v23 || p1v23 || p2v23)) = true)
    (h11 : ((p0v12 || p0v23 || p1v12 || p1v23) && (p0v12 || p0v23 || p2v12 || p2v23) && (p1v12 || p1v23 || p2v12 || p2v23) && (!p0v12 || !p0v23 || p1v12 || p1v23) && (!p0v12 || !p0v23 || p2v12 || p2v23) && (!p1v12 || !p1v23 || p0v12 || p0v23) && (!p1v12 || !p1v23 || p2v12 || p2v23) && (!p2v12 || !p2v23 || p0v12 || p0v23) && (!p2v12 || !p2v23 || p1v12 || p1v23)) = true)
    (h12 : ((p0v0 || p0v21 || p0v23) && (p1v0 || p1v21 || p1v23) && (p2v0 || p2v21 || p2v23) && (!p0v0 || !p0v21 || !p0v23) && (!p1v0 || !p1v21 || !p1v23) && (!p2v0 || !p2v21 || !p2v23)) = true)
    (h13 : ((p0v1 || p0v22 || p0v23) && (p1v1 || p1v22 || p1v23) && (p2v1 || p2v22 || p2v23) && (!p0v1 || !p0v22 || !p0v23) && (!p1v1 || !p1v22 || !p1v23) && (!p2v1 || !p2v22 || !p2v23)) = true)
    : False := by
  have c0 (q1 : p0v0 = false) (q2 : p0v1 = false) (q7 : p1v0 = false) (q8 : p1v1 = false) : False := by
    have bad := h0
    simp [q1, q2, q7, q8] at bad
  have c1 (q1 : p0v0 = false) (q2 : p0v1 = false) (q13 : p2v0 = false) (q14 : p2v1 = false) : False := by
    have bad := h0
    simp [q1, q2, q13, q14] at bad
  have c2 (q7 : p1v0 = false) (q8 : p1v1 = false) (q13 : p2v0 = false) (q14 : p2v1 = false) : False := by
    have bad := h0
    simp [q7, q8, q13, q14] at bad
  have c3 (q1 : p0v0 = false) (q3 : p0v12 = false) (q7 : p1v0 = false) (q9 : p1v12 = false) : False := by
    have bad := h1
    simp [q1, q3, q7, q9] at bad
  have c4 (q1 : p0v0 = false) (q3 : p0v12 = false) (q13 : p2v0 = false) (q15 : p2v12 = false) : False := by
    have bad := h1
    simp [q1, q3, q13, q15] at bad
  have c5 (q7 : p1v0 = false) (q9 : p1v12 = false) (q13 : p2v0 = false) (q15 : p2v12 = false) : False := by
    have bad := h1
    simp [q7, q9, q13, q15] at bad
  have c6 (q2 : p0v1 = false) (q3 : p0v12 = false) (q8 : p1v1 = false) (q9 : p1v12 = false) : False := by
    have bad := h2
    simp [q2, q3, q8, q9] at bad
  have c7 (q2 : p0v1 = false) (q3 : p0v12 = false) (q14 : p2v1 = false) (q15 : p2v12 = false) : False := by
    have bad := h2
    simp [q2, q3, q14, q15] at bad
  have c8 (q8 : p1v1 = false) (q9 : p1v12 = false) (q14 : p2v1 = false) (q15 : p2v12 = false) : False := by
    have bad := h2
    simp [q8, q9, q14, q15] at bad
  have c9 (q1 : p0v0 = false) (q2 : p0v1 = false) (q3 : p0v12 = false) : False := by
    have bad := h3
    simp [q1, q2, q3] at bad
  have c10 (q7 : p1v0 = false) (q8 : p1v1 = false) (q9 : p1v12 = false) : False := by
    have bad := h3
    simp [q7, q8, q9] at bad
  have c11 (q13 : p2v0 = false) (q14 : p2v1 = false) (q15 : p2v12 = false) : False := by
    have bad := h3
    simp [q13, q14, q15] at bad
  have c12 (q4 : p0v21 = false) (q10 : p1v21 = false) (q16 : p2v21 = false) : False := by
    have bad := h4
    simp [q4, q10, q16] at bad
  have c15 (q8 : p1v1 = false) (q10 : p1v21 = false) (q14 : p2v1 = false) (q16 : p2v21 = false) : False := by
    have bad := h5
    simp [q8, q10, q14, q16] at bad
  have c16 (q2 : p0v1 = true) (q4 : p0v21 = true) (q8 : p1v1 = false) (q10 : p1v21 = false) : False := by
    have bad := h5
    simp [q2, q4, q8, q10] at bad
  have c17 (q2 : p0v1 = true) (q4 : p0v21 = true) (q14 : p2v1 = false) (q16 : p2v21 = false) : False := by
    have bad := h5
    simp [q2, q4, q14, q16] at bad
  have c18 (q2 : p0v1 = false) (q4 : p0v21 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) : False := by
    have bad := h5
    simp [q2, q4, q8, q10] at bad
  have c19 (q8 : p1v1 = true) (q10 : p1v21 = true) (q14 : p2v1 = false) (q16 : p2v21 = false) : False := by
    have bad := h5
    simp [q8, q10, q14, q16] at bad
  have c20 (q2 : p0v1 = false) (q4 : p0v21 = false) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    have bad := h5
    simp [q2, q4, q14, q16] at bad
  have c21 (q8 : p1v1 = false) (q10 : p1v21 = false) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    have bad := h5
    simp [q8, q10, q14, q16] at bad
  have c23 (q7 : p1v0 = false) (q9 : p1v12 = false) (q10 : p1v21 = false) : False := by
    have bad := h6
    simp [q7, q9, q10] at bad
  have c24 (q13 : p2v0 = false) (q15 : p2v12 = false) (q16 : p2v21 = false) : False := by
    have bad := h6
    simp [q13, q15, q16] at bad
  have c25 (q1 : p0v0 = true) (q3 : p0v12 = true) (q4 : p0v21 = true) : False := by
    have bad := h6
    simp [q1, q3, q4] at bad
  have c26 (q7 : p1v0 = true) (q9 : p1v12 = true) (q10 : p1v21 = true) : False := by
    have bad := h6
    simp [q7, q9, q10] at bad
  have c27 (q13 : p2v0 = true) (q15 : p2v12 = true) (q16 : p2v21 = true) : False := by
    have bad := h6
    simp [q13, q15, q16] at bad
  have c28 (q5 : p0v22 = false) (q11 : p1v22 = false) (q17 : p2v22 = false) : False := by
    have bad := h7
    simp [q5, q11, q17] at bad
  have c30 (q1 : p0v0 = false) (q5 : p0v22 = false) (q13 : p2v0 = false) (q17 : p2v22 = false) : False := by
    have bad := h8
    simp [q1, q5, q13, q17] at bad
  have c31 (q7 : p1v0 = false) (q11 : p1v22 = false) (q13 : p2v0 = false) (q17 : p2v22 = false) : False := by
    have bad := h8
    simp [q7, q11, q13, q17] at bad
  have c32 (q1 : p0v0 = true) (q5 : p0v22 = true) (q7 : p1v0 = false) (q11 : p1v22 = false) : False := by
    have bad := h8
    simp [q1, q5, q7, q11] at bad
  have c33 (q1 : p0v0 = true) (q5 : p0v22 = true) (q13 : p2v0 = false) (q17 : p2v22 = false) : False := by
    have bad := h8
    simp [q1, q5, q13, q17] at bad
  have c34 (q1 : p0v0 = false) (q5 : p0v22 = false) (q7 : p1v0 = true) (q11 : p1v22 = true) : False := by
    have bad := h8
    simp [q1, q5, q7, q11] at bad
  have c35 (q7 : p1v0 = true) (q11 : p1v22 = true) (q13 : p2v0 = false) (q17 : p2v22 = false) : False := by
    have bad := h8
    simp [q7, q11, q13, q17] at bad
  have c36 (q1 : p0v0 = false) (q5 : p0v22 = false) (q13 : p2v0 = true) (q17 : p2v22 = true) : False := by
    have bad := h8
    simp [q1, q5, q13, q17] at bad
  have c37 (q7 : p1v0 = false) (q11 : p1v22 = false) (q13 : p2v0 = true) (q17 : p2v22 = true) : False := by
    have bad := h8
    simp [q7, q11, q13, q17] at bad
  have c38 (q3 : p0v12 = false) (q4 : p0v21 = false) (q5 : p0v22 = false) : False := by
    have bad := h9
    simp [q3, q4, q5] at bad
  have c39 (q9 : p1v12 = false) (q10 : p1v21 = false) (q11 : p1v22 = false) : False := by
    have bad := h9
    simp [q9, q10, q11] at bad
  have c40 (q15 : p2v12 = false) (q16 : p2v21 = false) (q17 : p2v22 = false) : False := by
    have bad := h9
    simp [q15, q16, q17] at bad
  have c41 (q3 : p0v12 = true) (q4 : p0v21 = true) (q5 : p0v22 = true) : False := by
    have bad := h9
    simp [q3, q4, q5] at bad
  have c42 (q9 : p1v12 = true) (q10 : p1v21 = true) (q11 : p1v22 = true) : False := by
    have bad := h9
    simp [q9, q10, q11] at bad
  have c43 (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = true) : False := by
    have bad := h9
    simp [q15, q16, q17] at bad
  have c44 (q6 : p0v23 = false) (q12 : p1v23 = false) (q18 : p2v23 = false) : False := by
    have bad := h10
    simp [q6, q12, q18] at bad
  have c45 (q3 : p0v12 = false) (q6 : p0v23 = false) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    have bad := h11
    simp [q3, q6, q9, q12] at bad
  have c46 (q3 : p0v12 = false) (q6 : p0v23 = false) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    have bad := h11
    simp [q3, q6, q15, q18] at bad
  have c47 (q9 : p1v12 = false) (q12 : p1v23 = false) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    have bad := h11
    simp [q9, q12, q15, q18] at bad
  have c48 (q3 : p0v12 = true) (q6 : p0v23 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    have bad := h11
    simp [q3, q6, q9, q12] at bad
  have c49 (q3 : p0v12 = true) (q6 : p0v23 = true) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    have bad := h11
    simp [q3, q6, q15, q18] at bad
  have c50 (q3 : p0v12 = false) (q6 : p0v23 = false) (q9 : p1v12 = true) (q12 : p1v23 = true) : False := by
    have bad := h11
    simp [q3, q6, q9, q12] at bad
  have c51 (q9 : p1v12 = true) (q12 : p1v23 = true) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    have bad := h11
    simp [q9, q12, q15, q18] at bad
  have c52 (q3 : p0v12 = false) (q6 : p0v23 = false) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    have bad := h11
    simp [q3, q6, q15, q18] at bad
  have c53 (q9 : p1v12 = false) (q12 : p1v23 = false) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    have bad := h11
    simp [q9, q12, q15, q18] at bad
  have c54 (q1 : p0v0 = false) (q4 : p0v21 = false) (q6 : p0v23 = false) : False := by
    have bad := h12
    simp [q1, q4, q6] at bad
  have c55 (q7 : p1v0 = false) (q10 : p1v21 = false) (q12 : p1v23 = false) : False := by
    have bad := h12
    simp [q7, q10, q12] at bad
  have c56 (q13 : p2v0 = false) (q16 : p2v21 = false) (q18 : p2v23 = false) : False := by
    have bad := h12
    simp [q13, q16, q18] at bad
  have c57 (q1 : p0v0 = true) (q4 : p0v21 = true) (q6 : p0v23 = true) : False := by
    have bad := h12
    simp [q1, q4, q6] at bad
  have c58 (q7 : p1v0 = true) (q10 : p1v21 = true) (q12 : p1v23 = true) : False := by
    have bad := h12
    simp [q7, q10, q12] at bad
  have c59 (q13 : p2v0 = true) (q16 : p2v21 = true) (q18 : p2v23 = true) : False := by
    have bad := h12
    simp [q13, q16, q18] at bad
  have c61 (q8 : p1v1 = false) (q11 : p1v22 = false) (q12 : p1v23 = false) : False := by
    have bad := h13
    simp [q8, q11, q12] at bad
  have c62 (q14 : p2v1 = false) (q17 : p2v22 = false) (q18 : p2v23 = false) : False := by
    have bad := h13
    simp [q14, q17, q18] at bad
  have c63 (q2 : p0v1 = true) (q5 : p0v22 = true) (q6 : p0v23 = true) : False := by
    have bad := h13
    simp [q2, q5, q6] at bad
  have c64 (q8 : p1v1 = true) (q11 : p1v22 = true) (q12 : p1v23 = true) : False := by
    have bad := h13
    simp [q8, q11, q12] at bad
  have c65 (q14 : p2v1 = true) (q17 : p2v22 = true) (q18 : p2v23 = true) : False := by
    have bad := h13
    simp [q14, q17, q18] at bad
  have c66 (q1 : p0v0 = true) (q3 : p0v12 = false) (q4 : p0v21 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c52 q3 e q15 q18
    · exact c57 q1 q4 e
  have c67 (q1 : p0v0 = true) (q4 : p0v21 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c66 q1 e q4 q15 q18
    · exact c25 q1 e q4
  have c68 (q2 : p0v1 = false) (q4 : p0v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = false) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c1 e q2 q13 q14
    · exact c67 e q4 q15 q18
  have c69 (q4 : p0v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c68 e q4 q13 q14 q15 q18
    · exact c17 e q4 q14 q16
  have c70 (q2 : p0v1 = true) (q3 : p0v12 = false) (q5 : p0v22 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c52 q3 e q15 q18
    · exact c63 q2 q5 e
  have c71 (q1 : p0v0 = false) (q3 : p0v12 = false) (q5 : p0v22 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c9 q1 e q3
    · exact c70 e q3 q5 q15 q18
  have c72 (q1 : p0v0 = false) (q4 : p0v21 = true) (q5 : p0v22 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c71 q1 e q5 q15 q18
    · exact c41 e q4 q5
  have c73 (q1 : p0v0 = false) (q4 : p0v21 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q17 : p2v22 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c30 q1 e q13 q17
    · exact c72 q1 q4 e q15 q18
  have c74 (q4 : p0v21 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q17 : p2v22 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c73 e q4 q13 q15 q17 q18
    · exact c67 e q4 q15 q18
  have c75 (q4 : p0v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c74 q4 q13 q15 e q18
    · exact c65 q14 e q18
  have c76 (q4 : p0v21 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c69 q4 q13 e q15 q16 q18
    · exact c75 q4 q13 e q15 q18
  have c77 (q10 : p1v21 = false) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c12 e q10 q16
    · exact c76 e q13 q15 q16 q18
  have c78 (q7 : p1v0 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c53 q9 e q15 q18
    · exact c58 q7 q10 e
  have c79 (q7 : p1v0 = true) (q10 : p1v21 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c78 q7 e q10 q15 q18
    · exact c26 q7 e q10
  have c80 (q8 : p1v1 = false) (q10 : p1v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = false) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c2 e q8 q13 q14
    · exact c79 e q10 q15 q18
  have c81 (q10 : p1v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c80 e q10 q13 q14 q15 q18
    · exact c19 e q10 q14 q16
  have c82 (q8 : p1v1 = true) (q9 : p1v12 = false) (q11 : p1v22 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c53 q9 e q15 q18
    · exact c64 q8 q11 e
  have c83 (q7 : p1v0 = false) (q9 : p1v12 = false) (q11 : p1v22 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c10 q7 e q9
    · exact c82 e q9 q11 q15 q18
  have c84 (q7 : p1v0 = false) (q10 : p1v21 = true) (q11 : p1v22 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c83 q7 e q11 q15 q18
    · exact c42 e q10 q11
  have c85 (q7 : p1v0 = false) (q10 : p1v21 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q17 : p2v22 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c31 q7 e q13 q17
    · exact c84 q7 q10 e q15 q18
  have c86 (q10 : p1v21 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q17 : p2v22 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c85 e q10 q13 q15 q17 q18
    · exact c79 e q10 q15 q18
  have c87 (q10 : p1v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c86 q10 q13 q15 e q18
    · exact c65 q14 e q18
  have c88 (q10 : p1v21 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c81 q10 q13 e q15 q16 q18
    · exact c87 q10 q13 e q15 q18
  have c89 (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c77 e q13 q15 q16 q18
    · exact c88 e q13 q15 q16 q18
  have c90 (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c56 q13 q16 e
    · exact c89 q13 q15 q16 e
  have c91 (q13 : p2v0 = false) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v12 with e | e
    · exact c24 q13 e q16
    · exact c90 q13 e q16
  have c92 (q1 : p0v0 = false) (q5 : p0v22 = false) (q11 : p1v22 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c28 q5 q11 e
    · exact c36 q1 q5 q13 e
  have c93 (q1 : p0v0 = false) (q5 : p0v22 = false) (q7 : p1v0 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c92 q1 q5 e q13
    · exact c34 q1 q5 q7 e
  have c94 (q1 : p0v0 = false) (q3 : p0v12 = true) (q4 : p0v21 = true) (q7 : p1v0 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c93 q1 e q7 q13
    · exact c41 q3 q4 e
  have c95 (q1 : p0v0 = false) (q2 : p0v1 = false) (q4 : p0v21 = true) (q7 : p1v0 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c9 q1 q2 e
    · exact c94 q1 e q4 q7 q13
  have c96 (q1 : p0v0 = false) (q2 : p0v1 = false) (q4 : p0v21 = true) (q8 : p1v1 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c0 q1 q2 e q8
    · exact c95 q1 q2 q4 e q13
  have c97 (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c40 q15 q16 e
    · exact c65 q14 e q18
  have c98 (q3 : p0v12 = false) (q6 : p0v23 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v12 with e | e
    · exact c97 q14 e q16 q18
    · exact c52 q3 q6 e q18
  have c99 (q3 : p0v12 = false) (q6 : p0v23 = false) (q12 : p1v23 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c44 q6 q12 e
    · exact c98 q3 q6 q14 q16 e
  have c100 (q3 : p0v12 = false) (q6 : p0v23 = false) (q9 : p1v12 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c99 q3 q6 e q14 q16
    · exact c50 q3 q6 q9 e
  have c101 (q1 : p0v0 = true) (q3 : p0v12 = false) (q4 : p0v21 = true) (q9 : p1v12 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c100 q3 e q9 q14 q16
    · exact c57 q1 q4 e
  have c102 (q1 : p0v0 = true) (q2 : p0v1 = false) (q3 : p0v12 = false) (q4 : p0v21 = true) (q8 : p1v1 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c6 q2 q3 q8 e
    · exact c101 q1 q3 q4 e q14 q16
  have c103 (q1 : p0v0 = true) (q2 : p0v1 = false) (q4 : p0v21 = true) (q8 : p1v1 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c102 q1 q2 e q4 q8 q14 q16
    · exact c25 q1 e q4
  have c104 (q2 : p0v1 = false) (q4 : p0v21 = true) (q8 : p1v1 = false) (q13 : p2v0 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c96 e q2 q4 q8 q13
    · exact c103 e q2 q4 q8 q14 q16
  have c105 (q4 : p0v21 = true) (q8 : p1v1 = false) (q10 : p1v21 = false) (q13 : p2v0 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c104 e q4 q8 q13 q14 q16
    · exact c16 e q4 q8 q10
  have c106 (q4 : p0v21 = true) (q8 : p1v1 = false) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c15 q8 q10 e q16
    · exact c105 q4 q8 q10 q13 e q16
  have c107 (q2 : p0v1 = true) (q3 : p0v12 = false) (q5 : p0v22 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c45 q3 e q9 q12
    · exact c63 q2 q5 e
  have c108 (q1 : p0v0 = false) (q3 : p0v12 = false) (q5 : p0v22 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c9 q1 e q3
    · exact c107 e q3 q5 q9 q12
  have c109 (q1 : p0v0 = false) (q4 : p0v21 = true) (q5 : p0v22 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c108 q1 e q5 q9 q12
    · exact c41 e q4 q5
  have c110 (q1 : p0v0 = false) (q4 : p0v21 = true) (q7 : p1v0 = true) (q9 : p1v12 = false) (q11 : p1v22 = true) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c34 q1 e q7 q11
    · exact c109 q1 q4 e q9 q12
  have c111 (q1 : p0v0 = true) (q3 : p0v12 = false) (q4 : p0v21 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c45 q3 e q9 q12
    · exact c57 q1 q4 e
  have c112 (q1 : p0v0 = true) (q4 : p0v21 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c111 q1 e q4 q9 q12
    · exact c25 q1 e q4
  have c113 (q4 : p0v21 = true) (q7 : p1v0 = true) (q9 : p1v12 = false) (q11 : p1v22 = true) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c110 e q4 q7 q9 q11 q12
    · exact c112 e q4 q9 q12
  have c114 (q4 : p0v21 = true) (q7 : p1v0 = true) (q8 : p1v1 = true) (q9 : p1v12 = false) (q11 : p1v22 = true) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c113 q4 q7 q9 q11 e
    · exact c64 q8 q11 e
  have c115 (q4 : p0v21 = true) (q7 : p1v0 = true) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = false) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c39 q9 q10 e
    · exact c114 q4 q7 q8 q9 e
  have c116 (q4 : p0v21 = true) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c23 e q9 q10
    · exact c115 q4 e q8 q9 q10
  have c117 (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = false) (q11 : p1v22 = true) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c55 q7 q10 e
    · exact c64 q8 q11 e
  have c118 (q1 : p0v0 = false) (q5 : p0v22 = false) (q8 : p1v1 = true) (q10 : p1v21 = false) (q11 : p1v22 = true) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c117 e q8 q10 q11
    · exact c34 q1 q5 e q11
  have c119 (q1 : p0v0 = false) (q5 : p0v22 = false) (q8 : p1v1 = true) (q10 : p1v21 = false) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c28 q5 e q17
    · exact c118 q1 q5 q8 q10 e
  have c120 (q1 : p0v0 = false) (q5 : p0v22 = false) (q8 : p1v1 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c119 q1 q5 q8 q10 e
    · exact c36 q1 q5 q13 e
  have c121 (q1 : p0v0 = false) (q2 : p0v1 = true) (q6 : p0v23 = true) (q8 : p1v1 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c120 q1 e q8 q10 q13
    · exact c63 q2 e q6
  have c122 (q1 : p0v0 = false) (q2 : p0v1 = true) (q3 : p0v12 = false) (q8 : p1v1 = true) (q9 : p1v12 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c100 q3 e q9 q14 q16
    · exact c121 q1 q2 e q8 q10 q13
  have c123 (q1 : p0v0 = false) (q2 : p0v1 = true) (q3 : p0v12 = false) (q4 : p0v21 = true) (q8 : p1v1 = true) (q9 : p1v12 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c17 q2 q4 e q16
    · exact c122 q1 q2 q3 q8 q9 q10 q13 e q16
  have c124 (q1 : p0v0 = false) (q3 : p0v12 = false) (q4 : p0v21 = true) (q8 : p1v1 = true) (q9 : p1v12 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c9 q1 e q3
    · exact c123 q1 e q3 q4 q8 q9 q10 q13 q16
  have c125 (q3 : p0v12 = false) (q6 : p0v23 = false) (q9 : p1v12 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c44 q6 e q18
    · exact c50 q3 q6 q9 e
  have c126 (q3 : p0v12 = false) (q6 : p0v23 = false) (q9 : p1v12 = true) (q15 : p2v12 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c125 q3 q6 q9 e
    · exact c52 q3 q6 q15 e
  have c127 (q2 : p0v1 = false) (q3 : p0v12 = false) (q6 : p0v23 = false) (q9 : p1v12 = true) (q14 : p2v1 = false) : False := by
    rcases splitBoolean p2v12 with e | e
    · exact c7 q2 q3 q14 e
    · exact c126 q3 q6 q9 e
  have c128 (q3 : p0v12 = false) (q4 : p0v21 = true) (q6 : p0v23 = false) (q9 : p1v12 = true) (q14 : p2v1 = false) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c127 e q3 q6 q9 q14
    · exact c17 e q4 q14 q16
  have c129 (q3 : p0v12 = false) (q4 : p0v21 = true) (q6 : p0v23 = false) (q9 : p1v12 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c128 q3 q4 q6 q9 e q16
    · exact c100 q3 q6 q9 e q16
  have c130 (q1 : p0v0 = true) (q3 : p0v12 = false) (q4 : p0v21 = true) (q9 : p1v12 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c129 q3 q4 e q9 q16
    · exact c57 q1 q4 e
  have c131 (q3 : p0v12 = false) (q4 : p0v21 = true) (q8 : p1v1 = true) (q9 : p1v12 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c124 e q3 q4 q8 q9 q10 q13 q16
    · exact c130 e q3 q4 q9 q16
  have c132 (q1 : p0v0 = false) (q3 : p0v12 = true) (q4 : p0v21 = true) (q8 : p1v1 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c120 q1 e q8 q10 q13
    · exact c41 q3 q4 e
  have c133 (q3 : p0v12 = true) (q4 : p0v21 = true) (q8 : p1v1 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c132 e q3 q4 q8 q10 q13
    · exact c25 e q3 q4
  have c134 (q4 : p0v21 = true) (q8 : p1v1 = true) (q9 : p1v12 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c131 e q4 q8 q9 q10 q13 q16
    · exact c133 e q4 q8 q10 q13
  have c135 (q4 : p0v21 = true) (q8 : p1v1 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c116 q4 q8 e q10
    · exact c134 q4 q8 e q10 q13 q16
  have c136 (q4 : p0v21 = true) (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c106 q4 e q10 q13 q16
    · exact c135 q4 e q10 q13 q16
  have c137 (q10 : p1v21 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c12 e q10 q16
    · exact c136 e q10 q13 q16
  have c138 (q1 : p0v0 = false) (q3 : p0v12 = true) (q5 : p0v22 = true) (q6 : p0v23 = false) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c54 q1 e q6
    · exact c41 q3 e q5
  have c139 (q1 : p0v0 = false) (q5 : p0v22 = true) (q6 : p0v23 = false) (q9 : p1v12 = true) (q12 : p1v23 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c50 e q6 q9 q12
    · exact c138 q1 e q5 q6
  have c140 (q1 : p0v0 = false) (q2 : p0v1 = true) (q5 : p0v22 = true) (q9 : p1v12 = true) (q12 : p1v23 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c139 q1 q5 e q9 q12
    · exact c63 q2 q5 e
  have c141 (q1 : p0v0 = false) (q2 : p0v1 = true) (q5 : p0v22 = true) (q8 : p1v1 = false) (q9 : p1v12 = true) (q11 : p1v22 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c61 q8 q11 e
    · exact c140 q1 q2 q5 q9 e
  have c142 (q1 : p0v0 = false) (q5 : p0v22 = true) (q7 : p1v0 = false) (q8 : p1v1 = false) (q9 : p1v12 = true) (q11 : p1v22 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c0 q1 e q7 q8
    · exact c141 q1 e q5 q8 q9 q11
  have c143 (q5 : p0v22 = true) (q7 : p1v0 = false) (q8 : p1v1 = false) (q9 : p1v12 = true) (q11 : p1v22 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c142 e q5 q7 q8 q9 q11
    · exact c32 e q5 q7 q11
  have c144 (q7 : p1v0 = false) (q8 : p1v1 = false) (q9 : p1v12 = true) (q11 : p1v22 = false) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c28 e q11 q17
    · exact c143 e q7 q8 q9 q11
  have c145 (q7 : p1v0 = false) (q8 : p1v1 = false) (q9 : p1v12 = true) (q11 : p1v22 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c144 q7 q8 q9 q11 e
    · exact c37 q7 q11 q13 e
  have c146 (q7 : p1v0 = false) (q8 : p1v1 = false) (q9 : p1v12 = true) (q10 : p1v21 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c145 q7 q8 q9 e q13
    · exact c42 q9 q10 e
  have c147 (q7 : p1v0 = false) (q8 : p1v1 = false) (q10 : p1v21 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c10 q7 q8 e
    · exact c146 q7 q8 e q10 q13
  have c148 (q1 : p0v0 = false) (q3 : p0v12 = false) (q5 : p0v22 = true) (q6 : p0v23 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c9 q1 e q3
    · exact c63 e q5 q6
  have c149 (q1 : p0v0 = false) (q3 : p0v12 = false) (q5 : p0v22 = true) (q9 : p1v12 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c100 q3 e q9 q14 q16
    · exact c148 q1 q3 q5 e
  have c150 (q1 : p0v0 = false) (q3 : p0v12 = false) (q5 : p0v22 = true) (q7 : p1v0 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c3 q1 q3 q7 e
    · exact c149 q1 q3 q5 e q14 q16
  have c151 (q4 : p0v21 = false) (q5 : p0v22 = true) (q6 : p0v23 = true) (q8 : p1v1 = true) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c18 e q4 q8 q10
    · exact c63 e q5 q6
  have c152 (q1 : p0v0 = false) (q4 : p0v21 = false) (q5 : p0v22 = true) (q8 : p1v1 = true) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c54 q1 q4 e
    · exact c151 q4 q5 e q8 q10
  have c153 (q1 : p0v0 = false) (q3 : p0v12 = true) (q5 : p0v22 = true) (q8 : p1v1 = true) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c152 q1 e q5 q8 q10
    · exact c41 q3 e q5
  have c154 (q1 : p0v0 = false) (q5 : p0v22 = true) (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c150 q1 e q5 q7 q14 q16
    · exact c153 q1 e q5 q8 q10
  have c155 (q5 : p0v22 = true) (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q11 : p1v22 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c154 e q5 q7 q8 q10 q14 q16
    · exact c32 e q5 q7 q11
  have c156 (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q11 : p1v22 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c28 e q11 q17
    · exact c155 e q7 q8 q10 q11 q14 q16
  have c157 (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q11 : p1v22 = false) (q13 : p2v0 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c156 q7 q8 q10 q11 q14 q16 e
    · exact c37 q7 q11 q13 e
  have c158 (q3 : p0v12 = false) (q4 : p0v21 = false) (q6 : p0v23 = true) (q8 : p1v1 = true) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c38 q3 q4 e
    · exact c151 q4 e q6 q8 q10
  have c159 (q1 : p0v0 = true) (q3 : p0v12 = false) (q6 : p0v23 = true) (q8 : p1v1 = true) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c158 q3 e q6 q8 q10
    · exact c57 q1 e q6
  have c160 (q3 : p0v12 = false) (q6 : p0v23 = true) (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c3 e q3 q7 q9
    · exact c159 e q3 q6 q8 q10
  have c161 (q6 : p0v23 = true) (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c160 e q6 q7 q8 q9 q10
    · exact c48 e q6 q9 q12
  have c162 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c44 e q12 q18
    · exact c161 e q7 q8 q9 q10 q12
  have c163 (q9 : p1v12 = false) (q12 : p1v23 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v12 with e | e
    · exact c97 q14 e q16 q18
    · exact c53 q9 q12 e q18
  have c164 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c162 q7 q8 q9 q10 q12 e
    · exact c163 q9 q12 q14 q16 e
  have c165 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q11 : p1v22 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c164 q7 q8 q9 q10 e q14 q16
    · exact c64 q8 q11 e
  have c166 (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q11 : p1v22 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c165 q7 q8 e q10 q11 q14 q16
    · exact c42 e q10 q11
  have c167 (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q13 : p2v0 = true) (q14 : p2v1 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c157 q7 q8 q10 e q13 q14 q16
    · exact c166 q7 q8 q10 e q14 q16
  have c168 (q7 : p1v0 = false) (q8 : p1v1 = true) (q10 : p1v21 = true) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c19 q8 q10 e q16
    · exact c167 q7 q8 q10 q13 e q16
  have c169 (q7 : p1v0 = false) (q10 : p1v21 = true) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c147 q7 e q10 q13
    · exact c168 q7 e q10 q13 q16
  have c170 (q1 : p0v0 = false) (q3 : p0v12 = false) (q7 : p1v0 = true) (q9 : p1v12 = false) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c93 q1 e q7 q13
    · exact c108 q1 q3 e q9 q12
  have c171 (q2 : p0v1 = true) (q3 : p0v12 = false) (q4 : p0v21 = false) (q6 : p0v23 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c38 q3 q4 e
    · exact c63 q2 e q6
  have c172 (q3 : p0v12 = false) (q4 : p0v21 = false) (q6 : p0v23 = true) (q8 : p1v1 = false) (q9 : p1v12 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c6 e q3 q8 q9
    · exact c171 e q3 q4 q6
  have c173 (q3 : p0v12 = false) (q4 : p0v21 = false) (q6 : p0v23 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c172 q3 q4 q6 e q9
    · exact c158 q3 q4 q6 e q10
  have c174 (q1 : p0v0 = true) (q3 : p0v12 = false) (q6 : p0v23 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c173 q3 e q6 q9 q10
    · exact c57 q1 e q6
  have c175 (q3 : p0v12 = false) (q6 : p0v23 = true) (q7 : p1v0 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c170 e q3 q7 q9 q12 q13
    · exact c174 e q3 q6 q9 q10
  have c176 (q6 : p0v23 = true) (q7 : p1v0 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c175 e q6 q7 q9 q10 q12 q13
    · exact c48 e q6 q9 q12
  have c177 (q7 : p1v0 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c44 e q12 q18
    · exact c176 e q7 q9 q10 q12 q13
  have c178 (q9 : p1v12 = false) (q10 : p1v21 = true) (q14 : p2v1 = false) (q15 : p2v12 = false) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c8 e q9 q14 q15
    · exact c19 e q10 q14 q16
  have c179 (q9 : p1v12 = false) (q10 : p1v21 = true) (q15 : p2v12 = false) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c178 q9 q10 e q15 q16
    · exact c97 e q15 q16 q18
  have c180 (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q16 : p2v21 = false) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v12 with e | e
    · exact c179 q9 q10 e q16 q18
    · exact c53 q9 q12 e q18
  have c181 (q7 : p1v0 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c177 q7 q9 q10 q12 q13 e
    · exact c180 q9 q10 q12 q16 e
  have c182 (q7 : p1v0 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c181 q7 q9 q10 e q13 q16
    · exact c58 q7 q10 e
  have c183 (q7 : p1v0 = true) (q10 : p1v21 = true) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c182 q7 e q10 q13 q16
    · exact c26 q7 e q10
  have c184 (q10 : p1v21 = true) (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c169 e q10 q13 q16
    · exact c183 e q10 q13 q16
  have c185 (q13 : p2v0 = true) (q16 : p2v21 = false) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c137 e q13 q16
    · exact c184 e q13 q16
  have c186 (q16 : p2v21 = false) : False := by
    rcases splitBoolean p2v0 with e | e
    · exact c91 e q16
    · exact c185 e q16
  have c187 (q1 : p0v0 = false) (q5 : p0v22 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c30 q1 q5 q13 e
    · exact c65 q14 e q18
  have c188 (q1 : p0v0 = false) (q2 : p0v1 = true) (q6 : p0v23 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c187 q1 e q13 q14 q18
    · exact c63 q2 e q6
  have c189 (q1 : p0v0 = false) (q2 : p0v1 = true) (q3 : p0v12 = true) (q6 : p0v23 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c49 q3 q6 q15 e
    · exact c188 q1 q2 q6 q13 q14 e
  have c190 (q1 : p0v0 = false) (q2 : p0v1 = true) (q3 : p0v12 = true) (q4 : p0v21 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c54 q1 q4 e
    · exact c189 q1 q2 q3 e q13 q14 q15
  have c191 (q1 : p0v0 = false) (q3 : p0v12 = true) (q4 : p0v21 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c20 e q4 q14 q16
    · exact c190 q1 e q3 q4 q13 q14 q15
  have c192 (q7 : p1v0 = true) (q9 : p1v12 = false) (q11 : p1v22 = false) (q12 : p1v23 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c39 q9 e q11
    · exact c58 q7 e q12
  have c193 (q1 : p0v0 = false) (q5 : p0v22 = false) (q7 : p1v0 = true) (q9 : p1v12 = false) (q12 : p1v23 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c192 q7 q9 e q12
    · exact c34 q1 q5 q7 e
  have c194 (q1 : p0v0 = false) (q5 : p0v22 = false) (q9 : p1v12 = false) (q12 : p1v23 = true) (q13 : p2v0 = false) (q15 : p2v12 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c5 e q9 q13 q15
    · exact c193 q1 q5 e q9 q12
  have c195 (q1 : p0v0 = false) (q5 : p0v22 = false) (q12 : p1v23 = true) (q13 : p2v0 = false) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c194 q1 q5 e q12 q13 q15
    · exact c51 e q12 q15 q18
  have c196 (q1 : p0v0 = false) (q5 : p0v22 = false) (q6 : p0v23 = false) (q13 : p2v0 = false) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c44 q6 e q18
    · exact c195 q1 q5 e q13 q15 q18
  have c197 (q1 : p0v0 = false) (q3 : p0v12 = true) (q5 : p0v22 = false) (q13 : p2v0 = false) (q15 : p2v12 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c196 q1 q5 e q13 q15 q18
    · exact c49 q3 e q15 q18
  have c198 (q1 : p0v0 = false) (q3 : p0v12 = true) (q5 : p0v22 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q17 : p2v22 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c197 q1 q3 q5 q13 q15 e
    · exact c65 q14 q17 e
  have c199 (q1 : p0v0 = false) (q3 : p0v12 = true) (q5 : p0v22 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c30 q1 q5 q13 e
    · exact c198 q1 q3 q5 q13 q14 q15 e
  have c200 (q1 : p0v0 = false) (q3 : p0v12 = true) (q4 : p0v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c199 q1 q3 e q13 q14 q15
    · exact c41 q3 q4 e
  have c201 (q1 : p0v0 = false) (q3 : p0v12 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c191 q1 q3 e q13 q14 q15 q16
    · exact c200 q1 q3 e q13 q14 q15
  have c202 (q1 : p0v0 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c4 q1 e q13 q15
    · exact c201 q1 e q13 q14 q15 q16
  have c203 (q7 : p1v0 = false) (q10 : p1v21 = false) (q11 : p1v22 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c21 e q10 q14 q16
    · exact c117 q7 e q10 q11
  have c204 (q7 : p1v0 = false) (q9 : p1v12 = true) (q11 : p1v22 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c203 q7 e q11 q14 q16
    · exact c42 q9 e q11
  have c205 (q7 : p1v0 = false) (q11 : p1v22 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c5 q7 e q13 q15
    · exact c204 q7 e q11 q14 q16
  have c206 (q11 : p1v22 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c205 e q11 q13 q14 q15 q16
    · exact c35 e q11 q13 q17
  have c207 (q5 : p0v22 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c28 q5 e q17
    · exact c206 e q13 q14 q15 q16 q17
  have c208 (q10 : p1v21 = false) (q11 : p1v22 = true) (q12 : p1v23 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c21 e q10 q14 q16
    · exact c64 e q11 q12
  have c209 (q9 : p1v12 = false) (q10 : p1v21 = false) (q12 : p1v23 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c39 q9 q10 e
    · exact c208 q10 e q12 q14 q16
  have c210 (q7 : p1v0 = true) (q9 : p1v12 = false) (q12 : p1v23 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c209 q9 e q12 q14 q16
    · exact c58 q7 e q12
  have c211 (q9 : p1v12 = false) (q12 : p1v23 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c5 e q9 q13 q15
    · exact c210 e q9 q12 q14 q16
  have c212 (q12 : p1v23 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c211 e q12 q13 q14 q15 q16
    · exact c51 e q12 q15 q18
  have c213 (q6 : p0v23 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c44 q6 e q18
    · exact c212 e q13 q14 q15 q16 q18
  have c214 (q3 : p0v12 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c213 e q13 q14 q15 q16 q18
    · exact c49 q3 e q15 q18
  have c215 (q3 : p0v12 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q17 : p2v22 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c214 q3 q13 q14 q15 q16 e
    · exact c65 q14 q17 e
  have c216 (q3 : p0v12 = true) (q5 : p0v22 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c207 q5 q13 q14 q15 q16 e
    · exact c215 q3 q13 q14 q15 q16 e
  have c217 (q4 : p0v21 = false) (q5 : p0v22 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c38 e q4 q5
    · exact c216 e q5 q13 q14 q15 q16
  have c218 (q6 : p0v23 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q17 : p2v22 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c213 q6 q13 q14 q15 q16 e
    · exact c65 q14 q17 e
  have c219 (q2 : p0v1 = true) (q5 : p0v22 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q17 : p2v22 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c218 e q13 q14 q15 q16 q17
    · exact c63 q2 q5 e
  have c220 (q1 : p0v0 = true) (q2 : p0v1 = true) (q5 : p0v22 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c33 q1 q5 q13 e
    · exact c219 q2 q5 q13 q14 q15 q16 e
  have c221 (q1 : p0v0 = true) (q2 : p0v1 = true) (q4 : p0v21 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c217 q4 e q13 q14 q15 q16
    · exact c220 q1 q2 e q13 q14 q15 q16
  have c222 (q1 : p0v0 = true) (q4 : p0v21 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c20 e q4 q14 q16
    · exact c221 q1 e q4 q13 q14 q15 q16
  have c223 (q1 : p0v0 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c207 e q13 q14 q15 q16 q17
    · exact c33 q1 e q13 q17
  have c224 (q1 : p0v0 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c223 q1 q13 q14 q15 q16 e
    · exact c65 q14 e q18
  have c225 (q1 : p0v0 = true) (q3 : p0v12 = false) (q6 : p0v23 = false) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c46 q3 q6 q15 e
    · exact c224 q1 q13 q14 q15 q16 e
  have c226 (q1 : p0v0 = true) (q3 : p0v12 = false) (q4 : p0v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c225 q1 q3 e q13 q14 q15 q16
    · exact c57 q1 q4 e
  have c227 (q1 : p0v0 = true) (q4 : p0v21 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c226 q1 e q4 q13 q14 q15 q16
    · exact c25 q1 e q4
  have c228 (q1 : p0v0 = true) (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c222 q1 e q13 q14 q15 q16
    · exact c227 q1 e q13 q14 q15 q16
  have c229 (q13 : p2v0 = false) (q14 : p2v1 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c202 e q13 q14 q15 q16
    · exact c228 e q13 q14 q15 q16
  have c230 (q13 : p2v0 = false) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c11 q13 e q15
    · exact c229 q13 e q15 q16
  have c231 (q1 : p0v0 = true) (q2 : p0v1 = false) (q6 : p0v23 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c20 q2 e q14 q16
    · exact c57 q1 e q6
  have c232 (q2 : p0v1 = false) (q3 : p0v12 = false) (q6 : p0v23 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c9 e q2 q3
    · exact c231 e q2 q6 q14 q16
  have c233 (q2 : p0v1 = false) (q3 : p0v12 = false) (q6 : p0v23 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c7 q2 q3 e q15
    · exact c232 q2 q3 q6 e q16
  have c234 (q7 : p1v0 = false) (q9 : p1v12 = true) (q11 : p1v22 = true) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c55 q7 e q12
    · exact c42 q9 e q11
  have c235 (q1 : p0v0 = false) (q5 : p0v22 = false) (q9 : p1v12 = true) (q11 : p1v22 = true) (q12 : p1v23 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c234 e q9 q11 q12
    · exact c34 q1 q5 e q11
  have c236 (q1 : p0v0 = false) (q5 : p0v22 = false) (q9 : p1v12 = true) (q12 : p1v23 = false) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c28 q5 e q17
    · exact c235 q1 q5 q9 e q12
  have c237 (q1 : p0v0 = false) (q5 : p0v22 = false) (q9 : p1v12 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c236 q1 q5 q9 q12 e
    · exact c36 q1 q5 q13 e
  have c238 (q4 : p0v21 = true) (q5 : p0v22 = false) (q6 : p0v23 = true) (q9 : p1v12 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c237 e q5 q9 q12 q13
    · exact c57 e q4 q6
  have c239 (q3 : p0v12 = false) (q5 : p0v22 = false) (q6 : p0v23 = true) (q9 : p1v12 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c38 q3 e q5
    · exact c238 e q5 q6 q9 q12 q13
  have c240 (q2 : p0v1 = true) (q3 : p0v12 = false) (q6 : p0v23 = true) (q9 : p1v12 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c239 q3 e q6 q9 q12 q13
    · exact c63 q2 e q6
  have c241 (q3 : p0v12 = false) (q6 : p0v23 = true) (q9 : p1v12 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c233 e q3 q6 q15 q16
    · exact c240 e q3 q6 q9 q12 q13
  have c242 (q6 : p0v23 = true) (q9 : p1v12 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c241 e q6 q9 q12 q13 q15 q16
    · exact c49 e q6 q15 q18
  have c243 (q6 : p0v23 = true) (q12 : p1v23 = false) (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c47 e q12 q15 q18
    · exact c242 q6 e q12 q13 q15 q16 q18
  have c244 (q12 : p1v23 = false) (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c44 e q12 q18
    · exact c243 e q12 q13 q15 q16 q18
  have c245 (q1 : p0v0 = false) (q5 : p0v22 = true) (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c3 q1 e q7 q9
    · exact c153 q1 e q5 q8 q10
  have c246 (q5 : p0v22 = true) (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q11 : p1v22 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c245 e q5 q7 q8 q9 q10
    · exact c32 e q5 q7 q11
  have c247 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q11 : p1v22 = false) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c28 e q11 q17
    · exact c246 e q7 q8 q9 q10 q11
  have c248 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q11 : p1v22 = false) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c247 q7 q8 q9 q10 q11 e
    · exact c37 q7 q11 q13 e
  have c249 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q12 : p1v23 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c248 q7 q8 q9 q10 e q13
    · exact c64 q8 e q12
  have c250 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q12 : p1v23 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c23 q7 q9 e
    · exact c249 q7 q8 q9 e q12 q13
  have c251 (q7 : p1v0 = false) (q9 : p1v12 = false) (q12 : p1v23 = true) (q13 : p2v0 = true) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c10 q7 e q9
    · exact c250 q7 e q9 q12 q13
  have c252 (q9 : p1v12 = false) (q11 : p1v22 = true) (q12 : p1v23 = true) (q14 : p2v1 = false) (q15 : p2v12 = false) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c8 e q9 q14 q15
    · exact c64 e q11 q12
  have c253 (q9 : p1v12 = false) (q10 : p1v21 = false) (q11 : p1v22 = true) (q12 : p1v23 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c252 q9 q11 q12 e q15
    · exact c208 q10 q11 q12 e q16
  have c254 (q9 : p1v12 = false) (q10 : p1v21 = false) (q12 : p1v23 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c39 q9 q10 e
    · exact c253 q9 q10 e q12 q15 q16
  have c255 (q7 : p1v0 = true) (q9 : p1v12 = false) (q12 : p1v23 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c254 q9 e q12 q15 q16
    · exact c58 q7 e q12
  have c256 (q9 : p1v12 = false) (q12 : p1v23 = true) (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c251 e q9 q12 q13
    · exact c255 e q9 q12 q15 q16
  have c257 (q12 : p1v23 = true) (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c256 e q12 q13 q15 q16
    · exact c51 e q12 q15 q18
  have c258 (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c244 e q13 q15 q16 q18
    · exact c257 e q13 q15 q16 q18
  have c259 (q13 : p2v0 = true) (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c258 q13 q15 q16 e
    · exact c59 q13 q16 e
  have c260 (q15 : p2v12 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v0 with e | e
    · exact c230 e q15 q16
    · exact c259 e q15 q16
  have c261 (q6 : p0v23 = false) (q7 : p1v0 = true) (q9 : p1v12 = false) (q11 : p1v22 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c44 q6 e q18
    · exact c192 q7 q9 q11 e
  have c262 (q3 : p0v12 = false) (q6 : p0v23 = false) (q7 : p1v0 = true) (q11 : p1v22 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c261 q6 q7 e q11 q18
    · exact c125 q3 q6 e q18
  have c263 (q2 : p0v1 = true) (q3 : p0v12 = false) (q5 : p0v22 = true) (q7 : p1v0 = true) (q11 : p1v22 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c262 q3 e q7 q11 q18
    · exact c63 q2 q5 e
  have c264 (q1 : p0v0 = false) (q3 : p0v12 = false) (q5 : p0v22 = true) (q7 : p1v0 = true) (q11 : p1v22 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c9 q1 e q3
    · exact c263 e q3 q5 q7 q11 q18
  have c265 (q4 : p0v21 = false) (q5 : p0v22 = true) (q6 : p0v23 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c20 e q4 q14 q16
    · exact c63 e q5 q6
  have c266 (q1 : p0v0 = false) (q4 : p0v21 = false) (q5 : p0v22 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c54 q1 q4 e
    · exact c265 q4 q5 e q14 q16
  have c267 (q1 : p0v0 = false) (q3 : p0v12 = true) (q5 : p0v22 = true) (q14 : p2v1 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c266 q1 e q5 q14 q16
    · exact c41 q3 e q5
  have c268 (q1 : p0v0 = false) (q5 : p0v22 = true) (q7 : p1v0 = true) (q11 : p1v22 = false) (q14 : p2v1 = true) (q16 : p2v21 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p0v12 with e | e
    · exact c264 q1 e q5 q7 q11 q18
    · exact c267 q1 e q5 q14 q16
  have c269 (q1 : p0v0 = false) (q5 : p0v22 = true) (q7 : p1v0 = true) (q11 : p1v22 = false) (q16 : p2v21 = true) (q17 : p2v22 = false) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c62 e q17 q18
    · exact c268 q1 q5 q7 q11 e q16 q18
  have c270 (q1 : p0v0 = false) (q5 : p0v22 = true) (q6 : p0v23 = true) (q13 : p2v0 = false) (q14 : p2v1 = false) : False := by
    rcases splitBoolean p0v1 with e | e
    · exact c1 q1 e q13 q14
    · exact c63 e q5 q6
  have c271 (q1 : p0v0 = false) (q4 : p0v21 = false) (q5 : p0v22 = true) (q6 : p0v23 = true) (q13 : p2v0 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c270 q1 q5 q6 q13 e
    · exact c265 q4 q5 q6 e q16
  have c272 (q1 : p0v0 = false) (q4 : p0v21 = false) (q5 : p0v22 = true) (q13 : p2v0 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p0v23 with e | e
    · exact c54 q1 q4 e
    · exact c271 q1 q4 q5 e q13 q16
  have c273 (q1 : p0v0 = false) (q5 : p0v22 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q18 : p2v23 = true) : False := by
    rcases splitBoolean p0v21 with e | e
    · exact c272 q1 e q5 q13 q16
    · exact c72 q1 e q5 q15 q18
  have c274 (q1 : p0v0 = false) (q5 : p0v22 = true) (q7 : p1v0 = true) (q11 : p1v22 = false) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c269 q1 q5 q7 q11 q16 q17 e
    · exact c273 q1 q5 q13 q15 q16 e
  have c275 (q5 : p0v22 = true) (q7 : p1v0 = true) (q11 : p1v22 = false) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p0v0 with e | e
    · exact c274 e q5 q7 q11 q13 q15 q16 q17
    · exact c33 e q5 q13 q17
  have c276 (q5 : p0v22 = true) (q11 : p1v22 = false) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c31 e q11 q13 q17
    · exact c275 q5 e q11 q13 q15 q16 q17
  have c277 (q11 : p1v22 = false) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p0v22 with e | e
    · exact c28 e q11 q17
    · exact c276 e q11 q13 q15 q16 q17
  have c278 (q7 : p1v0 = false) (q11 : p1v22 = true) (q12 : p1v23 = true) (q13 : p2v0 = false) (q14 : p2v1 = false) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c2 q7 e q13 q14
    · exact c64 e q11 q12
  have c279 (q7 : p1v0 = false) (q10 : p1v21 = false) (q11 : p1v22 = true) (q12 : p1v23 = true) (q13 : p2v0 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v1 with e | e
    · exact c278 q7 q11 q12 q13 e
    · exact c203 q7 q10 q11 e q16
  have c280 (q7 : p1v0 = false) (q10 : p1v21 = false) (q11 : p1v22 = true) (q13 : p2v0 = false) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c55 q7 q10 e
    · exact c279 q7 q10 q11 e q13 q16
  have c281 (q7 : p1v0 = false) (q8 : p1v1 = true) (q9 : p1v12 = false) (q10 : p1v21 = true) (q11 : p1v22 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v23 with e | e
    · exact c162 q7 q8 q9 q10 e q18
    · exact c64 q8 q11 e
  have c282 (q7 : p1v0 = false) (q9 : p1v12 = false) (q10 : p1v21 = true) (q11 : p1v22 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v1 with e | e
    · exact c10 q7 e q9
    · exact c281 q7 e q9 q10 q11 q18
  have c283 (q7 : p1v0 = false) (q10 : p1v21 = true) (q11 : p1v22 = true) (q18 : p2v23 = false) : False := by
    rcases splitBoolean p1v12 with e | e
    · exact c282 q7 e q10 q11 q18
    · exact c42 e q10 q11
  have c284 (q7 : p1v0 = false) (q10 : p1v21 = true) (q11 : p1v22 = true) (q15 : p2v12 = true) : False := by
    rcases splitBoolean p2v23 with e | e
    · exact c283 q7 q10 q11 e
    · exact c84 q7 q10 q11 q15 e
  have c285 (q7 : p1v0 = false) (q11 : p1v22 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p1v21 with e | e
    · exact c280 q7 e q11 q13 q16
    · exact c284 q7 e q11 q15
  have c286 (q11 : p1v22 = true) (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v0 with e | e
    · exact c285 e q11 q13 q15 q16
    · exact c35 e q11 q13 q17
  have c287 (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) (q17 : p2v22 = false) : False := by
    rcases splitBoolean p1v22 with e | e
    · exact c277 e q13 q15 q16 q17
    · exact c286 e q13 q15 q16 q17
  have c288 (q13 : p2v0 = false) (q15 : p2v12 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v22 with e | e
    · exact c287 q13 q15 q16 e
    · exact c43 q15 q16 e
  have c289 (q15 : p2v12 = true) (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v0 with e | e
    · exact c288 e q15 q16
    · exact c27 e q15 q16
  have c290 (q16 : p2v21 = true) : False := by
    rcases splitBoolean p2v12 with e | e
    · exact c260 e q16
    · exact c289 e q16
  have c291  : False := by
    rcases splitBoolean p2v21 with e | e
    · exact c186 e
    · exact c290 e
  exact c291

/-- The selected fourteen constraints on the three physical supports are contradictory.
Each selected set lies entirely outside the exceptional ineligible mask 0xe070. -/
theorem impossible (A B C : Finset V)
    (bounds : ∀ r ∈ tests, good r.sites.length r.delta r.ex
      (count A r.sites) (count B r.sites) (count C r.sites)) : False := by
  apply incompatible (decide (0 ∈ A)) (decide (1 ∈ A)) (decide (12 ∈ A)) (decide (21 ∈ A)) (decide (22 ∈ A)) (decide (23 ∈ A)) (decide (0 ∈ B)) (decide (1 ∈ B)) (decide (12 ∈ B)) (decide (21 ∈ B)) (decide (22 ∈ B)) (decide (23 ∈ B)) (decide (0 ∈ C)) (decide (1 ∈ C)) (decide (12 ∈ C)) (decide (21 ∈ C)) (decide (22 ∈ C)) (decide (23 ∈ C))
  · apply core2d2e5 (decide (0 ∈ A)) (decide (1 ∈ A)) (decide (0 ∈ B)) (decide (1 ∈ B)) (decide (0 ∈ C)) (decide (1 ∈ C))
    have h := bounds (⟨[0,1],2,5⟩) (by decide)
    change good 2 2 5 (count A [0,1]) (count B [0,1]) (count C [0,1]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core2d2e5 (decide (0 ∈ A)) (decide (12 ∈ A)) (decide (0 ∈ B)) (decide (12 ∈ B)) (decide (0 ∈ C)) (decide (12 ∈ C))
    have h := bounds (⟨[0,12],2,5⟩) (by decide)
    change good 2 2 5 (count A [0,12]) (count B [0,12]) (count C [0,12]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core2d2e5 (decide (1 ∈ A)) (decide (12 ∈ A)) (decide (1 ∈ B)) (decide (12 ∈ B)) (decide (1 ∈ C)) (decide (12 ∈ C))
    have h := bounds (⟨[1,12],2,5⟩) (by decide)
    change good 2 2 5 (count A [1,12]) (count B [1,12]) (count C [1,12]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core3d3e6 (decide (0 ∈ A)) (decide (1 ∈ A)) (decide (12 ∈ A)) (decide (0 ∈ B)) (decide (1 ∈ B)) (decide (12 ∈ B)) (decide (0 ∈ C)) (decide (1 ∈ C)) (decide (12 ∈ C))
    have h := bounds (⟨[0,1,12],3,6⟩) (by decide)
    change good 3 3 6 (count A [0,1,12]) (count B [0,1,12]) (count C [0,1,12]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core1d1e3 (decide (21 ∈ A)) (decide (21 ∈ B)) (decide (21 ∈ C))
    have h := bounds (⟨[21],1,3⟩) (by decide)
    change good 1 1 3 (count A [21]) (count B [21]) (count C [21]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core2d2e6 (decide (1 ∈ A)) (decide (21 ∈ A)) (decide (1 ∈ B)) (decide (21 ∈ B)) (decide (1 ∈ C)) (decide (21 ∈ C))
    have h := bounds (⟨[1,21],2,6⟩) (by decide)
    change good 2 2 6 (count A [1,21]) (count B [1,21]) (count C [1,21]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core3d3e8 (decide (0 ∈ A)) (decide (12 ∈ A)) (decide (21 ∈ A)) (decide (0 ∈ B)) (decide (12 ∈ B)) (decide (21 ∈ B)) (decide (0 ∈ C)) (decide (12 ∈ C)) (decide (21 ∈ C))
    have h := bounds (⟨[0,12,21],3,8⟩) (by decide)
    change good 3 3 8 (count A [0,12,21]) (count B [0,12,21]) (count C [0,12,21]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core1d1e3 (decide (22 ∈ A)) (decide (22 ∈ B)) (decide (22 ∈ C))
    have h := bounds (⟨[22],1,3⟩) (by decide)
    change good 1 1 3 (count A [22]) (count B [22]) (count C [22]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core2d2e6 (decide (0 ∈ A)) (decide (22 ∈ A)) (decide (0 ∈ B)) (decide (22 ∈ B)) (decide (0 ∈ C)) (decide (22 ∈ C))
    have h := bounds (⟨[0,22],2,6⟩) (by decide)
    change good 2 2 6 (count A [0,22]) (count B [0,22]) (count C [0,22]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core3d3e8 (decide (12 ∈ A)) (decide (21 ∈ A)) (decide (22 ∈ A)) (decide (12 ∈ B)) (decide (21 ∈ B)) (decide (22 ∈ B)) (decide (12 ∈ C)) (decide (21 ∈ C)) (decide (22 ∈ C))
    have h := bounds (⟨[12,21,22],3,8⟩) (by decide)
    change good 3 3 8 (count A [12,21,22]) (count B [12,21,22]) (count C [12,21,22]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core1d1e3 (decide (23 ∈ A)) (decide (23 ∈ B)) (decide (23 ∈ C))
    have h := bounds (⟨[23],1,3⟩) (by decide)
    change good 1 1 3 (count A [23]) (count B [23]) (count C [23]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core2d2e6 (decide (12 ∈ A)) (decide (23 ∈ A)) (decide (12 ∈ B)) (decide (23 ∈ B)) (decide (12 ∈ C)) (decide (23 ∈ C))
    have h := bounds (⟨[12,23],2,6⟩) (by decide)
    change good 2 2 6 (count A [12,23]) (count B [12,23]) (count C [12,23]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core3d3e8 (decide (0 ∈ A)) (decide (21 ∈ A)) (decide (23 ∈ A)) (decide (0 ∈ B)) (decide (21 ∈ B)) (decide (23 ∈ B)) (decide (0 ∈ C)) (decide (21 ∈ C)) (decide (23 ∈ C))
    have h := bounds (⟨[0,21,23],3,8⟩) (by decide)
    change good 3 3 8 (count A [0,21,23]) (count B [0,21,23]) (count C [0,21,23]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
  · apply core3d3e8 (decide (1 ∈ A)) (decide (22 ∈ A)) (decide (23 ∈ A)) (decide (1 ∈ B)) (decide (22 ∈ B)) (decide (23 ∈ B)) (decide (1 ∈ C)) (decide (22 ∈ C)) (decide (23 ∈ C))
    have h := bounds (⟨[1,22,23],3,8⟩) (by decide)
    change good 3 3 8 (count A [1,22,23]) (count B [1,22,23]) (count C [1,22,23]) at h
    simpa (disch := decide) only [List.length_cons,List.length_nil,count_cons,count_nil,Nat.add_zero,Nat.add_assoc] using h
end PEqualNP.Outside.L_meta_18948.SixSupport
namespace CellTable18948
open Geometry17245 Mixed17245 Price18948
structure Row where
  im : Nat
  tm : Nat
  um : Nat
  hm : Nat
  am : Array Nat
  r : Nat
  ex : Nat
  m : Nat
def I (v : Row) := members v.im
def T (v : Row) := members v.tm
def U (v : Row) := members v.um
def H (v : Row) := members v.hm
def A (v : Row) (i : V) := members ((v.am[i.val]?).getD 0)
def Valid (v : Row) := Data (I v) (T v) (U v) (H v) (A v) ∧ v.ex≤((I v)\(U v)).card+(H v).card ∧ GoodPrice (I v) (T v) v.r v.m
def Blocks (v : Row) := 48+(I v).card+(T v).card+((T v)\(I v)).card < 51+v.r+v.ex+v.m
lemma emptyAllowed {I T L : Finset V} {m : Nat} (h : m≤∑ z∈(I∩L),((nbr z∩T).card-1)) : CompPrice I T L 0 m := by
  intro Q hQ c
  have eq : Q=∅ := Finset.card_eq_zero.mp (by omega)
  simpa only [eq,Finset.sdiff_empty] using h
lemma noFee {I T : Finset V} (r : Nat) : GoodPrice I T r 0 := Or.inr (Or.inl (fun _ _ _=>Nat.zero_le _))
set_option maxHeartbeats 0
set_option maxRecDepth 20000
lemma cappedLoss {I T L : Finset V} (r m q : Nat)
    (bound : m+r*q ≤ ∑ z∈(I∩L), min ((nbr z∩T).card-1) q) :
    CompPrice I T L r m := by
  intro Q sub low
  let J := I∩L
  let f := fun z : V => (nbr z∩T).card-1
  let g := fun z : V => min (f z) q
  have sub' : Q⊆J := Finset.mem_powerset.mp sub
  have eq := Finset.sum_sdiff sub' (f:=g)
  have rem : (∑ z∈(J\Q), g z)≤∑ z∈(J\Q),f z := Finset.sum_le_sum (fun z hz=>Nat.min_le_left _ _)
  have cap : (∑ z∈Q,g z)≤∑ _z∈Q,q := Finset.sum_le_sum (fun z hz=>Nat.min_le_right _ _)
  simp only [Finset.sum_const,smul_eq_mul] at cap
  have cost:=Nat.mul_le_mul_right q low
  change m+r*q≤∑ z∈J,g z at bound
  change m≤∑ z∈(J\Q),f z
  omega

def fast (v : Row) : Bool :=
  let all := fun (mem : V→Prop) [DecidablePred mem] (k : V→Bool) =>
    (List.finRange 26).all fun i => if mem i then k i else true
  let any := fun (mem : V→Prop) [DecidablePred mem] (k : V→Bool) =>
    (List.finRange 26).any fun i => decide (mem i) && k i
  let t := fun (i : V) => v.tm.testBit i.val=true
  let u := fun (i : V) => v.um.testBit i.val=true
  let h := fun (i : V) => v.hm.testBit i.val=true
  let z := fun (i : V) => v.im.testBit i.val=true
  let a := fun (f i : V) => ((v.am[f.val]?).getD 0).testBit i.val=true
  (all h fun f=>decide (t f)) &&
    ((all z fun i=>if u i then true else
      (any t fun x=>decide (G i x)) && (all h fun f=>any (a f) fun x=>decide (G i x))) &&
     (all h fun f=>(all (a f) fun x=>all (a f) fun y=> !(decide (G x y))) &&
       ((all (fun x=>x≠f ∧ t x) fun x=>decide (a f x)) && (any (a f) fun x=>decide (G f x)))))

theorem fastData (v : Row) (h : fast v=true) : Data (I v) (T v) (U v) (H v) (A v) := by
  apply verifies_sound
  simpa only [fast,verifies,every,someIn,I,T,U,H,A,members,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_erase] using h
def row0 : Row := ⟨0x0,0x0,0x0,0x0,#[],0,0,0⟩
theorem valid0 : Valid row0 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block0 : Blocks row0 := by unfold Blocks; decide +kernel
def row1 : Row := ⟨0x0,0x0,0x0,0x0,#[],1,0,0⟩
theorem valid1 : Valid row1 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block1 : Blocks row1 := by unfold Blocks; decide +kernel
def row2 : Row := ⟨0x0,0x0,0x0,0x0,#[],2,0,0⟩
theorem valid2 : Valid row2 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block2 : Blocks row2 := by unfold Blocks; decide +kernel
def row3 : Row := ⟨0x1,0x0,0x1,0x0,#[],0,0,0⟩
theorem valid3 : Valid row3 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block3 : Blocks row3 := by unfold Blocks; decide +kernel
def row4 : Row := ⟨0x1,0x0,0x1,0x0,#[],1,0,0⟩
theorem valid4 : Valid row4 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block4 : Blocks row4 := by unfold Blocks; decide +kernel
def row5 : Row := ⟨0x1,0x0,0x1,0x0,#[],2,0,0⟩
theorem valid5 : Valid row5 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block5 : Blocks row5 := by unfold Blocks; decide +kernel
def row6 : Row := ⟨0x3,0x2000,0x0,0x2000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200],0,3,0⟩
theorem valid6 : Valid row6 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block6 : Blocks row6 := by unfold Blocks; decide +kernel
def row7 : Row := ⟨0x3,0x2000,0x0,0x2000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200],1,3,0⟩
theorem valid7 : Valid row7 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block7 : Blocks row7 := by unfold Blocks; decide +kernel
def row8 : Row := ⟨0x3,0x2000,0x0,0x2000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200],2,3,0⟩
theorem valid8 : Valid row8 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block8 : Blocks row8 := by unfold Blocks; decide +kernel
def row9 : Row := ⟨0x7,0x2006000,0x0,0x2006000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f4e400],0,6,3⟩
theorem valid9 : Valid row9 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block9 : Blocks row9 := by unfold Blocks; decide +kernel
def row10 : Row := ⟨0x7,0x6000,0x0,0x6000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100],1,5,1⟩
theorem valid10 : Valid row10 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨0,by decide +kernel,by decide +kernel⟩
theorem block10 : Blocks row10 := by unfold Blocks; decide +kernel
def row11 : Row := ⟨0x7,0x6000,0x0,0x6000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100],2,5,1⟩
theorem valid11 : Valid row11 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨0,by decide +kernel,by decide +kernel⟩
theorem block11 : Blocks row11 := by unfold Blocks; decide +kernel
def row12 : Row := ⟨0xb,0x2000,0x0,0x2000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200],0,4,0⟩
theorem valid12 : Valid row12 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block12 : Blocks row12 := by unfold Blocks; decide +kernel
def row13 : Row := ⟨0xb,0x2000,0x0,0x2000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200],1,4,0⟩
theorem valid13 : Valid row13 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block13 : Blocks row13 := by unfold Blocks; decide +kernel
def row14 : Row := ⟨0xb,0x2000,0x0,0x2000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200],2,4,0⟩
theorem valid14 : Valid row14 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block14 : Blocks row14 := by unfold Blocks; decide +kernel
def row15 : Row := ⟨0xf,0x3006000,0x0,0x3006000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2fa6800,0x1f4e400],0,8,5⟩
theorem valid15 : Valid row15 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block15 : Blocks row15 := by unfold Blocks; decide +kernel
def row16 : Row := ⟨0xf,0x6000,0x0,0x6000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100],1,6,1⟩
theorem valid16 : Valid row16 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨0,by decide +kernel,by decide +kernel⟩
theorem block16 : Blocks row16 := by unfold Blocks; decide +kernel
def row17 : Row := ⟨0xf,0x6000,0x0,0x6000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100],2,6,1⟩
theorem valid17 : Valid row17 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨0,by decide +kernel,by decide +kernel⟩
theorem block17 : Blocks row17 := by unfold Blocks; decide +kernel
def row18 : Row := ⟨0x1d,0x3c06000,0x0,0x3c06000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a76080,0x34ee040,0x2fa6800,0x1f4e400],0,10,8⟩
theorem valid18 : Valid row18 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block18 : Blocks row18 := by unfold Blocks; decide +kernel
def row19 : Row := ⟨0x1d,0x3c06000,0x0,0x3c06000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a76080,0x34ee040,0x2fa6800,0x1f4e400],1,10,6⟩
theorem valid19 : Valid row19 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block19 : Blocks row19 := by unfold Blocks; decide +kernel
def row20 : Row := ⟨0x1d,0x406000,0x0,0x406000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a76080],2,7,2⟩
theorem valid20 : Valid row20 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨0,by decide +kernel,by decide +kernel⟩
theorem block20 : Blocks row20 := by unfold Blocks; decide +kernel
def row21 : Row := ⟨0x1f,0x3c06000,0x0,0x3c06000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a76080,0x34ee040,0x2fa6800,0x1f4e400],0,11,9⟩
theorem valid21 : Valid row21 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block21 : Blocks row21 := by unfold Blocks; decide +kernel
def row22 : Row := ⟨0x1f,0x3c06000,0x0,0x3c06000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a76080,0x34ee040,0x2fa6800,0x1f4e400],1,11,7⟩
theorem valid22 : Valid row22 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block22 : Blocks row22 := by unfold Blocks; decide +kernel
def row23 : Row := ⟨0x1f,0x406000,0x0,0x406000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a76080],2,8,2⟩
theorem valid23 : Valid row23 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨0,by decide +kernel,by decide +kernel⟩
theorem block23 : Blocks row23 := by unfold Blocks; decide +kernel
def row24 : Row := ⟨0x3f,0x3606000,0x0,0x3606000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x37d3000,0x0,0x0,0x0,0x0,0x0,0x0,0x34ee040,0x3a76080,0x0,0x2fa6800,0x1f4e400],0,12,10⟩
theorem valid24 : Valid row24 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block24 : Blocks row24 := by unfold Blocks; decide +kernel
def row25 : Row := ⟨0x3f,0x3606000,0x0,0x3606000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x37d3000,0x0,0x0,0x0,0x0,0x0,0x0,0x34ee040,0x3a76080,0x0,0x2fa6800,0x1f4e400],1,12,8⟩
theorem valid25 : Valid row25 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block25 : Blocks row25 := by unfold Blocks; decide +kernel
def row26 : Row := ⟨0x3f,0x3402000,0x0,0x3402000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a76080,0x0,0x2fa6800,0x1f4e400],2,10,4⟩
theorem valid26 : Valid row26 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 1; decide +kernel
theorem block26 : Blocks row26 := by unfold Blocks; decide +kernel
def row27 : Row := ⟨0x4f,0x1816000,0x0,0x1816000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x1f4e400,0x0,0x0,0x0,0x0,0x0,0x0,0x13be010,0x29de020],0,10,6⟩
theorem valid27 : Valid row27 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block27 : Blocks row27 := by unfold Blocks; decide +kernel
def row28 : Row := ⟨0x4f,0x16000,0x0,0x16000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x2fa6800],1,8,2⟩
theorem valid28 : Valid row28 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨0,by decide +kernel,by decide +kernel⟩
theorem block28 : Blocks row28 := by unfold Blocks; decide +kernel
def row29 : Row := ⟨0x4f,0x16000,0x0,0x16000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x2fa6800],2,8,2⟩
theorem valid29 : Valid row29 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨0,by decide +kernel,by decide +kernel⟩
theorem block29 : Blocks row29 := by unfold Blocks; decide +kernel
def row30 : Row := ⟨0x5f,0x3e02000,0x0,0x3e02000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x3a76080,0x37d3000,0x2fa6800,0x1f4e400],0,12,9⟩
theorem valid30 : Valid row30 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block30 : Blocks row30 := by unfold Blocks; decide +kernel
def row31 : Row := ⟨0x5f,0x3e02000,0x0,0x3e02000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x3a76080,0x37d3000,0x2fa6800,0x1f4e400],1,12,7⟩
theorem valid31 : Valid row31 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block31 : Blocks row31 := by unfold Blocks; decide +kernel
def row32 : Row := ⟨0x5f,0x416000,0x0,0x416000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x2fa6800,0x0,0x0,0x0,0x0,0x0,0x3a76080],2,10,3⟩
theorem valid32 : Valid row32 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨0,by decide +kernel,by decide +kernel⟩
theorem block32 : Blocks row32 := by unfold Blocks; decide +kernel
def row33 : Row := ⟨0x7f,0x3e02000,0x0,0x3e02000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x3a76080,0x37d3000,0x2fa6800,0x1f4e400],0,13,11⟩
theorem valid33 : Valid row33 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block33 : Blocks row33 := by unfold Blocks; decide +kernel
def row34 : Row := ⟨0x7f,0x3e02000,0x0,0x3e02000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x3a76080,0x37d3000,0x2fa6800,0x1f4e400],1,13,9⟩
theorem valid34 : Valid row34 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block34 : Blocks row34 := by unfold Blocks; decide +kernel
def row35 : Row := ⟨0x7f,0x3e02000,0x0,0x3e02000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x3a76080,0x37d3000,0x2fa6800,0x1f4e400],2,13,7⟩
theorem valid35 : Valid row35 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block35 : Blocks row35 := by unfold Blocks; decide +kernel
def row36 : Row := ⟨0xb1,0x400000,0x0,0x0,#[],0,4,0⟩
theorem valid36 : Valid row36 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block36 : Blocks row36 := by unfold Blocks; decide +kernel
def row37 : Row := ⟨0xb1,0x400000,0x0,0x0,#[],1,4,0⟩
theorem valid37 : Valid row37 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block37 : Blocks row37 := by unfold Blocks; decide +kernel
def row38 : Row := ⟨0xb1,0x400000,0x0,0x0,#[],2,4,0⟩
theorem valid38 : Valid row38 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block38 : Blocks row38 := by unfold Blocks; decide +kernel
def row39 : Row := ⟨0xb3,0x260a000,0x0,0x220a000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x37d3000,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x0,0x0,0x1f4e400],0,9,7⟩
theorem valid39 : Valid row39 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block39 : Blocks row39 := by unfold Blocks; decide +kernel
def row40 : Row := ⟨0xb3,0x220a000,0x0,0x220a000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x37d3000,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x0,0x0,0x1f4e400],1,9,3⟩
theorem valid40 : Valid row40 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨1,by decide +kernel,by decide +kernel⟩
theorem block40 : Blocks row40 := by unfold Blocks; decide +kernel
def row41 : Row := ⟨0xb3,0x220a000,0x0,0x220a000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x37d3000,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x0,0x0,0x1f4e400],2,9,3⟩
theorem valid41 : Valid row41 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨1,by decide +kernel,by decide +kernel⟩
theorem block41 : Blocks row41 := by unfold Blocks; decide +kernel
def row42 : Row := ⟨0xb7,0x250e000,0x0,0x210e000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x277c008,0x3d3a100,0x2fa6800,0x0,0x0,0x0,0x0,0x34ee040,0x0,0x0,0x0,0x0,0x1f4e400],0,11,9⟩
theorem valid42 : Valid row42 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block42 : Blocks row42 := by unfold Blocks; decide +kernel
def row43 : Row := ⟨0xb7,0x250e000,0x0,0x210e000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x277c008,0x3d3a100,0x2fa6800,0x0,0x0,0x0,0x0,0x34ee040,0x0,0x0,0x0,0x0,0x1f4e400],1,11,7⟩
theorem valid43 : Valid row43 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block43 : Blocks row43 := by unfold Blocks; decide +kernel
def row44 : Row := ⟨0xb7,0x220a000,0x0,0x220a000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x37d3000,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x0,0x0,0x1f4e400],2,10,3⟩
theorem valid44 : Valid row44 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨1,by decide +kernel,by decide +kernel⟩
theorem block44 : Blocks row44 := by unfold Blocks; decide +kernel
def row45 : Row := ⟨0xbf,0x3606000,0x0,0x3206000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x37d3000,0x0,0x0,0x0,0x0,0x0,0x0,0x34ee040,0x0,0x0,0x2fa6800,0x1f4e400],0,12,10⟩
theorem valid45 : Valid row45 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block45 : Blocks row45 := by unfold Blocks; decide +kernel
def row46 : Row := ⟨0xbf,0x3606000,0x0,0x3206000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x37d3000,0x0,0x0,0x0,0x0,0x0,0x0,0x34ee040,0x0,0x0,0x2fa6800,0x1f4e400],1,12,8⟩
theorem valid46 : Valid row46 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block46 : Blocks row46 := by unfold Blocks; decide +kernel
def row47 : Row := ⟨0xbf,0x1882000,0x0,0x1882000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x0,0x0,0x37d3000,0x2fa6800],2,11,3⟩
theorem valid47 : Valid row47 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨3,by decide +kernel,by decide +kernel⟩
theorem block47 : Blocks row47 := by unfold Blocks; decide +kernel
def row48 : Row := ⟨0xcf,0x61a000,0x4,0x61a000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x37d3000,0x1f4e400,0x0,0x0,0x0,0x0,0x3d3a100,0x13be010],0,10,6⟩
theorem valid48 : Valid row48 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block48 : Blocks row48 := by unfold Blocks; decide +kernel
def row49 : Row := ⟨0xcf,0x416000,0x0,0x416000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x2fa6800,0x0,0x0,0x0,0x0,0x0,0x29de020],1,10,3⟩
theorem valid49 : Valid row49 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨0,by decide +kernel,by decide +kernel⟩
theorem block49 : Blocks row49 := by unfold Blocks; decide +kernel
def row50 : Row := ⟨0xcf,0x416000,0x0,0x416000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x2fa6800,0x0,0x0,0x0,0x0,0x0,0x29de020],2,10,3⟩
theorem valid50 : Valid row50 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨0,by decide +kernel,by decide +kernel⟩
theorem block50 : Blocks row50 := by unfold Blocks; decide +kernel
def row51 : Row := ⟨0xdf,0x2c0e000,0x0,0x240e000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x2fa6800,0x0,0x0,0x0,0x0,0x0,0x0,0x29de020,0x0,0x0,0x1f4e400],0,12,9⟩
theorem valid51 : Valid row51 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block51 : Blocks row51 := by unfold Blocks; decide +kernel
def row52 : Row := ⟨0xdf,0x2c0e000,0x0,0x240e000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x2fa6800,0x0,0x0,0x0,0x0,0x0,0x0,0x29de020,0x0,0x0,0x1f4e400],1,12,7⟩
theorem valid52 : Valid row52 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block52 : Blocks row52 := by unfold Blocks; decide +kernel
def row53 : Row := ⟨0xdf,0x416000,0x0,0x416000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x2fa6800,0x0,0x0,0x0,0x0,0x0,0x29de020],2,11,3⟩
theorem valid53 : Valid row53 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨0,by decide +kernel,by decide +kernel⟩
theorem block53 : Blocks row53 := by unfold Blocks; decide +kernel
def row54 : Row := ⟨0xff,0x3e02000,0x0,0x3a02000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x37d3000,0x2fa6800,0x1f4e400],0,13,11⟩
theorem valid54 : Valid row54 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block54 : Blocks row54 := by unfold Blocks; decide +kernel
def row55 : Row := ⟨0xff,0x3e02000,0x0,0x3a02000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x37d3000,0x2fa6800,0x1f4e400],1,13,9⟩
theorem valid55 : Valid row55 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block55 : Blocks row55 := by unfold Blocks; decide +kernel
def row56 : Row := ⟨0xff,0x3e02000,0x0,0x3a02000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x37d3000,0x2fa6800,0x1f4e400],2,13,7⟩
theorem valid56 : Valid row56 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block56 : Blocks row56 := by unfold Blocks; decide +kernel
def row57 : Row := ⟨0x1df,0x3c6000,0x0,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x0,0x0,0x2fa6800,0x1f4e400,0x0,0x29de020],0,12,9⟩
theorem valid57 : Valid row57 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block57 : Blocks row57 := by unfold Blocks; decide +kernel
def row58 : Row := ⟨0x1df,0x2c4000,0x0,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x0,0x0,0x3e9c200,0x1f4e400,0x0,0x29de020],1,12,3⟩
theorem valid58 : Valid row58 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨8,by decide +kernel,by decide +kernel⟩
theorem block58 : Blocks row58 := by unfold Blocks; decide +kernel
def row59 : Row := ⟨0x1df,0x2c4000,0x0,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x0,0x0,0x3e9c200,0x1f4e400,0x0,0x29de020],2,12,3⟩
theorem valid59 : Valid row59 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨8,by decide +kernel,by decide +kernel⟩
theorem block59 : Blocks row59 := by unfold Blocks; decide +kernel
def row60 : Row := ⟨0x1f3,0x68e000,0x0,0x8e000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0xefa004,0x2fa6800,0x0,0x0,0x0,0x1f4e400],0,11,9⟩
theorem valid60 : Valid row60 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block60 : Blocks row60 := by unfold Blocks; decide +kernel
def row61 : Row := ⟨0x1f3,0x658000,0x0,0x58000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x1f4e400,0x0,0x3e9c200],1,10,6⟩
theorem valid61 : Valid row61 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 1; decide +kernel
theorem block61 : Blocks row61 := by unfold Blocks; decide +kernel
def row62 : Row := ⟨0x1f3,0x2c4000,0x0,0xc4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x0,0x0,0x3e9c200,0x277c008],2,10,3⟩
theorem valid62 : Valid row62 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨8,by decide +kernel,by decide +kernel⟩
theorem block62 : Blocks row62 := by unfold Blocks; decide +kernel
def row63 : Row := ⟨0x1f7,0x2746000,0x0,0x2046000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x277c008,0x37d3000,0x0,0x0,0x0,0x2fa6800,0x0,0x0,0x0,0x0,0x0,0x0,0x1f4e400],0,12,13⟩
theorem valid63 : Valid row63 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block63 : Blocks row63 := by unfold Blocks; decide +kernel
def row64 : Row := ⟨0x1f7,0x2746000,0x0,0x2046000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x277c008,0x37d3000,0x0,0x0,0x0,0x2fa6800,0x0,0x0,0x0,0x0,0x0,0x0,0x1f4e400],1,12,11⟩
theorem valid64 : Valid row64 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block64 : Blocks row64 := by unfold Blocks; decide +kernel
def row65 : Row := ⟨0x1f7,0x3104000,0x0,0x3104000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x2fa6800,0x1f4e400],2,12,3⟩
theorem valid65 : Valid row65 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨2,by decide +kernel,by decide +kernel⟩
theorem block65 : Blocks row65 := by unfold Blocks; decide +kernel
def row66 : Row := ⟨0x1ff,0x1686000,0x0,0x1086000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x37d3000,0x0,0x0,0x0,0x0,0x1f4e400,0x0,0x0,0x0,0x0,0x2fa6800],0,13,11⟩
theorem valid66 : Valid row66 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block66 : Blocks row66 := by unfold Blocks; decide +kernel
def row67 : Row := ⟨0x1ff,0x1686000,0x0,0x1086000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x37d3000,0x0,0x0,0x0,0x0,0x1f4e400,0x0,0x0,0x0,0x0,0x2fa6800],1,13,9⟩
theorem valid67 : Valid row67 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block67 : Blocks row67 := by unfold Blocks; decide +kernel
def row68 : Row := ⟨0x1ff,0x1882000,0x0,0x1882000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x0,0x0,0x0,0x1f4e400,0x0,0x0,0x0,0x37d3000,0x2fa6800],2,13,3⟩
theorem valid68 : Valid row68 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨3,by decide +kernel,by decide +kernel⟩
theorem block68 : Blocks row68 := by unfold Blocks; decide +kernel
def row69 : Row := ⟨0x2ff,0x3f02000,0x0,0x3a00000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x37d3000,0x2fa6800,0x1f4e400],0,13,15⟩
theorem valid69 : Valid row69 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block69 : Blocks row69 := by unfold Blocks; decide +kernel
def row70 : Row := ⟨0x2ff,0x3f02000,0x0,0x3a00000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x37d3000,0x2fa6800,0x1f4e400],1,13,13⟩
theorem valid70 : Valid row70 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block70 : Blocks row70 := by unfold Blocks; decide +kernel
def row71 : Row := ⟨0x2ff,0x3f02000,0x0,0x3a00000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x0,0x37d3000,0x2fa6800,0x1f4e400],2,13,11⟩
theorem valid71 : Valid row71 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block71 : Blocks row71 := by unfold Blocks; decide +kernel
def row72 : Row := ⟨0x3ff,0x7c6000,0x0,0xc4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x0,0x0,0x2fa6800,0x1f4e400],0,13,15⟩
theorem valid72 : Valid row72 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block72 : Blocks row72 := by unfold Blocks; decide +kernel
def row73 : Row := ⟨0x3ff,0xfc2000,0x0,0x8c0000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2fa6800,0x1f4e400,0x0,0x0,0x0,0x37d3000],1,13,13⟩
theorem valid73 : Valid row73 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block73 : Blocks row73 := by unfold Blocks; decide +kernel
def row74 : Row := ⟨0x3ff,0xfc2000,0x0,0x8c0000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2fa6800,0x1f4e400,0x0,0x0,0x0,0x37d3000],2,13,11⟩
theorem valid74 : Valid row74 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block74 : Blocks row74 := by unfold Blocks; decide +kernel
def row75 : Row := ⟨0x77d,0x3ff6000,0x0,0x0,#[],0,9,27⟩
theorem valid75 : Valid row75 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block75 : Blocks row75 := by unfold Blocks; decide +kernel
def row76 : Row := ⟨0x77d,0x3ff6000,0x0,0x0,#[],1,9,24⟩
theorem valid76 : Valid row76 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 3; decide +kernel
theorem block76 : Blocks row76 := by unfold Blocks; decide +kernel
def row77 : Row := ⟨0x77d,0x162000,0x0,0x162000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1df4002,0x0,0x0,0x0,0x37d3000,0x2fa6800,0x0,0x3a76080],2,13,3⟩
theorem valid77 : Valid row77 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨9,by decide +kernel,by decide +kernel⟩
theorem block77 : Blocks row77 := by unfold Blocks; decide +kernel
def row78 : Row := ⟨0x77f,0x3ff6000,0x0,0x0,#[],0,10,29⟩
theorem valid78 : Valid row78 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block78 : Blocks row78 := by unfold Blocks; decide +kernel
def row79 : Row := ⟨0x77f,0x3ff6000,0x0,0x0,#[],1,10,26⟩
theorem valid79 : Valid row79 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 3; decide +kernel
theorem block79 : Blocks row79 := by unfold Blocks; decide +kernel
def row80 : Row := ⟨0x77f,0x3ff6000,0x0,0x0,#[],2,10,23⟩
theorem valid80 : Valid row80 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 3; decide +kernel
theorem block80 : Blocks row80 := by unfold Blocks; decide +kernel
def row81 : Row := ⟨0x7ff,0x3ff6000,0x0,0x0,#[],0,11,31⟩
theorem valid81 : Valid row81 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block81 : Blocks row81 := by unfold Blocks; decide +kernel
def row82 : Row := ⟨0x7ff,0x3ff6000,0x0,0x0,#[],1,11,28⟩
theorem valid82 : Valid row82 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 3; decide +kernel
theorem block82 : Blocks row82 := by unfold Blocks; decide +kernel
def row83 : Row := ⟨0x7ff,0x3ff6000,0x0,0x0,#[],2,11,25⟩
theorem valid83 : Valid row83 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 3; decide +kernel
theorem block83 : Blocks row83 := by unfold Blocks; decide +kernel
def row84 : Row := ⟨0xfff,0x3ffe000,0x0,0x0,#[],0,12,36⟩
theorem valid84 : Valid row84 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block84 : Blocks row84 := by unfold Blocks; decide +kernel
def row85 : Row := ⟨0xfff,0x3ffe000,0x0,0x0,#[],1,12,33⟩
theorem valid85 : Valid row85 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 3; decide +kernel
theorem block85 : Blocks row85 := by unfold Blocks; decide +kernel
def row86 : Row := ⟨0xfff,0x3ffe000,0x0,0x0,#[],2,12,30⟩
theorem valid86 : Valid row86 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 3; decide +kernel
theorem block86 : Blocks row86 := by unfold Blocks; decide +kernel
def row87 : Row := ⟨0x1fff,0x3ffe000,0x0,0x0,#[],0,13,39⟩
theorem valid87 : Valid row87 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block87 : Blocks row87 := by unfold Blocks; decide +kernel
def row88 : Row := ⟨0x1fff,0x3ffe000,0x0,0x0,#[],1,13,36⟩
theorem valid88 : Valid row88 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 3; decide +kernel
theorem block88 : Blocks row88 := by unfold Blocks; decide +kernel
def row89 : Row := ⟨0x1fff,0x3ffe000,0x0,0x0,#[],2,13,33⟩
theorem valid89 : Valid row89 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 3; decide +kernel
theorem block89 : Blocks row89 := by unfold Blocks; decide +kernel
def row90 : Row := ⟨0x2004,0x0,0x2004,0x0,#[],0,0,0⟩
theorem valid90 : Valid row90 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block90 : Blocks row90 := by unfold Blocks; decide +kernel
def row91 : Row := ⟨0x2004,0x0,0x2004,0x0,#[],1,0,0⟩
theorem valid91 : Valid row91 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block91 : Blocks row91 := by unfold Blocks; decide +kernel
def row92 : Row := ⟨0x2004,0x0,0x2004,0x0,#[],2,0,0⟩
theorem valid92 : Valid row92 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block92 : Blocks row92 := by unfold Blocks; decide +kernel
def row93 : Row := ⟨0x2014,0x2000000,0x2000,0x2000000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f4e400],0,3,0⟩
theorem valid93 : Valid row93 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block93 : Blocks row93 := by unfold Blocks; decide +kernel
def row94 : Row := ⟨0x2014,0x2000000,0x2000,0x2000000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f4e400],1,3,0⟩
theorem valid94 : Valid row94 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block94 : Blocks row94 := by unfold Blocks; decide +kernel
def row95 : Row := ⟨0x2014,0x2000000,0x2000,0x2000000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f4e400],2,3,0⟩
theorem valid95 : Valid row95 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block95 : Blocks row95 := by unfold Blocks; decide +kernel
def row96 : Row := ⟨0x2034,0x3400000,0x2000,0x3400000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x2fa6800,0x1f4e400],0,6,3⟩
theorem valid96 : Valid row96 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block96 : Blocks row96 := by unfold Blocks; decide +kernel
def row97 : Row := ⟨0x2034,0x1400000,0x2000,0x1400000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x2fa6800],1,5,1⟩
theorem valid97 : Valid row97 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨5,by decide +kernel,by decide +kernel⟩
theorem block97 : Blocks row97 := by unfold Blocks; decide +kernel
def row98 : Row := ⟨0x2034,0x1400000,0x2000,0x1400000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x2fa6800],2,5,1⟩
theorem valid98 : Valid row98 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨5,by decide +kernel,by decide +kernel⟩
theorem block98 : Blocks row98 := by unfold Blocks; decide +kernel
def row99 : Row := ⟨0x2074,0x3f00000,0x2000,0x3f00000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x3be8001,0x37d3000,0x2fa6800,0x1f4e400],0,10,8⟩
theorem valid99 : Valid row99 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block99 : Blocks row99 := by unfold Blocks; decide +kernel
def row100 : Row := ⟨0x2074,0x3f00000,0x2000,0x3f00000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x3be8001,0x37d3000,0x2fa6800,0x1f4e400],1,10,6⟩
theorem valid100 : Valid row100 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block100 : Blocks row100 := by unfold Blocks; decide +kernel
def row101 : Row := ⟨0x2074,0xb00000,0x2000,0xb00000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x0,0x37d3000],2,7,2⟩
theorem valid101 : Valid row101 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨6,by decide +kernel,by decide +kernel⟩
theorem block101 : Blocks row101 := by unfold Blocks; decide +kernel
def row102 : Row := ⟨0x20b0,0x400000,0x2000,0x400000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],0,4,0⟩
theorem valid102 : Valid row102 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block102 : Blocks row102 := by unfold Blocks; decide +kernel
def row103 : Row := ⟨0x20b0,0x400000,0x2000,0x400000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],1,4,0⟩
theorem valid103 : Valid row103 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block103 : Blocks row103 := by unfold Blocks; decide +kernel
def row104 : Row := ⟨0x20b0,0x400000,0x2000,0x400000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],2,4,0⟩
theorem valid104 : Valid row104 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block104 : Blocks row104 := by unfold Blocks; decide +kernel
def row105 : Row := ⟨0x20b4,0x3500000,0x2000,0x3500000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x3be8001,0x0,0x2fa6800,0x1f4e400],0,8,5⟩
theorem valid105 : Valid row105 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block105 : Blocks row105 := by unfold Blocks; decide +kernel
def row106 : Row := ⟨0x20b4,0x500000,0x2000,0x500000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x3be8001],1,6,1⟩
theorem valid106 : Valid row106 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨7,by decide +kernel,by decide +kernel⟩
theorem block106 : Blocks row106 := by unfold Blocks; decide +kernel
def row107 : Row := ⟨0x20b4,0x500000,0x2000,0x500000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x3be8001],2,6,1⟩
theorem valid107 : Valid row107 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨7,by decide +kernel,by decide +kernel⟩
theorem block107 : Blocks row107 := by unfold Blocks; decide +kernel
def row108 : Row := ⟨0x20f4,0x3f00000,0x2000,0x3f00000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x3be8001,0x37d3000,0x2fa6800,0x1f4e400],0,11,9⟩
theorem valid108 : Valid row108 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block108 : Blocks row108 := by unfold Blocks; decide +kernel
def row109 : Row := ⟨0x20f4,0x3f00000,0x2000,0x3f00000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x3be8001,0x37d3000,0x2fa6800,0x1f4e400],1,11,7⟩
theorem valid109 : Valid row109 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block109 : Blocks row109 := by unfold Blocks; decide +kernel
def row110 : Row := ⟨0x20f4,0x500000,0x2000,0x500000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x0,0x3be8001],2,7,1⟩
theorem valid110 : Valid row110 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨7,by decide +kernel,by decide +kernel⟩
theorem block110 : Blocks row110 := by unfold Blocks; decide +kernel
def row111 : Row := ⟨0x2174,0xb44000,0x2000,0xb44000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x2fa6800,0x0,0x3a76080,0x1df4002,0x0,0x277c008],0,10,6⟩
theorem valid111 : Valid row111 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block111 : Blocks row111 := by unfold Blocks; decide +kernel
def row112 : Row := ⟨0x2174,0x244000,0x2000,0x244000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x1df4002],1,8,2⟩
theorem valid112 : Valid row112 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨8,by decide +kernel,by decide +kernel⟩
theorem block112 : Blocks row112 := by unfold Blocks; decide +kernel
def row113 : Row := ⟨0x2174,0x244000,0x2000,0x244000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x3e9c200,0x0,0x0,0x1df4002],2,8,2⟩
theorem valid113 : Valid row113 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨8,by decide +kernel,by decide +kernel⟩
theorem block113 : Blocks row113 := by unfold Blocks; decide +kernel
def row114 : Row := ⟨0x21f4,0x1f80000,0x2000,0x1f80000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f4e400,0x3e9c200,0x1df4002,0x3be8001,0x37d3000,0x2fa6800],0,12,9⟩
theorem valid114 : Valid row114 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block114 : Blocks row114 := by unfold Blocks; decide +kernel
def row115 : Row := ⟨0x21f4,0x1f80000,0x2000,0x1f80000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f4e400,0x3e9c200,0x1df4002,0x3be8001,0x37d3000,0x2fa6800],1,12,7⟩
theorem valid115 : Valid row115 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block115 : Blocks row115 := by unfold Blocks; decide +kernel
def row116 : Row := ⟨0x21f4,0x2c4000,0x2000,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x3e9c200,0x277c008,0x0,0x1df4002],2,10,3⟩
theorem valid116 : Valid row116 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨8,by decide +kernel,by decide +kernel⟩
theorem block116 : Blocks row116 := by unfold Blocks; decide +kernel
def row117 : Row := ⟨0x2574,0x394000,0x2010,0x394000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x2fa6800,0x0,0x0,0x277c008,0x3e9c200,0x1df4002],0,10,6⟩
theorem valid117 : Valid row117 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block117 : Blocks row117 := by unfold Blocks; decide +kernel
def row118 : Row := ⟨0x2574,0x2c4000,0x2000,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x3e9c200,0x3a76080,0x0,0x1df4002],1,10,3⟩
theorem valid118 : Valid row118 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨8,by decide +kernel,by decide +kernel⟩
theorem block118 : Blocks row118 := by unfold Blocks; decide +kernel
def row119 : Row := ⟨0x2574,0x2c4000,0x2000,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x3e9c200,0x3a76080,0x0,0x1df4002],2,10,3⟩
theorem valid119 : Valid row119 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨8,by decide +kernel,by decide +kernel⟩
theorem block119 : Blocks row119 := by unfold Blocks; decide +kernel
def row120 : Row := ⟨0x25f4,0x794000,0x2000,0x394000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x2fa6800,0x0,0x0,0x277c008,0x3e9c200,0x1df4002],0,12,9⟩
theorem valid120 : Valid row120 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block120 : Blocks row120 := by unfold Blocks; decide +kernel
def row121 : Row := ⟨0x25f4,0x794000,0x2000,0x394000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x2fa6800,0x0,0x0,0x277c008,0x3e9c200,0x1df4002],1,12,7⟩
theorem valid121 : Valid row121 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block121 : Blocks row121 := by unfold Blocks; decide +kernel
def row122 : Row := ⟨0x25f4,0x2c4000,0x2000,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x3e9c200,0x277c008,0x0,0x1df4002],2,11,3⟩
theorem valid122 : Valid row122 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨8,by decide +kernel,by decide +kernel⟩
theorem block122 : Blocks row122 := by unfold Blocks; decide +kernel
def row123 : Row := ⟨0x2df4,0x3f0000,0x2000,0x2b0000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x37d3000,0x0,0x277c008,0x0,0x1df4002],0,12,9⟩
theorem valid123 : Valid row123 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block123 : Blocks row123 := by unfold Blocks; decide +kernel
def row124 : Row := ⟨0x2df4,0x2c4000,0x2000,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x3e9c200,0x277c008,0x0,0x1df4002],1,12,3⟩
theorem valid124 : Valid row124 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨8,by decide +kernel,by decide +kernel⟩
theorem block124 : Blocks row124 := by unfold Blocks; decide +kernel
def row125 : Row := ⟨0x2df4,0x2c4000,0x2000,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x3e9c200,0x277c008,0x0,0x1df4002],2,12,3⟩
theorem valid125 : Valid row125 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨8,by decide +kernel,by decide +kernel⟩
theorem block125 : Blocks row125 := by unfold Blocks; decide +kernel
def row126 : Row := ⟨0x3df4,0x3ffc000,0x2000,0x0,#[],0,9,27⟩
theorem valid126 : Valid row126 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block126 : Blocks row126 := by unfold Blocks; decide +kernel
def row127 : Row := ⟨0x3df4,0x3ffc000,0x2000,0x0,#[],1,9,24⟩
theorem valid127 : Valid row127 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 3; decide +kernel
theorem block127 : Blocks row127 := by unfold Blocks; decide +kernel
def row128 : Row := ⟨0x3df4,0x2c4000,0x2000,0x2c4000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x0,0x0,0x0,0x3e9c200,0x277c008,0x0,0x1df4002],2,13,3⟩
theorem valid128 : Valid row128 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨8,by decide +kernel,by decide +kernel⟩
theorem block128 : Blocks row128 := by unfold Blocks; decide +kernel
def row129 : Row := ⟨0x6030,0x400001,0x0,0x400001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],0,6,0⟩
theorem valid129 : Valid row129 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block129 : Blocks row129 := by unfold Blocks; decide +kernel
def row130 : Row := ⟨0x6030,0x400001,0x0,0x400001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],1,6,0⟩
theorem valid130 : Valid row130 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block130 : Blocks row130 := by unfold Blocks; decide +kernel
def row131 : Row := ⟨0x6030,0x400001,0x0,0x400001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],2,6,0⟩
theorem valid131 : Valid row131 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block131 : Blocks row131 := by unfold Blocks; decide +kernel
def row132 : Row := ⟨0x6050,0x800001,0x0,0x800001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x33c1001],0,6,0⟩
theorem valid132 : Valid row132 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block132 : Blocks row132 := by unfold Blocks; decide +kernel
def row133 : Row := ⟨0x6050,0x800001,0x0,0x800001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x33c1001],1,6,0⟩
theorem valid133 : Valid row133 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block133 : Blocks row133 := by unfold Blocks; decide +kernel
def row134 : Row := ⟨0x6050,0x800001,0x0,0x800001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x33c1001],2,6,0⟩
theorem valid134 : Valid row134 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block134 : Blocks row134 := by unfold Blocks; decide +kernel
def row135 : Row := ⟨0x6070,0xa00001,0x0,0xa00001,#[0xe98204,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3928101,0x0,0x33c1001],0,8,1⟩
theorem valid135 : Valid row135 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨6,by decide +kernel,by decide +kernel⟩
theorem block135 : Blocks row135 := by unfold Blocks; decide +kernel
def row136 : Row := ⟨0x6070,0xa00001,0x0,0xa00001,#[0xe98204,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3928101,0x0,0x33c1001],1,8,1⟩
theorem valid136 : Valid row136 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨6,by decide +kernel,by decide +kernel⟩
theorem block136 : Blocks row136 := by unfold Blocks; decide +kernel
def row137 : Row := ⟨0x6070,0xa00001,0x0,0xa00001,#[0xe98204,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3928101,0x0,0x33c1001],2,8,1⟩
theorem valid137 : Valid row137 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨6,by decide +kernel,by decide +kernel⟩
theorem block137 : Blocks row137 := by unfold Blocks; decide +kernel
def row138 : Row := ⟨0x60b0,0x400001,0x0,0x400001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],0,7,0⟩
theorem valid138 : Valid row138 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block138 : Blocks row138 := by unfold Blocks; decide +kernel
def row139 : Row := ⟨0x60b0,0x400001,0x0,0x400001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],1,7,0⟩
theorem valid139 : Valid row139 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block139 : Blocks row139 := by unfold Blocks; decide +kernel
def row140 : Row := ⟨0x60b0,0x400001,0x0,0x400001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],2,7,0⟩
theorem valid140 : Valid row140 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block140 : Blocks row140 := by unfold Blocks; decide +kernel
def row141 : Row := ⟨0x60f0,0xf00000,0x6000,0xf00000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3e9c200,0x3d3a100,0x3be8001,0x37d3000],0,8,5⟩
theorem valid141 : Valid row141 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block141 : Blocks row141 := by unfold Blocks; decide +kernel
def row142 : Row := ⟨0x60f0,0x300001,0x10,0x300001,#[0x2751008,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a88201,0x3928101],1,8,1⟩
theorem valid142 : Valid row142 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨6,by decide +kernel,by decide +kernel⟩
theorem block142 : Blocks row142 := by unfold Blocks; decide +kernel
def row143 : Row := ⟨0x60f0,0x300001,0x10,0x300001,#[0x2751008,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a88201,0x3928101],2,8,1⟩
theorem valid143 : Valid row143 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨6,by decide +kernel,by decide +kernel⟩
theorem block143 : Blocks row143 := by unfold Blocks; decide +kernel
def row144 : Row := ⟨0x6470,0x2e30000,0x6000,0x2e30000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2fa6800,0x3e9c200,0x0,0x0,0x0,0x3d3a100,0x3a76080,0x277c008,0x0,0xefa004],0,10,8⟩
theorem valid144 : Valid row144 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block144 : Blocks row144 := by unfold Blocks; decide +kernel
def row145 : Row := ⟨0x6470,0x2e30000,0x6000,0x2e30000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2fa6800,0x3e9c200,0x0,0x0,0x0,0x3d3a100,0x3a76080,0x277c008,0x0,0xefa004],1,10,6⟩
theorem valid145 : Valid row145 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply cappedLoss _ _ 2; decide +kernel
theorem block145 : Blocks row145 := by unfold Blocks; decide +kernel
def row146 : Row := ⟨0x6470,0x220001,0x10,0x220001,#[0x67800c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a88201,0x0,0x0,0x0,0x3928101],2,8,1⟩
theorem valid146 : Valid row146 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨5,by decide +kernel,by decide +kernel⟩
theorem block146 : Blocks row146 := by unfold Blocks; decide +kernel
def row147 : Row := ⟨0x64f0,0x7a0000,0x6000,0x7a0000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x277c008,0xefa004,0x1df4002,0x3be8001],0,10,6⟩
theorem valid147 : Valid row147 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block147 : Blocks row147 := by unfold Blocks; decide +kernel
def row148 : Row := ⟨0x64f0,0x580000,0x6000,0x580000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x3e9c200,0x0,0x3be8001],1,8,2⟩
theorem valid148 : Valid row148 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨7,by decide +kernel,by decide +kernel⟩
theorem block148 : Blocks row148 := by unfold Blocks; decide +kernel
def row149 : Row := ⟨0x64f0,0x580000,0x6000,0x580000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100,0x3e9c200,0x0,0x3be8001],2,8,2⟩
theorem valid149 : Valid row149 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨7,by decide +kernel,by decide +kernel⟩
theorem block149 : Blocks row149 := by unfold Blocks; decide +kernel
def row150 : Row := ⟨0x6cf0,0x3b0000,0x6010,0x3b0000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001,0x37d3000,0x0,0x277c008,0xefa004,0x1df4002],0,10,6⟩
theorem valid150 : Valid row150 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block150 : Blocks row150 := by unfold Blocks; decide +kernel
def row151 : Row := ⟨0x6cf0,0x588000,0x6000,0x588000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x0,0x0,0x3d3a100,0x3e9c200,0x0,0x3be8001],1,10,3⟩
theorem valid151 : Valid row151 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨7,by decide +kernel,by decide +kernel⟩
theorem block151 : Blocks row151 := by unfold Blocks; decide +kernel
def row152 : Row := ⟨0x6cf0,0x588000,0x6000,0x588000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000,0x0,0x0,0x0,0x3d3a100,0x3e9c200,0x0,0x3be8001],2,10,3⟩
theorem valid152 : Valid row152 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨7,by decide +kernel,by decide +kernel⟩
theorem block152 : Blocks row152 := by unfold Blocks; decide +kernel
def row153 : Row := ⟨0xe070,0x201001,0x10,0x201001,#[0x3691200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a60081,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3101101],1,8,1⟩
theorem valid153 : Valid row153 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨14,by decide +kernel,by decide +kernel⟩
theorem block153 : Blocks row153 := by unfold Blocks; decide +kernel
def row154 : Row := ⟨0xe070,0x201001,0x10,0x201001,#[0x3691200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a60081,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3101101],2,8,1⟩
theorem valid154 : Valid row154 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨14,by decide +kernel,by decide +kernel⟩
theorem block154 : Blocks row154 := by unfold Blocks; decide +kernel
def row155 : Row := ⟨0xe470,0x2e30000,0xe000,0x2e30000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2fa6800,0x3e9c200,0x0,0x0,0x0,0x3d3a100,0x3a76080,0x277c008,0x0,0xefa004],0,10,8⟩
theorem valid155 : Valid row155 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inr; apply emptyAllowed; decide +kernel
theorem block155 : Blocks row155 := by unfold Blocks; decide +kernel
def row156 : Row := ⟨0xe470,0x411002,0x0,0x411002,#[0x0,0x3691200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1d30102,0x0,0x0,0x0,0x581802,0x0,0x0,0x0,0x0,0x0,0x1051082],1,11,1⟩
theorem valid156 : Valid row156 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨15,by decide +kernel,by decide +kernel⟩
theorem block156 : Blocks row156 := by unfold Blocks; decide +kernel
def row157 : Row := ⟨0xe470,0x411002,0x0,0x411002,#[0x0,0x3691200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1d30102,0x0,0x0,0x0,0x581802,0x0,0x0,0x0,0x0,0x0,0x1051082],2,11,1⟩
theorem valid157 : Valid row157 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨15,by decide +kernel,by decide +kernel⟩
theorem block157 : Blocks row157 := by unfold Blocks; decide +kernel
def row158 : Row := ⟨0x160b0,0x400001,0x0,0x400001,#[0x3481240,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],0,8,0⟩
theorem valid158 : Valid row158 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block158 : Blocks row158 := by unfold Blocks; decide +kernel
def row159 : Row := ⟨0x160b0,0x400001,0x0,0x400001,#[0x3481240,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],1,8,0⟩
theorem valid159 : Valid row159 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block159 : Blocks row159 := by unfold Blocks; decide +kernel
def row160 : Row := ⟨0x160b0,0x400001,0x0,0x400001,#[0x3481240,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],2,8,0⟩
theorem valid160 : Valid row160 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
theorem block160 : Blocks row160 := by unfold Blocks; decide +kernel
def row161 : Row := ⟨0xe070,0x3,0x70,0x3,#[0x1d30102,0x3a60081],0,5,1⟩
theorem valid161 : Valid row161 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨13,by decide +kernel,by decide +kernel⟩
def row162 : Row := ⟨0xe070,0x1001,0x70,0x1001,#[0x3691200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a60081],0,5,1⟩
theorem valid162 : Valid row162 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨14,by decide +kernel,by decide +kernel⟩
def row163 : Row := ⟨0xe070,0x1002,0x70,0x1002,#[0x0,0x3691200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1d30102],0,5,1⟩
theorem valid163 : Valid row163 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨15,by decide +kernel,by decide +kernel⟩
def row164 : Row := ⟨0xe070,0x1003,0x70,0x1003,#[0x15d1002,0x33c1001,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x19e0003],0,6,3⟩
theorem valid164 : Valid row164 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  apply Or.inr; apply Or.inl; apply emptyAllowed; decide +kernel
def row165 : Row := ⟨0xe070,0x200000,0xe010,0x200000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3d3a100],0,3,0⟩
theorem valid165 : Valid row165 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
def row166 : Row := ⟨0xe070,0x200002,0x4010,0x200002,#[0x0,0x3a60081,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1df4002],0,6,0⟩
theorem valid166 : Valid row166 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
def row167 : Row := ⟨0xe070,0x201001,0x10,0x201001,#[0x3691200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a60081,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3101101],0,8,1⟩
theorem valid167 : Valid row167 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨14,by decide +kernel,by decide +kernel⟩
def row168 : Row := ⟨0xe070,0x400000,0xe040,0x400000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],0,3,0⟩
theorem valid168 : Valid row168 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
def row169 : Row := ⟨0xe070,0x400001,0x8040,0x400001,#[0x3c18300,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3be8001],0,6,0⟩
theorem valid169 : Valid row169 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
def row170 : Row := ⟨0xe070,0x601000,0x2000,0x601000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xea2804,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3513100,0x33c1001],0,8,1⟩
theorem valid170 : Valid row170 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨5,by decide +kernel,by decide +kernel⟩
def row171 : Row := ⟨0xe070,0x800000,0xe020,0x800000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000],0,3,0⟩
theorem valid171 : Valid row171 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
def row172 : Row := ⟨0xe070,0x801000,0x2020,0x801000,#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3a60081,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37d3000],0,6,0⟩
theorem valid172 : Valid row172 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact noFee _
def row173 : Row := ⟨0xe070,0xa00001,0x8000,0xa00001,#[0xe98204,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3928101,0x0,0x33c1001],0,8,1⟩
theorem valid173 : Valid row173 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨6,by decide +kernel,by decide +kernel⟩
def row174 : Row := ⟨0xe070,0xc00002,0x4000,0xc00002,#[0x0,0x2e84a00,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x19e0003,0x15d1002],0,8,1⟩
theorem valid174 : Valid row174 := by
  refine ⟨fastData _ (by decide +kernel),by decide +kernel,?_⟩
  exact Or.inl ⟨4,by decide +kernel,by decide +kernel⟩
end CellTable18948
namespace Grant18948.Budget
open Geometry17245 CellTable18948
open PEqualNP.Outside.L_meta_18948
def hits {α : Type} (R : Finset α) (W : α→Finset V) (T : Finset V) :=
  (R.filter (fun u=>(W u∩T).Nonempty)).card

lemma triple {α : Type} [DecidableEq α] (R : Finset α) (h : R.card=3) :
    ∃ a b c : α,a≠b ∧ a≠c ∧ b≠c ∧ R={a,b,c} := by
  obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0<R.card by omega)
  have hc : (R.erase a).card=2 := by rw [Finset.card_erase_of_mem ha,h]
  obtain ⟨b,c,hbc,he⟩:=Finset.card_eq_two.mp hc
  have nm : a∉({b,c} : Finset α) := he ▸ Finset.notMem_erase a R
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at nm
  refine ⟨a,b,c,nm.1,nm.2,hbc,?_⟩
  rw [←he,Finset.insert_erase ha]

lemma hits_three {α : Type} [DecidableEq α] (W : α→Finset V) (T : Finset V) {a b c : α}
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    hits {a,b,c} W T=SixSupport.hit (W a∩T).card (W b∩T).card (W c∩T).card := by
  unfold hits
  rw [Finset.card_filter]
  have noA : a∉({b,c} : Finset α) := by simp [ab,ac]
  have noB : b∉({c} : Finset α) := by simp [bc]
  rw [Finset.sum_insert noA,Finset.sum_insert noB,Finset.sum_singleton]
  simp only [SixSupport.hit,Finset.card_pos,Nat.add_assoc]

structure System {α : Type} [DecidableEq α] (R : Finset α) (W : α→Finset V) (Z : Finset V) (k r : Nat) : Prop where
  size : R.card+51+r=k+Z.card
  prices : ∀ v : CellTable18948.Row, CellTable18948.Valid v → Z=I v → r=v.r →
    v.ex+v.m≤(T v).card+((T v)\Z).card+hits R W (T v) ∧
    ∀ u, v.ex+((W u∩T v).card-1)≤(T v).card+((T v)\Z).card+hits R W (T v)

variable {α : Type} [DecidableEq α] {R : Finset α} {W : α→Finset V} {Z : Finset V} {k r : Nat}

theorem standard (S : System R W Z k r) {v : Row}
    (valid : CellTable18948.Valid v) (bad : Blocks v) (hi : Z=I v) (zero : r=v.r) : 49≤k := by
  have lower:=(S.prices v valid hi zero).1
  have upper : hits R W (T v)≤R.card := Finset.card_filter_le _ _
  have eq:=S.size
  rw [hi] at lower eq
  rw [zero] at eq
  unfold Blocks at bad
  omega

theorem singleRow (S : System R W Z k r) {a b c : α} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (er : R={a,b,c}) (v : Row) (s : SixSupport.Row) (valid : CellTable18948.Valid v)
    (hi : Z=I v) (zero : r=v.r) (sites : T v=s.sites.toFinset)
    (n : (T v).card=s.sites.length) (n' : ((T v)\I v).card=s.sites.length)
    (ex : v.ex=s.ex) (del : s.delta+2*s.sites.length≤v.ex+v.m) :
    SixSupport.good s.sites.length s.delta s.ex (SixSupport.count (W a) s.sites)
      (SixSupport.count (W b) s.sites) (SixSupport.count (W c) s.sites) := by
  obtain ⟨p,q⟩:=S.prices v valid hi zero
  have qa:=q a
  have qb:=q b
  have qc:=q c
  rw [hi,n,n',er,hits_three W _ ab ac bc] at p qa qb qc
  unfold SixSupport.good SixSupport.count
  rw [←sites,←ex]
  exact ⟨by omega,by omega,by omega,by omega⟩
end Grant18948.Budget
namespace Grant18948.Budget
open Geometry17245 CellTable18948 PEqualNP.Outside.L_meta_18948
open PEqualNP.Outside.L_meta_971_aux
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem exception {α : Type} [DecidableEq α] {R : Finset α} {W : α→Finset V} {Z : Finset V} {k r : Nat}
    (S : System R W Z k r) (z : Z=members 0xe070) (zr : r=0) : 49≤k := by
  by_contra! less
  have size:=S.size
  rw [z,zr,show (members 0xe070).card=6 by decide +kernel] at size
  have price:=(S.prices row164 valid164 z zr).1
  have cap : hits R W (T row164)≤R.card := Finset.card_filter_le _ _
  rw [z,show row164.ex+row164.m=9 by decide +kernel,
    show (T row164).card+((T row164)\members 0xe070).card=6 by decide +kernel] at price
  obtain ⟨a,b,c,ab,ac,bc,er⟩:=triple R (by omega)
  apply SixSupport.impossible (W a) (W b) (W c)
  intro v hv
  simp only [SixSupport.tests,List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact singleRow S ab ac bc er row161 _ valid161 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row162 _ valid162 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row163 _ valid163 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row164 _ valid164 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row165 _ valid165 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row166 _ valid166 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row167 _ valid167 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row168 _ valid168 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row169 _ valid169 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row170 _ valid170 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row171 _ valid171 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row172 _ valid172 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row173 _ valid173 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact singleRow S ab ac bc er row174 _ valid174 z zr (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)

theorem representative (i : Orbit54.R54) (D : Dag) (h : StrictLive 26 D) (co : sem_Comp 26 G D)
    (hi : ineligSet 26 D=Orbit54.rep i) : 49≤D.length := by
  have ind : ∀u∈ineligSet 26 D,∀v∈ineligSet 26 D,¬G u v := by
    intro u hu v hv edge
    exact (sem_elig_cover Mixed17245.regular h co edge).elim (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).2
  obtain ⟨b,hb⟩:=sem_exists_pureBranch Mixed17245.regular h.1 co
  let W : Price18948.Unit→Finset V := fun j=>supp 26 D j.1
  have sys : System (residualUnits 26 D b) W (ineligSet 26 D) D.length (Bzero 26 D) := by
    refine ⟨Price18948.residual_size D h b hb,?_⟩
    intro v val zi zr
    obtain ⟨c,all⟩:=Price18948.physical D h co b hb zi zr.le val.1 val.2.1 val.2.2
    rw [zi]
    exact ⟨c,fun j=>all j.1⟩
  have core:=Mixed17245.core Mixed17245.regular h co ind
  by_cases large : 49≤D.length
  · exact large
  have configs : Bzero 26 D=0 ∨ Bzero 26 D=1 ∨ Bzero 26 D=2 := by omega
  fin_cases i
  · rcases configs with h0|h1|h2
    · exact standard sys valid0 block0 hi h0
    · exact standard sys valid1 block1 hi h1
    · exact standard sys valid2 block2 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid3 block3 hi h0
    · exact standard sys valid4 block4 hi h1
    · exact standard sys valid5 block5 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid6 block6 hi h0
    · exact standard sys valid7 block7 hi h1
    · exact standard sys valid8 block8 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid9 block9 hi h0
    · exact standard sys valid10 block10 hi h1
    · exact standard sys valid11 block11 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid12 block12 hi h0
    · exact standard sys valid13 block13 hi h1
    · exact standard sys valid14 block14 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid15 block15 hi h0
    · exact standard sys valid16 block16 hi h1
    · exact standard sys valid17 block17 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid18 block18 hi h0
    · exact standard sys valid19 block19 hi h1
    · exact standard sys valid20 block20 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid21 block21 hi h0
    · exact standard sys valid22 block22 hi h1
    · exact standard sys valid23 block23 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid24 block24 hi h0
    · exact standard sys valid25 block25 hi h1
    · exact standard sys valid26 block26 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid27 block27 hi h0
    · exact standard sys valid28 block28 hi h1
    · exact standard sys valid29 block29 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid30 block30 hi h0
    · exact standard sys valid31 block31 hi h1
    · exact standard sys valid32 block32 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid33 block33 hi h0
    · exact standard sys valid34 block34 hi h1
    · exact standard sys valid35 block35 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid36 block36 hi h0
    · exact standard sys valid37 block37 hi h1
    · exact standard sys valid38 block38 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid39 block39 hi h0
    · exact standard sys valid40 block40 hi h1
    · exact standard sys valid41 block41 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid42 block42 hi h0
    · exact standard sys valid43 block43 hi h1
    · exact standard sys valid44 block44 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid45 block45 hi h0
    · exact standard sys valid46 block46 hi h1
    · exact standard sys valid47 block47 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid48 block48 hi h0
    · exact standard sys valid49 block49 hi h1
    · exact standard sys valid50 block50 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid51 block51 hi h0
    · exact standard sys valid52 block52 hi h1
    · exact standard sys valid53 block53 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid54 block54 hi h0
    · exact standard sys valid55 block55 hi h1
    · exact standard sys valid56 block56 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid57 block57 hi h0
    · exact standard sys valid58 block58 hi h1
    · exact standard sys valid59 block59 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid60 block60 hi h0
    · exact standard sys valid61 block61 hi h1
    · exact standard sys valid62 block62 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid63 block63 hi h0
    · exact standard sys valid64 block64 hi h1
    · exact standard sys valid65 block65 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid66 block66 hi h0
    · exact standard sys valid67 block67 hi h1
    · exact standard sys valid68 block68 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid69 block69 hi h0
    · exact standard sys valid70 block70 hi h1
    · exact standard sys valid71 block71 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid72 block72 hi h0
    · exact standard sys valid73 block73 hi h1
    · exact standard sys valid74 block74 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid75 block75 hi h0
    · exact standard sys valid76 block76 hi h1
    · exact standard sys valid77 block77 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid78 block78 hi h0
    · exact standard sys valid79 block79 hi h1
    · exact standard sys valid80 block80 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid81 block81 hi h0
    · exact standard sys valid82 block82 hi h1
    · exact standard sys valid83 block83 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid84 block84 hi h0
    · exact standard sys valid85 block85 hi h1
    · exact standard sys valid86 block86 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid87 block87 hi h0
    · exact standard sys valid88 block88 hi h1
    · exact standard sys valid89 block89 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid90 block90 hi h0
    · exact standard sys valid91 block91 hi h1
    · exact standard sys valid92 block92 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid93 block93 hi h0
    · exact standard sys valid94 block94 hi h1
    · exact standard sys valid95 block95 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid96 block96 hi h0
    · exact standard sys valid97 block97 hi h1
    · exact standard sys valid98 block98 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid99 block99 hi h0
    · exact standard sys valid100 block100 hi h1
    · exact standard sys valid101 block101 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid102 block102 hi h0
    · exact standard sys valid103 block103 hi h1
    · exact standard sys valid104 block104 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid105 block105 hi h0
    · exact standard sys valid106 block106 hi h1
    · exact standard sys valid107 block107 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid108 block108 hi h0
    · exact standard sys valid109 block109 hi h1
    · exact standard sys valid110 block110 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid111 block111 hi h0
    · exact standard sys valid112 block112 hi h1
    · exact standard sys valid113 block113 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid114 block114 hi h0
    · exact standard sys valid115 block115 hi h1
    · exact standard sys valid116 block116 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid117 block117 hi h0
    · exact standard sys valid118 block118 hi h1
    · exact standard sys valid119 block119 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid120 block120 hi h0
    · exact standard sys valid121 block121 hi h1
    · exact standard sys valid122 block122 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid123 block123 hi h0
    · exact standard sys valid124 block124 hi h1
    · exact standard sys valid125 block125 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid126 block126 hi h0
    · exact standard sys valid127 block127 hi h1
    · exact standard sys valid128 block128 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid129 block129 hi h0
    · exact standard sys valid130 block130 hi h1
    · exact standard sys valid131 block131 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid132 block132 hi h0
    · exact standard sys valid133 block133 hi h1
    · exact standard sys valid134 block134 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid135 block135 hi h0
    · exact standard sys valid136 block136 hi h1
    · exact standard sys valid137 block137 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid138 block138 hi h0
    · exact standard sys valid139 block139 hi h1
    · exact standard sys valid140 block140 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid141 block141 hi h0
    · exact standard sys valid142 block142 hi h1
    · exact standard sys valid143 block143 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid144 block144 hi h0
    · exact standard sys valid145 block145 hi h1
    · exact standard sys valid146 block146 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid147 block147 hi h0
    · exact standard sys valid148 block148 hi h1
    · exact standard sys valid149 block149 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid150 block150 hi h0
    · exact standard sys valid151 block151 hi h1
    · exact standard sys valid152 block152 hi h2
  · rcases configs with h0|h1|h2
    · exact exception sys hi h0
    · exact standard sys valid153 block153 hi h1
    · exact standard sys valid154 block154 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid155 block155 hi h0
    · exact standard sys valid156 block156 hi h1
    · exact standard sys valid157 block157 hi h2
  · rcases configs with h0|h1|h2
    · exact standard sys valid158 block158 hi h0
    · exact standard sys valid159 block159 hi h1
    · exact standard sys valid160 block160 hi h2

theorem floor {D : Dag} (h : StrictLive 26 D) (co : sem_Comp 26 G D)
    (ind : ∀ u∈ineligSet 26 D,∀v∈ineligSet 26 D,¬G u v) : 49≤D.length := by
  exact Orbit54.transfer (P:=fun E=>49≤E.length) (fun e _ E _ he=>by simpa only [relabel_length] using he)
    representative h co ind
end Grant18948.Budget
namespace Grant18948.Budget
open Geometry17245 PEqualNP.Outside.L_meta_971_aux PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem lower49 (hG : sem_Gr G)
    (C : Circuit) (hm : Monotone2 C) (correct : ∀ x : V → Bool,
      C.eval (List.ofFn x)=true ↔ sem_Edge G x) : 49≤C.size := by
  classical
  have single (i : V) : ¬ sem_Edge G (fun k => decide (k=i)) := by
    rintro ⟨u,v,edge,hu,hv⟩
    have eu : u=i := of_decide_eq_true hu
    have ev : v=i := of_decide_eq_true hv
    subst u
    subst v
    exact hG.2.1 i edge
  have extra (i : V) : ∃ j, G i j ∧ j≠i := hG.2.2.2 i i
  have hit {i j : V} (edge : G i j) :
      sem_Edge G (fun v => decide (v=i ∨ v=j)) := ⟨i,j,edge,by simp,by simp⟩
  obtain ⟨D,ld,lim,simulation⟩ := normalize_strictLive (n:=26) C hm
    (by
      intro b
      cases b
      · obtain ⟨v,edge,-⟩ := extra 0
        exact ⟨_,by rw [Ne,Bool.not_eq_false]; exact (correct _).mpr (hit edge)⟩
      · exact ⟨fun _ => false,fun e => by
          obtain ⟨u,v,_,h,_⟩ := (correct _).mp e
          contradiction⟩)
    (by
      intro i
      refine ⟨fun k => decide (k=i),fun h => single i ((correct _).mp ?_)⟩
      rw [h]
      simp)
    (by
      intro i
      obtain ⟨j,edge,diff⟩ := extra i
      refine ⟨fun k => decide (k=j),fun k => decide (k=i ∨ k=j),?_,?_⟩
      · intro k hk
        simp [hk]
      · intro same
        apply single j
        exact (correct _).mp (same.trans ((correct _).mpr (hit edge))))
  have sem : sem_Comp 26 G D := fun x => by rw [simulation x]; exact correct x
  have ind : ∀i∈ineligSet 26 D,∀j∈ineligSet 26 D,¬G i j := by
    intro i hi j hj ed
    exact (sem_elig_cover hG ld sem ed).elim (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).2
  have enriched := floor ld sem ind
  omega


end Grant18948.Budget
namespace Grant18948
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_971_aux
/-- Every gate after the selected wire can be removed before charging its 49-gate lower bound. -/
theorem prefix49 (C : Circuit) (w : Nat) (hm : Monotone2 C) (hw : 26≤w) (inRange : w<26+C.size)
    (compute : ∀ f : Fin 26 → Bool,(C.wires (List.ofFn f)).getD w false=true ↔
      ∃ p l : Fin 13,Promise17245.Inc p l ∧ f (Fin.castAdd 13 p)=true ∧ f (Fin.natAdd 13 l)=true) :
    74≤w ∧ 49≤C.size := by
  let n:=w+1-26
  let pre : Circuit := ⟨C.gates.take n,w⟩
  have mono : Monotone2 pre := fun g hg=>hm g (List.mem_of_mem_take hg)
  have small : n≤C.gates.length := by change w<26+C.gates.length at inRange; dsimp [n]; omega
  have correct (x : Fin 26 → Bool) : pre.eval (List.ofFn x)=true ↔ sem_Edge Geometry17245.G x := by
    change (PlaneOrdered.wf (C.gates.take n) (List.ofFn x)).getD w false=true ↔ _
    have eq : (PlaneOrdered.wf C.gates (List.ofFn x)).getD w false = (PlaneOrdered.wf (C.gates.take n) (List.ofFn x)).getD w false := by
      conv_lhs => rw [←List.take_append_drop n C.gates]
      apply PlaneOrdered.wf_prefix
      rw [List.length_ofFn,List.length_take,Nat.min_eq_left small]
      dsimp [n];omega
    rw [←eq]; change (C.wires (List.ofFn x)).getD w false=true ↔ _
    rw [compute]
    constructor
    · rintro ⟨p,l,pl,hp,hl⟩
      exact ⟨Fin.castAdd 13 p,Fin.natAdd 13 l,Physical17245.flags p l pl,hp,hl⟩
    · rintro ⟨a,b,ab,ha,hb⟩
      obtain ⟨p,l,pl,orient⟩:=Physical17245.endpoints a b ab
      rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨p,l,pl,ha,hb⟩
      · exact ⟨p,l,pl,hb,ha⟩
  have lower:=Budget.lower49 Mixed17245.regular pre mono correct
  change 49≤(C.gates.take n).length at lower
  rw [List.length_take,Nat.min_eq_left small] at lower
  change 74≤w ∧ 49≤C.gates.length
  dsimp [n] at lower
  omega
end Grant18948
namespace Plane
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev V := Fin 13
abbrev Board := Finset V × Finset V
def Inc (p l : V) := (p.val+l.val)%13 ∈ ([0,1,3,9] : List Nat)
def independent (z : Board) := ∀ p ∈ z.1, ∀ l ∈ z.2, ¬Inc p l
def hit (z : Board) := ∃ p ∈ z.1, ∃ l ∈ z.2, Inc p l
def vec (z : Board) (i : Fin 26) : Bool :=
  if i.val<13 then decide (Fin.ofNat 13 i.val ∈ z.1) else decide (Fin.ofNat 13 i.val ∈ z.2)
def tap (C : Circuit) (i : Nat) (z : Board) := (C.wires (List.ofFn (vec z))).getD i false
theorem isInd {z : Board} : independent z ↔ ¬hit z := by
  constructor
  · rintro h ⟨p,hp,l,hl,ed⟩
    exact h p hp l hl ed
  · intro h p hp l hl ed
    exact h ⟨p,hp,l,hl,ed⟩
theorem tapMono {C : Circuit} (hc : Monotone2 C) (i : Nat) {z w : Board} (h : z ≤ w) :
    tap C i z=true → tap C i w=true := by
  apply PlaneOrdered.cmono (⟨C.gates,i⟩ : Circuit) hc 26
  intro j
  by_cases hj : j.val<13
  · simp only [vec,hj,if_true,Bool.le_iff_imp,decide_eq_true_eq]
    exact fun hx => h.1 hx
  · simp only [vec,hj,if_false,Bool.le_iff_imp,decide_eq_true_eq]
    exact fun hx => h.2 hx
def positives (C : Circuit) (i j : Nat) := ∀ p l : V, Inc p l →
  tap C i ({p},{l})=true ∧ tap C j ({p},{l})=true
def negatives (C : Circuit) (i j : Nat) := ∀ z, Maximal independent z →
  tap C i z=false ∨ tap C j z=false
def exactPair (C : Circuit) (i j : Nat) := ∀ z, (tap C i z=true ∧ tap C j z=true) ↔ hit z
def dirty (C : Circuit) (i : Nat) := ∃ z, independent z ∧ tap C i z=true
def splitAt (C : Circuit) (i j : Nat) := ∃ z, Maximal independent z ∧ tap C i z=true ∧ tap C j z=false
theorem pair_exact {C : Circuit} {i j} (hc : Monotone2 C) :
    (positives C i j ∧ negatives C i j) ↔ exactPair C i j := by
  constructor
  · rintro ⟨hp,hn⟩ z
    constructor
    · rintro ⟨hi,hj⟩
      by_contra he
      obtain ⟨w,hw,hm⟩ := Finite.exists_le_maximal (p:=independent) (isInd.mpr he)
      have a := tapMono hc i hw hi
      have b := tapMono hc j hw hj
      rcases hn w hm with h | h <;> simp_all
    · rintro ⟨p,hp',l,hl',e⟩
      have hz : (({p},{l}) : Board) ≤ z := ⟨Finset.singleton_subset_iff.mpr hp', Finset.singleton_subset_iff.mpr hl'⟩
      exact ⟨tapMono hc i hz (hp p l e).1,tapMono hc j hz (hp p l e).2⟩
  · intro e
    constructor
    · intro p l h
      exact (e _).mpr ⟨p,by simp,l,by simp,h⟩
    · intro z hm
      cases a : tap C i z
      · exact Or.inl rfl
      · right
        cases b : tap C j z
        · rfl
        · exact (isInd.mp hm.1 ((e z).mp ⟨a,b⟩)).elim
theorem split_dirty {C : Circuit} {i j} (hc : Monotone2 C) (ex : exactPair C i j) :
    splitAt C i j ↔ dirty C i := by
  constructor
  · rintro ⟨z,hz,h,_⟩
    exact ⟨z,hz.1,h⟩
  · rintro ⟨z,hz,h⟩
    obtain ⟨w,hw,hm⟩ := Finite.exists_le_maximal (p:=independent) hz
    have a := tapMono hc i hw h
    refine ⟨w,hm,a,?_⟩
    cases b : tap C j w
    · rfl
    · exact (isInd.mp hm.1 ((ex w).mp ⟨a,b⟩)).elim
theorem upperFace {C : Circuit} {i j : Nat} (ex : exactPair C i j) (hc : Monotone2 C)
    {z : Board} (hz : Maximal independent z) (hi : tap C i z=true) {w : Board} (hw : z ≤ w) :
    tap C j w=true ↔ z ≠ w := by
  have ai := tapMono hc i hw hi
  constructor
  · intro aj heq
    subst w
    exact isInd.mp hz.1 ((ex z).mp ⟨hi,aj⟩)
  · intro h
    suffices how : hit w from ((ex w).mpr how).2
    by_contra hn
    exact h (le_antisymm hw (hz.2 (isInd.mpr hn) hw))
theorem tapInRange {C : Circuit} {i : Nat} {z : Board} (h : tap C i z=true) : i<26+C.size := by
  by_contra! he
  have le : (C.wires (List.ofFn (vec z))).length ≤ i := by
    change (PlaneOrdered.wf C.gates (List.ofFn (vec z))).length ≤ i
    rw [PlaneOrdered.wf_len,List.length_ofFn]
    exact he
  have bad := List.getD_eq_default (C.wires (List.ofFn (vec z))) false le
  unfold tap at h
  rw [bad] at h
  contradiction
end Plane
namespace Grant18948
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Plane
set_option maxHeartbeats 0
/-- The first literal premise of the checked R-18948-2 reduction. -/
theorem evaluates : have x1 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 x2 : Fin (13 : ℕ)) =>
        (↑x1 + ↑x2) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)];
      have x2 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ)) → Prop := fun (x2 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ))) =>
        Maximal (fun (x3 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ))) => ∀ x4 ∈ x3.1, ∀ x6 ∈ x3.2, ¬x1 x4 x6) x2;
      have x3 : PEqualNP.CircuitLowerBounds.Circuit → Finset (Fin (13 : ℕ)) → Finset (Fin (13 : ℕ)) → ℕ → Bool :=
        fun (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 x5 : Finset (Fin (13 : ℕ))) (x6 : ℕ) =>
          (x3.wires (List.ofFn fun (x7 : Fin (26 : ℕ)) =>
            if ↑x7 < (13 : ℕ) then Decidable.decide (Fin.ofNat (13 : ℕ) ↑x7 ∈ x4)
            else Decidable.decide (Fin.ofNat (13 : ℕ) ↑x7 ∈ x5))).getD x6 Bool.false;
      ∀ (x4 : PEqualNP.CircuitLowerBounds.Circuit) (x5 : ℕ),
        PEqualNP.MetaComplexity.Monotone2 x4 →
        (26 : ℕ) ≤ x5 →
        (∀ (x8 x9 : Fin (13 : ℕ)), x1 x8 x9 → x3 x4 {x8} {x9} x5 = Bool.true) →
        (∀ (x9 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ))), x2 x9 → x3 x4 x9.1 x9.2 x5 = Bool.false) →
        x5 < (26 : ℕ) + x4.size ∧
        ∀ (f : Fin (26 : ℕ) → Bool),
          (x4.wires (List.ofFn f)).getD x5 Bool.false = Bool.true ↔
            ∃ (p l : Fin (13 : ℕ)), x1 p l ∧ f (Fin.castAdd (13 : ℕ) p) = Bool.true ∧ f (Fin.natAdd (13 : ℕ) l) = Bool.true := by
  intro inc independent' read C w hm hw pos neg
  have p : Plane.positives C w w := fun a b h=>⟨pos a b h,pos a b h⟩
  have n : Plane.negatives C w w := fun z hz=>Or.inl (neg z hz)
  have full := (Plane.pair_exact (i:=w) (j:=w) hm).mp ⟨p,n⟩
  refine ⟨Plane.tapInRange (C:=C) (i:=w) (z:=({0},{0})) (pos 0 0 (by decide)),?_⟩
  intro x
  let P := Promise17245.pts x
  let L := Promise17245.lns x
  have h:=full (P,L)
  change (((C.wires (List.ofFn (Promise17245.vec P L))).getD w false=true) ∧
          ((C.wires (List.ofFn (Promise17245.vec P L))).getD w false=true)) ↔ _ at h
  rw [show Promise17245.vec P L=x from Promise17245.rebuild x,and_self] at h
  simp only [Plane.hit,P,L,Promise17245.pts,Promise17245.lns,Finset.mem_filter,Finset.mem_univ,true_and] at h
  refine h.trans ⟨?_,?_⟩
  · rintro ⟨a,ha,b,hb,ab⟩
    exact ⟨a,b,ab,ha,hb⟩
  · rintro ⟨a,b,ab,ha,hb⟩
    exact ⟨a,ha,b,hb,ab⟩
end Grant18948

set_option maxHeartbeats 0 in
theorem Grant18948.posted49 :
    (have x1 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 x2 : Fin (13 : ℕ)) => (↑x1 + ↑x2) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]; have x2 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ)) → Prop := fun (x2 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ))) => Maximal (fun (x3 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ))) => ∀ x4 ∈ x3.1, ∀ x6 ∈ x3.2, ¬x1 x4 x6) x2; have x3 : PEqualNP.CircuitLowerBounds.Circuit → Finset (Fin (13 : ℕ)) → Finset (Fin (13 : ℕ)) → ℕ → Bool := fun (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 x5 : Finset (Fin (13 : ℕ))) (x6 : ℕ) => (x3.wires (List.ofFn fun (x7 : Fin (26 : ℕ)) => if ↑x7 < (13 : ℕ) then Decidable.decide (Fin.ofNat (13 : ℕ) ↑x7 ∈ x4) else Decidable.decide (Fin.ofNat (13 : ℕ) ↑x7 ∈ x5))).getD x6 Bool.false; ∀ (x4 : PEqualNP.CircuitLowerBounds.Circuit) (x5 : ℕ), PEqualNP.MetaComplexity.Monotone2 x4 → (26 : ℕ) ≤ x5 → (∀ (x8 x9 : Fin (13 : ℕ)), x1 x8 x9 → x3 x4 {x8} {x9} x5 = Bool.true) → (∀ (x9 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ))), x2 x9 → x3 x4 x9.1 x9.2 x5 = Bool.false) → (49 : ℕ) ≤ x4.size) := by
  intro x1 x2 x3 C w hm hw pos neg
  obtain ⟨inRange,compute⟩:=Grant18948.evaluates C w hm hw pos neg
  exact (Grant18948.prefix49 C w hm hw inRange compute).2
namespace Meet18862
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev W := Fin 26
def read (C : Circuit) (o : List Nat) (x : W → Bool) :=
  GateOp.and.eval (o.map fun k => (C.wires (List.ofFn x)).getD k false)
def finish (C : Circuit) (o : List Nat) : Circuit :=
  ⟨C.gates++[⟨GateOp.and,o⟩],26+C.size⟩
theorem finish_size (C : Circuit) (o : List Nat) : (finish C o).size=C.size+1 := by
  simp [finish,Circuit.size]
theorem finish_mono {C : Circuit} (hm : Monotone2 C) {o : List Nat} (small : o.length≤2) :
    Monotone2 (finish C o) := by
  intro g hg
  change g∈C.gates++[⟨GateOp.and,o⟩] at hg
  rcases List.mem_append.mp hg with old|new
  · exact hm g old
  · obtain rfl := List.mem_singleton.mp new
    exact ⟨Or.inl rfl,small⟩
theorem finish_eval (C : Circuit) (o : List Nat) (x : W → Bool) :
    (finish C o).eval (List.ofFn x)=read C o x := by
  let u := PlaneOrdered.wf C.gates (List.ofFn x)
  have sz : u.length=26+C.size := by simp [u,PlaneOrdered.wf_len,Circuit.size]
  change (PlaneOrdered.wf (C.gates++[⟨GateOp.and,o⟩]) (List.ofFn x)).getD (26+C.size) false=_
  unfold PlaneOrdered.wf
  rw [List.foldl_append]
  change (u++[GateOp.and.eval (o.map fun k => u.getD k false)]).getD (26+C.size) false=_
  rw [←sz,PlaneOrdered.getD_snoc_eq]
  rfl
end Meet18862
namespace Bank18862
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PlaneOrdered
abbrev Row (n : ℕ) := Fin n → Bool
abbrev Term (n : ℕ) := Set (Row n)
def base (n : ℕ) : Set (Term n) := {∅,Set.univ} ∪ Set.range (fun i : Fin n => {x : Row n | x i=true})
noncomputable def avail {n} (L : List (Term n)) : Set (Term n) := by
  classical
  exact base n ∪ ↑L.toFinset
def legal {n} (L : List (Term n)) := ∀ i T, L[i]? = some T →
    ∃ A ∈ avail (L.take i), ∃ B ∈ avail (L.take i), T=A∩B ∨ T=A∪B
def rd {n} (gs : List Gate) (i : ℕ) (x : Row n) := (wf gs (List.ofFn x)).getD i false
def wire {n} (gs : List Gate) (A : Term n) := ∃ i, i<n+gs.length ∧ ∀ x, x∈A ↔ rd gs i x=true
def repr {n} (gs : List Gate) (A : Term n) := A=∅ ∨ A=Set.univ ∨ wire gs A
def good (gs : List Gate) := Monotone2 (⟨gs,0⟩ : Circuit)
theorem raw {n} {A : Term n} (h : A∈base n) : repr [] A := by
  rcases h with h|⟨i,rfl⟩
  · rcases h with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨i.val,by simpa using i.isLt,?_⟩)
    intro x
    change x i=true ↔ (List.ofFn x).getD i.val false=true
    simp [List.getD_eq_getElem?_getD]
theorem extend {n} {gs : List Gate} {A : Term n} (h : repr gs A) (g : Gate) : repr (gs++[g]) A := by
  rcases h with h|h|⟨i,hi,ok⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨i,by simp; omega,?_⟩)
    intro x
    apply (ok x).trans
    rw [rd,rd,wf_prefix gs [g] _ _ (by simpa using hi)]
theorem synth {n} {gs : List Gate} {A B T : Term n} (m : good gs)
    (a : repr gs A) (b : repr gs B) (op : T=A∩B ∨ T=A∪B) :
    ∃ gs', good gs' ∧ gs'.length≤gs.length+1 ∧
      (∀ S : Term n, repr gs S → repr gs' S) ∧ repr gs' T := by
  have keep (h : repr gs T) : ∃ gs', good gs' ∧ gs'.length≤gs.length+1 ∧
      (∀ S : Term n, repr gs S → repr gs' S) ∧ repr gs' T :=
    ⟨gs,m,by omega,fun _ v => v,h⟩
  rcases a with rfl|rfl|⟨i,hi,ai⟩
  · rcases op with rfl|rfl
    · exact keep (by simp [repr])
    · exact keep (by simpa using b)
  · rcases op with rfl|rfl
    · exact keep (by simpa using b)
    · exact keep (by simp [repr])
  rcases b with rfl|rfl|⟨j,hj,bj⟩
  · rcases op with rfl|rfl
    · exact keep (by simp [repr])
    · exact keep (by simpa [repr] using (show repr gs A from Or.inr (Or.inr ⟨i,hi,ai⟩)))
  · rcases op with rfl|rfl
    · exact keep (by simpa [repr] using (show repr gs A from Or.inr (Or.inr ⟨i,hi,ai⟩)))
    · exact keep (by simp [repr])
  have add (op : GateOp) (ao : op=.and ∨ op=.or)
      (ev : ∀ x, x∈T ↔ op.eval [rd gs i x,rd gs j x]=true) :
      ∃ gs', good gs' ∧ gs'.length≤gs.length+1 ∧
        (∀ S : Term n, repr gs S → repr gs' S) ∧ repr gs' T := by
    let g : Gate := ⟨op,[i,j]⟩
    refine ⟨gs++[g],?_,by simp,fun _ h => extend h g,Or.inr (Or.inr ⟨n+gs.length,by simp,?_⟩)⟩
    · intro t ht
      change t∈gs++[g] at ht
      rcases List.mem_append.mp ht with old|new
      · exact m t old
      · obtain rfl := List.mem_singleton.mp new
        exact ⟨ao,by simp [g]⟩
    · intro x
      apply (ev x).trans
      unfold rd
      rw [wf_snoc]
      have len : (wf gs (List.ofFn x)).length=n+gs.length := by simp [wf_len]
      rw [←len,getD_snoc_eq]
      rfl
  rcases op with rfl|rfl
  · apply add .and (Or.inl rfl)
    intro x
    simp [GateOp.eval,ai x,bj x]
  · apply add .or (Or.inr rfl)
    intro x
    simp [GateOp.eval,ai x,bj x]
end Bank18862
namespace Bank18862
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem compile {n : Nat} (L : List (Term n)) (h : legal L) :
    ∃ gs, good gs ∧ gs.length ≤ L.length ∧ ∀ A∈avail L, repr gs A := by
  classical
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨[],?_,by simp,?_⟩
    · intro g hg
      cases hg
    · intro A hA
      exact raw (by simpa [avail] using hA)
  | append_singleton L T ih =>
    have pre : legal L := by
      intro i S atI
      have hi := (List.getElem?_eq_some_iff.mp atI).1
      have w := h i S ((List.getElem?_append_left hi).trans atI)
      rwa [List.take_append_of_le_length hi.le] at w
    obtain ⟨gs,mg,cg,all⟩ := ih pre
    obtain ⟨A,hA,B,hB,eq⟩ := h L.length T (by simp)
    rw [List.take_append_length] at hA hB
    obtain ⟨gs',mg',cost,preserve,new⟩ := synth mg (all A hA) (all B hB) eq
    refine ⟨gs',mg',by simp; omega,?_⟩
    intro S hS
    rcases hS with hbase|hL
    · exact preserve S (all S (Or.inl hbase))
    · have hm : S∈L++[T] := List.mem_toFinset.mp (Finset.mem_coe.mp hL)
      rcases List.mem_append.mp hm with old|last
      · exact preserve S (all S (Or.inr (by simpa using old)))
      · simpa only [List.mem_singleton.mp last] using new

def target : Term 26 := {x | ∃ p l : Fin 13, (p.val+l.val)%13 ∈ ([0,1,3,9] : List Nat) ∧
  x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true}

def tapAnd (gs : List Gate) (o : List Nat) (x : Row 26) :=
  GateOp.and.eval (o.map (fun i => rd gs i x))

theorem asPort {gs : List Gate} {A : Term 26} {x : Row 26} (r : repr gs A) (h : x∈A) :
    ∃ a : List Nat, a.length≤1 ∧ ∀ z, z∈A ↔ tapAnd gs a z=true := by
  rcases r with rfl|rfl|⟨i,hi,eq⟩
  · exact False.elim h
  · exact ⟨[],by decide,fun _ => by simp [tapAnd,GateOp.eval]⟩
  · exact ⟨[i],by simp,fun z => by simpa [tapAnd,GateOp.eval] using eq z⟩

theorem convert {L : List (Term 26)} (h : legal L) {A B} (ha : A∈avail L) (hb : B∈avail L)
    (eq : A∩B = target) :
    ∃ (gs : List Gate) (o : List Nat), good gs ∧ gs.length≤L.length ∧ o.length≤2 ∧
      ∀ x, tapAnd gs o x=true ↔ x∈target := by
  obtain ⟨gs,mg,cg,all⟩ := compile L h
  let z : Row 26 := fun _ => true
  have zz : z∈A∩B := by
    rw [eq]
    exact ⟨0,0,by decide,rfl,rfl⟩
  obtain ⟨a,la,aa⟩ := asPort (all _ ha) zz.1
  obtain ⟨b,lb,bb⟩ := asPort (all _ hb) zz.2
  refine ⟨gs,a++b,mg,cg,by simp; omega,?_⟩
  intro x
  rw [←eq]
  change tapAnd gs (a++b) x=true ↔ x∈A ∧ x∈B
  rw [aa x,bb x]
  simp [tapAnd,GateOp.eval]
end Bank18862
namespace Bank18862
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_971_aux
theorem exactHit (x : Row 26) : x∈target ↔ sem_Edge Geometry17245.G x := by
  constructor
  · rintro ⟨p,l,ed,hp,hl⟩
    exact ⟨_,_,Physical17245.flags p l ed,hp,hl⟩
  · rintro ⟨a,b,ed,ha,hb⟩
    obtain ⟨p,l,flag,h⟩ := Physical17245.endpoints a b ed
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨p,l,flag,ha,hb⟩
    · exact ⟨p,l,flag,hb,ha⟩
theorem port48 {gs : List Gate} {o : List Nat} (mg : good gs) (arity : o.length≤2)
    (hx : ∀x, tapAnd gs o x=true ↔ x∈target) : 48≤gs.length := by
  let C : Circuit := ⟨gs,0⟩
  have ok (x : Row 26) : (Meet18862.finish C o).eval (List.ofFn x)=true ↔ sem_Edge Geometry17245.G x := by
    rw [Meet18862.finish_eval]
    exact (hx x).trans (exactHit x)
  have low := Grant18948.Budget.lower49 Mixed17245.regular (Meet18862.finish C o)
    (Meet18862.finish_mono mg arity) ok
  rw [Meet18862.finish_size] at low
  change 49≤gs.length+1 at low
  omega
theorem floor48 {L : List (Term 26)} (h : legal L) {A B} (ha : A∈avail L) (hb : B∈avail L)
    (eq : A∩B=target) : 48≤L.length := by
  obtain ⟨gs,o,mg,cg,arity,ok⟩ := convert h ha hb eq
  exact (port48 mg arity ok).trans cg
end Bank18862



namespace Plane
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem anyShared48 {C : Circuit} {i j : Nat} (hc : Monotone2 C)
    (hp : positives C i j) (hn : negatives C i j) : 48 ≤ C.size := by
  apply Bank18862.port48 (gs:=C.gates) (o:=[i,j]) hc (by change 2≤2; exact Nat.le_refl 2)
  intro x
  let P := Promise17245.pts x
  let L := Promise17245.lns x
  have e := (pair_exact hc).mp ⟨hp,hn⟩ (P,L)
  have ht (k : Nat) : tap C k (P,L) = Bank18862.rd C.gates k x := by
    change (C.wires (List.ofFn (Promise17245.vec P L))).getD k false = _
    rw [Promise17245.rebuild x]
    rfl
  have E : (Bank18862.rd C.gates i x=true ∧ Bank18862.rd C.gates j x=true) ↔ hit (P,L) := by
    simpa only [ht] using e
  change ((Bank18862.rd C.gates i x && (Bank18862.rd C.gates j x && true))=true) ↔ _
  rw [Bool.and_true,Bool.and_eq_true,E]
  constructor
  · rintro ⟨p,hp,l,hl,ed⟩
    exact ⟨p,l,ed,(Finset.mem_filter.mp hp).2,(Finset.mem_filter.mp hl).2⟩
  · rintro ⟨p,l,ed,hp,hl⟩
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,ed⟩
end Plane

set_option maxHeartbeats 0 in
theorem Grant18950.partial48 : (have x1 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 x2 : Fin (13 : ℕ)) => (↑x1 + ↑x2) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]; have x2 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ)) → Prop := fun (x2 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ))) => Maximal (fun (x3 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ))) => ∀ x4 ∈ x3.1, ∀ x6 ∈ x3.2, ¬x1 x4 x6) x2; have x3 : PEqualNP.CircuitLowerBounds.Circuit → Finset (Fin (13 : ℕ)) → Finset (Fin (13 : ℕ)) → ℕ → Bool := fun (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 x5 : Finset (Fin (13 : ℕ))) (x6 : ℕ) => (x3.wires (List.ofFn fun (x7 : Fin (26 : ℕ)) => if ↑x7 < (13 : ℕ) then Decidable.decide (Fin.ofNat (13 : ℕ) ↑x7 ∈ x4) else Decidable.decide (Fin.ofNat (13 : ℕ) ↑x7 ∈ x5))).getD x6 Bool.false; ∀ (x4 : PEqualNP.CircuitLowerBounds.Circuit) (x5 x6 : ℕ), PEqualNP.MetaComplexity.Monotone2 x4 → (26 : ℕ) ≤ x5 → (26 : ℕ) ≤ x6 → (∀ (x10 x11 : Fin (13 : ℕ)), x1 x10 x11 → x3 x4 {x10} {x11} x5 = Bool.true ∧ x3 x4 {x10} {x11} x6 = Bool.true) → (∀ (x11 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ))), x2 x11 → x3 x4 x11.1 x11.2 x5 = Bool.false ∨ x3 x4 x11.1 x11.2 x6 = Bool.false) → (∃ (x12 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ))), x2 x12 ∧ x3 x4 x12.1 x12.2 x5 = Bool.true ∧ x3 x4 x12.1 x12.2 x6 = Bool.false) → (∃ (x13 : Finset (Fin (13 : ℕ)) × Finset (Fin (13 : ℕ))), x2 x13 ∧ x3 x4 x13.1 x13.2 x6 = Bool.true ∧ x3 x4 x13.1 x13.2 x5 = Bool.false) → (48 : ℕ) ≤ x4.size) := by
  intro inc maxBoard read C i j hm hi hj pos neg wi wj
  exact Plane.anyShared48 hm pos neg

namespace Plane
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
/-- Removing the suffix after the later output prices the shared prefix. -/
theorem laterAddress73 {C : Circuit} {i j : Nat} (hc : Monotone2 C)
    (hp : positives C i j) (hn : negatives C i j) : 73 ≤ max i j := by
  have inc : Inc 0 0 := by unfold Inc; decide
  obtain ⟨yi,yj⟩:=hp 0 0 inc
  have vi:=tapInRange yi
  have vj:=tapInRange yj
  let n:=max i j + 1 - 26
  let pre : Circuit := ⟨C.gates.take n,0⟩
  have mono : Monotone2 pre := fun g hg=>hc g (List.mem_of_mem_take hg)
  have small : n≤C.gates.length := by
    change i<26+C.gates.length at vi
    change j<26+C.gates.length at vj
    dsimp [n]; omega
  have eq (z : Board) (k) (bound : k≤max i j) : tap C k z = tap pre k z := by
    change (PlaneOrdered.wf C.gates (List.ofFn (vec z))).getD k false=
      (PlaneOrdered.wf (C.gates.take n) (List.ofFn (vec z))).getD k false
    conv_lhs => rw [←List.take_append_drop n C.gates]
    apply PlaneOrdered.wf_prefix
    rw [List.length_ofFn,List.length_take,Nat.min_eq_left small]
    dsimp [n];omega
  have ex := (pair_exact hc).mp ⟨hp,hn⟩
  have preEx : exactPair pre i j := by
    intro z
    rw [←eq z i (Nat.le_max_left _ _),←eq z j (Nat.le_max_right _ _)]
    exact ex z
  obtain ⟨pp,pn⟩:=(pair_exact mono).mpr preEx
  have price:=anyShared48 mono pp pn
  change 48≤(C.gates.take n).length at price
  rw [List.length_take,Nat.min_eq_left small] at price
  dsimp [n] at price;omega
end Plane
