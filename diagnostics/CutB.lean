import PEqualNP.Defs
namespace Pivot17171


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


open PEqualNP.TopForm PEqualNP.MetaComplexity PEqualNP.EdgeOwnership
lemma val_ofFn {n} (C : Circuit) (x : Fin n → Bool) (u : Fin n) :
    val C (List.ofFn x) u.val = x u := by
  rw [val_input List.length_ofFn u.isLt]
  simp [List.getD]
variable {n : ℕ} {C : Circuit}
lemma wire_mono (hAO : IsAO2 n C) (x y : Fin n → Bool)
    (hxy : ∀ u, x u = true → y u = true) :
    ∀ w, val C (List.ofFn x) w = true → val C (List.ofFn y) w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hv
    by_cases hw : w < n
    · have hx : x ⟨w, hw⟩ = true := (val_ofFn C x ⟨w, hw⟩).symm.trans hv
      exact (val_ofFn C y ⟨w, hw⟩).trans (hxy _ hx)
    · by_cases hlen : n + C.gates.length ≤ w
      · rw [val_ge (n := n) (by simp) hlen] at hv
        cases hv
      · obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
        have hk : k < C.gates.length := by omega
        rcases hAO.1 _ (gateAt_mem hk) with hop | hop
        · apply (val_and (n := n) (by simp) hk hop).mpr
          intro i hi
          obtain ⟨hlt, hvi⟩ := (val_and (n := n) (by simp) hk hop).mp hv i hi
          exact ⟨hlt, ih i hlt hvi⟩
        · obtain ⟨i, hi, hlt, hvi⟩ := (val_or (n := n) (by simp) hk hop).mp hv
          exact (val_or (n := n) (by simp) hk hop).mpr ⟨i, hi, hlt, ih i hlt hvi⟩

lemma gate_mono (hAO : IsAO2 n C) (x y : Fin n → Bool)
    (hxy : ∀ u, x u = true → y u = true) (a : ℕ)
    (hx : gateVal n C a x = true) : gateVal n C a y = true :=
  wire_mono hAO x y hxy (n + a) hx

lemma primeEdge {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (x : Fin n → Bool) :
    graphFun G ∅ x=true ↔ ∃ u v, G.Adj u v ∧ x u=true ∧ x v=true := by
  simp [graphFun]

lemma pairBelow {u v : Fin n} {x : Fin n → Bool} (hu : x u=true) (hv : x v=true) :
    ∀ i, pairInput u v i=true → x i=true := by
  intro i h
  have hor : i=u ∨ i=v := by simpa [pairInput] using h
  rcases hor with rfl|rfl <;> assumption

theorem missedEdge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (least : IsLeastAO G C) (g : ℕ) (hg : g<C.size) (c : Fin n)
    (hot : gateVal n C g (pairInput c c)=true) :
    ∃ u v : Fin n, G.Adj u v ∧ c≠u ∧ c≠v ∧
      gateVal n C g (pairInput u v)=true ∧
      circuitFun n (bypass n C g c.val) (pairInput u v)=false := by
  classical
  let D := bypass n C g c.val
  have ci : c.val < n+g := by have := c.isLt; omega
  have ad := isAO2_bypass least.1 ci (r:=g)
  have gates (k : ℕ) (hk : k<C.gates.length) := least.1.1 _ (gateAt_mem hk)
  have smaller : D.size<C.size := by
    change (bypass n C g c.val).gates.length < C.gates.length
    rw [bypass_length]
    change g<C.gates.length at hg
    omega
  have force (x : Fin n→Bool) (hc : x c=true) : gateVal n C g x=true :=
    gate_mono least.1 _ _ (pairBelow hc hc) g hot
  have dom (x : Fin n→Bool) : circuitFun n D x=true → circuitFun n C x=true := by
    have rev : OpMono (fun a b => b=true → a=true) :=
      fun op hop l f q h => opMono_imp op hop l q f h
    have atGate : val C (List.ofFn x) c.val=true → val C (List.ofFn x) (n+g)=true := by
      rw [val_ofFn]
      exact force x
    exact bypass_eval_rel (R:=fun a b => b=true → a=true) (fun _ h=>h) rev
      List.length_ofFn gates hg (Or.inl ci) atGate
  have bad : ∃ u v : Fin n, G.Adj u v ∧ circuitFun n D (pairInput u v)=false := by
    by_contra neg
    have yes : ∀ u v : Fin n, G.Adj u v → circuitFun n D (pairInput u v)=true := by
      intro u v uv
      cases val : circuitFun n D (pairInput u v) with
      | false => exact False.elim (neg ⟨u,v,uv,val⟩)
      | true => rfl
    have computes : circuitFun n D=graphFun G ∅ := by
      funext x
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro h
        exact (congrFun least.2.1 x) ▸ dom x h
      · intro h
        obtain ⟨u,v,uv,hu,hv⟩ := (primeEdge x).mp h
        exact wire_mono ad _ _ (pairBelow hu hv) D.output (yes u v uv)
    exact (Nat.not_le_of_gt smaller) (least.2.2 D ad computes)
  obtain ⟨u,v,uv,miss⟩ := bad
  let x := pairInput u v
  have xu : x u=true := by simp [x,pairInput]
  have xv : x v=true := by simp [x,pairInput]
  have was : circuitFun n C x=true :=
    (congrFun least.2.1 x).trans ((primeEdge x).mpr ⟨u,v,uv,xu,xv⟩)
  have diff : gateVal n C g x ≠ x c := by
    intro same
    have eqv : val C (List.ofFn x) (n+g)=val C (List.ofFn x) c.val := by
      rw [val_ofFn]; exact same
    have eqd := bypass_eval_eq (n:=n) List.length_ofFn gates hg (Or.inl ci) eqv
    exact Bool.false_ne_true (miss.symm.trans (eqd.trans was))
  have xc : x c=false := by
    cases h : x c with
    | false => rfl
    | true => exact False.elim (diff ((force x h).trans h.symm))
  have gc : gateVal n C g x=true := by
    cases h : gateVal n C g x with
    | false => exact False.elim (diff (h.trans xc.symm))
    | true => rfl
  exact ⟨u,v,uv,(fun h=>Bool.false_ne_true (xc.symm.trans (by simpa only [h] using xu))),
    (fun h=>Bool.false_ne_true (xc.symm.trans (by simpa only [h] using xv))),gc,miss⟩

theorem outside (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (least : IsLeastAO G C) (j : ℕ) (jj : j∈junk G C) (c : Fin n)
    (S : Finset (Sym2 (Fin n))) (centre : ∀ e∈S∩gammaE G C j, c∈e)
    (hot : gateVal n C j (pairInput c c)=true) :
    ∃ u v : Fin n, c≠u ∧ c≠v ∧ s(u,v)∈G.edgeFinset \ S ∧
      gateVal n C j (pairInput u v)=true ∧
      circuitFun n (bypass n C j c.val) (pairInput u v)=false := by
  obtain ⟨jl,_⟩ := Finset.mem_filter.mp jj
  obtain ⟨u,v,uv,cu,cv,fire,broken⟩ := missedEdge G C least j (Finset.mem_range.mp jl) c hot
  have edge : s(u,v)∈G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr uv
  refine ⟨u,v,cu,cv,Finset.mem_sdiff.mpr ⟨edge,?_⟩,fire,broken⟩
  intro ins
  have fired : s(u,v)∈gammaE G C j := Finset.mem_filter.mpr ⟨edge,u,v,rfl,fire⟩
  exact (Sym2.mem_iff.mp (centre _ (Finset.mem_inter.mpr ⟨ins,fired⟩))).elim cu cv

end Pivot17171

namespace PEqualNP.Outside.L_meta_1491

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

namespace S90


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

lemma biclique_star {n : ℕ} (G : SimpleGraph (Fin n))
    (h4 : ∀ a b c d : Fin n, a ≠ c → b ≠ d →
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (A B : Finset (Fin n)) (hab : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    A.card ≤ 1 ∨ B.card ≤ 1 := by
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.mp hcon.1
  obtain ⟨b, hb, d, hd, hbd⟩ := Finset.one_lt_card.mp hcon.2
  exact h4 a b c d hac hbd
    ⟨hab a ha b hb, (hab c hc b hb).symm, hab c hc d hd, (hab a ha d hd).symm⟩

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

open PEqualNP.EdgeOwnership in
lemma pairInput_left {n : ℕ} (u v : Fin n) : pairInput u v u = true := by
  simp [pairInput]

open PEqualNP.EdgeOwnership in
lemma pairInput_right {n : ℕ} (u v : Fin n) : pairInput u v v = true := by
  simp [pairInput]

open PEqualNP.EdgeOwnership in
lemma pairInput_true {n : ℕ} (u v w : Fin n) : pairInput u v w = true ↔ w = u ∨ w = v := by
  simp [pairInput]

open PEqualNP.EdgeOwnership in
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

open PEqualNP.EdgeOwnership in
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

open PEqualNP.EdgeOwnership in
lemma reach_var_val {n : ℕ} {C : Circuit} (x : Fin n → Bool) (p : ℕ) (t : Fin n)
    (hr : Relation.ReflTransGen (OrStep n C) p t.val) (ht : x t = true) :
    val C (List.ofFn x) p = true :=
  orStep_up (n := n) (by simp) hr (by rw [val_ofFn]; exact ht)

open PEqualNP.EdgeOwnership in
lemma side_adj {n : ℕ} (G : SimpleGraph (Fin n)) {C : Circuit} (F : (Fin n → Bool) → Bool)
    (hF : ∀ u v : Fin n, F (pairInput u v) = true → G.Adj u v)
    (a : ℕ) (ha : a < C.gates.length) (hop : (gateAt C a).op = GateOp.and)
    (hbel : ∀ x : Fin n → Bool, val C (List.ofFn x) (n + a) = true → F x = true)
    (p q : ℕ) (hin : (gateAt C a).inputs = [p, q]) (hp : p < n + a) (hq : q < n + a)
    (u v : Fin n) (hu : Relation.ReflTransGen (OrStep n C) p u.val)
    (hv : Relation.ReflTransGen (OrStep n C) q v.val) : G.Adj u v := by
  apply hF
  apply hbel
  rw [val_and (n := n) (by simp) ha hop, hin]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact ⟨hp, reach_var_val _ _ u hu (pairInput_left u v)⟩
  · exact ⟨hq, reach_var_val _ _ v hv (pairInput_right u v)⟩

open PEqualNP.EdgeOwnership in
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

open PEqualNP.EdgeOwnership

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

open PEqualNP.CleanedNonEdge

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

open PEqualNP.TopForm in
lemma top_facts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (h4 : NoFourCycle G) (hL : IsLeastAO G C) (a : ℕ) (ha : a ∈ tops G C) :
    Disjoint (side (n := n) C a 0) (side (n := n) C a 1) ∧
    (∀ u ∈ side (n := n) C a 0, ∀ v ∈ side (n := n) C a 1, G.Adj u v) ∧
    ((side (n := n) C a 0).card ≤ 1 ∨ (side (n := n) C a 1).card ≤ 1) := by
  obtain ⟨⟨hAO, hRB, h2⟩, hfun, _⟩ := hL
  simp only [tops, gatesWhere, Finset.mem_filter, Finset.mem_range] at ha
  obtain ⟨halen, hop, hbel⟩ := ha
  obtain ⟨p, q, hin⟩ := List.length_eq_two.mp (h2 _ (gateAt_mem halen))
  have hp : p < n + a := hRB a halen p (by rw [hin]; simp)
  have hq : q < n + a := hRB a halen q (by rw [hin]; simp)
  have e0 : opnd C a 0 = p := by simp [opnd, hin]
  have e1 : opnd C a 1 = q := by simp [opnd, hin]
  have hadj : ∀ u ∈ side (n := n) C a 0, ∀ v ∈ side (n := n) C a 1, G.Adj u v := by
    intro u hu v hv
    simp only [side, e0] at hu
    simp only [side, e1] at hv
    exact side_adj G (graphFun G ∅) (fun u v h => (graphFun_pair G u v).mp h) a halen hop hbel
      p q hin hp hq u v (mem_orIn_reach u hu) (mem_orIn_reach v hv)
  refine ⟨?_, hadj, ?_⟩
  · rw [Finset.disjoint_left]
    intro u hu hv
    exact G.irrefl (hadj u hu u hv)
  · by_contra hcon
    simp only [not_or, not_le] at hcon
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcon.1
    have hsub : side (n := n) C a 1 ⊆ Finset.univ.filter (fun w => G.Adj x w ∧ G.Adj y w) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hadj x hx w hw, hadj y hy w hw⟩
    have h5 := Finset.card_le_card hsub
    have h6 := h4 x y hxy
    omega

open PEqualNP.TopForm in
lemma off_star {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (hL : IsLeastAO G C) (hT : PEqualNP.TopForm.TopForm G C) (u v : Fin n)
    (huv : s(u, v) ∈ Ustar G C) :
    ∃ a ∈ tops G C, ∃ b : Fin 2, ∃ h ∈ junk G C,
      gateVal n C a (pairInput u v) = true ∧
      OrReaches n C (opnd C a b) h ∧
      gateVal n C h (pairInput u v) = true := by
  obtain ⟨⟨hAO, hRB, h2⟩, hfun, _⟩ := hL
  simp only [Ustar, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at huv
  obtain ⟨hadj, hns⟩ := huv
  have hF : ∀ u v : Fin n, graphFun G ∅ (pairInput u v) = true → G.Adj u v :=
    fun u v h => (graphFun_pair G u v).mp h
  have hout : ∀ x : Fin n → Bool, val C (List.ofFn x) C.output = graphFun G ∅ x :=
    fun x => congrFun hfun x
  obtain ⟨a, halen, hnor, hreach, hval⟩ :=
    edge_trace G (graphFun G ∅) hF hout u v ((graphFun_pair G u v).mpr hadj)
  have hop : (gateAt C a).op = GateOp.and := by
    rcases hAO _ (gateAt_mem halen) with h | h
    · exact h
    · exact (hnor h).elim
  have hbel : BelowF G C a := fun x hx => below_of_reach (graphFun G ∅) hout a hreach x hx
  have hatop : a ∈ tops G C := by
    simp only [tops, gatesWhere, Finset.mem_filter, Finset.mem_range]
    exact ⟨halen, hop, hbel⟩
  obtain ⟨p, q, hin⟩ := List.length_eq_two.mp (h2 _ (gateAt_mem halen))
  have e0 : opnd C a 0 = p := by simp [opnd, hin]
  have e1 : opnd C a 1 = q := by simp [opnd, hin]
  have hpq := (val_and (n := n) (by simp) halen hop).mp hval
  have hp := hpq p (by rw [hin]; simp)
  have hq := hpq q (by rw [hin]; simp)
  have junk_of : ∀ (w : ℕ) (b : Fin 2), opnd C a b = w → w ∈ (gateAt C a).inputs → w < n + a →
      ∀ h, h < C.gates.length → (gateAt C h).op ≠ GateOp.or →
      Relation.ReflTransGen (OrStep n C) w (n + h) →
      val C (List.ofFn (pairInput u v)) (n + h) = true →
      ∃ a ∈ tops G C, ∃ b : Fin 2, ∃ h ∈ junk G C,
        gateVal n C a (pairInput u v) = true ∧
        OrReaches n C (opnd C a b) h ∧
        gateVal n C h (pairInput u v) = true := by
    intro w b hb hwin hwlt h hh hhor hr hv
    have hhand : (gateAt C h).op = GateOp.and := by
      rcases hAO _ (gateAt_mem hh) with h3 | h3
      · exact h3
      · exact (hhor h3).elim
    have hcone : InCone n C h a := operand_cone halen hwin hwlt hr
    have hnb : ¬ BelowF G C h := fun hb2 => hT h hh a halen hhand hb2 hop hcone
    have hdirty : IsDirtyAnd n G C h := by
      unfold IsDirtyAnd IsDirty
      refine ⟨hhand, hh, ?_⟩
      by_contra hne
      apply hnb
      intro x hx
      by_contra hfx
      exact hne ⟨x, hx, Bool.eq_false_iff.mpr hfx⟩
    have hjunk : h ∈ junk G C := by
      unfold junk gatesWhere
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh, hdirty⟩
    refine ⟨a, hatop, b, h, hjunk, hval, ?_, hv⟩
    rw [hb]
    exact reach_orReaches hr h rfl hh
  rcases operand_trace (C := C) u v p hp.2 with ⟨t1, ht1, hr1⟩ | ⟨h, hh, hhor, hr, hv⟩
  · rcases operand_trace (C := C) u v q hq.2 with ⟨t2, ht2, hr2⟩ | ⟨h, hh, hhor, hr, hv⟩
    · exfalso
      apply hns
      have hadj12 : G.Adj t1 t2 :=
        side_adj G (graphFun G ∅) hF a halen hop hbel p q hin hp.1 hq.1 t1 t2 hr1 hr2
      have hne : t1 ≠ t2 := G.ne_of_adj hadj12
      have hs : s(u, v) = s(t1, t2) := by
        rcases ht1 with h1 | h1 <;> rcases ht2 with h2 | h2
        · exact (hne (h1.trans h2.symm)).elim
        · rw [h1, h2]
        · rw [h1, h2]; exact Sym2.eq_swap
        · exact (hne (h1.trans h2.symm)).elim
      rw [hs]
      simp only [starEdges, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
      refine ⟨a, hatop, (t1, t2), ⟨?_, ?_⟩, rfl⟩
      · simp only [side, e0]
        exact reach_mem_orIn t1 hr1
      · simp only [side, e1]
        exact reach_mem_orIn t2 hr2
    · exact junk_of q 1 e1 (by rw [hin]; simp) hq.1 h hh hhor hr hv
  · exact junk_of p 0 e0 (by rw [hin]; simp) hp.1 h hh hhor hr hv

end S90
end PEqualNP.Outside.L_meta_1491

namespace Pivot17171
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity PEqualNP.EdgeOwnership
open PEqualNP.MetaComplexity.NestedCover

def cut {n} (C : Circuit) (g : ℕ) (c : Fin n) (x : Fin n→Bool) (w : ℕ) :=
  val (bypass n C g c.val) (List.ofFn x) (aliasWire (n+g) c.val w)

theorem cutInput {n} (C : Circuit) (g : ℕ) (hg : g<C.size) (c u : Fin n) (x : Fin n→Bool) :
    cut C g c x u.val=x u := by
  have small : u.val<n+g := by have := u.isLt; omega
  unfold cut
  rw [aliasWire_lt_self small,bypass_val_lt List.length_ofFn hg u.val small,val_ofFn]

theorem cutGate {n} (C : Circuit) (ao : IsAO2 n C) (g k : ℕ) (gok : g<C.size)
    (kok : k<C.size) (diff : k≠g) (c : Fin n) (x : Fin n→Bool) :
    cut C g c x (n+k)=(gateAt C k).op.eval ((gateAt C k).inputs.map (cut C g c x)) := by
  have ci : c.val<n+g := by have := c.isLt; omega
  have reads (i) (hi : i ∈ (gateAt C k).inputs) : i<n+k := ao.2.1 k kok i hi
  change g<C.gates.length at gok
  change k<C.gates.length at kok
  rcases lt_or_gt_of_ne diff with before|after
  · unfold cut
    rw [aliasWire_lt_self (by omega : n+k<n+g),bypass_val_lt List.length_ofFn gok _ (by omega),
      val_gate (n:=n) List.length_ofFn kok]
    congr 1
    apply List.map_congr_left
    intro i hi
    have pre := reads i hi
    rw [if_pos pre,aliasWire_lt_self (by omega : i<n+g),bypass_val_lt List.length_ofFn gok _ (by omega)]
  · have kp : k-1+1=k := by omega
    have key : n+k-1=n+(k-1) := by omega
    have kd : k-1<(bypass n C g c.val).gates.length := by rw [bypass_length]; omega
    unfold cut
    rw [aliasWire_gt_self (by omega : n+g<n+k),key,val_gate (n:=n) List.length_ofFn kd,
      gateAt_bypass (by omega : k-1<C.gates.length-1),if_neg (by omega : ¬k-1<g),kp]
    simp only [aliasGate,List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    have pre := reads i hi
    have bound : aliasWire (n+g) c.val i < n+(k-1) :=
      aliasWire_lt ci (by omega) (by omega)
    simp only [Function.comp_apply,if_pos bound]

theorem liveReader {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (h : IsLeastAO G C) (c : Fin n) (s : ℕ) (hs : s<C.size) (nout : n+s≠C.output) :
    ∃ k<C.size, n+s∈(gateAt C k).inputs := by
  classical
  by_contra no
  have ci : c.val<n+s := by have := c.isLt; omega
  have eqv : circuitFun n (bypass n C s c.val)=circuitFun n C := by
    funext x
    exact bypass_eval_unread List.length_ofFn (fun k hk=>h.1.1 _ (gateAt_mem hk)) hs
      (Or.inl ci) (Ne.symm nout) (fun k hk rd=>no ⟨k,hk,rd⟩)
  have bound := h.2.2 _ (isAO2_bypass h.1 ci) (eqv.trans h.2.1)
  change C.gates.length≤(bypass n C s c.val).gates.length at bound
  change s<C.gates.length at hs
  rw [bypass_length] at bound
  omega

attribute [local instance] PEqualNP.MetaComplexity.NestedCover.gateOpDecEq

theorem reachable {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (least : IsLeastAO G C) (top : TopForm G C) (c : Fin n) (a : ℕ) (ha : a∈tops G C) :
    Relation.ReflTransGen (PEqualNP.Outside.L_meta_1491.S90.OrStep n C) C.output (n+a) := by
  classical
  obtain ⟨al,aop,clean⟩ := Finset.mem_filter.mp ha
  have alen := Finset.mem_range.mp al
  suffices go : ∀ d s, C.size-s=d → s<C.size → a=s ∨ InCone n C a s →
      Relation.ReflTransGen (PEqualNP.Outside.L_meta_1491.S90.OrStep n C) C.output (n+s) by
    exact go _ a rfl alen (Or.inl rfl)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro s dd hs connected
    by_cases out : n+s=C.output
    · rw [out]
    obtain ⟨k,hk,ki⟩ := liveReader G C least c s hs out
    have before := least.1.2.1 k hk _ ki
    have sk : s<k := by omega
    have conn : InCone n C a k := (PEqualNP.Outside.L_meta_1491.S90.inCone_iff n C a k).mpr ⟨hk,s,sk,ki,connected⟩
    have op := (least.1.1 _ (gateAt_mem hk)).resolve_left (fun ak=>top a alen k hk aop clean ak conn)
    exact (ih (C.size-k) (by omega) k rfl hk (Or.inr conn)).tail ⟨k,hk,rfl,op,ki,before⟩

theorem orRise {n} (C : Circuit) (ao : IsAO2 n C) (g : ℕ) (hg : g<C.size)
    (andg : (gateAt C g).op=.and) (c : Fin n) (x : Fin n→Bool) {w t : ℕ}
    (path : Relation.ReflTransGen (PEqualNP.Outside.L_meta_1491.S90.OrStep n C) w t) (on : cut C g c x t=true) :
    cut C g c x w=true := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact on
  | head step _ ih =>
    obtain ⟨a,ha,rfl,orr,member,_⟩ := step
    have ne : a≠g := by rintro rfl; rw [andg] at orr; contradiction
    rw [cutGate C ao g a hg ha ne c x,orr]
    simp only [GateOp.eval,List.any_map,List.any_eq_true,Function.comp_apply,id_eq]
    exact ⟨_,member,ih⟩

theorem survives {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (least : IsLeastAO G C) (top : TopForm G C) (g : ℕ) (jj : g∈junk G C)
    (c u v : Fin n) (e : s(u,v)∈starEdges G C) :
    circuitFun n (bypass n C g c.val) (pairInput u v)=true := by
  classical
  obtain ⟨gl,dirty⟩ := Finset.mem_filter.mp jj
  have hg := Finset.mem_range.mp gl
  obtain ⟨a,ha,m⟩ := Finset.mem_biUnion.mp e
  obtain ⟨⟨p,q⟩,pq,eqv⟩ := Finset.mem_image.mp m
  obtain ⟨left,right⟩ := Finset.mem_product.mp pq
  obtain ⟨al,aop,clean⟩ := Finset.mem_filter.mp ha
  have alen := Finset.mem_range.mp al
  have ne : a≠g := by
    rintro rfl
    obtain ⟨_,_,x,f,off⟩ := dirty
    exact Bool.false_ne_true (off.symm.trans (clean x f))
  let x := pairInput u v
  have ps : x p=true ∧ x q=true := by
    rcases Sym2.eq_iff.mp eqv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [x,pairInput]
  have ports (b : Fin 2) : cut C g c x (opnd C a b)=true := by
    fin_cases b
    · exact orRise C least.1 g hg dirty.1 c x (PEqualNP.Outside.L_meta_1491.S90.mem_orIn_reach p left) ((cutInput C g hg c p x).trans ps.1)
    · exact orRise C least.1 g hg dirty.1 c x (PEqualNP.Outside.L_meta_1491.S90.mem_orIn_reach q right) ((cutInput C g hg c q x).trans ps.2)
  have hot : cut C g c x (n+a)=true := by
    rw [cutGate C least.1 g a hg alen ne c x,aop]
    obtain ⟨w,t,wt⟩ := List.length_eq_two.mp (least.1.2.2 _ (gateAt_mem alen))
    have one := ports 0
    have two := ports 1
    simp [opnd,wt] at one two
    simp [wt,GateOp.eval,one,two]
  exact orRise C least.1 g hg dirty.1 c x (reachable G C least top c a ha) hot

theorem missedOffStar {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (least : IsLeastAO G C) (top : TopForm G C) (j : ℕ) (jj : j∈junk G C) (c : Fin n)
    (S : Finset (Sym2 (Fin n))) (centre : ∀ e∈S∩gammaE G C j, c∈e)
    (hot : gateVal n C j (pairInput c c)=true) :
    ∃ u v : Fin n, c≠u ∧ c≠v ∧ s(u,v)∈Ustar G C \ S ∧
      gateVal n C j (pairInput u v)=true ∧
      circuitFun n (bypass n C j c.val) (pairInput u v)=false := by
  obtain ⟨u,v,cu,cv,he,fire,broken⟩ := outside G C least j jj c S centre hot
  obtain ⟨edge,notS⟩ := Finset.mem_sdiff.mp he
  have notStar : s(u,v)∉starEdges G C := fun on =>
    Bool.false_ne_true (broken.symm.trans (survives G C least top j jj c u v on))
  exact ⟨u,v,cu,cv,Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨edge,notStar⟩,notS⟩,fire,broken⟩

end Pivot17171
namespace Pivot17171
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity PEqualNP.EdgeOwnership
open PEqualNP.MetaComplexity.NestedCover

def dropMany (n : ℕ) (c : ℕ → Fin n) : List ℕ → Circuit → Circuit
  | [], C => C
  | j::js, C => dropMany n c js (bypass n C j (c j).val)

theorem batch {n : ℕ} (c : ℕ → Fin n) (R : Bool → Bool → Prop)
    (reflR : ∀ b, R b b) (transR : ∀ a b d, R a b → R b d → R a d) (mr : OpMono R)
    (js : List ℕ) (desc : js.Pairwise (· > ·)) (C : Circuit) (ao : IsAO2 n C)
    (ok : ∀ j∈js, j < C.gates.length) (x : Fin n→Bool)
    (sel : ∀ j∈js, R (val C (List.ofFn x) (n+j)) (x (c j))) :
    IsAO2 n (dropMany n c js C) ∧ (dropMany n c js C).size + js.length=C.size ∧
    R (circuitFun n C x) (circuitFun n (dropMany n c js C) x) := by
  induction js generalizing C with
  | nil => exact ⟨ao,by simp [dropMany],reflR _⟩
  | cons j js ih =>
    obtain ⟨early,order⟩ := List.pairwise_cons.mp desc
    have bounds := ok j (by simp)
    have ci : (c j).val<n+j := by have := (c j).isLt; omega
    let D := bypass n C j (c j).val
    have db : D.gates.length=C.gates.length-1 := bypass_length _ _ _ _
    have first : R (circuitFun n C x) (circuitFun n D x) := by
      apply bypass_eval_rel reflR mr List.length_ofFn (fun k hk => ao.1 _ (gateAt_mem hk)) bounds (Or.inl ci)
      rw [val_ofFn]
      exact sel j (by simp)
    have good : ∀ k∈js, k<D.gates.length := by
      intro k hk
      have := early k hk
      rw [db]; omega
    have next : ∀ k∈js, R (val D (List.ofFn x) (n+k)) (x (c k)) := by
      intro k hk
      have kj := early k hk
      rw [show val D (List.ofFn x) (n+k)=val C (List.ofFn x) (n+k) from
        bypass_val_lt List.length_ofFn bounds _ (by omega)]
      exact sel k (List.mem_cons_of_mem _ hk)
    obtain ⟨legal,count,truth⟩ := ih order D (isAO2_bypass ao ci) good next
    refine ⟨legal,?_, transR _ _ _ first truth⟩
    change (dropMany n c js D).gates.length+ (j::js).length=C.gates.length
    change (dropMany n c js D).gates.length+js.length=D.gates.length at count
    simp only [List.length_cons]; omega

theorem cutDominated {n} (C : Circuit) (ao : IsAO2 n C) (c : ℕ → Fin n) (js : List ℕ)
    (order : js.Pairwise (· > ·)) (ok : ∀ j∈js, j<C.gates.length)
    (hot : ∀ j∈js, gateVal n C j (pairInput (c j) (c j))=true) (x : Fin n→Bool) :
    circuitFun n (dropMany n c js C) x=true → circuitFun n C x=true := by
  exact (batch c (fun a b => b=true → a=true) (fun _ h => h)
    (fun _ _ _ h k z => h (k z)) (fun op hop l a b h => opMono_imp op hop l b a h)
    js order C ao ok x (fun j hj hc => gate_mono ao _ _ (pairBelow hc hc) _ (hot j hj))).2.2

theorem cutSelected {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (ao : IsAO2 n C) (c : ℕ → Fin n) (js : List ℕ) (order : js.Pairwise (· > ·))
    (ok : ∀ j∈js, j<C.gates.length) (S : Finset (Sym2 (Fin n)))
    (hot : ∀ j∈js, gateVal n C j (pairInput (c j) (c j))=true)
    (cent : ∀ j∈js, ∀ e∈S∩gammaE G C j, c j∈e) (u v : Fin n) (edge : G.Adj u v)
    (ins : s(u,v)∈S) :
    circuitFun n C (pairInput u v) = circuitFun n (dropMany n c js C) (pairInput u v) := by
  apply (batch c Eq (fun _=>rfl) (fun _ _ _ => Eq.trans) opMono_eq js order C ao ok _ ?_).2.2
  intro j hj
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hv
    have eg : s(u,v)∈G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr edge
    have gamma : s(u,v)∈gammaE G C j := Finset.mem_filter.mpr ⟨eg,u,v,rfl,hv⟩
    have member := Sym2.mem_iff.mp (cent j hj _ (Finset.mem_inter.mpr ⟨ins,gamma⟩))
    simpa [pairInput] using member
  · intro hh
    exact gate_mono ao _ _ (pairBelow hh hh) _ (hot j hj)
end Pivot17171
namespace Pivot17171
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity PEqualNP.EdgeOwnership
open PEqualNP.MetaComplexity.NestedCover

def route {n} (c : Nat → Fin n) : List Nat → Nat → Nat
  | [], w => w
  | j::js,w => route c js (aliasWire (n+j) (c j).val w)

theorem groupOutput {n} (c : ℕ→Fin n) (js : List ℕ) (C : Circuit) :
    (dropMany n c js C).output=route c js C.output := by
  induction js generalizing C with
  | nil => rfl
  | cons j js ih => exact ih (bypass n C j (c j).val)

theorem rawRoute {n} (c : ℕ→Fin n) (js : List ℕ) (p : Fin n) : route c js p.val=p.val := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [route, aliasWire_lt_self (by have := p.isLt; omega : p.val<n+j),ih]

def groupWire {n} (c : ℕ→Fin n) (js : List ℕ) (C : Circuit) (x : Fin n→Bool) (w : Nat) :=
  val (dropMany n c js C) (List.ofFn x) (route c js w)

theorem groupRaw {n} (c : ℕ→Fin n) (js : List ℕ) (C : Circuit) (x : Fin n→Bool) (p : Fin n) :
    groupWire c js C x p.val=x p := by rw [groupWire,rawRoute,val_ofFn]

theorem groupGate {n} (c : ℕ→Fin n) (js : List ℕ) (desc : js.Pairwise (· > ·))
    (C : Circuit) (ao : IsAO2 n C) (ok : ∀ j∈js, j<C.gates.length) (x : Fin n→Bool)
    (k : ℕ) (hk : k<C.gates.length) (un : k∉js) :
    groupWire c js C x (n+k)=(gateAt C k).op.eval ((gateAt C k).inputs.map (groupWire c js C x)) := by
  induction js generalizing C k with
  | nil =>
    change val C (List.ofFn x) (n+k) = (gateAt C k).op.eval ((gateAt C k).inputs.map (val C (List.ofFn x)))
    rw [val_gate List.length_ofFn hk]
    congr 1
    exact List.map_congr_left (fun i hi => if_pos (ao.2.1 k hk i hi))
  | cons j js ih =>
    let D := bypass n C j (c j).val
    have jl := ok j (by simp)
    obtain ⟨before,sort⟩ := List.pairwise_cons.mp desc
    have ci : (c j).val<n+j := by have := (c j).isLt; omega
    have ad : IsAO2 n D := isAO2_bypass ao ci
    have len : D.gates.length = C.gates.length-1 := bypass_length _ _ _ _
    have bounds (i) (hi : i∈js) : i<D.gates.length := by have := before i hi; omega
    have kj : k≠j := fun h=>un (by simp [h])
    rcases lt_or_gt_of_ne kj with lt|gt
    · have kk : k<D.gates.length := by omega
      have same : gateAt D k=gateAt C k := (gateAt_bypass (by omega)).trans (if_pos lt)
      have nextGate := ih sort D ad bounds k kk (fun h=>un (List.mem_cons_of_mem _ h))
      rw [same] at nextGate
      change groupWire c js D x (aliasWire (n+j) (c j).val (n+k)) = _
      rw [aliasWire_lt_self (by omega : n+k<n+j),nextGate]
      congr 1
      apply List.map_congr_left
      intro i hi
      have h := ao.2.1 k hk i hi
      change groupWire c js D x i = groupWire c js D x (aliasWire (n+j) _ i)
      rw [aliasWire_lt_self (by omega)]
    · have kk : k-1<D.gates.length := by omega
      have prev : k-1+1=k := by omega
      have same : gateAt D (k-1)=aliasGate (n+j) (c j).val (gateAt C k) := by
        rw [show gateAt D (k-1)=_ from gateAt_bypass (by omega),if_neg (by omega : ¬k-1<j),prev]
      have nt : k-1∉js := by intro h; have := before _ h; omega
      have nextGate := ih sort D ad bounds (k-1) kk nt
      rw [same] at nextGate
      change groupWire c js D x (aliasWire (n+j) (c j).val (n+k)) = _
      rw [aliasWire_gt_self (by omega : n+j<n+k),show n+k-1=n+(k-1) by omega,nextGate]
      simp only [aliasGate,List.map_map] <;> rfl

theorem groupRise {n} (c : ℕ→Fin n) (js : List ℕ) (desc : js.Pairwise (· > ·))
    (C : Circuit) (ao : IsAO2 n C) (ok : ∀ j∈js, j<C.gates.length)
    (onlyAnd : ∀ j∈js, (gateAt C j).op=.and) (x : Fin n→Bool) {w t : ℕ}
    (path : Relation.ReflTransGen (PEqualNP.Outside.L_meta_1491.S90.OrStep n C) w t)
    (on : groupWire c js C x t=true) : groupWire c js C x w=true := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact on
  | head step _ ih =>
    obtain ⟨a,ha,rfl,orr,member,_⟩ := step
    have ne : a∉js := by intro h; have andg := onlyAnd a h; rw [andg] at orr; contradiction
    rw [groupGate c js desc C ao ok x a ha ne,orr]
    simp only [GateOp.eval,List.any_map,List.any_eq_true,Function.comp_apply,id_eq]
    exact ⟨_,member,ih⟩
attribute [local instance] PEqualNP.MetaComplexity.NestedCover.gateOpDecEq

theorem allStars {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (least : IsLeastAO G C) (top : TopForm G C) (c : ℕ→Fin n) (js : List ℕ) (desc : js.Pairwise (· > ·)) (sub : ∀ j∈js, j∈junk G C)
    (u v : Fin n) (e : s(u,v)∈starEdges G C) :
    circuitFun n (dropMany n c js C) (pairInput u v)=true := by
  classical
  have ok (g) (hg : g∈js) : g<C.gates.length := Finset.mem_range.mp (Finset.mem_filter.mp (sub g hg)).1
  have onlyAnd (g) (hg : g∈js) : (gateAt C g).op=.and := (Finset.mem_filter.mp (sub g hg)).2.1
  obtain ⟨a,ha,m⟩ := Finset.mem_biUnion.mp e
  obtain ⟨⟨p,q⟩,pq,eqv⟩ := Finset.mem_image.mp m
  obtain ⟨left,right⟩ := Finset.mem_product.mp pq
  obtain ⟨al,aop,clean⟩ := Finset.mem_filter.mp ha
  have alen := Finset.mem_range.mp al
  have ne : a∉js := by
    intro h
    have dirty := (Finset.mem_filter.mp (sub a h)).2
    obtain ⟨_,_,x,f,off⟩ := dirty
    exact Bool.false_ne_true (off.symm.trans (clean x f))
  let x := pairInput u v
  have ps : x p=true ∧ x q=true := by
    rcases Sym2.eq_iff.mp eqv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [x,pairInput]
  have ports (b : Fin 2) : groupWire c js C x (opnd C a b)=true := by
    fin_cases b
    · exact groupRise c js desc C least.1 ok onlyAnd x (PEqualNP.Outside.L_meta_1491.S90.mem_orIn_reach p left) ((groupRaw c js C x p).trans ps.1)
    · exact groupRise c js desc C least.1 ok onlyAnd x (PEqualNP.Outside.L_meta_1491.S90.mem_orIn_reach q right) ((groupRaw c js C x q).trans ps.2)
  have hot : groupWire c js C x (n+a)=true := by
    rw [groupGate c js desc C least.1 ok x a alen ne,aop]
    obtain ⟨w,t,wt⟩ := List.length_eq_two.mp (least.1.2.2 _ (gateAt_mem alen))
    have one := ports 0
    have two := ports 1
    simp [opnd,wt] at one two
    simp [wt,GateOp.eval,one,two]
  change val (dropMany n c js C) (List.ofFn x) (dropMany n c js C).output=true
  rw [groupOutput]
  exact groupRise c js desc C least.1 ok onlyAnd x (reachable G C least top u a ha) hot


end Pivot17171
namespace Pivot17171
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity PEqualNP.EdgeOwnership
open PEqualNP.MetaComplexity.NestedCover

def snoc (n : ℕ) (D : Circuit) (g : Gate) : Circuit := ⟨D.gates++[g], n+D.size⟩

theorem atOld (n : ℕ) (D : Circuit) (g : Gate) (k : Nat) (hk : k<D.gates.length) :
    gateAt (snoc n D g) k=gateAt D k := by
  simp [snoc,gateAt,List.getD_eq_getElem?_getD,List.getElem?_append_left hk]

theorem atNew (n : ℕ) (D : Circuit) (g : Gate) :
    gateAt (snoc n D g) D.gates.length=g := by
  simp [snoc,gateAt,List.getD_eq_getElem?_getD]

theorem snocA {n : ℕ} {D : Circuit} (ao : IsAO2 n D) (g : Gate) (op : g.op=.and ∨ g.op=.or)
    (arity : g.inputs.length=2) (back : ∀ w∈g.inputs, w<n+D.size) : IsAO2 n (snoc n D g) := by
  refine ⟨?_,?_,?_⟩
  · intro h hh
    rcases List.mem_append.mp hh with old|fresh
    · exact ao.1 _ old
    · obtain rfl := List.mem_singleton.mp fresh; exact op
  · intro k hk w hw
    by_cases old : k<D.gates.length
    · rw [atOld n D g k old] at hw
      exact ao.2.1 k old w hw
    · have len : (snoc n D g).gates.length=D.gates.length+1 := by simp [snoc]
      have eqk : k=D.gates.length := by omega
      subst k
      rw [atNew] at hw
      exact back _ hw
  · intro h hh
    rcases List.mem_append.mp hh with old|fresh
    · exact ao.2.2 _ old
    · obtain rfl := List.mem_singleton.mp fresh; exact arity

theorem snocOld {n : ℕ} (D : Circuit) (g : Gate) (x : Fin n→Bool) (w : ℕ) (hw : w<n+D.size) :
    val (snoc n D g) (List.ofFn x) w=val D (List.ofFn x) w := by
  apply val_prefix (m:=D.gates.length) List.length_ofFn le_rfl (by simp [snoc])
    (atOld n D g) w hw

theorem snocEval {n : ℕ} (D : Circuit) (g : Gate) (x : Fin n→Bool)
    (back : ∀ w∈g.inputs, w<n+D.size) :
    circuitFun n (snoc n D g) x=g.op.eval (g.inputs.map (val D (List.ofFn x))) := by
  change val (snoc n D g) (List.ofFn x) (n+D.gates.length) = _
  rw [val_gate List.length_ofFn (by simp [snoc]),atNew]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [if_pos (show i < n+D.gates.length from back i hi),snocOld _ _ _ _ (back i hi)]

def addDyad {n : Nat} (D : Circuit) (p q : Fin n) : Circuit :=
  let A := snoc n D ⟨.and,[p.val,q.val]⟩
  snoc n A ⟨.or,[D.output,A.output]⟩

theorem patchOne {n : ℕ} (D : Circuit) (ao : IsAO2 n D) (out : D.output<n+D.size) (p q : Fin n) :
    let B := addDyad D p q
    IsAO2 n B ∧ B.output<n+B.size ∧ B.size=D.size+2 ∧
    ∀ x, circuitFun n B x=(circuitFun n D x || (x p && x q)) := by
  let a : Gate := ⟨.and,[p.val,q.val]⟩
  let A := snoc n D a
  let o : Gate := ⟨.or,[D.output,A.output]⟩
  have ap : ∀ w∈a.inputs,w<n+D.size := by
    intro w hw
    rcases (show w=p.val ∨ w=q.val by simpa [a] using hw) with rfl|rfl <;> first | exact Nat.lt_of_lt_of_le p.isLt (by omega) | exact Nat.lt_of_lt_of_le q.isLt (by omega)
  have AS : A.size=D.size+1 := by simp [A,snoc,Circuit.size]
  have AX : A.output=n+D.size := rfl
  have ob : ∀ w∈o.inputs,w<n+A.size := by
    intro w hw
    rcases (show w=D.output ∨ w=A.output by simpa [o] using hw) with rfl|rfl <;> omega
  have bs : (snoc n A o).size=D.size+2 := by
    change (A.gates++[o]).length=D.size+2
    simpa [Circuit.size] using AS
  refine ⟨snocA (snocA ao a (Or.inl rfl) rfl ap) o (Or.inr rfl) rfl ob, ?_,bs,?_⟩
  · change n+A.size < n+(snoc n A o).size; omega
  · intro x
    have e := snocEval D a x ap
    change circuitFun n A x = _ at e
    simp [a,GateOp.eval,val_ofFn] at e
    change circuitFun n (snoc n A o) x = _
    rw [snocEval A o x ob]
    change (val A (List.ofFn x) D.output || (val A (List.ofFn x) A.output || false))=_
    rw [Bool.or_false]
    have old := snocOld D a x D.output out
    change val A (List.ofFn x) D.output = _ at old
    rw [old]
    change (circuitFun n D x || circuitFun n A x) = _
    rw [e]

theorem patchFamily {n} (D : Circuit) (ao : IsAO2 n D) (out : D.output<n+D.size)
    (es : List (Fin n × Fin n)) :
    ∃ B : Circuit, IsAO2 n B ∧ B.output<n+B.size ∧ B.size=D.size+2*es.length ∧
      ∀ x, circuitFun n B x=true ↔ circuitFun n D x=true ∨ ∃ e∈es, x e.1=true ∧ x e.2=true := by
  induction es generalizing D with
  | nil => exact ⟨D,ao,out,by simp,by simp⟩
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨h1,h2,h3,h4⟩ := patchOne D ao out a b
    obtain ⟨B,c1,c2,c3,c4⟩ := ih (addDyad D a b) h1 h2
    refine ⟨B,c1,c2,by simp only [List.length_cons]; omega,?_⟩
    intro x
    rw [c4,h4]
    simp only [Bool.or_eq_true,Bool.and_eq_true,List.mem_cons]
    constructor
    · rintro ((h|h)|⟨e,he,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_,Or.inl rfl,h⟩
      · exact Or.inr ⟨e,Or.inr he,h⟩
    · rintro (h|⟨e,(rfl|he),h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨e,he,h⟩

end Pivot17171
namespace Pivot17171
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity PEqualNP.EdgeOwnership
open PEqualNP.MetaComplexity.NestedCover

theorem validOut {n} (c : ℕ→Fin n) (js : List ℕ) (desc : js.Pairwise (· > ·))
    (C : Circuit) (ok : ∀ j∈js, j<C.gates.length) (out : C.output<n+C.size) :
    (dropMany n c js C).output<n+(dropMany n c js C).size := by
  induction js generalizing C with
  | nil => exact out
  | cons j js ih =>
    obtain ⟨early,sorted⟩ := List.pairwise_cons.mp desc
    have jl := ok j (by simp)
    let D := bypass n C j (c j).val
    have len : D.gates.length=C.gates.length-1 := bypass_length _ _ _ _
    have ci : (c j).val<n+j := by have := (c j).isLt; omega
    have good (k) (hk : k∈js) : k<D.gates.length := by have := early k hk; omega
    apply ih sorted D good
    change aliasWire (n+j) (c j).val C.output<n+D.gates.length
    change C.output<n+C.gates.length at out
    apply aliasWire_lt ci <;> omega

theorem pairExists {n} (e : Sym2 (Fin n)) : ∃ t : Fin n × Fin n, s(t.1,t.2)=e := by
  induction e using Sym2.inductionOn with
  | _ p q => exact ⟨(p,q),rfl⟩

noncomputable def ends {n} (e : Sym2 (Fin n)) := Classical.choose (pairExists e)

theorem chargeHot {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (least : IsLeastAO G C) (top : TopForm G C) (nonempty : ∃ a b, G.Adj a b)
    (S : Finset (Sym2 (Fin n))) (c : ℕ→Fin n) (js : List ℕ) (order : js.Pairwise (· > ·))
    (dirty : ∀ j∈js, j∈junk G C)
    (hot : ∀ j∈js, gateVal n C j (pairInput (c j) (c j))=true)
    (cent : ∀ j∈js, ∀ e∈S∩gammaE G C j, c j∈e) :
    js.length≤2*(Ustar G C \ S).card := by
  classical
  let D := dropMany n c js C
  have ok (j) (hj : j∈js) : j<C.gates.length := Finset.mem_range.mp (Finset.mem_filter.mp (dirty j hj)).1
  have out : C.output<n+C.size := by
    obtain ⟨u,v,uv⟩ := nonempty
    have on : circuitFun n C (pairInput u v)=true := (congrFun least.2.1 _).trans
      ((primeEdge _).mpr ⟨u,v,uv,by simp [pairInput],by simp [pairInput]⟩)
    by_contra! invalid
    exact Bool.false_ne_true ((val_ge List.length_ofFn invalid).symm.trans on)
  have legal := batch c (fun _ _=>True) (fun _=>trivial) (fun _ _ _ _ _=>trivial)
    (fun _ _ _ _ _ _=>trivial) js order C least.1 ok (fun _=>false) (fun _ _=>trivial)
  have dOut := validOut c js order C ok out
  let M := Ustar G C \ S
  let es := M.toList.map ends
  have yes (e : Sym2 (Fin n)) : s((ends e).1,(ends e).2)=e := Classical.choose_spec (pairExists e)
  have sz : es.length=M.card := by simp [es]
  obtain ⟨B,ba,_,bs,be⟩ := patchFamily D legal.1 dOut es
  have rep : circuitFun n B=graphFun G ∅ := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [be]
    constructor
    · rintro (d|⟨t,tm,ut,vt⟩)
      · exact (congrFun least.2.1 x) ▸ cutDominated C least.1 c js order ok hot x d
      · obtain ⟨e,em,rfl⟩ := List.mem_map.mp tm
        have mi : e∈M := Finset.mem_toList.mp em
        have edge : e∈G.edgeFinset := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp mi).1).1
        have adj : G.Adj (ends e).1 (ends e).2 := SimpleGraph.mem_edgeFinset.mp ((yes e) ▸ edge)
        exact (primeEdge _).mpr ⟨_,_,adj,ut,vt⟩
    · intro h
      obtain ⟨u,v,uv,ux,vx⟩ := (primeEdge _).mp h
      have edge : s(u,v)∈G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr uv
      have pc : circuitFun n C (pairInput u v)=true := (congrFun least.2.1 _).trans
        ((primeEdge _).mpr ⟨u,v,uv,by simp [pairInput],by simp [pairInput]⟩)
      by_cases mem : s(u,v)∈M
      · right
        refine ⟨ends s(u,v),List.mem_map.mpr ⟨s(u,v),Finset.mem_toList.mpr mem,rfl⟩,?_⟩
        rcases Sym2.eq_iff.mp (yes s(u,v)) with ⟨a,b⟩|⟨a,b⟩ <;> simp only [a,b] <;> exact ⟨by assumption,by assumption⟩
      · left
        apply wire_mono legal.1 _ _ (pairBelow ux vx) D.output
        by_cases sel : s(u,v)∈S
        · exact (cutSelected G C least.1 c js order ok S hot cent u v uv sel).symm.trans pc
        · have star : s(u,v)∈starEdges G C := by
            by_contra ns
            exact mem (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨edge,ns⟩,sel⟩)
          exact allStars G C least top c js order dirty u v star
  have cb := least.2.2 B ba rep
  have count : D.size+js.length=C.size := legal.2.1
  change js.length≤2*M.card
  omega

end Pivot17171
namespace Pivot17171
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.EdgeOwnership

noncomputable def discrepancies {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Circuit) (c : ℕ→Fin n) (js : List ℕ) : Finset (Sym2 (Fin n)) := by
  classical
  exact (Ustar G C).filter (fun e => ∃ j∈js, e∈gammaE G C j ∧ c j∉e)

theorem chargeDiscrepancies {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (least : IsLeastAO G C) (top : TopForm G C) (nonempty : ∃ a b, G.Adj a b)
    (c : ℕ→Fin n) (js : List ℕ) (order : js.Pairwise (· > ·))
    (dirty : ∀ j∈js, j∈junk G C)
    (hot : ∀ j∈js, gateVal n C j (pairInput (c j) (c j))=true) :
    js.length≤2*(discrepancies G C c js).card := by
  classical
  let Q := discrepancies G C c js
  let S := Ustar G C \ Q
  have cent (j) (hj : j∈js) (e) (he : e∈S∩gammaE G C j) : c j∈e := by
    obtain ⟨es,ej⟩ := Finset.mem_inter.mp he
    obtain ⟨eu,en⟩ := Finset.mem_sdiff.mp es
    by_contra miss
    exact en (Finset.mem_filter.mpr ⟨eu,j,hj,ej,miss⟩)
  have eq : Ustar G C \ S=Q := by
    ext e
    have sub : e∈Q → e∈Ustar G C := fun h => (Finset.mem_filter.mp h).1
    simp only [S,Finset.mem_sdiff]
    tauto
  have E := chargeHot G C least top nonempty S c js order dirty hot cent
  rw [eq] at E
  exact E

end Pivot17171
namespace Pivot17171
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity PEqualNP.EdgeOwnership
open PEqualNP.MetaComplexity.NestedCover

theorem appendTwo {n : ℕ} (D : Circuit) (ao : IsAO2 n D) (join : Bool) (a b : ℕ)
    (ha : a<n+D.size) (hb : b<n+D.size) :
    ∃ B : Circuit, IsAO2 n B ∧ B.output<n+B.size ∧ B.size=D.size+1 ∧
      (∀ (x : Fin n→Bool) (i : ℕ), i<n+D.size → val B (List.ofFn x) i=val D (List.ofFn x) i) ∧
      ∀ x : Fin n→Bool, circuitFun n B x =
        if join then val D (List.ofFn x) a || val D (List.ofFn x) b
        else val D (List.ofFn x) a && val D (List.ofFn x) b := by
  let g : Gate := ⟨if join then .or else .and, [a,b]⟩
  have back : ∀ i∈g.inputs, i<n+D.size := by
    intro i hi
    rcases (show i=a ∨ i=b by simpa [g] using hi) with rfl|rfl <;> assumption
  have ok : g.op=.and ∨ g.op=.or := by cases join <;> simp [g]
  have sz : (snoc n D g).size=D.size+1 := by simp [snoc,Circuit.size]
  refine ⟨snoc n D g,snocA ao g ok rfl back,?_,sz,fun x i hi=>snocOld D g x i hi,?_⟩
  · change n+D.size<n+(snoc n D g).size
    omega
  · intro x
    rw [snocEval D g x back]
    cases join <;> simp [g,GateOp.eval]

end Pivot17171
namespace Common17171
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity
open Pivot17171 PEqualNP.EdgeOwnership PEqualNP.MetaComplexity.NestedCover
abbrev Sig (n : ℕ) := (Fin n→Bool)→Bool
def wire {n} (D : Circuit) (w : ℕ) : Sig n := fun x=>val D (List.ofFn x) w
def Have {n} (D : Circuit) (a : Sig n) := ∃ w<n+D.size, wire D w = a
def Keeps (n) (D B : Circuit) := ∀ f : Sig n, Have D f → Have B f
def bop {n} (op : Bool) (a b : Sig n) : Sig n := fun x=>if op then a x || b x else a x && b x
def mask {n} (r : Sig n) (marked : Bool) (a : Sig n) : Sig n := if marked then bop false r a else a
theorem add {n} (D : Circuit) (leg : IsAO2 n D) (op : Bool) (a b : Sig n)
    (ha : Have D a) (hb : Have D b) :
    ∃ B, IsAO2 n B ∧ B.size=D.size+1 ∧ Keeps n D B ∧ Have B (bop op a b) := by
  obtain ⟨u,hu,uv⟩ := ha
  obtain ⟨v,hv,vv⟩ := hb
  obtain ⟨B,ok,out,size,mem,calcOut⟩ := appendTwo D leg op u v hu hv
  refine ⟨B,ok,size,?_,B.output,out,?_⟩
  · rintro f ⟨w,hw,hf⟩
    refine ⟨w,by omega,?_⟩
    funext x
    exact (mem x w hw).trans (congrFun hf x)
  · funext x
    have h := calcOut x
    change wire B B.output x=(if op then wire D u x || wire D v x else wire D u x && wire D v x) at h
    simpa only [bop,uv,vv] using h

theorem maskSame {n} (r a : Sig n) (m : Bool) :
    bop false r (mask r m a)=mask r true a := by
  funext x;cases m <;> cases h : r x <;> simp [bop,mask,h]

def pass (op left right : Bool) := if op then left && right else left || right
theorem commute {n} (r a b : Sig n) (op left right : Bool) (ok : pass op left right=true) :
    bop op (mask r left a) (mask r right b) = mask r true (bop op a b) := by
  funext x
  cases op <;> cases left <;> cases right <;> cases h : r x <;> simp_all [bop,mask,pass]

theorem restore {n} (D : Circuit) (leg : IsAO2 n D) (r a b : Sig n) (op left right : Bool)
    (marked : left=true ∨ right=true) (hr : Have D r) (ha : Have D a) (hb : Have D b) :
    ∃ B,IsAO2 n B ∧ B.size=D.size+2 ∧ Keeps n D B ∧ Have B (bop op (mask r left a) (mask r right b)) := by
  by_cases together : pass op left right=true
  · obtain ⟨B,ok,size,old,ab⟩ := add D leg op a b ha hb
    obtain ⟨E,el,sz,previous,res⟩ := add B ok false r (bop op a b) (old r hr) ab
    refine ⟨E,el,by omega,fun f hf=>previous f (old f hf),?_⟩
    rw [commute r a b op left right together]
    exact res
  · cases op <;> cases left <;> cases right <;> simp_all only [pass,Bool.false_eq_true,Bool.true_eq_false,
      Bool.and_true,Bool.and_false,Bool.or_true,Bool.or_false,or_false,false_or,not_true_eq_false,not_false_eq_true,
      reduceIte, Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or]
    · obtain ⟨B,ok,size,old,rb⟩ := add D leg false r b hr hb
      obtain ⟨E,el,sz,previous,res⟩ := add B ok true a (bop false r b) (old a ha) rb
      exact ⟨E,el,by omega,fun f hf=>previous f (old f hf),res⟩
    · obtain ⟨B,ok,size,old,ra⟩ := add D leg false r a hr ha
      obtain ⟨E,el,sz,previous,res⟩ := add B ok true (bop false r a) b ra (old b hb)
      exact ⟨E,el,by omega,fun f hf=>previous f (old f hf),res⟩

inductive Instruction
 | omit
 | keep
 | clear
deriving DecidableEq

/-- An annotated physical binary gate. The two boundary cases are normal retention and a one-gate repair. -/
def Rule {n} (r : Sig n) (val : ℕ→Sig n) (marked : ℕ→Bool) (w : ℕ) : Instruction→Prop
 | .omit => marked w=true ∧ ∃ a<w, val w=bop false r (val a)
 | .keep => ∃ a<w, ∃ b<w, ∃ op : Bool, val w=bop op (val a) (val b) ∧
      ((marked w=true ∧ pass op (marked a) (marked b)=true) ∨
       (marked w=false ∧ marked a=false ∧ marked b=false))
 | .clear => marked w=false ∧ ∃ a<w, ∃ b<w, ∃ op : Bool, val w=bop op (val a) (val b) ∧
      (marked a=true ∨ marked b=true)

def weight : Instruction→ℕ
 | .omit => 0
 | .keep => 1
 | .clear => 2
def rawSignal {n} (i : Fin n) : Sig n := fun x=>x i
theorem compile {n k : ℕ} (val : ℕ→Sig n) (mark : ℕ→Bool) (r : ℕ) (ins : ℕ→Instruction)
    (raw : ∀ i : Fin n, val i.val=rawSignal i) (base : ∀ i<n, mark i=false)
    (cleanR : mark r=false)
    (available : ∀ j<k, ins j=.clear → r<n+j)
    (rules : ∀ j<k, Rule (val r) val mark (n+j) (ins j)) :
    ∃ D : Circuit, IsAO2 n D ∧ D.size=(∑j∈Finset.range k, weight (ins j)) ∧
      ∀ w<n+k, ∃ z : Sig n, Have D z ∧ val w=mask (val r) (mark w) z := by
  induction k with
  | zero =>
    let B : Circuit := ⟨[],0⟩
    have leg : IsAO2 n B := by simp [B,IsAO2,AndOrOnly,ReadsBack]
    refine ⟨B,leg,by simp [B,Circuit.size],?_⟩
    intro w hw
    have lt : w<n := by omega
    let i : Fin n := ⟨w,lt⟩
    refine ⟨rawSignal i,⟨w,by simpa [B,Circuit.size] using lt,?_⟩,?_⟩
    · funext x
      exact Pivot17171.val_ofFn B x i
    · simpa only [base w lt,mask, Bool.false_eq_true,if_false] using raw i
  | succ k ih =>
    obtain ⟨D,leg,sz,has⟩ := ih (fun j hj => available j (by omega)) (fun j hj => rules j (by omega))
    have extend (B : Circuit) (el : IsAO2 n B) (cost : B.size=D.size+weight (ins k))
        (old : Keeps n D B) (z : Sig n) (hz : Have B z) (ev : val (n+k)=mask (val r) (mark (n+k)) z) :
        ∃ B : Circuit, IsAO2 n B ∧ B.size=∑j∈Finset.range (k+1),weight (ins j) ∧
          ∀ w<n+(k+1), ∃ t : Sig n, Have B t ∧ val w=mask (val r) (mark w) t := by
      refine ⟨B,el,by rw [Finset.sum_range_succ,←sz];exact cost,?_⟩
      intro w hw
      by_cases h : w<n+k
      · obtain ⟨t,ht,eq⟩ := has w h
        exact ⟨t,old t ht,eq⟩
      · have equal : w=n+k := by omega
        subst w
        exact ⟨z,hz,ev⟩
    have rule := rules k (Nat.lt_succ_self k)
    cases ty : ins k with
    | «omit» =>
      rw [ty] at rule
      obtain ⟨mw,a,lt,v⟩ := rule
      obtain ⟨z,hz,ae⟩ := has a lt
      apply extend D leg (by simp [ty,weight]) (fun _ h=>h) z hz
      rw [v,ae,mw,maskSame]
    | keep =>
      rw [ty] at rule
      obtain ⟨a,al,b,bl,op,v,m⟩ := rule
      obtain ⟨x,hx,ae⟩ := has a al
      obtain ⟨y,hy,be⟩ := has b bl
      obtain ⟨B,el,price,old,found⟩ := add D leg op x y hx hy
      apply extend B el (by simpa [ty,weight] using price) old (bop op x y) found
      rw [v,ae,be]
      rcases m with ⟨mw,both⟩|⟨mw,ma,mb⟩
      · rw [mw,commute (val r) x y op (mark a) (mark b) both]
      · simp [mw,ma,mb,mask]
    | «clear» =>
      rw [ty] at rule
      obtain ⟨mw,a,al,b,bl,op,v,marked⟩ := rule
      obtain ⟨x,hx,ae⟩ := has a al
      obtain ⟨y,hy,be⟩ := has b bl
      obtain ⟨t,ht,rt⟩ := has r (available k (Nat.lt_succ_self k) ty)
      have hr : Have D (val r) := by simpa [rt,cleanR,mask] using ht
      obtain ⟨B,el,price,old,found⟩ := restore D leg (val r) x y op (mark a) (mark b) marked hr hx hy
      apply extend B el (by simpa [ty,weight] using price) old _ found
      rw [v,ae,be]
      simp [mw,mask]

theorem sumPrice (ins : ℕ→Instruction) (k : ℕ) :
    (∑j∈Finset.range k,weight (ins j))+((Finset.range k).filter fun j=>ins j=.omit).card =
      k+((Finset.range k).filter fun j=>ins j=.clear).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have rg : Finset.range (k+1)=insert k (Finset.range k) := by
      ext j
      simp only [Finset.mem_range,Finset.mem_insert]
      omega
    rw [Finset.sum_range_succ,rg]
    cases hi : ins k <;> simp [weight,hi,Finset.filter_insert,Finset.card_insert_of_notMem,
      show k∉Finset.range k from Finset.notMem_range_self] <;> omega

theorem leastCharge {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Circuit) (least : IsLeastAO G C) (r : ℕ) (mark : ℕ→Bool) (ins : ℕ→Instruction)
    (okOut : C.output<n+C.size) (out : mark C.output=false) (initial : ∀ i<n,mark i=false)
    (cleanR : mark r=false) (avail : ∀j<C.size,ins j=.clear → r<n+j)
    (rules : ∀j<C.size, Rule (wire (n:=n) C r) (wire C) mark (n+j) (ins j)) :
    ((Finset.range C.size).filter fun j=>ins j=.omit).card ≤
      ((Finset.range C.size).filter fun j=>ins j=.clear).card := by
  have raw : ∀i : Fin n, wire C i.val=rawSignal i := fun i=>funext (fun x=>Pivot17171.val_ofFn C x i)
  obtain ⟨D,leg,count,found⟩ := compile (wire C) mark r ins raw initial cleanR avail rules
  obtain ⟨z,⟨w,valid,sem⟩,ev⟩ := found C.output okOut
  have orig : wire (n:=n) C C.output=z := by simpa [out,mask] using ev
  let B : Circuit := ⟨D.gates,w⟩
  have repr : circuitFun n B=NestedCover.graphFun G ∅ := by
    calc
      circuitFun n B = wire D w := rfl
      _ = z := sem
      _ = wire C C.output := orig.symm
      _ = _ := least.2.1
  have lower := least.2.2 B (show IsAO2 n B from leg) repr
  change C.size≤D.size at lower
  have eq := sumPrice ins C.size
  omega
end Common17171
namespace Paid4081
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm PEqualNP.EdgeOwnership PEqualNP.Outside.L_meta_1491
lemma orIn_iff_reach {n : ℕ} {C : Circuit} (p : ℕ) (u : Fin n) :
    u ∈ PEqualNP.TopForm.orIn n C p ↔ Relation.ReflTransGen (S90.OrStep n C) p u.val :=
  ⟨S90.mem_orIn_reach u, S90.reach_mem_orIn u⟩

lemma orIn_input {n : ℕ} (C : Circuit) (w : ℕ) (hw : w < n) :
    (PEqualNP.TopForm.orIn n C w).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [orIn_iff_reach] at ha hb
  have h1 : ∀ c : Fin n, Relation.ReflTransGen (S90.OrStep n C) w c.val → c.val = w := by
    intro c hc
    rcases Relation.ReflTransGen.cases_head hc with h | ⟨d, hd, _⟩
    · exact h.symm
    · obtain ⟨k, _, h3, _⟩ := hd
      omega
  exact Fin.ext ((h1 a ha).trans (h1 b hb).symm)

lemma orIn_gate {n : ℕ} (C : Circuit) (k : ℕ) (u : Fin n) :
    u ∈ PEqualNP.TopForm.orIn n C (n + k) ↔ k < C.gates.length ∧
      (gateAt C k).op = GateOp.or ∧ ∃ w ∈ (gateAt C k).inputs, w < n + k ∧
        u ∈ PEqualNP.TopForm.orIn n C w := by
  rw [orIn_iff_reach]
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨d, hd, hr⟩
    · have := u.isLt
      omega
    · obtain ⟨k', hk', he, hop, hin, hlt⟩ := hd
      have hkk : k' = k := by omega
      subst hkk
      exact ⟨hk', hop, d, hin, hlt, (orIn_iff_reach d u).2 hr⟩
  · rintro ⟨hk, hop, w, hw, hlt, hu⟩
    exact Relation.ReflTransGen.head ⟨k, hk, rfl, hop, hw, hlt⟩ ((orIn_iff_reach w u).1 hu)



end Paid4081
namespace Common17171
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity PEqualNP.EdgeOwnership
open PEqualNP.Outside.L_meta_1491 PEqualNP.MetaComplexity.NestedCover
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)

attribute [local instance] PEqualNP.MetaComplexity.NestedCover.gateOpDecEq

def op (j : ℕ) := decide ((gateAt C j).op=.or)
theorem gateData (ao : IsAO2 n C) (j : ℕ) (hj : j<C.size) :
    opnd C j 0<n+j ∧ opnd C j 1<n+j ∧
    (gateAt C j).inputs=[opnd C j 0,opnd C j 1] ∧
    wire (n:=n) C (n+j)=bop (op C j) (wire C (opnd C j 0)) (wire C (opnd C j 1)) := by
  obtain ⟨a,b,eq⟩ := List.length_eq_two.mp (ao.2.2 _ (S90.gateAt_mem hj))
  have a0 : opnd C j 0=a := by simp [opnd,eq]
  have b1 : opnd C j 1=b := by simp [opnd,eq]
  rw [a0,b1]
  have al := ao.2.1 j hj a (by simp [eq])
  have bl := ao.2.1 j hj b (by simp [eq])
  refine ⟨al,bl,eq,?_⟩
  funext x
  change Pivot17171.val C (List.ofFn x) (n+j) = _
  rw [Pivot17171.val_gate (n:=n) (by simp) hj,eq]
  rcases ao.1 _ (S90.gateAt_mem hj) with andGate|orGate
  · simp [andGate,op,bop,wire,al,bl,GateOp.eval]
  · simp [orGate,op,bop,wire,al,bl,GateOp.eval]

noncomputable def paint (r : ℕ) (S : Finset ℕ) (w : ℕ) : Bool :=
  if w≤r ∨ w<n then false else
  let j:=w-n
  if j≥C.size then false else
  if j∈S then true else
  if BelowF G C j then false else
  if ha : opnd C j 0<w then
    if hb : opnd C j 1<w then pass (op C j) (paint r S (opnd C j 0)) (paint r S (opnd C j 1))
    else false
  else false
termination_by w

theorem paintLow (r) (S : Finset ℕ) (w) (h : w≤r ∨ w<n) : paint G C r S w=false := by
  rw [paint,if_pos h]
theorem paintAt (ao : IsAO2 n C) (r) (S : Finset ℕ) (j) (hj : j<C.size) (later : r<n+j) :
    paint G C r S (n+j) = if j∈S then true else if BelowF G C j then false else
      pass (op C j) (paint G C r S (opnd C j 0)) (paint G C r S (opnd C j 1)) := by
  have gates := gateData C ao j hj
  rw [paint]
  simp only [show ¬(n+j≤r ∨ n+j<n) by omega,if_false,Nat.add_sub_cancel_left,
    Nat.not_le_of_gt hj, gates.1,gates.2.1,dif_pos]

theorem paintedRaw (ao : IsAO2 n C) (r) (S : Finset ℕ) (dirty : S⊆junk G C) (w : ℕ)
    (hot : paint G C r S w=true) :
    ∃ j<C.size,w=n+j ∧ ¬BelowF G C j ∧ orIn n C w=∅ := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    have low : ¬(w≤r ∨ w<n) := fun h=>Bool.noConfusion ((paintLow G C r S w h).symm.trans hot)
    obtain ⟨j,eq⟩ : ∃j,w=n+j := ⟨w-n,by omega⟩
    subst w
    have hj : j<C.size := by
      by_contra! no
      rw [paint] at hot
      simp [low,no] at hot
    have data := gateData C ao j hj
    have on := (paintAt G C ao r S j hj (by omega)).symm.trans hot
    have emptyAnd (opAnd : (gateAt C j).op=.and) : orIn n C (n+j)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have isOr := ((Paid4081.orIn_gate C j v).mp hv).2.1
      rw [opAnd] at isOr
      contradiction
    by_cases sel : j∈S
    · obtain ⟨_,andGate,_,x,on,off⟩ := Finset.mem_filter.mp (dirty sel)
      exact ⟨j,hj,rfl,fun below=>Bool.noConfusion (off.symm.trans (below x on)),emptyAnd andGate⟩
    have bad : ¬BelowF G C j := by intro clean;simp [sel,clean] at on
    refine ⟨j,hj,rfl,bad,?_⟩
    rcases ao.1 _ (S90.gateAt_mem hj) with a|o
    · exact emptyAnd a
    · have both : paint G C r S (opnd C j 0)=true ∧ paint G C r S (opnd C j 1)=true := by
        simpa [sel,bad,pass,op,o] using on
      obtain ⟨_,_,_,_,ea⟩ := ih _ data.1 both.1
      obtain ⟨_,_,_,_,eb⟩ := ih _ data.2.1 both.2
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨_,_,p,mem,_,inp⟩ := (Paid4081.orIn_gate C j q).mp hq
      rw [data.2.2.1] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · simp [ea] at inp
      · simp [eb] at inp

def design (S : Finset ℕ) (tag : ℕ→Bool) (j : ℕ) : Instruction :=
  if j∈S then .omit else if tag (n+j)=false ∧ (tag (opnd C j 0)=true ∨ tag (opnd C j 1)=true) then .clear else .keep

theorem gateRule (ao : IsAO2 n C) (r) (S : Finset ℕ) (dirty : S⊆junk G C)
    (shared : ∀ j∈S,r∈(gateAt C j).inputs) (j) (hj : j<C.size) :
    Rule (wire (n:=n) C r) (wire C) (paint G C r S) (n+j) (design (n:=n) C S (paint G C r S) j) := by
  let t:=paint G C r S
  let a:=opnd C j 0
  let b:=opnd C j 1
  have dt := gateData C ao j hj
  change a<n+j ∧ b<n+j ∧ (gateAt C j).inputs=[a,b] ∧ _ at dt
  by_cases s : j∈S
  · have andGate := (Finset.mem_filter.mp (dirty s)).2.1
    have loc := shared j s
    have lt := ao.2.1 j hj r loc
    have tag : t (n+j)=true := by simp [t,paintAt G C ao r S j hj lt,s]
    simp only [design,s,if_true,Rule]
    refine ⟨tag,?_⟩
    rw [dt.2.2.1] at loc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at loc
    rcases loc with h|h
    · refine ⟨b,dt.2.1,?_⟩
      simpa [op,andGate,h,a,b] using dt.2.2.2
    · refine ⟨a,dt.1,?_⟩
      rw [dt.2.2.2]
      funext x
      simp [bop,op,andGate,h,a,b,Bool.and_comm]
  · by_cases marked : t a=true ∨ t b=true
    · have later : r<n+j := by
        rcases marked with hit|hit
        · by_contra! le
          exact Bool.noConfusion ((paintLow G C r S a (Or.inl (by omega))).symm.trans hit)
        · by_contra! le
          exact Bool.noConfusion ((paintLow G C r S b (Or.inl (by omega))).symm.trans hit)
      by_cases tagged : t (n+j)=true
      · have on := (paintAt G C ao r S j hj later).symm.trans tagged
        have good : ¬BelowF G C j := by intro bad;simp [s,bad] at on
        have p : pass (op C j) (t a) (t b)=true := by simpa [s,good] using on
        change Rule _ _ t (n+j) (design (n:=n) C S t j)
        simp only [design,s,if_false,tagged,Bool.true_eq_false,false_and,Rule]
        exact ⟨a,dt.1,b,dt.2.1,op C j,dt.2.2.2,Or.inl ⟨tagged,p⟩⟩
      · have off : t (n+j)=false := Bool.eq_false_iff.mpr tagged
        change Rule _ _ t (n+j) (design (n:=n) C S t j)
        rw [design,if_neg s,if_pos (show t (n+j)=false ∧ _ from ⟨off,marked⟩)]
        exact ⟨off,a,dt.1,b,dt.2.1,op C j,dt.2.2.2,marked⟩
    · have fa : t a=false := Bool.eq_false_iff.mpr (fun h=>marked (Or.inl h))
      have fb : t b=false := Bool.eq_false_iff.mpr (fun h=>marked (Or.inr h))
      have fw : t (n+j)=false := by
        by_cases early : n+j≤r
        · exact paintLow G C r S _ (Or.inl early)
        · rw [show t (n+j)=_ from paintAt G C ao r S j hj (by omega)]
          have aa : paint G C r S (opnd C j 0)=false := fa
          have bb : paint G C r S (opnd C j 1)=false := fb
          by_cases cl : BelowF G C j <;> cases o : op C j <;> simp [s,cl,pass,o,aa,bb]
      change Rule _ _ t (n+j) (design (n:=n) C S t j)
      have notClear : ¬(t (n+j)=false ∧ (t a=true ∨ t b=true)) := fun h=>marked h.2
      rw [design,if_neg s,if_neg notClear]
      exact ⟨a,dt.1,b,dt.2.1,op C j,dt.2.2.2,Or.inr ⟨fw,fa,fb⟩⟩
end Common17171
namespace Common17171
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity
open PEqualNP.EdgeOwnership PEqualNP.Outside.L_meta_1491 PEqualNP.MetaComplexity.NestedCover
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
theorem clearData {S : Finset ℕ} {t : ℕ→Bool} {j : ℕ} (h : design (n:=n) C S t j=.clear) :
    j∉S ∧ t (n+j)=false ∧ ∃ b : Fin 2,t (opnd C j b)=true := by
  by_cases s : j∈S
  · simp [design,s] at h
  by_cases z : t (n+j)=false ∧ (t (opnd C j 0)=true ∨ t (opnd C j 1)=true)
  · refine ⟨s,z.1,?_⟩
    rcases z.2 with a|b
    · exact ⟨0,a⟩
    · exact ⟨1,b⟩
  · simp [design,s,z] at h
theorem exit (ao : IsAO2 n C) (r) (S : Finset ℕ) (dirty : S⊆junk G C)
    (j) (hj : j<C.size) (clear : design (n:=n) C S (paint G C r S) j=.clear) :
    j∈(orN G C \ lam G C) ∪ centreless G C := by
  classical
  obtain ⟨notS,off,b,hb⟩ := clearData C clear
  have dt := gateData C ao j hj
  have member : opnd C j b∈(gateAt C j).inputs := by rw [dt.2.2.1];fin_cases b <;> simp
  have earlier := ao.2.1 j hj _ member
  obtain ⟨k,hk,loc,bad,empty⟩ := paintedRaw G C ao r S dirty _ hb
  have later : r<n+j := by
    by_contra! he
    exact Bool.noConfusion ((paintLow G C r S _ (Or.inl (by omega))).symm.trans hb)
  have emptyside : side (n:=n) C j b=∅ := empty
  rcases ao.1 _ (S90.gateAt_mem hj) with an|orr
  · have clean : BelowF G C j := by
      by_contra h
      have p := paintAt G C ao r S j hj later
      have any : paint G C r S (opnd C j 0)=true ∨ paint G C r S (opnd C j 1)=true := by
        fin_cases b
        · exact Or.inl hb
        · exact Or.inr hb
      have trueTag : paint G C r S (n+j)=true := by simpa [p,notS,h,pass,op,an] using any
      exact Bool.noConfusion (off.symm.trans trueTag)
    have top : j∈tops G C := by
      simp only [tops,gatesWhere,Finset.mem_filter,Finset.mem_range]
      exact ⟨hj,an,clean⟩
    apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨top,?_⟩
    fin_cases b
    · exact Or.inl emptyside
    · exact Or.inr emptyside
  · have unclean : ¬BelowF G C j := by
      intro cl
      apply bad
      intro x kOn
      apply cl
      apply (S90.val_or (n:=n) (x:=List.ofFn x) (by simp) hj orr).mpr
      exact ⟨opnd C j b,member,earlier,by rw [loc];exact kOn⟩
    have orNmem : j∈orN G C := by
      simp only [orN,gatesWhere,Finset.mem_filter,Finset.mem_range]
      exact ⟨hj,orr,unclean⟩
    refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨orNmem,?_⟩)
    intro lamj
    obtain ⟨_,first,second,_⟩ := Finset.mem_filter.mp lamj
    fin_cases b
    · rw [empty] at first
      exact Finset.not_nonempty_empty first
    · rw [empty] at second
      exact Finset.not_nonempty_empty second

theorem commonInputBound (least : IsLeastAO G C) (positive : ∃ a b,G.Adj a b)
    (r : ℕ) (S : Finset ℕ) (dirty : S⊆junk G C) (shared : ∀j∈S,r∈(gateAt C j).inputs) :
    S.card ≤ (orN G C \ lam G C).card+(centreless G C).card := by
  classical
  let t:=paint G C r S
  let ins:=design (n:=n) C S t
  have valid : C.output<n+C.size := by
    by_contra! h
    obtain ⟨u,v,ed⟩ := positive
    have before := (congrFun least.2.1 (pairInput u v)).trans ((S90.graphFun_pair G u v).mpr ed)
    have wrong := Pivot17171.val_ge (C:=C) (x:=List.ofFn (pairInput u v)) (by simp) h
    exact Bool.noConfusion (wrong.symm.trans before)
  have clearOut : t C.output=false := by
    cases e : t C.output with
    | false => rfl
    | true =>
      obtain ⟨j,_,addr,bad,_⟩ := paintedRaw G C least.1 r S dirty _ e
      exfalso
      apply bad
      intro x hit
      have eq : circuitFun n C x=gateVal n C j x := by
        change Pivot17171.val C _ C.output=Pivot17171.val C _ (n+j)
        rw [addr]
      exact (congrFun least.2.1 x) ▸ (eq.symm.trans hit)
  have avail (j) (hj : j<C.size) (fix : ins j=.clear) : r<n+j := by
    obtain ⟨_,_,b,on⟩ := clearData C fix
    have dt := gateData C least.1 j hj
    have earlier : opnd C j b<n+j := by
      fin_cases b
      · exact dt.1
      · exact dt.2.1
    by_contra! h
    exact Bool.noConfusion ((paintLow G C r S _ (Or.inl (by omega))).symm.trans on)
  have price := leastCharge G C least r t ins valid clearOut
    (fun i hi=>paintLow G C r S i (Or.inr hi)) (paintLow G C r S r (Or.inl (le_refl _)))
    avail (gateRule G C least.1 r S dirty shared)
  have rem : S⊆(Finset.range C.size).filter (fun j=>ins j=.omit) := by
    intro j js
    obtain ⟨len,_⟩ := Finset.mem_filter.mp (dirty js)
    exact Finset.mem_filter.mpr ⟨len,by simp [ins,design,js]⟩
  have other : (Finset.range C.size).filter (fun j=>ins j=.clear) ⊆ (orN G C \ lam G C)∪centreless G C := by
    intro j h
    obtain ⟨l,cl⟩ := Finset.mem_filter.mp h
    exact exit G C least.1 r S dirty j (Finset.mem_range.mp l) cl
  exact ((Finset.card_le_card rem).trans price).trans ((Finset.card_le_card other).trans (Finset.card_union_le ..))
end Common17171

namespace Common17171
open PEqualNP.MetaComplexity.NestedCover PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity PEqualNP.EdgeOwnership
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)

/-- Each selected edge is assigned a physical owner. Only the owners with a
second assigned edge must read the common signal. The other dirty gates
and the remainder of the circuit are unrestricted. -/
theorem ownerPairBound (least : IsLeastAO G C) (positive : ∃ a b,G.Adj a b)
    (r : ℕ) (E : Finset (Sym2 (Fin n))) (A : Finset ℕ) (dirty : A⊆junk G C)
    (owner : Sym2 (Fin n)→ℕ) (into : ∀e∈E,owner e∈A)
    (short : ∀ j∈A, (E.filter (fun e=>owner e=j)).card ≤ 2)
    (shared : ∀ j∈A, 2 ≤ (E.filter (fun e=>owner e=j)).card → r∈(gateAt C j).inputs) :
    E.card ≤ 2*(centreless G C).card+A.card+(orN G C \ lam G C).card := by
  classical
  let f := fun j=> E.filter (fun e=>owner e=j)
  let H := A.filter (fun j=>2≤(f j).card)
  have dir : H⊆junk G C := fun _ h=>dirty (Finset.mem_filter.mp h).1
  have bound := commonInputBound G C least positive r H dir
    (fun j h=>shared j (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)
  have incl : E⊆(A\H).biUnion f ∪ H.biUnion f := by
    intro e he
    have eg : e∈f (owner e) := Finset.mem_filter.mpr ⟨he,rfl⟩
    by_cases h : owner e∈H
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨owner e,h,eg⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨owner e,Finset.mem_sdiff.mpr ⟨into _ he,h⟩,eg⟩)
  have left : ((A\H).biUnion f).card ≤ (A\H).card := by
    apply Finset.card_biUnion_le.trans
    calc
      (∑j∈A\H,(f j).card) ≤ ∑j∈A\H,1 := Finset.sum_le_sum (by
        intro j hj
        obtain ⟨ja,jh⟩ := Finset.mem_sdiff.mp hj
        by_contra! large
        exact jh (Finset.mem_filter.mpr ⟨ja,by omega⟩))
      _ = _ := by simp
  have right : (H.biUnion f).card ≤ 2*H.card := by
    apply Finset.card_biUnion_le.trans
    calc
      (∑j∈H,(f j).card) ≤ ∑j∈H,2 := Finset.sum_le_sum (fun j hj=>short j (Finset.mem_filter.mp hj).1)
      _ = _ := by simp [Nat.mul_comm]
  have partition := Finset.card_sdiff_add_card_eq_card (show H⊆A from Finset.filter_subset ..)
  have total := (Finset.card_le_card incl).trans (Finset.card_union_le ..)
  omega

end Common17171
