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
