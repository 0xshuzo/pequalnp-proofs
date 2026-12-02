import Mathlib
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


namespace First4081
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.TopForm PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge
open PEqualNP.Outside.L_meta_1491.S90

theorem direct {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (ao : IsAO2 n C) (top : TopForm G C) (g : ℕ) (jg : g∈junk G C)
    (u v : Fin n) (on : gateVal n C g (pairInput u v)=true)
    (first : ∀ h∈junk G C, h < g → gateVal n C h (pairInput u v)=false) :
    ∀ b : Fin 2, u∈side (n:=n) C g b ∨ v∈side (n:=n) C g b := by
  classical
  obtain ⟨gl,dirty⟩ := Finset.mem_filter.mp jg
  have hg := Finset.mem_range.mp gl
  have op : (gateAt C g).op=.and := dirty.1
  obtain ⟨a,b,eq⟩ := List.length_eq_two.mp (ao.2.2 _ (gateAt_mem hg))
  intro t
  let w := opnd C g t
  have win : w∈(gateAt C g).inputs := by fin_cases t <;> simp [w,opnd,eq]
  obtain ⟨before,valw⟩ := (val_and (n:=n) (by simp) hg op).mp on w win
  rcases operand_trace (C:=C) u v w valw with ⟨p,hp,reach⟩|⟨h,hl,notOr,reach,valh⟩
  · have inSide := reach_mem_orIn p reach
    rcases hp with rfl|rfl
    · exact Or.inl inSide
    · exact Or.inr inSide
  · have hand : (gateAt C h).op=.and := (ao.1 _ (gateAt_mem hl)).resolve_right notOr
    have cone := operand_cone hg win before reach
    have notBelow : ¬BelowF G C h := fun below => top h hl g hg hand below op cone
    have dirtyH : IsDirtyAnd n G C h := by
      unfold IsDirtyAnd IsDirty
      refine ⟨hand,hl,?_⟩
      by_contra no
      apply notBelow
      intro x valx
      by_contra out
      exact no ⟨x,valx,Bool.eq_false_iff.mpr out⟩
    have mem : h∈junk G C := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,dirtyH⟩
    have le := orStep_le reach
    have off := first h mem (by omega)
    exact False.elim (Bool.noConfusion (off.symm.trans valh))

theorem fire_of_ports {n : ℕ} (C : Circuit) (ao : IsAO2 n C) (g : ℕ) (gl : g < C.gates.length)
    (op : (gateAt C g).op=.and) (u v : Fin n)
    (hit : ∀ b : Fin 2, u∈side (n:=n) C g b ∨ v∈side (n:=n) C g b) :
    gateVal n C g (pairInput u v)=true := by
  obtain ⟨a,b,eq⟩ := List.length_eq_two.mp (ao.2.2 _ (gateAt_mem gl))
  apply (val_and (n:=n) (by simp) gl op).mpr
  intro w mem
  refine ⟨ao.2.1 g gl w mem,?_⟩
  have k : ∃ k : Fin 2, opnd C g k=w := by
    rw [eq] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨0,by simp [opnd,eq]⟩
    · exact ⟨1,by simp [opnd,eq]⟩
  obtain ⟨k,rfl⟩ := k
  rcases hit k with h|h
  · exact reach_var_val _ _ u (mem_orIn_reach u h) ((pairInput_true u v u).mpr (Or.inl rfl))
  · exact reach_var_val _ _ v (mem_orIn_reach v h) ((pairInput_true u v v).mpr (Or.inr rfl))

end First4081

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



theorem cross {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (least : IsLeastAO G C) (free : NoFourCycle G) (a : ℕ) (ha : a∈tops G C)
    (u v : Fin n) (hu : u∈side (n:=n) C a 0) (hv : v∈side (n:=n) C a 1) :
    s(u,v)∈G.edgeFinset ∧ s(u,v)∉Ustar G C := by
  have adj := (S90.top_facts G C free least a ha).2.1 u hu v hv
  have inside : s(u,v)∈starEdges G C := Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image.mpr ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,rfl⟩⟩
  exact ⟨SimpleGraph.mem_edgeFinset.mpr adj,fun h => (Finset.mem_sdiff.mp h).2 inside⟩

theorem lambda_anchor {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (least : IsLeastAO G C) (free : NoFourCycle G) (h : ℕ) (lamh : h∈lam G C) :
    ∃ c : Fin n, ∀ x∈orIn n C (n+h), s(c,x)∈G.edgeFinset ∧ s(c,x)∉Ustar G C := by
  obtain ⟨_,_,_,a,ha,b,sing,reach⟩ := Finset.mem_filter.mp lamh
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp sing
  have base : c∈side (n:=n) C a (1-b) := by rw [hc];simp
  refine ⟨c,?_⟩
  intro x hx
  have inleaf : x∈side (n:=n) C a b :=
    S90.reach_mem_orIn x ((S90.orReaches_reach h _ reach).1.trans (S90.mem_orIn_reach x hx))
  fin_cases b
  · change c∈side (n:=n) C a 1 at base
    have swap : s(c,x)=s(x,c) := Sym2.eq_swap
    rw [swap]
    exact cross G C least free a ha x c inleaf base
  · change c∈side (n:=n) C a 0 at base
    exact cross G C least free a ha c x base inleaf

theorem paid_or_anchor {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (least : IsLeastAO G C) (free : NoFourCycle G) (j : ℕ) (junkj : j∈junk G C) (b : Fin 2) :
    (side (n:=n) C j b).card ≤ 1 ∨
      (∃ c : Fin n, ∀ x∈side (n:=n) C j b, s(c,x)∈G.edgeFinset ∧ s(c,x)∉Ustar G C) ∨
      ∃ h∈orN G C \ lam G C, opnd C j b=n+h := by
  classical
  by_cases tiny : (side (n:=n) C j b).card ≤ 1
  · exact Or.inl tiny
  right
  let w := opnd C j b
  have wr : ¬w < n := fun low => tiny (orIn_input C w low)
  let h := w-n
  have eq : w=n+h := by dsimp [h];omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < (side (n:=n) C j b).card)
  change v∈orIn n C w at hv
  rw [eq] at hv
  obtain ⟨hl,hop,_⟩ := (orIn_gate C h v).mp hv
  by_cases isL : h∈lam G C
  · left
    obtain ⟨c,H⟩ := lambda_anchor G C least free h isL
    exact ⟨c,fun x hx => H x (by change x∈orIn n C w at hx;rw [eq] at hx;exact hx)⟩
  · right
    obtain ⟨jl,dirty⟩ := Finset.mem_filter.mp junkj
    have jlen := Finset.mem_range.mp jl
    obtain ⟨u,v,inputs⟩ := List.length_eq_two.mp (least.1.2.2 _ (S90.gateAt_mem jlen))
    have member : w∈(gateAt C j).inputs := by fin_cases b <;> simp [w,opnd,inputs]
    have bad : ¬BelowF G C h := by
      intro clean
      obtain ⟨dop,_,x,on,off⟩ := dirty
      have val := ((S90.val_and (n:=n) (by simp) jlen dop).mp on w member).2
      rw [eq] at val
      exact Bool.noConfusion (off.symm.trans (clean x val))
    have outside : h∈orN G C := by
      simp only [orN,gatesWhere,Finset.mem_filter,Finset.mem_range]
      exact ⟨hl,hop,bad⟩
    exact ⟨h,Finset.mem_sdiff.mpr ⟨outside,isL⟩,eq⟩

theorem overlap {n : ℕ} (C : Circuit) (ao : IsAO2 n C) (j : ℕ) (jl : j < C.gates.length)
    (op : (gateAt C j).op=.and) (none : ∀ v : Fin n, gateVal n C j (pairInput v v)=false) :
    Disjoint (side (n:=n) C j 0) (side (n:=n) C j 1) := by
  apply Finset.disjoint_left.mpr
  intro v a b
  have hit : ∀ i : Fin 2, v∈side (n:=n) C j i ∨ v∈side (n:=n) C j i := by
    intro i
    fin_cases i
    · exact Or.inl a
    · exact Or.inl b
  have on := First4081.fire_of_ports C ao j jl op v v hit
  exact Bool.noConfusion ((none v).symm.trans on)

end Paid4081

namespace Star17171
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm PEqualNP.EdgeOwnership
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)

theorem anchoredPair (free : NoFourCycle G) {c v w : Fin n}
    (ev : s(c,v)∈Ustar G C) (ew : s(c,w)∈Ustar G C) (ne : v ≠ w)
    (P : Finset (Fin n)) (pv : v∈P) (pw : w∈P) :
    ¬ ((P.card ≤ 1) ∨ ∃ t : Fin n, ∀ x∈P, s(t,x)∈G.edgeFinset ∧ s(t,x)∉Ustar G C) := by
  classical
  rintro (tiny|⟨t,links⟩)
  · exact ne (Finset.card_le_one.mp tiny v pv w pw)
  · have ct : c ≠ t := by rintro rfl; exact (links v pv).2 ev
    apply ne
    have common := Finset.card_le_one.mp (free c t ct)
    apply common
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp ev).1,
        SimpleGraph.mem_edgeFinset.mp (links v pv).1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp ew).1,
        SimpleGraph.mem_edgeFinset.mp (links w pw).1⟩

theorem gammaPair (j : ℕ) (v w : Fin n) (mem : s(v,w)∈gammaE G C j) :
    gateVal n C j (pairInput v w)=true := by
  obtain ⟨_,p,l,eq,fire⟩ := Finset.mem_filter.mp mem
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact fire
  · have swap : pairInput v w=pairInput w v := by funext i; simp [pairInput,or_comm]
    simpa only [swap] using fire

def firstOwn (j : ℕ) (e : Sym2 (Fin n)) : Prop :=
  e ∈ gammaE G C j ∧ ∀ h∈junk G C, h < j → e∉gammaE G C h

theorem firstPorts (least : IsLeastAO G C) (top : TopForm G C) (j : ℕ)
    (jj : j∈junk G C) (c v : Fin n) (e : s(c,v)∈Ustar G C)
    (ofst : firstOwn G C j s(c,v)) (b : Fin 2) :
    c∈side (n:=n) C j b ∨ v∈side (n:=n) C j b := by
  apply First4081.direct G C least.1 top j jj c v (gammaPair G C j c v ofst.1) _ b
  intro h hh hj
  cases val : gateVal n C h (pairInput c v) with
  | false => rfl
  | true => exact False.elim (ofst.2 h hh hj (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp e).1,c,v,rfl,val⟩))

theorem pairPort (free : NoFourCycle G) (least : IsLeastAO G C) (top : TopForm G C)
    (j : ℕ) (jj : j∈junk G C) (c v w : Fin n) (ne : v≠w)
    (ev : s(c,v)∈Ustar G C) (ew : s(c,w)∈Ustar G C)
    (fv : firstOwn G C j s(c,v)) (fw : firstOwn G C j s(c,w)) :
    gateVal n C j (pairInput c c)=true ∨
      ∃ (b : Fin 2) (h : ℕ), h∈orN G C \ lam G C ∧ opnd C j b = n+h ∧
        c∉side (n:=n) C j b ∧ v∈side (n:=n) C j b ∧ w∈side (n:=n) C j b := by
  classical
  by_cases both : ∀ b : Fin 2, c∈side (n:=n) C j b
  · obtain ⟨jl,dirty⟩ := Finset.mem_filter.mp jj
    exact Or.inl (First4081.fire_of_ports C least.1 j (Finset.mem_range.mp jl) dirty.1 c c
      (fun b => Or.inl (both b)))
  · push_neg at both
    obtain ⟨b,bc⟩ := both
    have bv := (firstPorts G C least top j jj c v ev fv b).resolve_left bc
    have bw := (firstPorts G C least top j jj c w ew fw b).resolve_left bc
    have no := anchoredPair G C free ev ew ne _ bv bw
    rcases Paid4081.paid_or_anchor G C least free j jj b with tiny|anchor|⟨h,hm,read⟩
    · exact False.elim (no (Or.inl tiny))
    · exact False.elim (no (Or.inr anchor))
    · exact Or.inr ⟨b,h,hm,read,bc,bv,bw⟩

end Star17171

namespace Star17171
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm PEqualNP.EdgeOwnership

theorem repAt {n : ℕ} (c : Fin n) (e : Sym2 (Fin n)) (he : c ∈ e) :
    ∃ v, e=s(c,v) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := e.exists_rep
  rcases Sym2.mem_iff.mp he with h|h
  · subst u; exact ⟨v,rfl⟩
  · subst v; exact ⟨u,Sym2.eq_swap⟩

end Star17171
namespace Anchor17171
variable {α : Type} [DecidableEq α]
def Admission (F : ℕ → Finset α) (O : Finset ℕ) := ∀ w,
  (F w).card ≤ 1 ∨ (∃ i<w, F w ⊆ F i) ∨
  (w∈O ∧ ∃ a<w, ∃ b<w, F w ⊆ F a ∪ F b)
theorem thinout (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O) (z : α) (N : ℕ) :
    ∃ R : Finset α, R.card ≤ (O.filter (·<N)).card ∧ z∉R ∧ ∀ i<N, (F i \ R).card ≤ 1 := by
  classical
  induction N with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨R,hR,hz,prior⟩ := ih
    have sub : O.filter (·<n) ⊆ O.filter (·<n+1) :=
      fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,by have := (Finset.mem_filter.mp hi).2;omega⟩
    have keep (small : (F n \ R).card ≤ 1) :
        ∃ R' : Finset α, R'.card ≤ (O.filter (·<n+1)).card ∧ z∉R' ∧ ∀ i<n+1, (F i \ R').card ≤ 1 :=
      ⟨R,hR.trans (Finset.card_le_card sub),hz,fun i hi => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact prior _ hi
        · exact small⟩
    by_cases tiny : (F n \ R).card ≤ 1
    · exact keep tiny
    obtain h0|⟨a,ha,hs⟩|⟨ho,a,ha,b,hb,hu⟩ := h n
    · exact keep ((Finset.card_le_card Finset.sdiff_subset).trans h0)
    · apply keep
      exact (Finset.card_le_card (Finset.sdiff_subset_sdiff hs (Finset.Subset.refl _))).trans (prior a ha)
    · have all : F n \ R ⊆ (F a \ R) ∪ (F b \ R) := by
        intro i hi
        obtain ⟨good,old⟩ := Finset.mem_sdiff.mp hi
        rcases Finset.mem_union.mp (hu good) with hx|hx
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,old⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,old⟩)
      have two : (F n \ R).card ≤ 2 :=
        (Finset.card_le_card all).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (prior a ha) (prior b hb)))
      have ex : ∃ x ∈ F n \ R, x ≠ z := by
        obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge tiny)
        by_cases h : x=z
        · exact ⟨y,hy,fun e => hxy (h.trans e.symm)⟩
        · exact ⟨x,hx,h⟩
      obtain ⟨x,hx,hne⟩ := ex
      have ns : O.filter (·<n+1) = insert n (O.filter (·<n)) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_insert]
        constructor
        · rintro ⟨hi,lt⟩
          by_cases eq : i=n
          · exact Or.inl eq
          · exact Or.inr ⟨hi,by omega⟩
        · rintro (rfl|⟨hi,lt⟩)
          · exact ⟨ho,by omega⟩
          · exact ⟨hi,by omega⟩
      have card : (O.filter (·<n+1)).card = (O.filter (·<n)).card+1 := by rw [ns];simp
      refine ⟨insert x R, (Finset.card_insert_le ..).trans (by omega), by simpa [hz] using Ne.symm hne, ?_⟩
      intro i hi
      have eq : F i \ insert x R = (F i \ R).erase x := by ext u; simp;tauto
      rw [eq]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact (Finset.card_le_card (Finset.erase_subset ..)).trans (prior _ hi)
      · rw [Finset.card_erase_of_mem hx];omega

theorem many (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O) (z : α)
    (roots : Finset ℕ) (N : ℕ) (before : ∀ i∈roots, i<N) :
    (roots.biUnion F).card ≤ O.card + roots.card := by
  classical
  obtain ⟨R,size,_,tiny⟩:=thinout F O h z N
  have contain : roots.biUnion F ⊆ R ∪ roots.biUnion (fun i=>F i \ R) := by
    intro x hx
    by_cases inR : x∈R
    · exact Finset.mem_union_left _ inR
    · obtain ⟨i,hi,hx⟩:=Finset.mem_biUnion.mp hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_sdiff.mpr ⟨hx,inR⟩⟩)
  have past := size.trans (Finset.card_filter_le ..)
  have sum : (∑i∈roots,(F i \ R).card) ≤ ∑_i∈roots,1 :=
    Finset.sum_le_sum (fun i hi=>tiny i (before i hi))
  have small := (Finset.card_biUnion_le).trans sum
  simp at small
  exact (Finset.card_le_card contain).trans ((Finset.card_union_le ..).trans (Nat.add_le_add past small))

end Anchor17171
namespace Mixed17171
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.EdgeOwnership PEqualNP.Outside.L_meta_1491
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
def leaves (E : Finset (Sym2 (Fin n))) (c : Fin n) (w : ℕ) : Finset (Fin n) :=
  (orIn n C w).filter (fun v => s(c,v) ∈ E)
def seen (R : Finset ℕ) (w : ℕ) : Prop := ∃ r∈R, Relation.ReflTransGen (S90.OrStep n C) r w
noncomputable def localSet (E : Finset (Sym2 (Fin n))) (c : Fin n) (R : Finset ℕ) (w : ℕ) : Finset (Fin n) := by
  classical
  exact if seen (n:=n) C R w then leaves C E c w else ∅
noncomputable def fees (E : Finset (Sym2 (Fin n))) (c : Fin n) (R : Finset ℕ) : Finset ℕ := by
  classical
  exact (orN G C \ lam G C).filter fun i => 2 ≤ (localSet C E c R (n+i)).card

theorem paid {E : Finset (Sym2 (Fin n))} (sub : E ⊆ Ustar G C) (least : IsLeastAO G C)
    (free : NoFourCycle G) (c : Fin n) (k : ℕ) (two : 2 ≤ (leaves C E c (n+k)).card) :
    k ∈ orN G C \ lam G C := by
  classical
  have big : 1 < (leaves C E c (n+k)).card := by omega
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp big
  obtain ⟨pi,ei⟩ := Finset.mem_filter.mp hi
  obtain ⟨pj,ej⟩ := Finset.mem_filter.mp hj
  have atgate := (Paid4081.orIn_gate C k i).mp pi
  have dirty : ¬BelowF G C k := by
    intro clean
    have on : gateVal n C k (pairInput i i) = true :=
      S90.reach_var_val (pairInput i i) (n+k) i (S90.mem_orIn_reach i pi) (S90.pairInput_left i i)
    exact G.irrefl ((S90.graphFun_pair G i i).mp (clean _ on))
  have out : k∈orN G C := by
    simp only [orN,gatesWhere,Finset.mem_filter,Finset.mem_range]
    exact ⟨atgate.1,atgate.2.1,dirty⟩
  exact Finset.mem_sdiff.mpr ⟨out,fun h => (Star17171.anchoredPair G C free (sub ei) (sub ej) ne _ pi pj)
    (Or.inr (Paid4081.lambda_anchor G C least free k h))⟩

theorem supportUnion (E : Finset (Sym2 (Fin n))) (c : Fin n) (R : Finset ℕ)
    (sub : E ⊆ Ustar G C) (least : IsLeastAO G C) (free : NoFourCycle G) :
    (R.biUnion (leaves C E c)).card ≤ R.card + (fees G C E c R).card := by
  classical
  let F := localSet C E c R
  let O := (fees G C E c R).image (fun k => n+k)
  have admission : Anchor17171.Admission F O := by
    intro w
    by_cases tiny : (F w).card ≤ 1
    · exact Or.inl tiny
    right;right
    have tw : 2 ≤ (F w).card := by omega
    have hit : seen (n:=n) C R w := by
      by_contra bad
      simp [F,localSet,bad] at tw
    have re : F w = leaves C E c w := by simp [F,localSet,hit]
    have big := tw
    rw [re] at big
    have subraw : leaves C E c w ⊆ orIn n C w := Finset.filter_subset .. 
    have outside : n≤w := by
      by_contra hn
      have q := (Finset.card_le_card subraw).trans (Paid4081.orIn_input C w (by omega))
      omega
    obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le outside
    subst w
    have bill : k ∈ fees G C E c R := Finset.mem_filter.mpr ⟨paid G C sub least free c k big,tw⟩
    have born : n+k∈O := Finset.mem_image.mpr ⟨k,bill,rfl⟩
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0 < (leaves C E c (n+k)).card)
    have label := (Paid4081.orIn_gate C k u).mp (Finset.mem_filter.mp hu).1
    obtain ⟨a,b,pars⟩ := List.length_eq_two.mp (least.1.2.2 _ (S90.gateAt_mem label.1))
    have inf (x : ℕ) (hx : x∈[a,b]) : x<n+k := least.1.2.1 k label.1 x (pars ▸ hx)
    have jump (x : ℕ) (hx : x∈[a,b]) : seen (n:=n) C R x := by
      obtain ⟨r,hr,rr⟩ := hit
      exact ⟨r,hr,rr.tail ⟨k,label.1,rfl,label.2.1,pars ▸ hx,inf x hx⟩⟩
    refine ⟨born,a,inf a (by simp),b,inf b (by simp),?_⟩
    intro v hv
    rw [re] at hv
    obtain ⟨iv,ev⟩ := Finset.mem_filter.mp hv
    obtain ⟨_,_,x,xm,_,vx⟩ := (Paid4081.orIn_gate C k v).mp iv
    rw [pars] at xm
    have ix : v ∈ F x := by
      change v∈localSet C E c R x
      simpa [localSet,jump x xm,leaves] using (show v∈orIn n C x ∧ s(c,v)∈E from ⟨vx,ev⟩)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at xm
    rcases xm with rfl|rfl
    · exact Finset.mem_union_left _ ix
    · exact Finset.mem_union_right _ ix
  have bi : R.biUnion (leaves C E c) = R.biUnion F := by
    ext v
    simp only [Finset.mem_biUnion]
    apply exists_congr
    intro w
    apply and_congr_right
    intro hw
    have known : seen (n:=n) C R w := ⟨w,hw,Relation.ReflTransGen.refl⟩
    simp [F,localSet,known]
  rw [bi]
  have h := Anchor17171.many F O admission c R (R.sup id+1) (fun i hi=>Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi))
  have bo : O.card ≤ (fees G C E c R).card := Finset.card_image_le
  omega
end Mixed17171
namespace Mixed17171
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.EdgeOwnership PEqualNP.Outside.L_meta_1491
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
def roots (A : Finset ℕ) (center : ℕ → Fin n) (arm : ℕ → ℕ) (c : Fin n) :=
  (A.filter fun j => center j=c).image arm
theorem fibers {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype β] (s : Finset α) (f : α→β) :
    (∑b:β,(s.filter (fun a=>f a=b)).card)=s.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

theorem charged (E : Finset (Sym2 (Fin n))) (A : Finset ℕ)
    (sub : E⊆Ustar G C) (least : IsLeastAO G C) (free : NoFourCycle G)
    (center : ℕ→Fin n) (arm : ℕ→ℕ)
    (witness : ∀ e∈E, ∃ j∈A, ∃ u∈orIn n C (arm j), s(center j,u)=e) :
    E.card ≤ A.card + ∑ c, (fees G C E c (roots A center arm c)).card := by
  classical
  let R := roots A center arm
  let L := fun c => (R c).biUnion (leaves C E c)
  let M := fun c => (L c).image (fun u => s(c,u))
  have cover : E ⊆ Finset.univ.biUnion M := by
    intro e he
    obtain ⟨j,jm,u,um,eq⟩ := witness e he
    refine Finset.mem_biUnion.mpr ⟨center j,Finset.mem_univ _,Finset.mem_image.mpr ⟨u,?_,eq⟩⟩
    refine Finset.mem_biUnion.mpr ⟨arm j,Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨jm,rfl⟩,rfl⟩,?_⟩
    exact Finset.mem_filter.mpr ⟨um,eq ▸ he⟩
  have raw : ∀ c, (M c).card ≤ ((A.filter (fun j=>center j=c)).card + (fees G C E c (R c)).card) := by
    intro c
    have hi : (M c).card ≤ (L c).card := Finset.card_image_le
    have hj := supportUnion G C E c (R c) sub least free
    have hk : (R c).card ≤ (A.filter fun j=>center j=c).card := Finset.card_image_le
    dsimp [L] at hi
    omega
  have s1 := (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have s2 := Finset.sum_le_sum (s:=Finset.univ) (fun c _=>raw c)
  rw [Finset.sum_add_distrib,fibers] at s2
  exact s1.trans s2

theorem smallSharing (E : Finset (Sym2 (Fin n))) (sub : E⊆Ustar G C) (free : NoFourCycle G)
    (R : Fin n → Finset ℕ) (thin : ∀ h∈orN G C \ lam G C, (orIn n C (n+h)).card ≤ 2) :
    (∑ c, (fees G C E c (R c)).card) ≤ (orN G C \ lam G C).card := by
  classical
  let H := fun c => fees G C E c (R c)
  have restrict (c : Fin n) (j : ℕ) (hj : j∈H c) :
      ∀ u∈orIn n C (n+j), G.Adj c u := by
    obtain ⟨pay,big⟩ := Finset.mem_filter.mp hj
    have seenHere : seen (n:=n) C (R c) (n+j) := by
      by_contra h
      simp [localSet,h] at big
    rw [show localSet C E c (R c) (n+j)=leaves C E c (n+j) by simp [localSet,seenHere]] at big
    have eq : leaves C E c (n+j) = orIn n C (n+j) :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset ..) ((thin _ pay).trans big)
    intro u hu
    rw [←eq] at hu
    exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp (sub (Finset.mem_filter.mp hu).2)).1
  have single : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint H := by
    intro c _ d _ cd
    apply Finset.disjoint_left.mpr
    intro j hc hd
    have subN : orIn n C (n+j) ⊆ Finset.univ.filter (fun u => G.Adj c u ∧ G.Adj d u) :=
      fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,restrict c j hc u hu,restrict d j hd u hu⟩
    have small := (Finset.card_le_card subN).trans (free c d cd)
    obtain ⟨_,hi⟩ := Finset.mem_filter.mp hc
    by_cases hx : seen (n:=n) C (R c) (n+j)
    · rw [show localSet C E c (R c) (n+j)=leaves C E c (n+j) by simp [localSet,hx]] at hi
      have le : (leaves C E c (n+j)).card ≤ (orIn n C (n+j)).card := Finset.card_filter_le ..
      omega
    · simp [localSet,hx] at hi
  have total := Finset.card_biUnion single
  have inside : Finset.univ.biUnion H ⊆ orN G C \ lam G C := by
    intro j hj
    obtain ⟨c,_,inc⟩ := Finset.mem_biUnion.mp hj
    exact (Finset.mem_filter.mp inc).1
  simpa only [total] using Finset.card_le_card inside

theorem portAssignment [NeZero n] (least : IsLeastAO G C) (top : TopForm G C)
    (center : ℕ → Fin n) (star : ∀ j∈junk G C, ∀ e∈Ustar G C∩gammaE G C j, center j∈e) :
    ∃ arm : ℕ→ℕ, ∀ e∈Ustar G C, ∃ j∈junk G C, ∃ u∈orIn n C (arm j), s(center j,u)=e := by
  classical
  let U := Ustar G C
  let J := junk G C
  have cold (j : ℕ) (jj : j∈J) : ∃ b : Fin 2, center j∉side (n:=n) C j b := by
    by_contra h
    push_neg at h
    obtain ⟨hjl,dirty⟩ := Finset.mem_filter.mp jj
    have fire := First4081.fire_of_ports C least.1 j (Finset.mem_range.mp hjl) dirty.1 (center j) (center j)
      (fun b=>Or.inl (h b))
    obtain ⟨u,v,_,_,miss,_,_⟩ := Pivot17171.missedOffStar G C least top j jj (center j) U (star j jj) fire
    exact (Finset.mem_sdiff.mp miss).2 (Finset.mem_sdiff.mp miss).1
  let b := fun j => if h : j∈J then Classical.choose (cold j h) else (0:Fin 2)
  refine ⟨fun j=>opnd C j (b j),?_⟩
  intro e he
  obtain ⟨⟨u,v⟩,rfl⟩ := e.exists_rep
  obtain ⟨_,_,_,j0,jj0,_,_,fires⟩ := S90.off_star G C least top u v he
  let F := J.filter (fun j=>s(u,v)∈gammaE G C j)
  have ne : F.Nonempty := ⟨j0,Finset.mem_filter.mpr ⟨jj0,Finset.mem_filter.mpr
    ⟨(Finset.mem_sdiff.mp he).1,u,v,rfl,fires⟩⟩⟩
  let j := F.min' ne
  obtain ⟨jj,gamma⟩ := Finset.mem_filter.mp (F.min'_mem ne)
  have mine : Star17171.firstOwn G C j s(u,v) := by
    refine ⟨gamma,?_⟩
    intro h hj hjl gh
    exact (not_lt_of_ge (F.min'_le h (Finset.mem_filter.mpr ⟨hj,gh⟩))) hjl
  have contains := star j jj s(u,v) (Finset.mem_inter.mpr ⟨he,gamma⟩)
  obtain ⟨z,hz⟩ := Star17171.repAt (center j) s(u,v) contains
  have he2 : s(center j,z) ∈ Ustar G C := (congrArg (fun e => e∈Ustar G C) hz).mp he
  have mine2 : Star17171.firstOwn G C j s(center j,z) := (congrArg (Star17171.firstOwn G C j) hz).mp mine
  have missing : center j ∉ side (n:=n) C j (b j) := by
    have memj : j∈J := jj
    have porteq : b j=Classical.choose (cold j memj) := dif_pos memj
    rw [porteq]
    exact Classical.choose_spec (cold j memj)
  exact ⟨j,jj,z,(Star17171.firstPorts G C least top j jj _ _ he2 mine2 (b j)).resolve_left missing,hz.symm⟩

theorem allSelected [NeZero n] (least : IsLeastAO G C) (top : TopForm G C) (free : NoFourCycle G)
    (center : ℕ → Fin n) (star : ∀ j∈junk G C, ∀ e∈Ustar G C∩gammaE G C j, center j∈e)
    (thin : ∀ h∈orN G C \ lam G C, (orIn n C (n+h)).card ≤ 2) :
    (Ustar G C).card ≤ (junk G C).card + (orN G C \ lam G C).card := by
  obtain ⟨arm,w⟩ := portAssignment G C least top center star
  exact (charged G C _ _ (fun _ h=>h) least free center arm w).trans
    (Nat.add_le_add_left (smallSharing G C _ (fun _ h=>h) free _ thin) _)
end Mixed17171
