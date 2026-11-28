import PEqualNP.Defs

-- Wire bypass lemmas from the published L_meta_1485.
namespace PEqualNP.Outside.L_meta_54378.Pin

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

open PEqualNP.MetaComplexity

lemma reader_alias (op : GateOp) (xs : List Nat) (b j : Nat) (hj : j < b)
    (hm : op = .and ∨ op = .or) (len : xs.length ≤ 2) (mem : j ∈ xs) :
    ∃ k < b, ∀ v : Nat → Bool, v j = false →
      op.eval (xs.map fun t => if t<b then v t else false) = v k := by
  have shapes : xs=[j] ∨ ∃ t, xs=[j,t] ∨ xs=[t,j] := by
    cases xs with
    | nil => simp at mem
    | cons a tail =>
      cases tail with
      | nil =>
        have e : j=a := by simpa using mem
        exact Or.inl (by rw [e])
      | cons c rest =>
        cases rest with
        | nil =>
          simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
          rcases mem with rfl|rfl
          · exact Or.inr ⟨c,Or.inl rfl⟩
          · exact Or.inr ⟨a,Or.inr rfl⟩
        | cons z rest => simp only [List.length_cons] at len; omega
  rcases shapes with rfl|⟨t,ht⟩
  · refine ⟨j,hj,?_⟩
    intro v hv
    rcases hm with rfl|rfl <;> simp [GateOp.eval,hj,hv]
  · rcases hm with rfl|rfl
    · refine ⟨j,hj,?_⟩
      intro v hv
      rcases ht with rfl|rfl <;> simp [GateOp.eval,hj,hv]
    · by_cases h : t < b
      · refine ⟨t,h,?_⟩
        intro v hv
        rcases ht with rfl|rfl <;> simp [GateOp.eval,h,hj,hv]
      · refine ⟨j,hj,?_⟩
        intro v hv
        rcases ht with rfl|rfl <;> simp [GateOp.eval,h,hj,hv]

theorem deleteReader {n j r : Nat} {C : Circuit} (hC : Monotone2 C) (hj : j<n)
    (hr : r<C.gates.length) (hm : j ∈ (gateAt C r).inputs) :
    ∃ D : Circuit, Monotone2 D ∧ D.size+1=C.size ∧
      ∀ x : List Bool, x.length=n → x.getD j false=false → D.eval x=C.eval x := by
  have ops (k : Nat) (hk : k<C.gates.length) :
      (gateAt C k).op=.and ∨ (gateAt C k).op=.or := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (hC _ (gateAt_mem hk)).1
  obtain ⟨k,hk,halias⟩ := reader_alias _ _ (n+r) j (by omega) (ops r hr)
    (hC _ (gateAt_mem hr)).2 hm
  refine ⟨bypass n C r k,?_,?_,?_⟩
  · intro g hg
    obtain ⟨g',hg',hop,hlen⟩ := bypass_mem g hg
    rw [hop,hlen]
    exact hC g' hg'
  · change (bypass n C r k).gates.length+1=C.gates.length
    rw [bypass_length]; omega
  · intro x hx hfalse
    apply bypass_eval_eq hx ops hr (Or.inl hk)
    rw [val_gate hx hr]
    exact halias (val C x) (by rw [val_input hx hj,hfalse])

end PEqualNP.Outside.L_meta_54378.Pin


namespace PEqualNP.Outside.L_meta_54378.Shrink

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def route (n m : Nat) (π : Nat → Nat) (wire : Nat) : Nat :=
  if wire<n then π wire else wire-n+m

def replace (n m : Nat) (π : Nat → Nat) (g : Gate) : Gate :=
  ⟨g.op,g.inputs.map (route n m π)⟩

def Rel (n m : Nat) (π : Nat → Nat) (a b : List Bool) : Prop :=
  n ≤ a.length ∧ b.length+n=a.length+m ∧ ∀ t, b.getD (route n m π t) false=a.getD t false

theorem step_rel {n m S : Nat} {π : Nat → Nat} (valid : ∀ i<n, π i<m ∨ π i=S)
    {a b : List Bool} (rel : Rel n m π a b) (bound : b.length < S) (g : Gate) :
    Rel n m π (step a g) (step b (replace n m π g)) := by
  obtain ⟨ha,hb,hh⟩ := rel
  have hv : (replace n m π g).op.eval ((replace n m π g).inputs.map fun i => b.getD i false) =
      g.op.eval (g.inputs.map fun i => a.getD i false) := by
    simp only [replace,List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    exact hh i
  refine ⟨by simp [step]; omega,by simp [step]; omega,?_⟩
  intro t
  simp only [step,hv]
  rcases Nat.lt_trichotomy t a.length with h|h|h
  · rw [List.getD_append _ _ _ _ h]
    have loc : route n m π t < b.length ∨ route n m π t = S := by
      by_cases small : t<n
      · rw [route,if_pos small]
        rcases valid t small with hv|hv
        · exact Or.inl (by omega)
        · exact Or.inr hv
      · exact Or.inl (by simp [route,small]; omega)
    rcases loc with l|l
    · rw [List.getD_append _ _ _ _ l]; exact hh t
    · have k := hh t
      rw [l,List.getD_eq_default _ _ (by omega)] at k
      rw [l,List.getD_eq_default _ _ (by simp; omega)]
      exact k
  · have loc : route n m π t = b.length := by
      rw [route,if_neg (by omega)]; omega
    rw [loc,h]
    simp
  · have loc : b.length+1 ≤ route n m π t := by
      rw [route,if_neg (by omega)]; omega
    rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega)]

theorem fold_rel {n m S : Nat} {π : Nat → Nat} (valid : ∀ i<n, π i<m ∨ π i=S) (gs : List Gate) :
    ∀ (a b : List Bool), Rel n m π a b → b.length+gs.length≤S →
      Rel n m π (gs.foldl step a) ((gs.map (replace n m π)).foldl step b) := by
  induction gs with
  | nil => intro a b h _; exact h
  | cons g gs ih =>
    intro a b h bound
    simp only [List.length_cons] at bound
    apply ih
    · exact step_rel valid h (by omega) g
    · simp [step]; omega

def reduced (n m : Nat) (π : Nat → Nat) (C : Circuit) : Circuit :=
  ⟨C.gates.map (replace n m π),route n m π C.output⟩

theorem cost (n m : Nat) (π : Nat → Nat) (C : Circuit) : (reduced n m π C).size = C.size := by
  simp [Circuit.size,reduced]

theorem mono (n m : Nat) (π : Nat → Nat) {C : Circuit} (hm : Monotone2 C) :
    Monotone2 (reduced n m π C) := by
  intro g hg
  change g ∈ C.gates.map (replace n m π) at hg
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hg
  simpa [replace] using hm old ho

theorem evaluation {n m S : Nat} (π : Nat → Nat) (valid : ∀ i<n, π i<m ∨ π i=S)
    (C : Circuit) (cover : m+C.gates.length ≤ S) (a b : List Bool)
    (la : a.length=n) (lb : b.length=m)
    (hr : ∀ i<n, a.getD i false = b.getD (π i) false) :
    (reduced n m π C).eval b = C.eval a := by
  have r : Rel n m π a b := by
    refine ⟨by omega,by omega,?_⟩
    intro t
    by_cases h : t<n
    · simpa [route,h] using (hr t h).symm
    · rw [route,if_neg h,List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by omega)]
  exact (fold_rel valid C.gates a b r (by omega)).2.2 C.output

end PEqualNP.Outside.L_meta_54378.Shrink

namespace PEqualNP.Outside.L_meta_54378.Contraction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open PEqualNP.Outside.L_meta_54378.Pin

theorem reader_of_order {C : Circuit} (hm : Monotone2 C) {n j : Nat} {x y : List Bool}
    (hx : x.length=n) (hy : y.length=n)
    (hxy : ∀ t, t≠j → x.getD t false=true → y.getD t false=true)
    (ho : C.output≠j) (px : C.eval x=true) (ny : C.eval y=false) :
    ∃ r, r<C.gates.length ∧ j ∈ (gateAt C r).inputs := by
  by_contra! none
  have order : ∀ i, i≠j → val C x i=true → val C y i=true := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro ne good
      have casesI : i < n ∨ n + C.gates.length ≤ i ∨ (n ≤ i ∧ i < n + C.gates.length) := by omega
      rcases casesI with raw | past | bounds
      · rw [val_input hx raw] at good
        rw [val_input hy raw]
        exact hxy i ne good
      · rw [val_ge hx past] at good; contradiction
      · let k := i - n
        have eq : i=n+k := by dsimp [k]; omega
        have hk : k<C.gates.length := by dsimp [k]; omega
        have ops : (gateAt C k).op=.and ∨ (gateAt C k).op=.or := by
          simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using (hm _ (gateAt_mem hk)).1
        rw [eq,val_gate hx hk] at good
        rw [eq,val_gate hy hk]
        apply opMono_imp _ ops _ _ _ ?_ good
        intro t used
        by_cases lt : t<n+k
        · rw [if_pos lt,if_pos lt]
          apply ih t (by omega)
          intro hj
          exact none k hk (hj ▸ used)
        · simp [lt]
  have bad := order C.output ho px
  change C.eval y=true at bad
  rw [ny] at bad
  contradiction

end PEqualNP.Outside.L_meta_54378.Contraction

namespace PEqualNP.Outside.L_meta_54378.Contraction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open PEqualNP.Outside.L_meta_54378

theorem contractProjection {n m j : Nat} {C : Circuit} (hm : Monotone2 C) (hj : j<n)
    (π : Nat → Nat) (route : ∀ i<n, π i<m ∨ π i=m+C.size)
    {x y : List Bool} (hx : x.length=n) (hy : y.length=n)
    (hxy : ∀ i, i≠j → x.getD i false=true → y.getD i false=true)
    (px : C.eval x=true) (ny : C.eval y=false)
    {z : List Bool} (hz : z.length=n) (zero : z.getD j false=false) (pz : C.eval z=true) :
    ∃ D : Circuit, Monotone2 D ∧ D.size+1=C.size ∧
      ∀ a b : List Bool, a.length=n → b.length=m → a.getD j false=false →
        (∀ i<n, a.getD i false=b.getD (π i) false) → D.eval b=C.eval a := by
  have ho : C.output≠j := by
    intro eq
    rw [Pin.eval_eq_val,eq,Pin.val_input hz hj,zero] at pz
    contradiction
  obtain ⟨r,hr,read⟩ := reader_of_order hm hx hy hxy ho px ny
  obtain ⟨E,he,hcost,pin⟩ := Pin.deleteReader hm hj hr read
  refine ⟨Shrink.reduced n m π E,Shrink.mono n m π he,?_,?_⟩
  · rw [Shrink.cost]; exact hcost
  · intro a b ha hb hj0 agree
    have cover : m+E.gates.length ≤ m+C.size := by
      change E.gates.length+1=C.size at hcost
      omega
    exact (Shrink.evaluation π route E cover a b ha hb agree).trans (pin a ha hj0)

end PEqualNP.Outside.L_meta_54378.Contraction

namespace PEqualNP.Outside.L_meta_54378.Short
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.L_meta_54378.Contraction

def embed (v : Fin 5) : Fin 6 := if h : v.val < 2 then ⟨v.val, by omega⟩ else ⟨v.val + 1, by omega⟩
def reducedPin (S t : Nat) : Nat := if t < 6 then t else if t = 6 then S else t - 1

theorem transport : ∀ (u : Fin 4) (v : Fin 5) (i : Fin 10), i.val ≠ 6 →
    (oneEach u (embed v)).getD i.val false = (oneEach u v).getD (reducedPin 0 i.val) false := by decide +kernel

theorem noPin : ∀ (u : Fin 4) (v : Fin 5), (oneEach u (embed v)).getD 6 false = false := by decide +kernel

theorem sameLabels : ∀ (u : Fin 4) (v : Fin 5), (320958 : Nat).testBit (6*u.val+(embed v).val) =
    (39262 : Nat).testBit (5*u.val+v.val) := by decide +kernel

theorem drop (k : Nat) : RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (320958 : ℕ).testBit (6*u.val+v.val)) (k+1) →
    RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (39262 : ℕ).testBit (5*u.val+v.val)) k := by
  rintro ⟨C,hm,hs,hr⟩
  let S := 9 + C.size
  have routes (i : Nat) (hi : i < 10) : reducedPin S i < 9 ∨ reducedPin S i = 9 + C.size := by
    by_cases h : i < 6
    · left; simpa [reducedPin,h] using (show i < 9 by omega)
    · by_cases j : i = 6
      · right; simp [reducedPin,h,j,S]
      · left; simp only [reducedPin,if_neg h,if_neg j]; omega
  let x := oneEach (0 : Fin 4) (2 : Fin 6)
  let y := oneEach (0 : Fin 4) (0 : Fin 6)
  let z := oneEach (0 : Fin 4) (1 : Fin 6)
  have cmp (i : Nat) (other : i ≠ 6) (bit : x.getD i false = true) : y.getD i false = true := by
    by_cases b : i < 10
    · exact (show ∀ t : Fin 10, t.val ≠ 6 → x.getD t.val false = true → y.getD t.val false = true by decide +kernel) ⟨i,b⟩ other bit
    · have len : x.length = 10 := by decide
      rw [List.getD_eq_default _ _ (by omega)] at bit
      contradiction
  have px : C.eval x = true := by dsimp only [x]; rw [hr] <;> decide
  have ny : C.eval y = false := by dsimp only [y]; rw [hr] <;> decide
  have pz : C.eval z = true := by dsimp only [z]; rw [hr] <;> decide
  obtain ⟨D,md,cost,eval⟩ := contractProjection (n:=10) (m:=9) (j:=6) hm (by decide)
    (reducedPin S) routes (x:=x) (y:=y) (by decide) (by decide) cmp px ny (z:=z) (by decide) (by decide) pz
  refine ⟨D,md,by omega,?_⟩
  intro u v
  have lenA : (oneEach u (embed v)).length = 10 := by simp [oneEach]
  have lenB : (oneEach u v).length = 9 := by simp [oneEach]
  have agree (i : Nat) (hi : i < 10) : (oneEach u (embed v)).getD i false =
      (oneEach u v).getD (reducedPin S i) false := by
    by_cases h : i = 6
    · subst i
      rw [noPin]
      change false = (oneEach u v).getD S false
      exact (List.getD_eq_default _ _ (by dsimp [S]; omega)).symm
    · simpa [reducedPin,h] using transport u v ⟨i,hi⟩ h
  rw [eval _ _ lenA lenB (noPin u v) agree,hr]
  exact sameLabels u v
end PEqualNP.Outside.L_meta_54378.Short

namespace PEqualNP.Outside.L_meta_54378.Quotient

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 198

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 99 := ((x >>> 99) &&& ~~~x).setWidth 99

def cuts (ws : List W) : BitVec 99 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 99) ++ (0 : BitVec 99)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [(BitVec.ofNat 198 (((0x7fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat)), (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0xe01c038) * 2^64 + 0x700e01c0380700e) : Nat)), (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat)), (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat)), (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x1302604c) * 2^64 + 0x981302604c09813) : Nat)), (BitVec.ofNat 198 (((0xffe003ff8000 * 2^64 + 0x3ff880100200) * 2^64 + 0x4008010020040080) : Nat)), (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc00104208410) * 2^64 + 0x8210420841082104) : Nat)), (BitVec.ofNat 198 (((0x1ffc00000f * 2^64 + 0xfe00000220440881) * 2^64 + 0x1022044088110220) : Nat)), (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))]

def inputs : List W := rawInputs

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 99) (w : W) : Prop :=
  w.getLsbD (99 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 99) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (99 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (99 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 99, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 99) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 198 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 99)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 198 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 198) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 198) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 198, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 198 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 198 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 198 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 198 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))

private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 198) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 198 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => ws == [goal]
  | k + 1, extra, ws => ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps goal n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps goal k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def A : Fin 4 → Fin 5 → Bool := fun (u : Fin 4) (v : Fin 5) => (39262 : ℕ).testBit (5 * u.val + v.val)

def posL : List (Fin 4 × Fin 5) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 3), (2, 1), (2, 2), (3, 0)]

def negL : List (Fin 4 × Fin 5) :=
  [(0, 0), (1, 0), (1, 2), (1, 4), (2, 0), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (3, 4)]

def samp (k : Fin 198) : Fin 4 × Fin 5 :=
  if k.val < 99 then negL.getD (k.val % 11) (0, 0) else posL.getD ((k.val - 99) / 11) (0, 0)

theorem input_rows : ∀ k : Fin 198,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 198, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 198) :
    (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false = bit k goal := by
  rw [input_rows k, goal_rows k]
  exact hr (samp k).1 (samp k).2

theorem initial_rep : represents inputs.toFinset rawInputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOps goal C.gates.length inputs.toFinset :=
  compile C.gates C.output hg rawInputs inputs.toFinset initial_rep (rows_eval C hr)

theorem extend_live {m n : ℕ} {s : Finset W} (le : m ≤ n) (h : live basicOps goal m s) :
    live basicOps goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem inputs_nodup : inputs.Nodup := by decide +kernel

def canon (w : List W) := w.insertionSort (fun x y => x.toNat≤y.toNat)
def beforeL : List W → List W → Bool
  | [], [] => false
  | [], _::_ => true
  | _::_, [] => false
  | a::as',b::bs => decide (a.toNat<b.toNat) || ((a==b) && beforeL as' bs)

inductive BankTree where
  | block (rows : List (List W))
  | fork (pivot : List W) (left right : BankTree)
def BankTree.contains : BankTree → List W → Bool
  | .block rows, s => rows.contains s
  | .fork p l r, s => if beforeL s p then l.contains s else r.contains s
def BankTree.rows : BankTree → List (List W)
  | .block xs => xs
  | .fork _ a b => a.rows ++ b.rows
theorem BankTree.sound (tree : BankTree) (s : List W) (h : tree.contains s=true) : s∈tree.rows := by
  induction tree with
  | block xs => simpa [BankTree.contains,BankTree.rows] using h
  | fork p l r il ir =>
    simp only [BankTree.contains] at h
    simp only [BankTree.rows,List.mem_append]
    split at h
    · exact Or.inl (il h)
    · exact Or.inr (ir h)
def advance (prev : BankTree) (ws : List W) (_ : Nat) : List W → Bool
  | [] => true
  | z::rest => !(ws.contains z) && !(prev.contains (canon (z::rest)))
def refuses (k : Nat) (prev : BankTree) (ws : List W) := !(ws==[goal] ||
  (pairs ws).any (fun (a,b,r) => dispatch (k+2-ws.length) (advance prev ws) a b r))
def Safe (k : Nat) (tree : BankTree) := ∀ ws, tree.contains ws=true → ws.Nodup →
  ¬ live basicOps goal k ws.toFinset
theorem certify (k : Nat) (prev next : BankTree) (old : Safe k prev)
    (verified : next.rows.all (refuses k prev)=true) : Safe (k+1) next := by
  intro ws hw hn h
  have miss := List.all_eq_true.mp verified ws (BankTree.sound next ws hw)
  let extra := k+2-ws.length
  have card := live_card h
  rw [List.toFinset_card_of_nodup hn] at card
  have room : extra+ws.length=k+2 := by dsimp [extra]; omega
  have eqf : (ws==[goal] || (pairs ws).any (fun (a,b,r) =>
      dispatch extra (advance prev ws) a b r))=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    change (!(ws==[goal] || (pairs ws).any (fun (a,b,r) => dispatch extra (advance prev ws) a b r)))=true at miss
    rw [yes] at miss
    contradiction
  have impossible (yes : (ws==[goal] || (pairs ws).any (fun (a,b,r) =>
      dispatch extra (advance prev ws) a b r))=true) : False := Bool.noConfusion (yes.symm.trans eqf)
  apply impossible
  rcases first_live h with done | ⟨a,ha,b,hb,hab,z,hz,hout,needed,hs,tail⟩
  · simp [singleton_list hn done]
  · obtain ⟨r,hm,hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (perm : ws.Perm (a::b::r)) (hset : ws.toFinset=insert a (insert b needed))
        (hop : z∈basicOps a b) : dispatch extra (advance prev ws) a b r=true := by
      obtain ⟨kept,hk,hnk,hfin⟩ := recover_kept perm hn hset
      have hznew : z∉kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu))
      have hnd : (z::kept).Nodup := List.nodup_cons.mpr ⟨hznew,hnk⟩
      have hl : live basicOps goal k (z::kept).toFinset := by simpa [hfin] using tail
      have hc := live_card hl
      rw [List.toFinset_card_of_nodup hnd,List.length_cons] at hc
      have len := perm.length_eq
      simp only [List.length_cons] at len
      apply dispatch_complete (k:=k) (extra:=extra) (advance prev ws) hop hk (by omega) (by omega) (cuts_full hl)
      have pp : (canon (z::kept)).Perm (z::kept) := List.perm_insertionSort _ _
      have eqSet : (canon (z::kept)).toFinset=(z::kept).toFinset := by
        ext v; simpa only [List.mem_toFinset] using (pp.mem_iff (a:=v))
      have no : prev.contains (canon (z::kept))=false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        exact old _ yes (pp.nodup_iff.mpr hnd) (eqSet.symm ▸ hl)
      have noW : z∉ws := fun hz => hout (List.mem_toFinset.mpr hz)
      simp [advance,no,noW]
    simp only [Bool.or_eq_true,List.any_eq_true]
    right
    rcases hm with direct|sw
    · exact ⟨(a,b,r),direct,go hp hs hz⟩
    · exact ⟨(b,a,r),sw,go (hp.trans (.swap _ _ _)) (by rw [hs,Finset.insert_comm]) (ops_swap a b ▸ hz)⟩
def v0 : W := 0x0
def v1 : W := (BitVec.ofNat 198 ((0x1002004 * 2^64 + 0x80100200400801) : Nat))
def v2 : W := (BitVec.ofNat 198 ((0x2004008 * 2^64 + 0x100200400801002) : Nat))
def v3 : W := (BitVec.ofNat 198 ((0x4008010 * 2^64 + 0x200400801002004) : Nat))
def v4 : W := (BitVec.ofNat 198 ((0x8010020 * 2^64 + 0x400801002004008) : Nat))
def v5 : W := (BitVec.ofNat 198 ((0x10020040 * 2^64 + 0x801002004008010) : Nat))
def v6 : W := (BitVec.ofNat 198 ((0x18030060 * 2^64 + 0xc0180300600c018) : Nat))
def v7 : W := (BitVec.ofNat 198 ((0x20040080 * 2^64 + 0x1002004008010020) : Nat))
def v8 : W := (BitVec.ofNat 198 ((0x40080100 * 2^64 + 0x2004008010020040) : Nat))
def v9 : W := (BitVec.ofNat 198 ((0x42084108 * 2^64 + 0x2104208410821042) : Nat))
def v10 : W := (BitVec.ofNat 198 ((0x80100200 * 2^64 + 0x4008010020040080) : Nat))
def v11 : W := (BitVec.ofNat 198 ((0x100200400 * 2^64 + 0x8010020040080100) : Nat))
def v12 : W := (BitVec.ofNat 198 ((0x108210420 * 2^64 + 0x8410821042084108) : Nat))
def v13 : W := (BitVec.ofNat 198 ((0x200400801 * 2^64 + 0x20040080100200) : Nat))
def v14 : W := (BitVec.ofNat 198 ((0x240480901 * 2^64 + 0x2024048090120240) : Nat))
def v15 : W := (BitVec.ofNat 198 ((0x400801002 * 2^64 + 0x40080100200400) : Nat))
def v16 : W := (BitVec.ofNat 198 ((0x404809012 * 2^64 + 0x240480901202404) : Nat))
def v17 : W := (BitVec.ofNat 198 ((0x420841082 * 2^64 + 0x1042084108210420) : Nat))
def v18 : W := (BitVec.ofNat 198 ((0x3ff800000000 * 2^64 + 0x0) : Nat))
def v19 : W := (BitVec.ofNat 198 ((0x1ffc00000000000 * 2^64 + 0x0) : Nat))
def v20 : W := (BitVec.ofNat 198 (((0xf * 2^64 + 0xfe00000000000000) * 2^64 + 0x0) : Nat))
def v21 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v22 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x8010020) * 2^64 + 0x400801002004008) : Nat))
def v23 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x40080100) * 2^64 + 0x2004008010020040) : Nat))
def v24 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x400801002) * 2^64 + 0x40080100200400) : Nat))
def v25 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v26 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x44a89512a) * 2^64 + 0x2544a89512a2544a) : Nat))
def v27 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x44c899132) * 2^64 + 0x2644c8991322644c) : Nat))
def v28 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x4588b1162) * 2^64 + 0x2c4588b11622c458) : Nat))
def v29 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x4688d11a2) * 2^64 + 0x344688d11a234468) : Nat))
def v30 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x4c8991322) * 2^64 + 0x644c8991322644c8) : Nat))
def v31 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x548a91522) * 2^64 + 0xa4548a91522a4548) : Nat))
def v32 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x648c91923) * 2^64 + 0x24648c9192324648) : Nat))
def v33 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x3ff800000000) * 2^64 + 0x0) : Nat))
def v34 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x3ffc48891122) * 2^64 + 0x2444889112224448) : Nat))
def v35 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x1ffc00000000000) * 2^64 + 0x0) : Nat))
def v36 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x1ffc00448891122) * 2^64 + 0x2444889112224448) : Nat))
def v37 : W := (BitVec.ofNat 198 (((0x7fff * 2^64 + 0xfe00000000000000) * 2^64 + 0x0) : Nat))
def v38 : W := (BitVec.ofNat 198 (((0x7fff * 2^64 + 0xfe00000448891122) * 2^64 + 0x2444889112224448) : Nat))
def v39 : W := (BitVec.ofNat 198 (((0x7fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v40 : W := (BitVec.ofNat 198 (((0x7fff * 2^64 + 0xfffffff80300600c) * 2^64 + 0x180300600c01803) : Nat))
def v41 : W := (BitVec.ofNat 198 (((0x7fff * 2^64 + 0xfffffff811022044) * 2^64 + 0x881102204408811) : Nat))
def v42 : W := (BitVec.ofNat 198 (((0x7fff * 2^64 + 0xfffffffc49893126) * 2^64 + 0x24c4989312624c49) : Nat))
def v43 : W := (BitVec.ofNat 198 (((0x3ff8000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v44 : W := (BitVec.ofNat 198 (((0x3fffff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v45 : W := (BitVec.ofNat 198 (((0x3ffffff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v46 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v47 : W := (BitVec.ofNat 198 (((0x1ffc00000f * 2^64 + 0xfe00000000000000) * 2^64 + 0x0) : Nat))
def v48 : W := (BitVec.ofNat 198 (((0x1ffc00000f * 2^64 + 0xfe00000220440881) * 2^64 + 0x1022044088110220) : Nat))
def v49 : W := (BitVec.ofNat 198 (((0x1ffc00000f * 2^64 + 0xfe000002304608c1) * 2^64 + 0x182304608c118230) : Nat))
def v50 : W := (BitVec.ofNat 198 (((0x1ffc00000f * 2^64 + 0xfe000002604c0981) * 2^64 + 0x302604c098130260) : Nat))
def v51 : W := (BitVec.ofNat 198 (((0x1ffc00000f * 2^64 + 0xfe000002a0540a81) * 2^64 + 0x502a0540a81502a0) : Nat))
def v52 : W := (BitVec.ofNat 198 (((0x1ffc00000f * 2^64 + 0xfe00000320640c81) * 2^64 + 0x90320640c8190320) : Nat))
def v53 : W := (BitVec.ofNat 198 (((0x1ffc00000f * 2^64 + 0xfe00000620c41883) * 2^64 + 0x10620c4188310620) : Nat))
def v54 : W := (BitVec.ofNat 198 (((0x1ffc00000f * 2^64 + 0xfe003ffa20440881) * 2^64 + 0x1022044088110220) : Nat))
def v55 : W := (BitVec.ofNat 198 (((0x1ffc00000f * 2^64 + 0xffffc00220440881) * 2^64 + 0x1022044088110220) : Nat))
def v56 : W := (BitVec.ofNat 198 (((0x1ffc007ff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v57 : W := (BitVec.ofNat 198 (((0x1ffc007fff * 2^64 + 0xfe00000220440881) * 2^64 + 0x1022044088110220) : Nat))
def v58 : W := (BitVec.ofNat 198 (((0x1ffc007fff * 2^64 + 0xfe000002604c0981) * 2^64 + 0x302604c098130260) : Nat))
def v59 : W := (BitVec.ofNat 198 (((0x1ffc007fff * 2^64 + 0xfe00000620c41883) * 2^64 + 0x10620c4188310620) : Nat))
def v60 : W := (BitVec.ofNat 198 (((0x1ffc007fff * 2^64 + 0xfe00000668cd19a3) * 2^64 + 0x34668cd19a334668) : Nat))
def v61 : W := (BitVec.ofNat 198 (((0x1ffc007fff * 2^64 + 0xfe003ffa20440881) * 2^64 + 0x1022044088110220) : Nat))
def v62 : W := (BitVec.ofNat 198 (((0x1ffc007fff * 2^64 + 0xffffc00220440881) * 2^64 + 0x1022044088110220) : Nat))
def v63 : W := (BitVec.ofNat 198 (((0x1ffc007fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v64 : W := (BitVec.ofNat 198 (((0x1ffc007fff * 2^64 + 0xfffffffa21442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v65 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v66 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0xe01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v67 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0xf01e03c) * 2^64 + 0x780f01e03c0780f) : Nat))
def v68 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0x1e03c078) * 2^64 + 0xf01e03c0780f01e) : Nat))
def v69 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0x4e09c138) * 2^64 + 0x2704e09c1382704e) : Nat))
def v70 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0x10e21c438) * 2^64 + 0x8710e21c4388710e) : Nat))
def v71 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0x40e81d03a) * 2^64 + 0x740e81d03a0740e) : Nat))
def v72 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0x3ff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v73 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0x1ffc0000e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v74 : W := (BitVec.ofNat 198 (((0x1fffff800f * 2^64 + 0xfe0000000e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v75 : W := (BitVec.ofNat 198 (((0x1fffff800f * 2^64 + 0xfe00000220440881) * 2^64 + 0x1022044088110220) : Nat))
def v76 : W := (BitVec.ofNat 198 (((0x1fffff800f * 2^64 + 0xfe0000022e45c8b9) * 2^64 + 0x1722e45c8b91722e) : Nat))
def v77 : W := (BitVec.ofNat 198 (((0x1fffff800f * 2^64 + 0xfe003ff800000000) * 2^64 + 0x0) : Nat))
def v78 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0xe01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v79 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x4e09c138) * 2^64 + 0x2704e09c1382704e) : Nat))
def v80 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x40e81d03a) * 2^64 + 0x740e81d03a0740e) : Nat))
def v81 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v82 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x44e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v83 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x45e8bd17a) * 2^64 + 0x2f45e8bd17a2f45e) : Nat))
def v84 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x54ea9d53a) * 2^64 + 0xa754ea9d53aa754e) : Nat))
def v85 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x3ff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v86 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x3ffc4e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v87 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x1ffc0000e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v88 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x1ffc0044e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v89 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfe0000000e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v90 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfe0000044e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v91 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfe0000066ecdd9bb) * 2^64 + 0x3766ecdd9bb3766e) : Nat))
def v92 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v93 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfffffff80f01e03c) * 2^64 + 0x780f01e03c0780f) : Nat))
def v94 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfffffffc4f89f13e) * 2^64 + 0x27c4f89f13e27c4f) : Nat))
def v95 : W := (BitVec.ofNat 198 (((0xffe000000000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v96 : W := (BitVec.ofNat 198 (((0xffe000007ff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v97 : W := (BitVec.ofNat 198 (((0xffe000007fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v98 : W := (BitVec.ofNat 198 (((0xffe003ff8000 * 2^64 + 0x3ff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v99 : W := (BitVec.ofNat 198 (((0xffe003ff8000 * 2^64 + 0x3ff980300600) * 2^64 + 0xc0180300600c0180) : Nat))
def v100 : W := (BitVec.ofNat 198 (((0xffe003ff8000 * 2^64 + 0x3ffa80500a01) * 2^64 + 0x40280500a0140280) : Nat))
def v101 : W := (BitVec.ofNat 198 (((0xffe003ff8000 * 2^64 + 0x3ffc80901202) * 2^64 + 0x4048090120240480) : Nat))
def v102 : W := (BitVec.ofNat 198 (((0xffe003ff8000 * 2^64 + 0x1fffff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v103 : W := (BitVec.ofNat 198 (((0xffe003ff800f * 2^64 + 0xfe003ff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v104 : W := (BitVec.ofNat 198 (((0xffe003fffff0 * 2^64 + 0x3ff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v105 : W := (BitVec.ofNat 198 (((0xffe003fffff0 * 2^64 + 0x3ffc80901202) * 2^64 + 0x4048090120240480) : Nat))
def v106 : W := (BitVec.ofNat 198 (((0xffe003fffff0 * 2^64 + 0x3ffcc8991322) * 2^64 + 0x644c8991322644c8) : Nat))
def v107 : W := (BitVec.ofNat 198 (((0xffe003fffff0 * 2^64 + 0x1fffff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v108 : W := (BitVec.ofNat 198 (((0xffe003ffffff * 2^64 + 0xfe003ff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v109 : W := (BitVec.ofNat 198 (((0xffe003ffffff * 2^64 + 0xfffffff881102204) * 2^64 + 0x4088110220440881) : Nat))
def v110 : W := (BitVec.ofNat 198 (((0xfffffc00000f * 2^64 + 0xfe00000220440881) * 2^64 + 0x1022044088110220) : Nat))
def v111 : W := (BitVec.ofNat 198 (((0xffffffff8000 * 2^64 + 0xe01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v112 : W := (BitVec.ofNat 198 (((0xffffffff8000 * 2^64 + 0x3ff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v113 : W := (BitVec.ofNat 198 (((0xffffffff8000 * 2^64 + 0x3ff88e11c238) * 2^64 + 0x4708e11c2384708e) : Nat))
def v114 : W := (BitVec.ofNat 198 (((0xffffffff800f * 2^64 + 0xfe003ff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v115 : W := (BitVec.ofNat 198 (((0xffffffff800f * 2^64 + 0xfe003ffaa0540a81) * 2^64 + 0x502a0540a81502a0) : Nat))
def v116 : W := (BitVec.ofNat 198 (((0xfffffffffff0 * 2^64 + 0x44e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v117 : W := (BitVec.ofNat 198 (((0xfffffffffff0 * 2^64 + 0x3ffcce99d33a) * 2^64 + 0x674ce99d33a674ce) : Nat))
def v118 : W := (BitVec.ofNat 198 (((0xffffffffffff * 2^64 + 0xfe003ffaa0540a81) * 2^64 + 0x502a0540a81502a0) : Nat))
def v119 : W := (BitVec.ofNat 198 (((0xffffffffffff * 2^64 + 0xfe003ffee8dd1ba3) * 2^64 + 0x746e8dd1ba3746e8) : Nat))
def v120 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v121 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc00000000000) * 2^64 + 0x0) : Nat))
def v122 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc00104208410) * 2^64 + 0x8210420841082104) : Nat))
def v123 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc0010620c418) * 2^64 + 0x8310620c41883106) : Nat))
def v124 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc0010c218430) * 2^64 + 0x8610c2184308610c) : Nat))
def v125 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc00184308610) * 2^64 + 0xc2184308610c2184) : Nat))
def v126 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc00304608c11) * 2^64 + 0x82304608c1182304) : Nat))
def v127 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc00504a09412) * 2^64 + 0x82504a0941282504) : Nat))
def v128 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1fffff904208410) * 2^64 + 0x8210420841082104) : Nat))
def v129 : W := (BitVec.ofNat 198 (((0x7ff00000000000f * 2^64 + 0xffffc00104208410) * 2^64 + 0x8210420841082104) : Nat))
def v130 : W := (BitVec.ofNat 198 (((0x7ff000000007ff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v131 : W := (BitVec.ofNat 198 (((0x7ff000000007ff0 * 2^64 + 0x1ffc00104208410) * 2^64 + 0x8210420841082104) : Nat))
def v132 : W := (BitVec.ofNat 198 (((0x7ff000000007ff0 * 2^64 + 0x1ffc0010c218430) * 2^64 + 0x8610c2184308610c) : Nat))
def v133 : W := (BitVec.ofNat 198 (((0x7ff000000007ff0 * 2^64 + 0x1ffc00504a09412) * 2^64 + 0x82504a0941282504) : Nat))
def v134 : W := (BitVec.ofNat 198 (((0x7ff000000007ff0 * 2^64 + 0x1ffc0054ca99532) * 2^64 + 0xa654ca99532a654c) : Nat))
def v135 : W := (BitVec.ofNat 198 (((0x7ff000000007ff0 * 2^64 + 0x1fffff904208410) * 2^64 + 0x8210420841082104) : Nat))
def v136 : W := (BitVec.ofNat 198 (((0x7ff000000007fff * 2^64 + 0xffffc00104208410) * 2^64 + 0x8210420841082104) : Nat))
def v137 : W := (BitVec.ofNat 198 (((0x7ff000000007fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v138 : W := (BitVec.ofNat 198 (((0x7ff000000007fff * 2^64 + 0xfffffff90520a414) * 2^64 + 0x8290520a41482905) : Nat))
def v139 : W := (BitVec.ofNat 198 (((0x7ff000003ff8000 * 2^64 + 0x1ffc00104208410) * 2^64 + 0x8210420841082104) : Nat))
def v140 : W := (BitVec.ofNat 198 (((0x7ff001ffc000000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v141 : W := (BitVec.ofNat 198 (((0x7ff001ffc000000 * 2^64 + 0x1ffc00104208410) * 2^64 + 0x8210420841082104) : Nat))
def v142 : W := (BitVec.ofNat 198 (((0x7ff001ffc00000f * 2^64 + 0xfe00000220440881) * 2^64 + 0x1022044088110220) : Nat))
def v143 : W := (BitVec.ofNat 198 (((0x7ff001ffc00000f * 2^64 + 0xffffc00324648c91) * 2^64 + 0x92324648c9192324) : Nat))
def v144 : W := (BitVec.ofNat 198 (((0x7ff001ffc007ff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v145 : W := (BitVec.ofNat 198 (((0x7ff001ffc007fff * 2^64 + 0xffffc0076ced9db3) * 2^64 + 0xb676ced9db3b676c) : Nat))
def v146 : W := (BitVec.ofNat 198 (((0x7ff001ffc007fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v147 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0xe01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v148 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0x1ffc0000e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v149 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0x1ffc00104208410) * 2^64 + 0x8210420841082104) : Nat))
def v150 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0x1ffc0010e21c438) * 2^64 + 0x8710e21c4388710e) : Nat))
def v151 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0x1ffc0050ea1d43a) * 2^64 + 0x8750ea1d43a8750e) : Nat))
def v152 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0x1fffff90e21c438) * 2^64 + 0x8710e21c4388710e) : Nat))
def v153 : W := (BitVec.ofNat 198 (((0x7ff001fffff800f * 2^64 + 0xffffc0010e21c438) * 2^64 + 0x8710e21c4388710e) : Nat))
def v154 : W := (BitVec.ofNat 198 (((0x7ff001fffff800f * 2^64 + 0xffffc0032e65ccb9) * 2^64 + 0x9732e65ccb99732e) : Nat))
def v155 : W := (BitVec.ofNat 198 (((0x7ff001ffffffff0 * 2^64 + 0x44e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v156 : W := (BitVec.ofNat 198 (((0x7ff001ffffffff0 * 2^64 + 0x1ffc0010e21c438) * 2^64 + 0x8710e21c4388710e) : Nat))
def v157 : W := (BitVec.ofNat 198 (((0x7ff001ffffffff0 * 2^64 + 0x1ffc0050ea1d43a) * 2^64 + 0x8750ea1d43a8750e) : Nat))
def v158 : W := (BitVec.ofNat 198 (((0x7ff001ffffffff0 * 2^64 + 0x1ffc0054ea9d53a) * 2^64 + 0xa754ea9d53aa754e) : Nat))
def v159 : W := (BitVec.ofNat 198 (((0x7ff001ffffffff0 * 2^64 + 0x1fffff90e21c438) * 2^64 + 0x8710e21c4388710e) : Nat))
def v160 : W := (BitVec.ofNat 198 (((0x7ff001fffffffff * 2^64 + 0xffffc0010e21c438) * 2^64 + 0x8710e21c4388710e) : Nat))
def v161 : W := (BitVec.ofNat 198 (((0x7ff001fffffffff * 2^64 + 0xffffc0076eedddbb) * 2^64 + 0xb776eedddbbb776e) : Nat))
def v162 : W := (BitVec.ofNat 198 (((0x7ff001fffffffff * 2^64 + 0xfffffff90f21e43c) * 2^64 + 0x8790f21e43c8790f) : Nat))
def v163 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v164 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v165 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x710e21c4) * 2^64 + 0x388710e21c438871) : Nat))
def v166 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x720e41c8) * 2^64 + 0x390720e41c839072) : Nat))
def v167 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x780f01e0) * 2^64 + 0x3c0780f01e03c078) : Nat))
def v168 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x2704e09c1) * 2^64 + 0x382704e09c138270) : Nat))
def v169 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x4708e11c2) * 2^64 + 0x384708e11c238470) : Nat))
def v170 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x3ff8700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v171 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x1ffc000700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v172 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x1ffc00104208410) * 2^64 + 0x8210420841082104) : Nat))
def v173 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x1ffc001742e85d0) * 2^64 + 0xba1742e85d0ba174) : Nat))
def v174 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x1fffff800000000) * 2^64 + 0x0) : Nat))
def v175 : W := (BitVec.ofNat 198 (((0x7ffffe00000000f * 2^64 + 0xfe000000700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v176 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v177 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x780f01e0) * 2^64 + 0x3c0780f01e03c078) : Nat))
def v178 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v179 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x4708e11c2) * 2^64 + 0x384708e11c238470) : Nat))
def v180 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x4788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v181 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x47a8f51ea) * 2^64 + 0x3d47a8f51ea3d47a) : Nat))
def v182 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x678cf19e3) * 2^64 + 0x3c678cf19e33c678) : Nat))
def v183 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x3ff8700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v184 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x3ffc788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v185 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x1ffc000700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v186 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x1ffc004788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v187 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x1ffc0057caf95f2) * 2^64 + 0xbe57caf95f2be57c) : Nat))
def v188 : W := (BitVec.ofNat 198 (((0x7ffffe000007fff * 2^64 + 0xfe000000700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v189 : W := (BitVec.ofNat 198 (((0x7ffffe000007fff * 2^64 + 0xfe000004788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v190 : W := (BitVec.ofNat 198 (((0x7ffffe000007fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v191 : W := (BitVec.ofNat 198 (((0x7ffffe000007fff * 2^64 + 0xfffffff8710e21c4) * 2^64 + 0x388710e21c438871) : Nat))
def v192 : W := (BitVec.ofNat 198 (((0x7ffffe000007fff * 2^64 + 0xfffffffc798f31e6) * 2^64 + 0x3cc798f31e63cc79) : Nat))
def v193 : W := (BitVec.ofNat 198 (((0x7ffffe003ff8000 * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v194 : W := (BitVec.ofNat 198 (((0x7ffffe003ff8000 * 2^64 + 0x3ff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v195 : W := (BitVec.ofNat 198 (((0x7ffffe003ff8000 * 2^64 + 0x3ff8f01e03c0) * 2^64 + 0x780f01e03c0780f0) : Nat))
def v196 : W := (BitVec.ofNat 198 (((0x7ffffe003ff8000 * 2^64 + 0x1fffff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v197 : W := (BitVec.ofNat 198 (((0x7ffffe003ff8000 * 2^64 + 0x1fffff984308610) * 2^64 + 0xc2184308610c2184) : Nat))
def v198 : W := (BitVec.ofNat 198 (((0x7ffffe003fffff0 * 2^64 + 0x4788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v199 : W := (BitVec.ofNat 198 (((0x7ffffe003fffff0 * 2^64 + 0x3ffcf89f13e2) * 2^64 + 0x7c4f89f13e27c4f8) : Nat))
def v200 : W := (BitVec.ofNat 198 (((0x7ffffe003fffff0 * 2^64 + 0x1fffff984308610) * 2^64 + 0xc2184308610c2184) : Nat))
def v201 : W := (BitVec.ofNat 198 (((0x7ffffe003fffff0 * 2^64 + 0x1fffffdccb99732) * 2^64 + 0xe65ccb99732e65cc) : Nat))
def v202 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v203 : W := (BitVec.ofNat 198 (((0x7fffffffc00000f * 2^64 + 0xfe000000700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v204 : W := (BitVec.ofNat 198 (((0x7fffffffc00000f * 2^64 + 0xfe00000220440881) * 2^64 + 0x1022044088110220) : Nat))
def v205 : W := (BitVec.ofNat 198 (((0x7fffffffc00000f * 2^64 + 0xfe000002704e09c1) * 2^64 + 0x382704e09c138270) : Nat))
def v206 : W := (BitVec.ofNat 198 (((0x7fffffffc00000f * 2^64 + 0xfe00000670ce19c3) * 2^64 + 0x38670ce19c338670) : Nat))
def v207 : W := (BitVec.ofNat 198 (((0x7fffffffc00000f * 2^64 + 0xfe003ffa704e09c1) * 2^64 + 0x382704e09c138270) : Nat))
def v208 : W := (BitVec.ofNat 198 (((0x7fffffffc00000f * 2^64 + 0xffffc002704e09c1) * 2^64 + 0x382704e09c138270) : Nat))
def v209 : W := (BitVec.ofNat 198 (((0x7fffffffc00000f * 2^64 + 0xffffc003746e8dd1) * 2^64 + 0xba3746e8dd1ba374) : Nat))
def v210 : W := (BitVec.ofNat 198 (((0x7fffffffc007ff0 * 2^64 + 0x4788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v211 : W := (BitVec.ofNat 198 (((0x7fffffffc007fff * 2^64 + 0xfe000002704e09c1) * 2^64 + 0x382704e09c138270) : Nat))
def v212 : W := (BitVec.ofNat 198 (((0x7fffffffc007fff * 2^64 + 0xfe00000670ce19c3) * 2^64 + 0x38670ce19c338670) : Nat))
def v213 : W := (BitVec.ofNat 198 (((0x7fffffffc007fff * 2^64 + 0xfe00000678cf19e3) * 2^64 + 0x3c678cf19e33c678) : Nat))
def v214 : W := (BitVec.ofNat 198 (((0x7fffffffc007fff * 2^64 + 0xfe003ffa704e09c1) * 2^64 + 0x382704e09c138270) : Nat))
def v215 : W := (BitVec.ofNat 198 (((0x7fffffffc007fff * 2^64 + 0xffffc002704e09c1) * 2^64 + 0x382704e09c138270) : Nat))
def v216 : W := (BitVec.ofNat 198 (((0x7fffffffc007fff * 2^64 + 0xffffc0077cef9df3) * 2^64 + 0xbe77cef9df3be77c) : Nat))
def v217 : W := (BitVec.ofNat 198 (((0x7fffffffc007fff * 2^64 + 0xfffffffa714e29c5) * 2^64 + 0x38a714e29c538a71) : Nat))
def v218 : W := (BitVec.ofNat 198 (((0x7ffffffffff8000 * 2^64 + 0x7e0fc1f8) * 2^64 + 0x3f07e0fc1f83f07e) : Nat))
def v219 : W := (BitVec.ofNat 198 (((0x7ffffffffff8000 * 2^64 + 0x3ff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v220 : W := (BitVec.ofNat 198 (((0x7ffffffffff8000 * 2^64 + 0x1ffc0010e21c438) * 2^64 + 0x8710e21c4388710e) : Nat))
def v221 : W := (BitVec.ofNat 198 (((0x7ffffffffff8000 * 2^64 + 0x1ffc0017e2fc5f8) * 2^64 + 0xbf17e2fc5f8bf17e) : Nat))
def v222 : W := (BitVec.ofNat 198 (((0x7ffffffffff8000 * 2^64 + 0x1fffff98e31c638) * 2^64 + 0xc718e31c638c718e) : Nat))
def v223 : W := (BitVec.ofNat 198 (((0x7ffffffffff800f * 2^64 + 0xfe000002704e09c1) * 2^64 + 0x382704e09c138270) : Nat))
def v224 : W := (BitVec.ofNat 198 (((0x7ffffffffff800f * 2^64 + 0xfe0000027e4fc9f9) * 2^64 + 0x3f27e4fc9f93f27e) : Nat))
def v225 : W := (BitVec.ofNat 198 (((0x7ffffffffff800f * 2^64 + 0xfe003ffaf05e0bc1) * 2^64 + 0x782f05e0bc1782f0) : Nat))
def v226 : W := (BitVec.ofNat 198 (((0x7ffffffffff800f * 2^64 + 0xffffc0037e6fcdf9) * 2^64 + 0xbf37e6fcdf9bf37e) : Nat))
def v227 : W := (BitVec.ofNat 198 (((0x7fffffffffffff0 * 2^64 + 0x47e8fd1fa) * 2^64 + 0x3f47e8fd1fa3f47e) : Nat))
def v228 : W := (BitVec.ofNat 198 (((0x7fffffffffffff0 * 2^64 + 0x1ffc0057eafd5fa) * 2^64 + 0xbf57eafd5fabf57e) : Nat))
def v229 : W := (BitVec.ofNat 198 (((0x7fffffffffffff0 * 2^64 + 0x1fffffdceb9d73a) * 2^64 + 0xe75ceb9d73ae75ce) : Nat))
def v230 : W := (BitVec.ofNat 198 (((0x7ffffffffffffff * 2^64 + 0xfe0000067ecfd9fb) * 2^64 + 0x3f67ecfd9fb3f67e) : Nat))
def v231 : W := (BitVec.ofNat 198 (((0x7ffffffffffffff * 2^64 + 0xfe003ffef8df1be3) * 2^64 + 0x7c6f8df1be37c6f8) : Nat))
def v232 : W := (BitVec.ofNat 198 (((0x7ffffffffffffff * 2^64 + 0xffffc0077eefddfb) * 2^64 + 0xbf77eefddfbbf77e) : Nat))
def v233 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v234 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x1002004) * 2^64 + 0x80100200400801) : Nat))
def v235 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x2004008) * 2^64 + 0x100200400801002) : Nat))
def v236 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x10020040) * 2^64 + 0x801002004008010) : Nat))
def v237 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x1302604c) * 2^64 + 0x981302604c09813) : Nat))
def v238 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x1702e05c) * 2^64 + 0xb81702e05c0b817) : Nat))
def v239 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x1b03606c) * 2^64 + 0xd81b03606c0d81b) : Nat))
def v240 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x330660cc) * 2^64 + 0x198330660cc19833) : Nat))
def v241 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x530a614c) * 2^64 + 0x298530a614c29853) : Nat))
def v242 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x80100200) * 2^64 + 0x4008010020040080) : Nat))
def v243 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x100200400) * 2^64 + 0x8010020040080100) : Nat))
def v244 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x200400801) * 2^64 + 0x20040080100200) : Nat))
def v245 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x400801002) * 2^64 + 0x40080100200400) : Nat))
def v246 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v247 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v248 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x788f11e23) * 2^64 + 0xc4788f11e23c4788) : Nat))
def v249 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x793f27e4f) * 2^64 + 0xc9f93f27e4fc9f93) : Nat))
def v250 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x7a0f41e83) * 2^64 + 0xd07a0f41e83d07a0) : Nat))
def v251 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x7c0f81f03) * 2^64 + 0xe07c0f81f03e07c0) : Nat))
def v252 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x3ff800000000) * 2^64 + 0x0) : Nat))
def v253 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x3ff81302604c) * 2^64 + 0x981302604c09813) : Nat))
def v254 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x3fff80f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v255 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x1ffc00000000000) * 2^64 + 0x0) : Nat))
def v256 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x1ffc0001302604c) * 2^64 + 0x981302604c09813) : Nat))
def v257 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x1ffc00780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v258 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf80000000000000f) * 2^64 + 0xfe00000000000000) * 2^64 + 0x0) : Nat))
def v259 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf80000000000000f) * 2^64 + 0xfe0000001302604c) * 2^64 + 0x981302604c09813) : Nat))
def v260 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf80000000000000f) * 2^64 + 0xfe00000780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v261 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v262 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x8010020) * 2^64 + 0x400801002004008) : Nat))
def v263 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x1302604c) * 2^64 + 0x981302604c09813) : Nat))
def v264 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x40080100) * 2^64 + 0x2004008010020040) : Nat))
def v265 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x80100200) * 2^64 + 0x4008010020040080) : Nat))
def v266 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x100200400) * 2^64 + 0x8010020040080100) : Nat))
def v267 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x200400801) * 2^64 + 0x20040080100200) : Nat))
def v268 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v269 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x45b8b716e) * 2^64 + 0x2dc5b8b716e2dc5b) : Nat))
def v270 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x4c8991322) * 2^64 + 0x644c8991322644c8) : Nat))
def v271 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x548a91522) * 2^64 + 0xa4548a91522a4548) : Nat))
def v272 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x648c91923) * 2^64 + 0x24648c9192324648) : Nat))
def v273 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v274 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x788f11e23) * 2^64 + 0xc4788f11e23c4788) : Nat))
def v275 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x7c0f81f03) * 2^64 + 0xe07c0f81f03e07c0) : Nat))
def v276 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x7c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v277 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x7ccf99f33) * 2^64 + 0xe67ccf99f33e67cc) : Nat))
def v278 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x7dbfb7f6f) * 2^64 + 0xedfdbfb7f6fedfdb) : Nat))
def v279 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x7e8fd1fa3) * 2^64 + 0xf47e8fd1fa3f47e8) : Nat))
def v280 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x3ff800000000) * 2^64 + 0x0) : Nat))
def v281 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x3ffc48891122) * 2^64 + 0x2444889112224448) : Nat))
def v282 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x3fff80f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v283 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x3fffc8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v284 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x1ffc00000000000) * 2^64 + 0x0) : Nat))
def v285 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x1ffc00448891122) * 2^64 + 0x2444889112224448) : Nat))
def v286 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x1ffc00780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v287 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x1ffc007c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v288 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xfe00000000000000) * 2^64 + 0x0) : Nat))
def v289 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xfe00000448891122) * 2^64 + 0x2444889112224448) : Nat))
def v290 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xfe00000780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v291 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xfe000007c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v292 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v293 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xfffffff80300600c) * 2^64 + 0x180300600c01803) : Nat))
def v294 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xfffffff811022044) * 2^64 + 0x881102204408811) : Nat))
def v295 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xfffffff81302604c) * 2^64 + 0x981302604c09813) : Nat))
def v296 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xfffffffc5b8b716e) * 2^64 + 0x2dc5b8b716e2dc5b) : Nat))
def v297 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xffffffff81f03e07) * 2^64 + 0xc0f81f03e07c0f81) : Nat))
def v298 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xffffffff93f27e4f) * 2^64 + 0xc9f93f27e4fc9f93) : Nat))
def v299 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xffffffffc9f93f27) * 2^64 + 0xe4fc9f93f27e4fc9) : Nat))
def v300 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xffffffffdbfb7f6f) * 2^64 + 0xedfdbfb7f6fedfdb) : Nat))
def v301 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff8000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v302 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff8000) * 2^64 + 0x1302604c) * 2^64 + 0x981302604c09813) : Nat))
def v303 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff8000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v304 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003fffff0) * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v305 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003fffff0) * 2^64 + 0x7c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v306 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v307 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xfffffff81302604c) * 2^64 + 0x981302604c09813) : Nat))
def v308 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v309 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x1302604c) * 2^64 + 0x981302604c09813) : Nat))
def v310 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v311 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc00000f) * 2^64 + 0xfe00000000000000) * 2^64 + 0x0) : Nat))
def v312 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc00000f) * 2^64 + 0xfe00000220440881) * 2^64 + 0x1022044088110220) : Nat))
def v313 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc00000f) * 2^64 + 0xfe000002334668cd) * 2^64 + 0x19a334668cd19a33) : Nat))
def v314 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc00000f) * 2^64 + 0xfe000002a0540a81) * 2^64 + 0x502a0540a81502a0) : Nat))
def v315 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc00000f) * 2^64 + 0xfe00000320640c81) * 2^64 + 0x90320640c8190320) : Nat))
def v316 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc00000f) * 2^64 + 0xfe00000620c41883) * 2^64 + 0x10620c4188310620) : Nat))
def v317 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc00000f) * 2^64 + 0xfe00000780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v318 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc00000f) * 2^64 + 0xfe000007a0f41e83) * 2^64 + 0xd07a0f41e83d07a0) : Nat))
def v319 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc00000f) * 2^64 + 0xfe000007b3f67ecf) * 2^64 + 0xd9fb3f67ecfd9fb3) : Nat))
def v320 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc00000f) * 2^64 + 0xfe000007e0fc1f83) * 2^64 + 0xf07e0fc1f83f07e0) : Nat))
def v321 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc00000f) * 2^64 + 0xfe003ffa20440881) * 2^64 + 0x1022044088110220) : Nat))
def v322 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc00000f) * 2^64 + 0xfe003fffa0f41e83) * 2^64 + 0xd07a0f41e83d07a0) : Nat))
def v323 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc00000f) * 2^64 + 0xffffc00220440881) * 2^64 + 0x1022044088110220) : Nat))
def v324 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc00000f) * 2^64 + 0xffffc007a0f41e83) * 2^64 + 0xd07a0f41e83d07a0) : Nat))
def v325 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007ff0) * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v326 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007ff0) * 2^64 + 0x7c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v327 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xfe00000220440881) * 2^64 + 0x1022044088110220) : Nat))
def v328 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xfe000002604c0981) * 2^64 + 0x302604c098130260) : Nat))
def v329 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xfe000002a0540a81) * 2^64 + 0x502a0540a81502a0) : Nat))
def v330 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xfe00000320640c81) * 2^64 + 0x90320640c8190320) : Nat))
def v331 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xfe00000668cd19a3) * 2^64 + 0x34668cd19a334668) : Nat))
def v332 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xfe000007a0f41e83) * 2^64 + 0xd07a0f41e83d07a0) : Nat))
def v333 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xfe000007e0fc1f83) * 2^64 + 0xf07e0fc1f83f07e0) : Nat))
def v334 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xfe000007e8fd1fa3) * 2^64 + 0xf47e8fd1fa3f47e8) : Nat))
def v335 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xfe003ffa20440881) * 2^64 + 0x1022044088110220) : Nat))
def v336 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xfe003fffa0f41e83) * 2^64 + 0xd07a0f41e83d07a0) : Nat))
def v337 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xffffc00220440881) * 2^64 + 0x1022044088110220) : Nat))
def v338 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xffffc007a0f41e83) * 2^64 + 0xd07a0f41e83d07a0) : Nat))
def v339 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v340 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xfffffff81302604c) * 2^64 + 0x981302604c09813) : Nat))
def v341 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xfffffffa334668cd) * 2^64 + 0x19a334668cd19a33) : Nat))
def v342 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xffffffffa1f43e87) * 2^64 + 0xd0fa1f43e87d0fa1) : Nat))
def v343 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xffffffffb3f67ecf) * 2^64 + 0xd9fb3f67ecfd9fb3) : Nat))
def v344 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v345 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0xe01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v346 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0xf01e03c) * 2^64 + 0x780f01e03c0780f) : Nat))
def v347 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0x1302604c) * 2^64 + 0x981302604c09813) : Nat))
def v348 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0x1e03c078) * 2^64 + 0xf01e03c0780f01e) : Nat))
def v349 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0x1f03e07c) * 2^64 + 0xf81f03e07c0f81f) : Nat))
def v350 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0x5f0be17c) * 2^64 + 0x2f85f0be17c2f85f) : Nat))
def v351 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0x78ef1de3b) * 2^64 + 0xc778ef1de3bc778e) : Nat))
def v352 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0x79ff3fe7f) * 2^64 + 0xcff9ff3fe7fcff9f) : Nat))
def v353 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0x3ff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v354 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0x3ff81f03e07c) * 2^64 + 0xf81f03e07c0f81f) : Nat))
def v355 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0x1ffc0000e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v356 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0x1ffc0001f03e07c) * 2^64 + 0xf81f03e07c0f81f) : Nat))
def v357 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe0000000e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v358 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe0000001f03e07c) * 2^64 + 0xf81f03e07c0f81f) : Nat))
def v359 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe00000220440881) * 2^64 + 0x1022044088110220) : Nat))
def v360 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe0000023f47e8fd) * 2^64 + 0x1fa3f47e8fd1fa3f) : Nat))
def v361 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe000007a0f41e83) * 2^64 + 0xd07a0f41e83d07a0) : Nat))
def v362 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe000007aef5debb) * 2^64 + 0xd77aef5debbd77ae) : Nat))
def v363 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe000007bff7feff) * 2^64 + 0xdffbff7feffdffbf) : Nat))
def v364 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe003ff800000000) * 2^64 + 0x0) : Nat))
def v365 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffffffff0) * 2^64 + 0xe01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v366 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffffffff0) * 2^64 + 0x1f03e07c) * 2^64 + 0xf81f03e07c0f81f) : Nat))
def v367 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffffffff0) * 2^64 + 0x44e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v368 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffffffff0) * 2^64 + 0x45f8bf17e) * 2^64 + 0x2fc5f8bf17e2fc5f) : Nat))
def v369 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffffffff0) * 2^64 + 0x7cef9df3b) * 2^64 + 0xe77cef9df3be77ce) : Nat))
def v370 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffffffff0) * 2^64 + 0x3ff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v371 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xfe0000000e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v372 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xfe000007eefddfbb) * 2^64 + 0xf77eefddfbbf77ee) : Nat))
def v373 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v374 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xfffffff80f01e03c) * 2^64 + 0x780f01e03c0780f) : Nat))
def v375 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xfffffff81302604c) * 2^64 + 0x981302604c09813) : Nat))
def v376 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xfffffff81f03e07c) * 2^64 + 0xf81f03e07c0f81f) : Nat))
def v377 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xfffffffc5f8bf17e) * 2^64 + 0x2fc5f8bf17e2fc5f) : Nat))
def v378 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000000000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v379 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000000000) * 2^64 + 0x1302604c) * 2^64 + 0x981302604c09813) : Nat))
def v380 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000000000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v381 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007ff0) * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v382 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007ff0) * 2^64 + 0x7c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v383 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007fff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v384 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007fff) * 2^64 + 0xfffffff81302604c) * 2^64 + 0x981302604c09813) : Nat))
def v385 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff8000) * 2^64 + 0x3ff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v386 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff8000) * 2^64 + 0x3ff89312624c) * 2^64 + 0x4989312624c49893) : Nat))
def v387 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff8000) * 2^64 + 0x3ff980300600) * 2^64 + 0xc0180300600c0180) : Nat))
def v388 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff8000) * 2^64 + 0x3ffa80500a01) * 2^64 + 0x40280500a0140280) : Nat))
def v389 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff8000) * 2^64 + 0x3ffc80901202) * 2^64 + 0x4048090120240480) : Nat))
def v390 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff8000) * 2^64 + 0x3fff80f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v391 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff8000) * 2^64 + 0x3fff93f27e4f) * 2^64 + 0xc9f93f27e4fc9f93) : Nat))
def v392 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff8000) * 2^64 + 0x1fffff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v393 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff8000) * 2^64 + 0x1ffffff80f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v394 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff800f) * 2^64 + 0xfe003ff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v395 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff800f) * 2^64 + 0xfe003fff80f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v396 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003fffff0) * 2^64 + 0x3ff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v397 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003fffff0) * 2^64 + 0x3ff980300600) * 2^64 + 0xc0180300600c0180) : Nat))
def v398 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003fffff0) * 2^64 + 0x3ffa80500a01) * 2^64 + 0x40280500a0140280) : Nat))
def v399 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003fffff0) * 2^64 + 0x3ffcc8991322) * 2^64 + 0x644c8991322644c8) : Nat))
def v400 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003fffff0) * 2^64 + 0x3fff80f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v401 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003fffff0) * 2^64 + 0x3fffc8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v402 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003fffff0) * 2^64 + 0x1fffff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v403 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003fffff0) * 2^64 + 0x1ffffff80f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v404 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ffffff) * 2^64 + 0xfe003ff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v405 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ffffff) * 2^64 + 0xfe003fff80f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v406 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ffffff) * 2^64 + 0xfffffff89312624c) * 2^64 + 0x4989312624c49893) : Nat))
def v407 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ffffff) * 2^64 + 0xffffffff81f03e07) * 2^64 + 0xc0f81f03e07c0f81) : Nat))
def v408 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ffffff) * 2^64 + 0xffffffff93f27e4f) * 2^64 + 0xc9f93f27e4fc9f93) : Nat))
def v409 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffc00000f) * 2^64 + 0xfe00000220440881) * 2^64 + 0x1022044088110220) : Nat))
def v410 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffc00000f) * 2^64 + 0xfe000007a0f41e83) * 2^64 + 0xd07a0f41e83d07a0) : Nat))
def v411 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0xe01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v412 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x1f03e07c) * 2^64 + 0xf81f03e07c0f81f) : Nat))
def v413 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x3ff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v414 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x3ff89f13e27c) * 2^64 + 0x4f89f13e27c4f89f) : Nat))
def v415 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x3fff80f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v416 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x3fff8ef1de3b) * 2^64 + 0xc778ef1de3bc778e) : Nat))
def v417 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x3fff9ff3fe7f) * 2^64 + 0xcff9ff3fe7fcff9f) : Nat))
def v418 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff800f) * 2^64 + 0xfe003ff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v419 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff800f) * 2^64 + 0xfe003ffaa0540a81) * 2^64 + 0x502a0540a81502a0) : Nat))
def v420 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff800f) * 2^64 + 0xfe003fff80f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v421 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff800f) * 2^64 + 0xfe003fffa0f41e83) * 2^64 + 0xd07a0f41e83d07a0) : Nat))
def v422 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffffffff0) * 2^64 + 0x3fffcef9df3b) * 2^64 + 0xe77cef9df3be77ce) : Nat))
def v423 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffffffff) * 2^64 + 0xfe003ffaa0540a81) * 2^64 + 0x502a0540a81502a0) : Nat))
def v424 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffffffff) * 2^64 + 0xfe003fffa0f41e83) * 2^64 + 0xd07a0f41e83d07a0) : Nat))
def v425 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffffffff) * 2^64 + 0xfe003fffe8fd1fa3) * 2^64 + 0xf47e8fd1fa3f47e8) : Nat))
def v426 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v427 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1302604c) * 2^64 + 0x981302604c09813) : Nat))
def v428 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v429 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffc00000000000) * 2^64 + 0x0) : Nat))
def v430 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffc00104208410) * 2^64 + 0x8210420841082104) : Nat))
def v431 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffc0011722e45c) * 2^64 + 0x8b91722e45c8b917) : Nat))
def v432 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffc00184308610) * 2^64 + 0xc2184308610c2184) : Nat))
def v433 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffc00304608c11) * 2^64 + 0x82304608c1182304) : Nat))
def v434 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffc00504a09412) * 2^64 + 0x82504a0941282504) : Nat))
def v435 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffc00780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v436 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffc00784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v437 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffc0078cf19e33) * 2^64 + 0xc678cf19e33c678c) : Nat))
def v438 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffc00797f2fe5f) * 2^64 + 0xcbf97f2fe5fcbf97) : Nat))
def v439 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1fffff904208410) * 2^64 + 0x8210420841082104) : Nat))
def v440 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffffff84f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v441 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff00000000000f) * 2^64 + 0xffffc00104208410) * 2^64 + 0x8210420841082104) : Nat))
def v442 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff00000000000f) * 2^64 + 0xffffc00784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v443 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v444 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x7c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v445 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x1ffc00104208410) * 2^64 + 0x8210420841082104) : Nat))
def v446 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x1ffc0010c218430) * 2^64 + 0x8610c2184308610c) : Nat))
def v447 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x1ffc00184308610) * 2^64 + 0xc2184308610c2184) : Nat))
def v448 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x1ffc00304608c11) * 2^64 + 0x82304608c1182304) : Nat))
def v449 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x1ffc0054ca99532) * 2^64 + 0xa654ca99532a654c) : Nat))
def v450 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x1ffc00784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v451 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x1ffc0078cf19e33) * 2^64 + 0xc678cf19e33c678c) : Nat))
def v452 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x1ffc007ccf99f33) * 2^64 + 0xe67ccf99f33e67cc) : Nat))
def v453 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x1fffff904208410) * 2^64 + 0x8210420841082104) : Nat))
def v454 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x1ffffff84f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v455 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007fff) * 2^64 + 0xffffc00104208410) * 2^64 + 0x8210420841082104) : Nat))
def v456 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007fff) * 2^64 + 0xffffc00784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v457 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007fff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v458 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007fff) * 2^64 + 0xfffffff81302604c) * 2^64 + 0x981302604c09813) : Nat))
def v459 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007fff) * 2^64 + 0xfffffff91722e45c) * 2^64 + 0x8b91722e45c8b917) : Nat))
def v460 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007fff) * 2^64 + 0xffffffff85f0be17) * 2^64 + 0xc2f85f0be17c2f85) : Nat))
def v461 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007fff) * 2^64 + 0xffffffff97f2fe5f) * 2^64 + 0xcbf97f2fe5fcbf97) : Nat))
def v462 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000003ff8000) * 2^64 + 0x1ffc00104208410) * 2^64 + 0x8210420841082104) : Nat))
def v463 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000003ff8000) * 2^64 + 0x1ffc00784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v464 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc000000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v465 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc000000) * 2^64 + 0x1302604c) * 2^64 + 0x981302604c09813) : Nat))
def v466 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc000000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v467 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc000000) * 2^64 + 0x1ffc00104208410) * 2^64 + 0x8210420841082104) : Nat))
def v468 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc000000) * 2^64 + 0x1ffc00784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v469 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc00000f) * 2^64 + 0xfe00000220440881) * 2^64 + 0x1022044088110220) : Nat))
def v470 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc00000f) * 2^64 + 0xfe000007a0f41e83) * 2^64 + 0xd07a0f41e83d07a0) : Nat))
def v471 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc00000f) * 2^64 + 0xffffc007a4f49e93) * 2^64 + 0xd27a4f49e93d27a4) : Nat))
def v472 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc007ff0) * 2^64 + 0x7c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v473 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc007fff) * 2^64 + 0xffffc007ecfd9fb3) * 2^64 + 0xf67ecfd9fb3f67ec) : Nat))
def v474 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001fffff8000) * 2^64 + 0xe01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v475 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001fffff8000) * 2^64 + 0x1f03e07c) * 2^64 + 0xf81f03e07c0f81f) : Nat))
def v476 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001fffff8000) * 2^64 + 0x1ffc0010e21c438) * 2^64 + 0x8710e21c4388710e) : Nat))
def v477 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001fffff8000) * 2^64 + 0x1ffc0011f23e47c) * 2^64 + 0x8f91f23e47c8f91f) : Nat))
def v478 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001fffff8000) * 2^64 + 0x1ffc0078ef1de3b) * 2^64 + 0xc778ef1de3bc778e) : Nat))
def v479 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffffffff0) * 2^64 + 0x44e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v480 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffffffff0) * 2^64 + 0x1ffc0010e21c438) * 2^64 + 0x8710e21c4388710e) : Nat))
def v481 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffffffff0) * 2^64 + 0x1ffc0054ea9d53a) * 2^64 + 0xa754ea9d53aa754e) : Nat))
def v482 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffffffff0) * 2^64 + 0x1ffc007cef9df3b) * 2^64 + 0xe77cef9df3be77ce) : Nat))
def v483 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001fffffffff) * 2^64 + 0xfffffff91f23e47c) * 2^64 + 0x8f91f23e47c8f91f) : Nat))
def v484 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v485 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1302604c) * 2^64 + 0x981302604c09813) : Nat))
def v486 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v487 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x710e21c4) * 2^64 + 0x388710e21c438871) : Nat))
def v488 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x720e41c8) * 2^64 + 0x390720e41c839072) : Nat))
def v489 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x730e61cc) * 2^64 + 0x398730e61cc39873) : Nat))
def v490 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x7b0f61ec) * 2^64 + 0x3d87b0f61ec3d87b) : Nat))
def v491 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x7f0fe1fc3) * 2^64 + 0xf87f0fe1fc3f87f0) : Nat))
def v492 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x7f3fe7fcf) * 2^64 + 0xf9ff3fe7fcff9ff3) : Nat))
def v493 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x3ff8700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v494 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x3ff8730e61cc) * 2^64 + 0x398730e61cc39873) : Nat))
def v495 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1ffc000700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v496 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1ffc000730e61cc) * 2^64 + 0x398730e61cc39873) : Nat))
def v497 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1ffc00104208410) * 2^64 + 0x8210420841082104) : Nat))
def v498 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1ffc001772ee5dc) * 2^64 + 0xbb9772ee5dcbb977) : Nat))
def v499 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1ffc00784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v500 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1ffc007f4fe9fd3) * 2^64 + 0xfa7f4fe9fd3fa7f4) : Nat))
def v501 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1ffc007f7feffdf) * 2^64 + 0xfbff7feffdffbff7) : Nat))
def v502 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1fffff800000000) * 2^64 + 0x0) : Nat))
def v503 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe00000000f) * 2^64 + 0xfe000000700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v504 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe00000000f) * 2^64 + 0xfe000000730e61cc) * 2^64 + 0x398730e61cc39873) : Nat))
def v505 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v506 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x730e61cc) * 2^64 + 0x398730e61cc39873) : Nat))
def v507 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x4788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v508 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x47b8f71ee) * 2^64 + 0x3dc7b8f71ee3dc7b) : Nat))
def v509 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x7f8ff1fe3) * 2^64 + 0xfc7f8ff1fe3fc7f8) : Nat))
def v510 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x3ff8700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v511 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x1ffc000700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v512 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x1ffc007fcff9ff3) * 2^64 + 0xfe7fcff9ff3fe7fc) : Nat))
def v513 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007fff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v514 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007fff) * 2^64 + 0xfffffff81302604c) * 2^64 + 0x981302604c09813) : Nat))
def v515 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007fff) * 2^64 + 0xfffffff8710e21c4) * 2^64 + 0x388710e21c438871) : Nat))
def v516 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007fff) * 2^64 + 0xfffffff8730e61cc) * 2^64 + 0x398730e61cc39873) : Nat))
def v517 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007fff) * 2^64 + 0xfffffffc7b8f71ee) * 2^64 + 0x3dc7b8f71ee3dc7b) : Nat))
def v518 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff8000) * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v519 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff8000) * 2^64 + 0x730e61cc) * 2^64 + 0x398730e61cc39873) : Nat))
def v520 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff8000) * 2^64 + 0x3ff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v521 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff8000) * 2^64 + 0x3ff8f31e63cc) * 2^64 + 0x798f31e63cc798f3) : Nat))
def v522 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff8000) * 2^64 + 0x3fff80f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v523 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff8000) * 2^64 + 0x3ffff0fe1fc3) * 2^64 + 0xf87f0fe1fc3f87f0) : Nat))
def v524 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff8000) * 2^64 + 0x3ffff3fe7fcf) * 2^64 + 0xf9ff3fe7fcff9ff3) : Nat))
def v525 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff8000) * 2^64 + 0x1fffff880100200) * 2^64 + 0x4008010020040080) : Nat))
def v526 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff8000) * 2^64 + 0x1fffff984308610) * 2^64 + 0xc2184308610c2184) : Nat))
def v527 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff8000) * 2^64 + 0x1ffffff80f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v528 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff8000) * 2^64 + 0x1ffffff84f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v529 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003fffff0) * 2^64 + 0x3ffff8ff1fe3) * 2^64 + 0xfc7f8ff1fe3fc7f8) : Nat))
def v530 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003fffff0) * 2^64 + 0x1fffff984308610) * 2^64 + 0xc2184308610c2184) : Nat))
def v531 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003fffff0) * 2^64 + 0x1ffffff84f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v532 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003fffff0) * 2^64 + 0x1ffffffccf99f33) * 2^64 + 0xe67ccf99f33e67cc) : Nat))
def v533 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v534 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x730e61cc) * 2^64 + 0x398730e61cc39873) : Nat))
def v535 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc00000f) * 2^64 + 0xfe000002704e09c1) * 2^64 + 0x382704e09c138270) : Nat))
def v536 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc00000f) * 2^64 + 0xfe000002734e69cd) * 2^64 + 0x39a734e69cd39a73) : Nat))
def v537 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc00000f) * 2^64 + 0xfe000007f0fe1fc3) * 2^64 + 0xf87f0fe1fc3f87f0) : Nat))
def v538 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007ff0) * 2^64 + 0x4788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v539 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007fff) * 2^64 + 0xfe000002704e09c1) * 2^64 + 0x382704e09c138270) : Nat))
def v540 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007fff) * 2^64 + 0xfe00000678cf19e3) * 2^64 + 0x3c678cf19e33c678) : Nat))
def v541 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007fff) * 2^64 + 0xfe000007f8ff1fe3) * 2^64 + 0xfc7f8ff1fe3fc7f8) : Nat))
def v542 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007fff) * 2^64 + 0xfffffffa734e69cd) * 2^64 + 0x39a734e69cd39a73) : Nat))
def v543 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff8000) * 2^64 + 0x7f0fe1fc) * 2^64 + 0x3f87f0fe1fc3f87f) : Nat))
def v544 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff8000) * 2^64 + 0x1ffffff8ef1de3b) * 2^64 + 0xc778ef1de3bc778e) : Nat))
def v545 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff800f) * 2^64 + 0xfe003ffff0fe1fc3) * 2^64 + 0xf87f0fe1fc3f87f0) : Nat))
def v546 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffffffff0) * 2^64 + 0x47f8ff1fe) * 2^64 + 0x3fc7f8ff1fe3fc7f) : Nat))
set_option maxRecDepth 4000 in
def dic : Array W := #[v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,v25,v26,v27,v28,v29,v30,v31,v32,v33,v34,v35,v36,v37,v38,v39,v40,v41,v42,v43,v44,v45,v46,v47,v48,v49,v50,v51,v52,v53,v54,v55,v56,v57,v58,v59,v60,v61,v62,v63,v64,v65,v66,v67,v68,v69,v70,v71,v72,v73,v74,v75,v76,v77,v78,v79,v80,v81,v82,v83,v84,v85,v86,v87,v88,v89,v90,v91,v92,v93,v94,v95,v96,v97,v98,v99,v100,v101,v102,v103,v104,v105,v106,v107,v108,v109,v110,v111,v112,v113,v114,v115,v116,v117,v118,v119,v120,v121,v122,v123,v124,v125,v126,v127,v128,v129,v130,v131,v132,v133,v134,v135,v136,v137,v138,v139,v140,v141,v142,v143,v144,v145,v146,v147,v148,v149,v150,v151,v152,v153,v154,v155,v156,v157,v158,v159,v160,v161,v162,v163,v164,v165,v166,v167,v168,v169,v170,v171,v172,v173,v174,v175,v176,v177,v178,v179,v180,v181,v182,v183,v184,v185,v186,v187,v188,v189,v190,v191,v192,v193,v194,v195,v196,v197,v198,v199,v200,v201,v202,v203,v204,v205,v206,v207,v208,v209,v210,v211,v212,v213,v214,v215,v216,v217,v218,v219,v220,v221,v222,v223,v224,v225,v226,v227,v228,v229,v230,v231,v232,v233,v234,v235,v236,v237,v238,v239,v240,v241,v242,v243,v244,v245,v246,v247,v248,v249,v250,v251,v252,v253,v254,v255,v256,v257,v258,v259,v260,v261,v262,v263,v264,v265,v266,v267,v268,v269,v270,v271,v272,v273,v274,v275,v276,v277,v278,v279,v280,v281,v282,v283,v284,v285,v286,v287,v288,v289,v290,v291,v292,v293,v294,v295,v296,v297,v298,v299,v300,v301,v302,v303,v304,v305,v306,v307,v308,v309,v310,v311,v312,v313,v314,v315,v316,v317,v318,v319,v320,v321,v322,v323,v324,v325,v326,v327,v328,v329,v330,v331,v332,v333,v334,v335,v336,v337,v338,v339,v340,v341,v342,v343,v344,v345,v346,v347,v348,v349,v350,v351,v352,v353,v354,v355,v356,v357,v358,v359,v360,v361,v362,v363,v364,v365,v366,v367,v368,v369,v370,v371,v372,v373,v374,v375,v376,v377,v378,v379,v380,v381,v382,v383,v384,v385,v386,v387,v388,v389,v390,v391,v392,v393,v394,v395,v396,v397,v398,v399,v400,v401,v402,v403,v404,v405,v406,v407,v408,v409,v410,v411,v412,v413,v414,v415,v416,v417,v418,v419,v420,v421,v422,v423,v424,v425,v426,v427,v428,v429,v430,v431,v432,v433,v434,v435,v436,v437,v438,v439,v440,v441,v442,v443,v444,v445,v446,v447,v448,v449,v450,v451,v452,v453,v454,v455,v456,v457,v458,v459,v460,v461,v462,v463,v464,v465,v466,v467,v468,v469,v470,v471,v472,v473,v474,v475,v476,v477,v478,v479,v480,v481,v482,v483,v484,v485,v486,v487,v488,v489,v490,v491,v492,v493,v494,v495,v496,v497,v498,v499,v500,v501,v502,v503,v504,v505,v506,v507,v508,v509,v510,v511,v512,v513,v514,v515,v516,v517,v518,v519,v520,v521,v522,v523,v524,v525,v526,v527,v528,v529,v530,v531,v532,v533,v534,v535,v536,v537,v538,v539,v540,v541,v542,v543,v544,v545,v546]

def limbs : List ℕ → ℕ
  | [] => 0
  | x::xs => x ||| (limbs xs <<< 64)

def rowsUnpack : ℕ → ℕ → List W → List (List W)
  | 0, _, _ => []
  | n+1, x, prev =>
    let p := x % 16
    let len := (x >>> 4) % 16
    let y := x >>> 8
    let newRow := prev.take p ++ (List.range len).map (fun i => dic[(y >>> (10*i)) % 1024]!)
    newRow :: rowsUnpack n (y >>> (10*len)) newRow

def lf (n : ℕ) (xs : List ℕ) : BankTree := .block (rowsUnpack n (limbs xs) [])

abbrev br := BankTree.fork

theorem mergeOK {f : List W → Bool} {l r : BankTree} {p : List W}
    (a : l.rows.all f = true) (b : r.rows.all f = true) :
    (BankTree.fork p l r).rows.all f = true := by simp [BankTree.rows,List.all_append,a,b]

def t0g0 : BankTree := (lf 0 [])
def t0_0 : BankTree := t0g0
theorem safe0 : Safe 0 t0_0 := by intro ws h; simp [t0_0,t0g0,lf,rowsUnpack,BankTree.contains] at h
def t1g0 : BankTree := (lf 0 [])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t1g0 : t1g0.rows.all (refuses 0 t0_0) = true := by decide +kernel
def t1_0 : BankTree := t1g0
theorem safe1 : Safe 1 t1_0 := certify 0 t0_0 t1_0 safe0 vfy_t1g0
def t2g0 : BankTree := (lf 0 [])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t2g0 : t2g0.rows.all (refuses 1 t1_0) = true := by decide +kernel
def t2_0 : BankTree := t2g0
theorem safe2 : Safe 2 t2_0 := certify 1 t1_0 t2_0 safe1 vfy_t2g0
def t3g0 : BankTree := (br [v92,v197,v213,v233] (lf 34 [0x62317d8731482740,0x808a1b77089d03a0,0x7770683186c4e177,0x496317909e1ccc61,0x86c4e176308a1b60,0xc52d0c6176049c31,0x34c558354c5315b0,0x137718c22781813,0xdb317718134cc5e,0xf61b4520c100e93a,0x90c6107a45c0f101,0x2408417722841752,0x48a0213805c41cc4,0x218c6148088a1480,0xa5324c60213805a5,0x88a14805a531809,0xa016d07314902148,0x7a47717102108048,0x210]) (lf 35 [0xa9313a4d53145c40,0x93a09218902107a5,0xd2422480d9258c4e,0x280c6174909c3186,0x891c334a2313a4d9,0x178124334c4e935c,0x961a101dc490d33,0x4077124334c61749,0x586c403a4cd2886b,0xb41e86d403a4d92,0x358891833496315b,0x73403a4cd27cc4e9,0x729077403a4be278,0x6955d2f886408417,0xd331631243349640,0x1490cd2710181490,0xc4d75538c5291018,0x6a577226a575225d,0xa95dcc6106a57531,0x25d53e314b440841,0x55d324be40695752,0x2146955d3169]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t3g0 : t3g0.rows.all (refuses 2 t2_0) = true := by decide +kernel
def t3_0 : BankTree := t3g0
theorem safe3 : Safe 3 t3_0 := certify 2 t2_0 t3_0 safe2 vfy_t3g0
def t4g0 : BankTree := (br [v39,v48,v82,v489,v525] (br [v25,v92,v197,v205,v233] (lf 48 [0xca177706209c1550,0xc604cd3285d81258,0x4ca174909618905d,0x2433496417712433,0x61cc4209c1950605,0x1e9134c9f66948df,0x7708dd0388623284,0x9632790961ccca17,0x90ca176048d7a384,0xe328416c235b0c52,0x560cd314c9a5574a,0xdc6048d2d378cd32,0x84dc323a4e236cc9,0x1323a4df378c8e93,0x378cd0b506177718,0xc9f61b4420c104e9,0xd8105d32841e9170,0xe105d4a43283c520,0x83d782fcca105dc8,0x4183c520d8117832,0x5b4237d9271cc42,0x88e108048e02148,0x214805a51e8ca108,0x4c532695272b8ca0,0x327d9a549cca0269,0x6108088e10805a5,0x3171061049ca4135,0x2107a47]) (lf 48 [0xc8e9334c51701950,0x41c85d41841e9694,0x8ca108107332811b,0x10811a532811a41e,0x8904e93849618506,0xd24258c8e9388921,0x490c9dc490cd3285,0xb0a41e86d4185ddc,0x933c8cfc33496325,0x72413a4cd260c8e,0xbe2587341811b45e,0xe0ca105dca4323a4,0x55d2f87a41842045,0x69051a25e0bf3269,0x46908e046897832,0x90c981490cd25906,0x127314a44185d814,0x48d77145d53e235b,0x49cc9a55dc8da55d,0xca1069575328416c,0xd314be41841a55dc,0xd06106955d326955,0x78314c9784f8c42f,0x1106106957832695,0x57831506045e13e3,0xdc60524335060469,0x854210811a55e105,0x422503a4cd2586d0,0x6208d40e9334961b,0x618825503a4cd288,0x1483009d40e93649,0x7d862])) (br [v39,v66,v122,v396,v535] (lf 48 [0x8e0d7a4520c02750,0x1c8e108188e0d810,0xc237909e188ca108,0x9f914799e0237e5d,0x6049632799dc1a0c,0x327e451e66308df9,0x21e9278c9e66049c,0xc6308de0604a4328,0x9dc604b03278051d,0x1883941560c52d0c,0xc9e66049632799dc,0x91043c4177181290,0x8ca177706232841e,0x58314a43285d8125,0xca1056c8e105608d,0x91dc414177181334,0x4c8e9354c532841e,0xae1884241841e96a,0xca1b1485dbd2386d,0x78386a3285dae1a0,0xc923790861ccca1,0x8de514791c42379,0x7a48e147948e1479,0xe91d8ca0e7ec8e13,0x6d811e8ca1314841,0x8]) (lf 48 [0x52176307a1082750,0x18ca17604833286c,0x5324c9e514791a52,0x8dbd604cd32795a,0x604d3326f451ae63,0xa33285e0e63cc9ae,0x3851e4694ca0e7ed,0x83284de923851e52,0x84b4184c52107a5a,0xc52d04d41841e914,0x285dae1884e413a4,0xd811e8ca107a4733,0x694c9ae604cd3285,0x41e91cc5141841e9,0x23285ddc18852418,0x7907a1ccc9e96d07,0x23790c5233a4ae23,0x107908de514791b4,0x520e7988e107948e,0x51f3147c5e923840,0xca108108e1014838,0xc604cd3285d81258,0x9e923839e668cc9d,0x417a5b41c05b4183,0xd07a3285ddc1a862,0x16c2])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t4g0 : t4g0.rows.all (refuses 3 t3_0) = true := by decide +kernel
def t4g1 : BankTree := (br [v39,v150,v205,v295,v396] (br [v39,v98,v476,v535,v540] (lf 48 [0x8d583547a1882750,0x6c52175b48e1b564,0xc218ca1756483328,0x4c8e93a08c3285dd,0x533496323a4d525,0x23480511c1446051,0xe93508d05143a4d3,0x8ce93588dd03548c,0x148e1b3a48ce935c,0x93349c3286c52174,0x9233a4d32341450e,0x8c8e93349d3285ce,0x23740cd233a4cc27,0xc8e93349f3285ddc,0x4e0a4323a4cd280,0x3278051dc51c8de,0x85ddc2d0c9dc4e0b,0xdc4148de03a4cd32,0xc9dc3a4d33278051,0x77710c3285ddc354,0x14b3285ddc450ca1,0x3285ddc5bcca1777,0x5de1770ca17771c1,0x85dfb238]) (lf 48 [0x61c85ddc1882750,0xd258ca175647a1a1,0xce934c8d05143a4c,0x3a4cd270ca173a48,0xe9334c9dc4e0a432,0x13a4cd2586941770,0x49632799dc1cc6a4,0x32771a3290ca1760,0x7181334ca17564c5,0xc413a4cd2586b417,0x1d073413a4cd2586,0x8ce928c9e327a5b4,0x1560c52d0ca107a4,0x4a4327a586254774,0x1e9061056c8d5831,0x8da25e08da2574b4,0x34c9a56708da566c,0xc146056d23631593,0x4d5326055934cc98,0x81564cd20d059d57,0x8cca176049621905,0x5dc604cd326955d2,0x290ca176049e2590,0x8c14605472363138,0x4b432605382c0c9,0xd23630e9334ca176,0xd8c146050523630e,0x1814308])) (br [v39,v180,v197,v318,v347] (lf 48 [0x8d8c49ccd2582750,0x48d815bc8d8152c,0x7051fb1478451c16,0x13b48d813a4d3328,0xd81233a4db354c98,0x85d81430ca181485,0x8152cca176051432,0xec8e1763d813285d,0x363cca1c85c8e177,0x605382909c41799a,0x813b48d813a4cd32,0x48ce936ccd27905,0xd324a34177451dc6,0x106146955d326955,0x2356c5158538c529,0x5d236a55b236a558,0x74c83268d6f236a1,0x6a558326a051a55,0x55d32841a956cca1,0x84c52106a08e1369,0xa363cca0e68d6f32,0x16955d2d0ac41771,0x55d326955d314b04,0xa5574c52c9061069,0x14c95d4f8c42d105,0x5613e3]) (lf 48 [0x8d5b4f8c52d02750,0x9451a35648da5560,0x459d5d236955b236,0xe08da51468c51691,0x93277181334c9a55,0x839a3574ca0e68d5,0xc5415753e308bb41,0x5574d5325753e318,0x50586574cc32505a,0x81430c9dc604d533,0x64c9dc6051432771,0x9dc6056f328398f5,0x771c1237718f604c,0xed388db41785dc23,0x7104f63b4e832450,0x4df37905143b4e13,0xe9148300b541143b,0x15753e314b441841,0x83050450ed378cd4,0x2380852017106210,0x123811c823811c7,0x46a328520223852,0x41b0ca108088e108,0x48e046507a32811b,0x1480586218ca0465,0xc53281186220ca02,0x80986324ca02644])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t4g1 : t4g1.rows.all (refuses 3 t3_0) = true := by decide +kernel
def t4g2 : BankTree := (br [v60,v122,v164,v375,v390] (br [v48,v122,v191,v349,v405] (lf 48 [0x8e14805861083050,0x384201644ca14808,0x5b41885241842022,0x2b86d32842012380,0x32290ca108108ce9,0x13a4c52d05c41841,0x1bd237fdb41885d4,0x811c323811c22381,0x41a8ca046d06832,0xe8c9e96d06b32842,0x32381190238118c1,0xca0461883327a59,0x1081191328118621,0x908d202fc9618906,0xe3279924270c9f94,0x3a4bf280c8e92f89,0xe92e48d1c290a232,0x90b03278124290c8,0xe23811bd5e0c9dc4,0x1c323811c223811b,0x1a1060478dc43281,0x7124290c9e649096,0x81a906046d178327,0x290a21ad06108117,0x4e92fc961b104e9,0x92dc8d18290961b5,0x7a413a4a427cc8e,0x193146497829]) (lf 48 [0x8d95574bf1e83050,0x317832640518c5e0,0xf20d06046408e046,0x811865e0c9865e0b,0x7832619782fc8441,0x6574be2190604619,0x90586574bf221058,0x9249c8d8c490a425,0x9cbf32605242c0c9,0x581490a4271058c4,0x5e0c977450c52910,0x195d324be416d192,0x6448e146195d326,0x10610645782fd061,0x7831506045e11431,0x811915e10604645,0x811b41885d0e5421,0x9618906046187a32,0x277124290c9e6490,0xbf1e906046d1783,0x41811865e0c9865e,0x743a506052429096,0x1861e8ca046d0621,0x41811b45e0624181,0x197832619782fc7a,0x127290410f142046,0x327a5b41885c4184,0xa4c5290c9e96187a,0x93d8c532840ed233,0xca174909618905e,0xdc490cd326d17729,0x1865d4a41e905])) (br [v66,v115,v190,v201,v233] (lf 48 [0x5865dca41e83c50,0x52910581490cd259,0x2586d0f541773d8c,0xd0621743e503a4a4,0x2417a5861e8c9e96,0x2907a413a4a42886,0xd06216c3f5061978,0xa42586210141e96,0x1b104e9290a03248,0x907710540e929096,0x927314a441841272,0x841a949cc9a91453,0x8d203647a1884250,0x285d2420cca1b490,0x4d9220ca024f8863,0x35c8d1c3348a323a,0xcd328093e324c8e9,0x108dc749c8dbd490,0xe326b92434cc9c97,0x4907a1a1060471d3,0x6a416b924334ca17,0x28093e2385d24314,0x48a1ad060e490cd3,0xe93647a1b104e933,0x588d183347a1b504,0x3413a4cd21cc8e93,0x2f88632809141e87,0x2728cca023d88ce9,0x4927290ca1414711,0x249d142b8ca13148,0x20e490b43]) (lf 48 [0x8ce9324be1cc4250,0x50c53285051c43b4,0x6324c9fb4908e024,0x841272907641808f,0xa55fcb41e9061314,0x51272363124334c9,0x44f8c981490d3326,0x6052433483418119,0xbe326952728c8641,0x549cc928d05a53b4,0x4a441851a549cc9a,0x320c9a81469d2731,0xa549cc9a81469527,0x41a823849a72384d,0x549cc52c90613148,0x451a3490c52d105a,0x2f9060e68d243269,0x51a53b4c9a53b4c9,0xd3264527330c5418,0x52723644518f490c,0x4161927330c9416a,0xb44d508398f490cd,0xc529104e92d07a1,0x241e862139412745,0xe905ae490cd3285d,0x731454181490cd1,0x7318452508412729,0x74909618905e96d0,0xc6d4177124334ca1,0x811b41c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t4g2 : t4g2.rows.all (refuses 3 t3_0) = true := by decide +kernel
def t4g3 : BankTree := (br [v98,v150,v205,v292,v481] (br [v98,v122,v164,v373,v425] (lf 48 [0xc8e92f87a1cc5250,0xf8ca101483924290,0x146d0ed233a4c52,0xc532841272fcca1,0x81490cd25905e649,0x90c9a3490c529105,0x47a1b45550839a34,0xd91e86216540e933,0x96d0771885c503a4,0xc6a413a4d51e8c9e,0xc52d073417a5b41c,0x27a5861e877413a4,0xa103b48ce9314a43,0x6187a417a4f6314c,0x5e969591327a5a9,0x26a4514e3b4c5291,0x4c52d106106a4ed3,0x334c541694513e3b,0x40f63b4d532450ed,0x723470cd1e862175,0x905bd49ccd323a4d,0x7a1ad06046d0731a,0xc49ccd1e904e9334,0x4b441811a5644c98,0x27334c5416952731,0x5574b41e86150645,0x941143b4e125905a,0xcd3285d242586a18,0x45dca41dd05dc490,0xc5175538a41e905b,0x5e152235e151235d]) (lf 48 [0x8da95d4a41e86250,0x35d53e2d0c9a95dc,0xd734f8bf32695752,0x48d785308d7851c8,0x325b524334c97853,0x117851cc959490d3,0x8530ca045e148328,0x8ca045e14d328117,0x3e2fc83418797853,0xf8c959490cd325e1,0x13e2fc8441811784,0x21906045e13e325e,0x753e2f8ca1749096,0xf22105dc490cd325,0x4f8bb225055d4f8b,0xc8e935496249055d,0x43b4e2323a4cd278,0x896413d8ed3a0c91,0x47490a43285d2427,0xc9535388d5149c8d,0x7490b4324e1242c0,0x4cd3251d272fcca1,0x4448d244308d2441,0x4b4908d244508d24,0x145c4516f1453851,0x71051c114644518f])) (br [v106,v150,v164,v292,v419] (lf 48 [0x51e1490cd2586250,0x1c147f451fb14788,0xd332765272387452,0x54c9243d88d243a4,0x7364ca191485d243,0xca174910c325392,0x1752d243285d2445,0x61c85c8e177ec8e,0x9334c938490a4271,0x49e41490f623490e,0x28105de147712433,0x9ccd28904f63b4d9,0x4413d8ed35cc9c44,0x334b4416d178544a,0x753e324be4177124,0xc3277124354cd415,0x77124450c9dc4910,0xdc7048ddc5bd2432,0xfc7a1a141e17708d,0x959490cd325e13e2,0x2909641811784f8c,0x8d243a4cd324e124,0x4258731a941243d8,0xc8ddc490a4327992,0x41811b45e0c9b45d,0x957723695752907a,0x55e0c9a55e0bf326,0x811a]) (lf 49 [0xc9a3490a42586a50,0xf905861460524334,0x8c52fd055d4f8c52,0x59490cd31505784f,0xe86b50811784f8c9,0x4cd28905784f8a41,0x3e2fc7a1b140f63b,0x3d8ed3649641575,0x905a55e0b41e86d5,0xed358c99149ccd25,0x13d8ed3349f413d8,0x872505e13e314b44,0x7a1cd42045e1141e,0x4645783264577290,0x5055d3d8be219060,0xa4259059149ca425,0x512723644518f490,0x72fcc9143b4be328,0x3d8ed2f89e416452,0x24235dd14314a441,0x156524314b4415bd,0xc541574f6324be4,0xa41e877508117845,0x649ca425505865dc,0x941773d8c5291058,0x91236a5865d4a41e,0x448da96197732695,0x5a5645782fd05a56,0x2194204695915e10,0x7896506052433496,0xd242910581490cd2,0x81490cd2d105a363,0x30c981490d533505,0x9814911432605244,0x63d81490c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t4g3 : t4g3.rows.all (refuses 3 t3_0) = true := by decide +kernel
def t4_0 : BankTree := (br [v48,v66,v390,v513,v532] (br [v39,v98,v122,v213,v344] t4g0 t4g1) (br [v82,v115,v122,v190,v233] t4g2 t4g3))
theorem safe4 : Safe 4 t4_0 := certify 3 t3_0 t4_0 safe3 (mergeOK (p := [v48,v66,v390,v513,v532]) (mergeOK (p := [v39,v98,v122,v213,v344]) vfy_t4g0 vfy_t4g1) (mergeOK (p := [v82,v115,v122,v190,v233]) vfy_t4g2 vfy_t4g3))
def t5g0 : BankTree := (br [v25,v39,v48,v66,v516,v527] (br [v21,v66,v115,v164,v295,v528] (lf 34 [0xa4cd2586d0641260,0x9dc1883009c15603,0x290cde6604963379,0x5dae188424277181,0x11e8ce107a473338,0x4cdae604cd3385d8,0x591e86242841e969,0x1454e9334963385d,0x385ce9243a4d3244,0x138290cce93349c3,0x1a109dc3a4cd3377,0x64cd1e908e933496,0xd814e0a425909815,0x604ed24604e9334c,0x5d336955d314a442,0x41885d0c14610695,0x90a046187a33811b,0x24290cde64909618,0xe90a046d17833771,0x1865e0cd865e0bf1,0x5160524290964281,0x34ce174907a18842,0x6b9243]) (lf 34 [0x4127290731081560,0x442605243347a428,0x695273369527314a,0xe13e2fc7a1894610,0x84f8cd59490cd335,0x4e12429096428117,0x243d891243a4cd33,0x9334961882705981,0x811b41885d0c144e,0x781890a046187a33,0x65e0bf1e90a046d1,0x86251811865e0cd8,0x784f8cd784f8bf1e,0xd2586209c1760811,0x6d06217430513a4c,0x6242811861e8ce04,0x82fc7a42811b45e0,0x9460461978336197,0x3e335e13e2fc7a18,0x61882706182045e1,0xac2706580e93349,0xa4410c108e9378cd,0x6247d862108ce107,0x20f15835e9247d98,0x20d8109])) (br [v25,v39,v66,v98,v526,v535] (lf 34 [0x3e041083009c1960,0x3842072484206248,0x5e677091e4258623,0x8c3258ce171580c5,0xc56031579981245e,0x821e924819862485,0x2d3789158314a433,0x921056c921056091,0xb8cddc604920f574,0x20f574bf336195d2,0x3a4de304cddc6049,0x81334cce9370c333,0x4ce108195d33771,0x1e91cc4142799dc6,0x694cce9334c53384,0x41e912c4242841e9,0x76b891ad33462338,0x217770921]) (lf 35 [0x5e0e1884209c1960,0xa1cccde96d072338,0xc5243a4ae247907,0x91e515791b42479,0x7989210794921079,0x157c5e924840560e,0x81092101583855f3,0x81245e8e11e8ce10,0x91a5247a5a42485d,0x385d81258cde5157,0x4ed2b8cce9384ac3,0x314cce9334c43369,0x81243a4df244b4cd,0x4cd33795a52485d,0x7a4e13377055ae6,0xe0e2485dae604ce1,0x20e799a33385])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g0 : t5g0.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g1 : BankTree := (br [v25,v39,v98,v205,v292,v476] (br [v25,v39,v98,v150,v203,v233] (lf 34 [0x39e968c4209c1960,0x7949210791a5338,0x5f17a49210798921,0x1e93384204248405,0xe9378a412d0a2184,0x3509e96d07013108,0x5861e8cde96d0621,0x3b490e9314a4337a,0x52427a4f6314ce10,0xe1885d42841e91cc,0xccde96d0723385da,0x176047a33841e91c,0xb981334cde969092,0x617d0a107a5a5336,0x7707318908e93849,0xcd245b0a41e8cde6,0x5d762485d5924560,0x93888c3385ddc248,0x495333a4cd250cce,0x4dca4258cce933]) (lf 35 [0xa4cb2586209c1960,0x53a4cd243a4cc243,0x145502153fc54fc1,0x557a154d0552d154,0x90e933891d0156a8,0x4c90e934090e933c,0x73a490e937c90e93,0x2175649217490921,0x92176b892176049,0x333a4cd25cce1777,0xa4cd264cce933498,0x8290cce93349c333,0xddc24771a3247713,0x2fccd5d4f8ae3385,0xce17564c53377138,0x770e9243a4dc334])) (br [v25,v39,v115,v164,v385,v476] (lf 34 [0x71243346209c1960,0x4771812477138247,0xc3a4ce1715799dc2,0x8ce17770ed3385dd,0xe6771383385ddc3d,0x92176b9593385c55,0x385ddc6b8ce17770,0x54285c5217799dc3,0x25866423a4cd2586,0xa4cd25867423a4cd,0xf423a4cd25868423,0x3847a337a5b41cc6,0x8e9334961c108e9,0x937c912d3347a1c5,0xd08e9290961c908e,0xa3258cde9618951c,0x9981245e8a4243a4,0x3841e92479986247,0xe93709158314a43,0x21056c9]) (lf 35 [0x71812907309c1960,0x9314cd5d3d8ae337,0x90a107a55d337995,0x5d28cce17604961e,0x9055a2574a433695,0x568978246196c246,0x567091a566c91a41,0x55d2460559334cda,0x7718124605762467,0x17605593366d8624,0x9096427a5a566cce,0xf3385d8124605382,0x3a4cd308cd814e0b,0x813a490e936ccd33,0xc2461455813b491,0x524246050d24605,0x4605382460527246,0x6055924605392])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g1 : t5g1.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g2 : BankTree := (br [v25,v39,v220,v225,v237,v246] (br [v25,v39,v164,v205,v385,v476] (lf 34 [0x55d3349609c1960,0x7055af156b981246,0x55e91579855dd157,0xce1f61892181585c,0x7604e9337a586384,0x4f63385d813b4ce1,0x15799814e0ce1760,0xe624799a3604ce17,0x74c528d0a171485d,0x442841a5574cda55,0x4f8c4336955d2b0a,0x5b155613e314cd5d,0x55a356491a556091,0x9d5d246955b24694,0x91a51568c5569155,0x1a55e0]) (lf 34 [0x7181334a409c1960,0x14e0cda5574de337,0x4ce1069558337718,0x33841a524839a356,0x4167574ce106955b,0x5841a524839a3248,0x133841a55e0ce201,0x4f8c22b509dc68d8,0x9a5574c52d1095d,0xd314cd5d4f8c42fd,0x50a106955d336955,0xcc315095d4f8c530,0x560559334cd86574,0x5574cda557491861,0x6195d378cd427a5a,0x813b4cddc604e933,0x64cddc604f633771,0x383855dc156b9815,0xb4277051dc6b9813,0x3d8ed388d])) (br [v25,v48,v66,v295,v516,v525] (lf 34 [0xd8ed384dc09c1960,0xd423d8ed37cde423,0xc02d51841e96955,0xa4de290ce107a442,0x2423a4cd31442423,0x1e871423a4cd2586,0x753e314a4423a4cd,0xf513d8ed378cd425,0x1e8ce046d0621742,0x11b45e0624281186,0x833619782fc7a428,0x290410c146046197,0xd927188424284127,0x4920215805b4247,0xe1b4ce1080892108,0x87a3384204243a4a,0x49ca433808560161,0x24841322483c560d,0xcd8649cae3384133,0x49cc13383d272fc,0x9273380986314ce1,0x1f661]) (lf 35 [0x360449c420c01960,0x484201618ce0f158,0xe108119633842022,0x81198338420465cc,0xcde96d0621710a10,0x9314a4337a5861e8,0x4f6314ce103b490e,0x246b4bf1885d427a,0x41580dae24811ad,0x56036d092046cc92,0xa46d338420424810,0xa33811861e4ce107,0xd862481056036047,0x3a4c42fcce041580,0x336b9812483ced24,0x1186314ce043d8c4,0x81092046d186338,0x86142841e965cce1,0x3a4c325])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g2 : t5g2.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g3 : BankTree := (br [v25,v65,v164,v197,v295,v318] (br [v25,v48,v122,v376,v390,v516] (lf 34 [0xa4be258620c01960,0x88ce171579924243,0x1dc490a433811b42,0x771242fccdb45dc9,0xdc490cd336cd7824,0xce0315799dc490cd,0x380db42480dae5d8,0x2046b892046b5783,0x92046d092046cc9,0x42811e36d0ce1081,0xa4aa243f0a42586d,0xf1e508e929098333,0x811865e0cd865e0b,0x7724619752907a42,0xfccd86574be33619,0x15e0918615605762,0x2036057633618558,0x811815e0ce036189]) (lf 35 [0x11865e07a0c01960,0x642619272fc94428,0x6212724605242909,0x81490bf336193224,0xcd865e0918149c91,0x6605243360524334,0xcf6314a44280c55e,0x4c8cddc60524335d,0x921065978338415d,0xf90a10660921065c,0x186574cd86574c52,0x335e0f6310bf4284,0x4197574cd865e0c5,0x284055b461978338,0xc542811783d8c44,0xb46197842811865e,0xb436518420424811,0x84c0fd44e9290961,0xcd25862427a5b418,0x22909618840513a4,0x867423a4a4264cd0,0xa41cc41513a4a425,0x21049c])) (br [v25,v66,v115,v164,v295,v528] (lf 34 [0xf927314a41041960,0x1841a549ccda5154,0x50a1049ca412c425,0xe11e8cde96d07318,0x485d241e862423a4,0xff3348a338093e2,0x85d24258cce93409,0x24314cd3e49cae33,0x90cd338093e2485d,0x9c920e1577055ae4,0xe490cdc96d091b94,0x3a4cd228664285da,0x7a33811b41cc6d42,0xcce933c90fc334,0x12729072423a4cd2,0x243a4be1e873426d,0x55b449ca333808f6,0x40560e490a433840,0x20e157cd27248]) (lf 35 [0x4127290731081960,0x73d8ae336d180248,0xed243a4c52f8cd2,0x841272fcce10156d,0xe649092023d8c533,0x420424841e949ccd,0x31e90a046d196338,0x68927290cda549ca,0x60091a55fc91a415,0xcd33694ed2f8cda5,0xfc918a49c9181490,0xf3385d81490cd865,0x811a5658cde96957,0xa5660ce046959733,0x2605243349642811,0x5273369527314a34,0xa549cac2910a1069,0x90c5334f927310cd,0x55a5272469455a34,0x1a31])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g3 : t5g3.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g4 : BankTree := (br [v25,v93,v122,v205,v295,v385] (br [v25,v92,v115,v164,v197,v233] (lf 34 [0x9527314a41081960,0xe68d24334f933246,0x9a349cce10694920,0x314b442841a52483,0x94ed314be4269527,0x42fd0a10694ed336,0x69527314cd3e49cc,0xc53050a106952733,0x44f927311093e49c,0x4cd8649ccc3150a0,0x49c9186156052433,0x4157a5a549ccda5,0x90cd42811964f8ce,0x549d0a0e156b9814,0x1461081092107a5a,0x4d513a4cd1e86d12,0xa1b509b449ca4188,0x49ca41e908e92907,0x45273d8c52910986,0xc518412729073149,0x1e8cde96d0731885,0xa5861e873423a4cd,0x7]) (lf 34 [0xa4c5290731701960,0x93d8c533840ed243,0x109e9695861e909e,0x33694553e3b4c529,0xb4cd3150a10694ed,0x1b41cc6217544f63,0x49091372fc7a3381,0x382fcce044f49217,0x34cdb449ccb336b9,0x4246b927246b9243,0x50a046d13e33811b,0xcd314cde96d0731b,0x43a4bf1e872423a4,0xdb449ca433810f62,0x1e873426d0ed2fcc,0xce1049ca43381186,0x3840ed243a4c52fc,0xca41e90a043d8c53,0x24690ed2fccda449,0xcd8649ccb3360538,0x60524334])) (br [v25,v98,v122,v191,v376,v421] (lf 34 [0x5273347a1741960,0x46193e3381186246,0x59733811a5618ce0,0xa549cc529109e969,0x10bf42841a549ccd,0xda53b4c5334f8ed3,0x334c542841a53b4c,0x3496188615161927,0x8e9290961cd08e93,0x25909a5574a41e90,0x587318944f63b4e1,0x1dc490a433799242,0x811b45e0cdb45dc9,0x3e335e13e2fc7942,0x7490961e90a045e1,0x53e245b127290ce1,0xc91a55d49177155d,0x335753e2f8cda55d,0x55764e091784dcbf,0xd93e245e13d245e0,0x178155]) (lf 35 [0x95782fc7a1881960,0x37705559490cd336,0xd59490cd784f8d93,0x5e1373385d762485,0x782480d764e0ce04,0xf8ce045e13d33811,0xe15811782480d764,0x88942811a55e0ce1,0x5d4f8ad333a4cd25,0x88cce93349624909,0x9272fc94423d8ed3,0x154e12429096424f,0x2450d272485c55a3,0x9138490bf3354d3e,0x34cd784f8913849c,0xc24490f624490e93,0x1242449114244910,0x15f15564553e154e])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g4 : t5g4.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g5 : BankTree := (br [v25,v122,v164,v295,v364,v390] (br [v25,v98,v205,v292,v430,v476] (lf 34 [0x524334961881960,0x55b4156b85586156,0xeb1579855de15770,0xd749c92191585c55,0x90e9334f927364cd,0x63385d243b4ce174,0x79938490ce17490f,0x85de62485c560315,0xb449ccd2890a1714,0x90cddc490cd29109,0x53e314be42771384,0x335e13e314bf4257,0x90cd31509b45e13e,0xd42811784f8cd594,0x490ed33771243a4c,0x2433771243d8cddc,0xb9762477055ae565,0x6]) (lf 35 [0x71ae490cd1881960,0x46d1784f909dc147,0x3a4bf258731b5460,0xbf33695782907a42,0x649ccd25909a5574,0x498423d8ed33ccd8,0x3e314a4423d8ed33,0x15753e314bf425e1,0x909b449ca41cc6f5,0x7a1c945a549ca41e,0x45e0f6335e0f62fc,0xd45b45e1272910a0,0xbe33619772907a1c,0x3619782fccd5d3d8,0xca42550a04619783,0x81490a4259098649,0xbe33841272461855,0x2619272fcccf63b4,0x524245dcf6314a44,0x5e09210575273356,0xbe426d1965e0ce10,0x6314bf42574f6314,0x811783d8c5425e0f,0x181490cd2587a51])) (br [v33,v39,v98,v150,v205,v233] (lf 34 [0x196c49ca41e81960,0xd4cda41568978246,0xda56197733695865,0x6959724695965e0c,0x784f8bf426959824,0xe0cda565d5d33619,0x559490cd42695865,0x5e13e42605762460,0x11a5619784281186,0xd81490cd29096518,0x68d812460538490c,0xed33605243a4cd42,0x3605243d8cd81490,0x527314a451605242,0x4f8cda55e091a557,0x41a5575274265978,0x7069821069578338,0x6d80e9334961882,0x7180e93349618827,0x580e933496188270,0x80e9334961882707,0xe93349618827079,0xe9334961882707d8,0x9334961882708180,0xe]) (lf 35 [0xa4cd2586209c2160,0x4e9290961b430513,0x513a4cd1e86d1094,0x8980f63b4cd2586d,0x144e933496188270,0x42513a4a42586d0c,0x61b544e93347a1b4,0x9c23603d8ed3349,0x7430513a4cd25862,0x5861e8cde96d0621,0x423a4a428862427a,0x884251619782907a,0x86217544e93348a1,0xa41e862513a4cd1e,0x63b4cd28909784f8,0x334961882709180f,0xa4cd2286210944e9,0x4cd2586209c25603,0x46d06210830513a,0x586242811861e8ce,0x95d2fc7a423a4bf2,0xe929096188405161,0x13a4d91e86210944,0x9095d4f8bf1e8625,0x2709980f63b4d925,0x210144e933496188,0xac27603a4a42586,0x14b442841e914830,0xed378cd425753e3,0x107a4420c02c5145,0xe9334c51090a])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g5 : t5g5.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g6 : BankTree := (br [v39,v48,v66,v122,v403,v489] (br [v39,v48,v66,v104,v430,v486] (lf 34 [0xa4cd258620b02760,0xe515753e314a4423,0xbd45e96d06216c2,0xf030517a5b418852,0x981258cde6770620,0x10509dc604a43379,0x186210908e9314b4,0xa2ec91ad2d091e42,0x5f96b891e432491a,0x5f96d0921c157ec5,0x5e915799bd247fc5,0x5e67089204157e45,0x32481055fa157a45,0x1e515791c4247a5c,0x91e972091e97189,0x7a49214794921479,0x20e7ec9213]) (lf 34 [0x99ae1a0420c02760,0xa455e66d091e9157,0xa5c22481055fa157,0xa4ce1315841e9247,0x1e43146a337a5b41,0x8921079492107909,0x839e924840560e79,0x1acce10810921015,0xcde96d06c337a5b4,0x96047a33841e91dc,0x9618921c157ec55f,0x9157998c247f855f,0x66409204157e455e,0x81055fa157a455e])) (br [v39,v48,v66,v385,v430,v507] (lf 34 [0xa5931e8420c02760,0x660483337a595247,0x91579986247a455e,0x96409204157e855e,0x885337a586210cde,0x1579186218cde961,0x3382856087a491e5,0xa586220cde961887,0xe63091bd604a4337,0xdae604b0336f455a,0x4b4c5243a4c42d0c,0xe9308bb336b98124,0xed81243a4c6314cc,0x379591247a590247,0x586320ce107a4c73,0x618c9337a590247a,0x6b981354cde5]) (lf 35 [0xedae604420c02760,0x97098633839fb247,0x214794921479091e,0x839e663cce137a49,0xe96d19033839e924,0x56107a491e970891,0x949210791913384c,0x7a4921079892107,0x1e96a4ce10810921,0x7a4ce087a5c43384,0x99ae1884e4284610,0xa455e66d091e9157,0xa5c22481055fa157,0x96d06833841e9247,0x1e915799811e8cde,0x5fa157a455e66189,0x8105])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g6 : t5g6.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g7 : BankTree := (br [v39,v48,v82,v100,v436,v489] (br [v39,v48,v82,v98,v435,v516] (lf 34 [0xa5901e84e0c02760,0x1290cde961883337,0x8cde9618c5336b98,0x42841e9247a5b461,0xce04157a5b41884f,0x410a04157a5861e8,0x6214509e96d0621,0x333a4c5290cde96d,0xe86214909e93d8c5,0xa2b491ad29091e41,0x1ad2fc90e92b891a,0x55e96b491e43149,0xc55e915799ae2481,0x6041580c55fc157e,0x1e96c092181585c5,0xc91e96c891e96c49,0x1e96c]) (lf 35 [0x11b3188520c02760,0x9855e515791b4248,0x55e9157a055e7157,0xf0157bc55ee157a8,0x1580c55fa157e055,0x6d492161581c5604,0xe96e891e96e091e9,0x91e973c91e970891,0x7891e677091e9750,0x794921079091e67,0x924840560e798921,0x1583855f3157c5e,0x5b418cce10810921,0x7a])) (br [v39,v48,v82,v193,v237,v528] (lf 34 [0xa5b4190520c02760,0x419ccde96d066337,0x4cde96d068337a5b,0xe96d07033841e91b,0x47a33841e91cccd,0xf055fb157a455e66,0x5617158105603157,0xa584247a58324860,0xa492071581986247,0x6337a58622cce087,0xcde661891e66049,0x244b4c5243a4c429,0x81248412e248412d,0xa4c22b4cddc156b9,0x42fccdae604b4333,0x4c1336b981243a4c,0xe931]) (lf 35 [0x40ed304520c02760,0x930ccde96d0c2338,0x55e93d8c433841e,0x4bc92073d8c53381,0x247a455e660491e9,0x3381055e61579586,0x99ae604cdae604cd,0xa455e66d091e9157,0x3839e924839e6247,0x1e96d0ce107a5823,0x14d0a10825e93382,0xd06215109e96d062,0xde96d06215509e96,0x18856427a5861e8c,0xa5b418857427a5b4,0x216109e96187a337,0x6d06216509e96d06,0x5a427a5861e8cde9,0xe1885d427a5b4188,0x7a5c2247eda])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g7 : t5g7.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g8 : BankTree := (br [v39,v48,v98,v180,v476,v486] (br [v39,v48,v98,v150,v261,v486] (lf 34 [0xa5c31885d0c02760,0x91a8cde96d068337,0x91fb6047a33841e,0x337a58620ccde964,0xb9812d0cde961884,0xa1890a107a591336,0x7a5b41d0cde67706,0xf956491582d07a33,0x83337e455e65b491,0x3799dc218cde6564,0x4a4258cce92d0953,0x1201547055181541,0x4b32441454e92c09,0x3a4b7246a8b4243a,0x243a4bc243a4b924,0xd324414cd24414bf,0xe4f6247e4e9243a4,0x7]) (lf 34 [0x9905258620c02760,0xb891e644491f9157,0x426ccde970891fb6,0x454e92909c337a5b,0x3a4bf243a4b02441,0x24798e9243a4cd24,0xc2247a5b424798f6,0x78cce92909d337a5,0xa246a8a4243a4a32,0x9ae247a5ac247a5a,0x455e66d091e91579,0x891e67709204157a,0x27cce107a491e677,0xcce9290a0333a4a4,0x57710524780e9290,0x770e92c0cde01])) (br [v39,v48,v105,v150,v164,v233] (lf 34 [0x99dc2d0620c02760,0xc450cde67710c337,0x4cdfb6b95933799d,0x337a5c2247edae57,0xfb157a455e66b96f,0xdc247a455e66d091,0x8491fb771ae33799,0x977db4337a455e67,0xde915799dc704cde,0x7a5dd247a5da710c,0xfb79891e6785dc33,0x58cde65647a1a109,0x92c09105153a4a42,0xe933490e92fc90e,0x91e63d891e63a49,0x333a4a4270cde96d,0xa5b4574cddc3a4a4,0x7]) (lf 35 [0xa4a4258690c02760,0x624799812586a423,0x4a433841e9247998,0x3379959314cddc60,0x90961ad0a107a55d,0x8e9290961b108e92,0x278cdfb604961e90,0x59290cde91579981,0x558c574919015631,0x6d24654559315640,0x6e24630558615605,0x1972246056f24641,0x491901563178246,0x615605592c0cde16,0x156185581574918,0xd865e091865b8919,0x6195d2c4c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g8 : t5g8.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g9 : BankTree := (br [v39,v48,v150,v180,v385,v431] (br [v39,v48,v131,v164,v376,v390] (lf 34 [0x19782c47a0c02760,0x15749181564b4336,0x467455841560c558,0x62460570246056f2,0x1812460578246057,0x559b61891dd1577,0x2e4cd86574b73367,0xcd86574bc336195d,0x36056f246415d2fc,0x559354cd815bccd3,0x60559336055d2460,0x90247ed81574cdfb,0xa455e66056f337a5,0x1564a420d09fb157,0x6156055d24618558,0x6196e24640558]) (lf 35 [0x1978290830c02760,0xd2fccd86574b0336,0x109e96195d336195,0x865e09186574a421,0x190986574a421509,0x981258cde9618932,0x6195d28ccde91579,0xdc604920a574a433,0x874276d862477455,0xd29088426195d290,0x7998127896426195,0x8c3b4918c3a4a433,0xc24630558141491,0x54b246312724605,0x46056f246415d246,0x37ec55e115705812,0x1813b491813a4b03,0x3a4c22d0cd865749,0x6b98124])) (br [v39,v48,v164,v349,v390,v450] (lf 34 [0xbd812d0960c02760,0x30bf337a455e6156,0xd337a58631ccd814,0x79981430cd81430c,0x8f604cde66051433,0x909c427ede624799,0xd24604ed24604e92,0x9e426196e246195,0x156b981243a4c229,0x308cddd1577055af,0x195d324a3427a4f6,0x64492146195d336,0x4cddc604b42910a1,0x246415d2456d1431,0x5586574c8336056f,0x50cddc6050c33640,0xe105753033771814,0x84191248398f564c]) (lf 35 [0x986574a40c02760,0x40920e63c9213157,0x4c56101570855b46,0x4841a92484191248,0x5ae6056f33846102,0x62483855dc156d05,0x4ce1064578337718,0x24785ae247718f60,0xac42785dc24771c1,0xd314b0426195d2d0,0x55b46195d336195,0x426195d314b24284,0xd8c533574f6310b4,0xd4bc915d4b4915b3,0xd246185581564915,0xd865e091a5156055,0x6b981564c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g9 : t5g9.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g10 : BankTree := (br [v39,v57,v131,v164,v349,v390] (br [v39,v57,v66,v131,v390,v489] (lf 34 [0x3981564b40c02760,0x383855ae6055d338,0x8c22ed09dc6b9813,0x106455d2fd095d3d,0xd09143b4de3050a,0x8c631509143b4dc3,0x336195d354cd5d3d,0xa59157509e96455d,0x5b4188520c546107,0xe96d06214833517a,0x17a5b4188520d145,0xd45e96d062148365,0x38517a5b4188520d,0x20e544e933496188,0x91e915799ae1884,0x55fa157a455e66d,0x841e9247a5c22481,0x811e8cde96d06833,0x55e661891e915799,0x902481055fa157a4,0x7a5]) (lf 34 [0xa58620c420e42760,0x6314cdae604a4337,0x491e96d186337a58,0xe96d0621390a107a,0x8852427a5861e8cd,0x5b41885d427a5b41,0x18909e96187a337a,0xa4a4258cde65647a,0xfc90e92c09105153,0x934c90e933490e92,0x1e63d891e63a490e,0x3a4a4270cde96d09,0xb4574cddc3a4a433,0x23a4a425868427a5,0x18615605592907a4,0x1901561855815749,0xcd865e091865b89,0x86574bf336195d2c,0x7a586574cd])) (br [v39,v60,v66,v141,v390,v489] (lf 34 [0x195d290830e42760,0xd24604e929096426,0x4a4426195d24604e,0xb46195d336195d31,0xd0621083a5184055,0x96187a3381055e96,0x4a4258624281055e,0x2907a423a4bf243a,0x4586574bf336195d,0xa337a5b4188420ed,0x2909618909e96187,0x4586574a41e908e9,0xa337a5b4188410f1,0x3a4c5290cde96187,0xe93d8c533840ed24,0x6056176b86210909,0x37a5d424859b4248,0x1e91cccde96d0703,0x86056176047a3384,0x7a59f248598624]) (lf 35 [0xa586234420f02760,0x9694cdae604cd337,0x560a41e86242841e,0xe9290953385d5924,0xd0a4258cde93d890,0x43a4cd243a4ca244,0x43385ce9243a4d92,0x4cdb456c91dc4e0a,0xa42587042770e933,0x4619582907a423a4,0xf156755d246195b2,0x4cd336195d328cd9,0x2350981574918156,0xe0a42590986574a4,0x9334cd814e491814,0x4a442604ed24604e,0x336955d2456cf631,0x74cd3150a106955d,0x5b4188420f545865,0x18909e96187a337a,0xe929096])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g10 : t5g10.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g11 : BankTree := (br [v39,v66,v98,v180,v419,v430] (br [v39,v66,v98,v122,v205,v261] (lf 34 [0x195d2907a0f42760,0xde96d0621083e516,0x25862427a5861e8c,0x195d2907a423a4a4,0xde96d07718841516,0x1cc6a423a4d51e8c,0xa4c52d073427a5b4,0x4337a5861e877423,0x4ce103b490e9314a,0xa96187a427a4f631,0x9109e969591337a5,0xd336a4554e3b4c52,0x3b4c52d10a106a4e,0xed334c542694553e,0x944f63b4d533450,0x852423a4c52d04b1,0x107a4733385dae18,0x4cd3385d811e8ce,0x42841e9694cdae6,0x1a862427a5b41cc6,0x91fb6b8733385dae,0x37a5b41d8cde9708,0x1372d07a3]) (lf 35 [0x14cd1e8621082760,0x9120154705518154,0xa4d42441454e934c,0x43a4d6244d0d5243,0x52486ce9243a4d72,0x4cd20cce1b1585d0,0x490e934c9105153a,0x333a4cd210ce173a,0xa4cc218cce933485,0x47953e246a8cd243,0xce9334873385dae2,0x3548d333a4cd220c,0xd324414cd258cce9,0x90cce93349c333a4,0xd156b947246f5382,0xb4336b9382c0cdb,0x83855ae4e])) (br [v39,v66,v98,v318,v450,v489] (lf 34 [0xb9a32d0621082760,0x5334c53385dae246,0x4cd320cce934c910,0x4f890e9330c9333a,0xed246f4e9334cde5,0x91bd156b905246f4,0xf5272483855ae430,0x46b98f246b94b246,0xe24711ab24711aa2,0xde9708921c157eda,0x6b8ed246b8e934cc,0x354cdfa157a5b424,0xae246b939246b938,0x5dae430ce181585d,0xe4e0ce176b914338,0xdae4f8ce1c157eda,0x7e]) (lf 35 [0xa5c24f8621082760,0x4530ce176b94b337,0x5ae337a5c2247a5b,0x85c92177ec921770,0xc43385dfb6d0ce1c,0x96d0731a109e9755,0x47a337a5b41d8cde,0x3a4d32441454e933,0xe9334833385ce924,0xe0a4333a4cd258cc,0x8333a4cd314cdae4,0x6b8e9334cce9334c,0x337a5b4246b8ed24,0x347a1a509e96d13e,0x5e66b8731a908e93,0x20415799b4247a45,0x85d811e8ce107a49,0xae68c920e4e0a433,0xa4cd243a4cc314cd,0x3])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g11 : t5g11.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g12 : BankTree := (br [v39,v66,v122,v164,v312,v396] (br [v39,v66,v115,v174,v237,v276] (lf 34 [0x5ce93146a1082760,0xe3a4cd337953e248,0x1ae604920e3b4920,0x8ce107a491ae6089,0xe96d1a533841e94f,0x347a1ad0a107a491,0x8e93347a1b108e93,0x1c908e93547a1c10,0xd0751cd08e92d07a,0xa33841e91dccde96,0x917a2d090e92c87,0x64091fb60491e545,0x86337a58620ccde9,0xa491e53d890e928c,0xd243a4c928cce107,0x4c5290ce1415710e,0x84ced243a4c82441,0x336b98f248390c24,0xe92d0ac]) (lf 34 [0x50ed2b8731082760,0x3b490e9314b0334,0x4b4333a4c52c8ce1,0x3b4920e3a490e931,0xae60891ae604920e,0xa4d5314ce107a491,0x47a511247ece9243,0xde93d8c833795142,0x7a5b424794f6324c,0x107a51433841e924,0x41e9247a5b4644ce,0x9710ce147a5b4338,0x90a14841e933841e,0xe964091e96187a1d,0xa4c8243a4c5290cd,0x14ce1315840ed243,0x9e93d8c8337a4f63,0x1e908e9334c51dd0,0x21760486])) (br [v39,v66,v122,v331,v385,v535] (lf 34 [0x31382907a1082760,0xc0cd8c1560547246,0x1814e0b433605382,0x491a55ec91a55e89,0x24630e9334ce1760,0x8c156050524630ed,0x918c49c918143091,0x491815bc918152c,0x40921c157ec55c16,0xd24604e934ccde96,0xdfa157a58624604e,0x605392460538354c,0x430ce181585d8124,0xce17605143385d81,0xf8ce1c157ed814e0,0x7a590247ed814]) (lf 35 [0x5d8152c7a1082760,0x964091e96194c338,0xd81337a5a55f4cde,0x7ec91fb68c921763,0xa8618ce1c85c9217,0x8d8f3385dfb247a5,0x969590337a455e66,0x9a5644cde96a091e,0x9a53381055e91579,0x20d0a147a491e969,0x4e9334cd814e0a4,0x37a58624604ed246,0x5a5618cde96193e3,0x337a58623886427a,0xa4cd308cda53b4a3,0x36bc55ae604cd333,0xcd2590a107a5a53,0xa53b4c928d098143,0x14a442851a53b4cd,0x6a0ed3])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g12 : t5g12.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g13 : BankTree := (br [v39,v66,v205,v268,v385,v526] (br [v39,v66,v180,v385,v419,v430] (lf 34 [0x8d0c314a41082760,0x53b4c83363d38246,0x213694ed336a055a,0xd0c3384c56106a09,0x338398f4e0ce0e68,0xb4b42b109ae68d8f,0x42450ed384cda53,0x694ed33694ed314b,0x9a53b4c52c90a10,0x1314cd3e3b4c42d1,0x1a51568ce9243a4e,0x1a51568c55693b49,0x913e4b891a549c9,0x6955d2460855814e,0xed384cdae604cd33,0xb4ce0e68ce933840,0x5ae6053833839a33,0x1ae6053e338385]) (lf 35 [0xb9a3604b41082760,0x22ed0a107a5a5336,0x3b4cd309093e3b4c,0x9143b4cd31109c4,0xd31ccd3e3b4c6315,0x4cd913b4cc333a4c,0x1563ce9243a4e733,0x1563c55313b49191,0x43091a9156445590,0x244b914246085581,0xcd863b4d33364527,0x3694ed243a4e1354,0x5a5450cd143b4df3,0x644cde96453e337a,0x40ed334c7427a5a5,0x15618ed334c8428,0x509863b4cc325099,0x8f3a4cdae604d533,0x30ce0e63ced33839,0x6b9814])) (br [v39,v78,v98,v205,v237,v430] (lf 34 [0x3981430cd1082760,0xf604cdae60514338,0x59133705ae246b98,0x107a5a54510a107a,0x450a107a5914f90a,0xa107a491e96d1a56,0x7a4ce107a5a96950,0xd0621484b5185210,0x4337a5861e8cde96,0x4ce103b490e9314a,0xed378a4427a4f631,0x1574f6314b442450,0x109342d07a1884c5,0x6213544e92d07a1c,0xd314a4423a4b41e8,0x3d8ed314b442450e,0xcde96d0731884e51,0x4c9105153a4cd1e8,0xd20cce173a490e93,0xcce933496333a4c,0xae4e0a4333a4cd27,0xa4cd333a4cd314cd,0x1ae3]) (lf 35 [0xb8ed334621382760,0x96d13e337a5b4246,0xd08e93347a1a109e,0xc5290cde96187a1c,0xd8c533840ed243a4,0xd814e0a41e909e93,0x604ed24604e9334c,0xe96193e337a58624,0x14a4427a5a5618cd,0xa10694ed33694ed3,0x14145863b4cd3150,0x8851513a4cd1e862,0x87a1cd09e96d0731,0x243a4c5290cde961,0x45e93d8c533840ed,0x2427a5b41cc5f149,0x6b873337a5b41b86,0x15799b4247a455e6,0xa41e8ce107a49204,0xd0cd243a4cc244dc,0x93348d3385d59244,0xe])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g13 : t5g13.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g14 : BankTree := (br [v39,v82,v115,v237,v489,v528] (br [v39,v82,v115,v122,v385,v489] (lf 34 [0xa5b4238621482760,0x73a490e933496337,0x5dc156b938290ce1,0xb4336b9a3248385,0x336b9382fccdae4e,0xa4de334cce9330c5,0x46b93824770e9243,0x5e66b938336b9392,0x5e66d09217157a45,0x909e9755b4337a45,0x731b509e96d0731a,0x93347a1c109e96d0,0x909e96d0731c508e,0xe93d890e92907a1c,0xd473426d0ed290cd,0xe928c7a337a5b41,0x891e53d8917a2909,0x60491e95f091e95e,0x1e6]) (lf 34 [0xa5811e8731482760,0xa492041579986247,0xd243a4c528cce107,0x4ac290ce10156d0e,0x3a4de243a4c5243a,0x3b4921015838e924,0x49c92101583855f3,0xae60491b45ec9210,0xce107a491ae60891,0x63b4ae337a4f62b0,0x4bf333a4c52d0ccf,0x314ce103b490e931,0xe915798e9243a4cd,0x41579855e53d891,0x91e96d091e961892,0x2107a4])) (br [v39,v82,v164,v349,v421,v528] (lf 34 [0x41e93b4731482760,0x4608ce107a4f6338,0x491e96d186337a5b,0x23841e96d0ce107a,0x5382907a42841e9,0x82fccd814e0b4336,0x491814e0cd336053,0x574918156491814e,0xe915799814e0cd81,0x55e668d813385c55,0x36053829096427a4,0x1813b491813a4cd3,0x3a4c529109e96189,0x814e091a33b491a3,0xde336955d2460855,0x3839a33a4cda53b4,0x9814e0ce0e68ced3,0x83855b4156b]) (lf 35 [0x41a5574a41482760,0xc31509ae68d81338,0x694ed334cd863b4c,0xed378cd426195d24,0x93347a1885551618,0x3a4cd1e86215d44e,0x44e93347a1885951,0x6334d0a41e86216d,0x2907a1c108e93349,0xed290cde93d890e9,0x72d07a1885d516d0,0xce934c9105334913,0x33484333a4cd20cc,0xcd336b9382d0cce9,0x93347a1a109ae430,0x4cde96d0731a908e,0xb41e872423a4cd31,0x23a4c52d073423a4,0xcd33605382d07a4,0x427a5a5644cd8143,0x34c542694ed314b4,0x4b41e85f51644ed3,0x143b4e125909a557,0x23a4cd2586218145,0x3a4a4258734])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g14 : t5g14.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g15 : BankTree := (br [v39,v98,v122,v180,v312,v477] (br [v39,v98,v122,v164,v327,v376] (lf 34 [0x955d2907a1802760,0x8e9334961a062516,0x258ce175647a1a90,0xa43385ce9243a4cd,0x2770e9334cddc4e0,0x9533560b41e8734,0x24414a4258cce92d,0xcce92909c333a4b0,0xd25875427a5b4278,0x3a4a425876423a4c,0x9533560a41e87742,0x58cde93d890e9290,0x9b456ca4333a4cd2,0x1e5095d4f8bb1e10,0x64861e9095d4f8b4,0x324414cd258ce175,0xcce93349c333a4d,0x784556f155b53829,0x51c9173155b53e24,0x16d155745559]) (lf 35 [0xe1472907a1882760,0xb8555d155654c245,0x38915d5349178155,0x4575502456c55585,0xb246a55824575522,0xd6f246a15d246a55,0x57455594e0b03368,0x5b8555d155653e24,0x574915d530917815,0x78155753e2c4cda5,0xf8b3335753e2c8cd,0x815575372d0cd5d4,0xf1557455594e0917,0x55e05576155c0556,0x1dc1])) (br [v39,v98,v122,v180,v349,v410] (lf 34 [0x75382d07a1882760,0x45753b245753a247,0x8155753d245753c2,0xa1556455584f8917,0x5574555c1556c555,0x94556415588555e1,0x5576155b85566155,0x402476c559c155e0,0x7544245754224575,0x469558245754c245,0x585c55a51568d592,0x757491a556c92191,0x5a4556]) (lf 35 [0x695d2d07a1882760,0x91d61569455a3156,0x35753e2d4cda55e0,0x53e2dccd5d4f8b63,0x2e4cd5d4f8b83357,0xcd5d4f8ba335753e,0xd4f8bd335753e2f0,0x54c245bd382fccd5,0x4f8c6335754d2457,0xf6245b4e9334cd5d,0x916d1556505245b4,0x30916f4e09159444,0x3335753e348cd5d5,0x891593d891593a4d,0x354cd5d530915d4f,0x3824575362457534,0x55594f8915d15565,0x574])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g15 : t5g15.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g16 : BankTree := (br [v39,v98,v140,v232,v237,v246] (br [v39,v98,v131,v164,v312,v349] (lf 34 [0xe13e3547a1882760,0x7492191585d59245,0x43385d59430cda55,0x7ed594e0ce175651,0x87055fb574921c15,0x7ec55e9157996f24,0x247ed594f8ce1715,0x5952cce1a157ed5d,0x754c3385d5d2485d,0x8158555d538cde95,0xdfb2485d6f564ce1,0x2d07b42872172485,0x753e2d07d425753e,0x425753e2d07e425,0x2d081425753e2d08,0xa4cd25882425753e,0xc333a4cd25883423,0x56538290cce93349]) (lf 34 [0x7538290831882760,0xb8555d155653e245,0x74915d5309178155,0x4335753e2c0cda55,0x5753e2fccd5d4f8b,0x593d891593a4cd33,0xa55d4f8cd5d4f891,0x8155753e29084427,0x9095d4f8a4215097,0xcd258cce93349321,0x34a23385ce9243a4,0x4335753e28ccce93,0xd3e2477455dc4e0a,0x3d8cc337595d2476,0x8742770e9334cd5d,0xe29088425753e290,0x5753e2d08b425753,0x9e333a4d52588c42,0x450ed388cce9334])) (br [v39,v98,v150,v176,v205,v233] (lf 34 [0xd8ed3a08c1882760,0x5335753e2d08d423,0x2d096239095d3d8d,0xf6243a4a4278cce9,0x33a4d52588f427a4,0x49624108e93349e3,0xe93349624508e933,0x5109c43b4cd24d08,0x4cd25509143b4cd2,0x423d8ed354cd143b,0x349e333a4cd27096,0xd284ce173a490e93,0xc9105334a4333a4c,0x3b491473a490e934,0x2451c55384149147,0x4749c91a3154e10c,0x914e4d4914e4d091,0x55c11563c556f4e0,0x5754c24784]) (lf 35 [0xa4cd2c0961882760,0x44e0e9243a4d3243,0x4335753e244e0ed2,0x490e938490e9334b,0x6bc55ae4e092173a,0xc2fccce9334bb33,0x24cce9334c7334e1,0xd4e3b4ca333a4cd3,0x3b4cc33450ed32cc,0xd5243a4d3334cd14,0xa4e3243a4d8243a4,0x43a4e5243a4e4243,0x8243a4e7243a4e62,0x50c15414e9243a4e,0xe1552c5514154445,0x63c5571155bc554])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g16 : t5g16.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g17 : BankTree := (br [v39,v98,v150,v205,v276,v302] (br [v39,v98,v150,v205,v237,v382] (lf 34 [0x44e9334961882760,0x55e11571055c1156,0x1c157f455fb15788,0xeb24450ea2487456,0x14ed24450ec24450,0x550f15438550c154,0x1315448551115440,0x1545c55151545055,0x47c551e1546c551a,0x855311548c552215,0x14e15530554b1551]) (lf 35 [0xf8ed334961882760,0x559115640558f155,0xc21570455bc156a4,0x1576455d81571055,0x143c091143b89214,0x91143f491053d891,0x14511440c9114400,0x45072449c5514154,0x9c55244309114154,0x5581154e45538154,0x11246bc55ae15608,0x14247a4555d1549d,0x491])) (br [v39,v98,v150,v213,v237,v471] (lf 34 [0xb914334961882760,0x55ab155ec5535154,0x5591155392724744,0x3ccd143b4ce33710,0xd143b4d033450ed3,0x3a4d3233a4d5344c,0x3d8ed243d854ed15,0x553e15450551115,0xcf6246d055861553,0x5e91557455271541,0x4ccf63b4d4337e85,0x243a4e1243a4d935,0x2486456181585ce9,0x748ed]) (lf 35 [0x5ced354961882760,0x63b4d633744f6247,0x4d9333d8ed35cccf,0x33450ed37ccd4e3b,0x92174509217430e9,0x5c92177ec921752c,0x42485d0c3b4ce1c8,0xf63385d4b2485d1,0x430ce177ec921743,0x38450ce171579938,0x2450ed3349742799,0x49942450ed334984,0xcd2789a42450ed33,0x43a4cd2909c423a4,0xe244e0ed244e0e92,0x4e93348d6e155753,0x4f63b490f6153b45,0x4f85514154445])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g17 : t5g17.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g18 : BankTree := (br [v39,v98,v205,v233,v449,v476] (br [v39,v98,v164,v312,v367,v430] (lf 34 [0x18ed3349c1882760,0x1cf62470855b4156,0x556e155745527154,0x7508f63b4d3337a4,0x4a227908f63b4cd2,0x156b938290cce933,0x330cddd1577055af,0x90e9378cd333d8ed,0x91de1577455dc3a4,0x44f62475c55d23b4,0x423d8ed3349f427,0x334a2423d8ed334a,0x753e324a342710ed,0x533771382d0a4425,0xcd5d530916f4e0c,0xdc4e10c335753e32,0x2d383377138450cd,0x1dc5]) (lf 34 [0xb96f4e0a41882760,0x85ae2477055b4156,0x3785dc24771c1247,0xddc5bc91c25753e3,0x8cdc2156d15d530c,0x3e2d0ac4274d5d53,0x35753e314b042575,0x8c52c909b45753e3,0x594e0c52d1095d4f,0x78155653e2457455,0x70e9334cda557491,0xe57491ae56538337,0x9594f8cddc6b891a,0x509d3156b95d246b,0xcc325095d4f8d531,0xc3a4d5335095d3d8,0xe933450ed370cdd,0x5bc91dc45091dc43,0x1dc])) (br [v39,v104,v122,v205,v318,v349] (lf 34 [0x71c13a4cd1882760,0xc430ed33785dc247,0xddc70491dc45091d,0x7716f247710c3d8c,0xdc6b891ae5650c33,0xe863516b959450cd,0x7a191455d4f8b41,0xcd25865515753e2d,0xe2d07a19945143b4,0x450ed33496425753,0x95d4f8b41e86751,0x31a145143b4cd259,0x25876423a4a42587,0xa4cd2587a423a4a4,0x457455594e0a4333,0x55b8555d155653e2,0x5574915d53091781,0xd5d4f8b0336a055a,0x4f8bf335753e2d0c,0xf624564e9334cd5d,0x564]) (lf 35 [0x753e3347a1a02760,0x420d09e95753e335,0x334a4259095d4f8a,0x383b491383a490e9,0x54e93348d5d4f891,0x54f63b490f6153b4,0x86154f8551415444,0x73d891b41564055,0x337a4555d1549c55,0xb4cd27108f63b4d3,0xd5d4f8c529108f63,0x5753e335753e320c,0x753e2907a1a545b4,0xa513d8ed33496425,0x1cd08e9334961b46,0xcde656491582907a,0x37a4f6243a4a4254,0xe92fc90e9290963])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g18 : t5g18.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g19 : BankTree := (br [v39,v114,v150,v164,v237,v276] (br [v39,v106,v163,v197,v318,v349] (lf 34 [0xa4cd258731a82760,0x4798f624798e9243,0x1dc3a4a4337a5b42,0x7a5b4574cdb456c9,0x5924695582907a42,0x91a556c91a51568d,0x95782469455a3574,0x9334cda5574bf336,0xda55749186156055,0x29096427a5a5574c,0x382468ced2468ce9,0xcda5574918215605,0x13a4cd333a4cd314,0x13b4918615608558,0x649c921015694558,0x1e96189186574918]) (lf 35 [0x753e314a31a82760,0xd1556538314a4425,0xd245e055594f8915,0x4ce105753e336955,0x2d10a10156d1a557,0xf8c52fd095d4f8c5,0xd5d3d8cc315095d4,0x564f624564e9334c,0xe95753e335753e24,0x25753e2907a1ad45,0x86c513d8ed334964,0xcd259095d4f8a41e,0xd2d07a1b544f63b4,0x644ed33496426955,0x6e515753e314b442,0x31bd4586574b41e8,0x2d07a423a4b41e87,0x45143b4e133694ed,0x5335753e2d07a1c1,0x3b4a4259095d3d8d,0x7151450ed334cd4e,0xd37ccda5574b41e8,0x3d8b41e87251450e,0x5e0555d])) (br [v39,v115,v150,v164,v268,v385] (lf 34 [0x50ed290961c82760,0xe92907a1d073514,0x6d0ed290cde93d89,0x7a423a4a42587542,0x156ca4337a586278,0xd815bc9190574919,0x3d8b2336195d2c0c,0x5924670f62d0cd5d,0x918656c918615605,0x197824604557c574,0x420d09e96455d336,0x618962190986574a,0x9542574f628ccde9,0x63b4b433644ed290,0xcd143b4a3259098,0x243a4e5243a4c929,0x7e3b491911563ce9,0x1564455901563c55,0x214]) (lf 35 [0x50c290961cc2760,0x9c917b4509182156,0x433618ed2c0cd914,0x892103b490e9314b,0x33644ed2fccde961,0xb4a427109e93d8c9,0xcf63b4a327909863,0x3a4de243a4c5290c,0xe93d8c533840ed24,0x91095d3d8c928d09,0x15d444916f3a4c52,0x574f6320cd5b4509,0x5d450cd143b4dc33,0x4055b46455d33841,0x42574f62d0ac428,0x314b242574f6314b,0x64e9314b442574f6,0x6c55593d8915d155,0x74915d4f89178155,0x1865])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g19 : t5g19.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g20 : BankTree := (br [v39,v134,v142,v164,v349,v390] (br [v39,v122,v164,v347,v401,v421] (lf 34 [0x955d314b41cc2760,0x433574f6354c5426,0x2907a1d545e95751,0x986574cd336955d,0xd334cda53b4a4259,0x574a41e87651618e,0xed29096426405586,0xd8c5291099015618,0x751574f6320cd5d3,0x255098656ca41e87,0xd8c529109863b4a4,0x5574915d4f8915b3,0x9455d3d8cd31509a,0x964260559334861e,0x1430cd33605382d0,0x109814e0a4279098,0x6f4e0cda5574c929,0x30cd905753e33605,0xd538cd90156195d5,0x491a961958336755,0x2468d8f564cda564,0x1a96195b3369591]) (lf 34 [0x959156ca41e82760,0x363c91a86195d336,0x1246a055a564091a,0xe1415699a5246959,0x645783368d815bcc,0xcd865753e2c109a5,0xe308b44269586574,0x4cda5574c5335753,0x4e0cd86156055933,0x3e336055d2460559,0x7455815749181565,0x1574cda360559336,0x59e24695822468d8,0x4269591574bf4269,0x650c3360559354cd,0x93360559450cd815,0x5098f60491815bd5,0xa420d45e96959157,0x56195d336195d4f8,0x1a])) (br [v39,v150,v205,v237,v276,v385] (lf 34 [0x195d2908e2182760,0xd336053829096426,0x109813b491813a4c,0x5d314cd5d4f8c229,0x5946106955d33695,0x4cd33605382909e2,0x29109813b491813a,0x50c334cd814e0b4,0xf3b4cda363ce9336,0x491814e10c3368d8,0x3360538450cda360,0xcd8f604918152d38,0x9334b44269591574,0x95d24604ed24604e,0x30909863b4e13361,0xb4cd31d09143b4cd,0x1813a4d533509863,0x450ed36ccd813b49,0xc3a4cd863b4e333,0x3d81246051424605,0x181430ed336]) (lf 35 [0x5143b4cd2582760,0x3645822463d81246,0x9814308d81430f63,0x27944f63b4db3550,0xd0a4513d8ed36ccd,0x1a5574cda5574c52,0x335753e31cc54284,0x955d450cda5574c9,0x36a455915753e336,0x591574cda55754e3,0x57514426a5a52469,0x41915753e42841a5,0x156d1a56455d428,0x21024841a9694ce1,0x5d4f8c530cb45185,0xb4cd5d4f8c731509,0xda5574f6336955d3,0x45586156095d4f8c,0x69451a56195d3369,0x753e2d07a1882860,0x5b4188520c029605,0x14334961882a607a,0x49d])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g20 : t5g20.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g21 : BankTree := (br [v48,v66,v98,v180,v436,v457] (br [v48,v66,v98,v134,v190,v233] (lf 34 [0x4127290420c02c60,0x13e49cc529042518,0xe9314b4108300b58,0xe8cde96d06214908,0xe9314a4337a5861,0x7a4f6314ce103b49,0xb442450ed378a442,0x52d04251574f6314,0x3b4cd315093e3b4c,0x753e2d07a1894514,0x151450ed33496425,0xbd81143b4cd1e87,0xc182045e1141e862,0x8ce046d0621743c0,0x242586242811861e,0xe0cddc490a433799,0x9782fc7a42811b45,0x2590a04619783361,0x88520fd4581490a4,0xc529041517a5b41,0xbf1e862109452745,0x1120248091424480,0x57e5242481122248,0x6490833387055fb1,0x1e]) (lf 35 [0xa4be218621083060,0x92fc8833808f6243,0x4bb224ce043d890e,0x2d0911c2908a333a,0xe92e890e92e490ff,0xce14157112728ccc,0x9c91c2156f524290,0x55bf156f855bd4,0x55c51570c55c2157,0x121572055c715718,0xc4246f5282484c56,0x9d142b8cdca15725,0x46d055ae490b0334,0x5ae490b433709272,0x6f527248385])) (br [v48,v66,v104,v295,v436,v516] (lf 34 [0x25b42d0621083060,0x43b490e9324be337,0x1c83b4bf3385055c,0xc53370855bd49c9,0x324cdfb490920245,0xcdbd49ccd33808f6,0xb6b924336b924354,0x5f9157a5bd49ccdf,0xe04157a5c2248105,0x811cb247a5c9710c,0x42811cd24811cc24,0xe868423a4b422866,0x5ae490a433799241,0x5b4156b927246d05,0x3384c5610157085,0x6d1272fccdb449cb,0x1e96d12733]) (lf 35 [0x11b449c681083060,0xa426d12729069428,0x49ca333811b41b46,0x101583924290ce10,0xbe33840560e49c92,0xfcce103b490e9314,0x2023d8c533841272,0x841e949ccde64909,0x46d196338420424,0x90cce92908a1ad0a,0x4bf1e86c426d1272,0x49ca433810f6243a,0x6d426d0ed2fccdb4,0x43f0b424460a41e8,0x333a4b8243a4b72,0x3a4a421ccce92d08,0x7a42841272907742,0x9c91901563124290,0x40558e15634558c4,0x6])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g21 : t5g21.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g22 : BankTree := (br [v48,v66,v164,v295,v390,v531] (br [v48,v66,v132,v164,v295,v390] (lf 34 [0x49272907a1083060,0x9195156505593156,0x5605242c0cd8c4a0,0x42d0cd9049c91861,0x97f2463127246052,0x49c91953b4bf3361,0x8c49ccd33640558c,0x5243360524354cd,0x9157a58c49ccdfb6,0x4157a5902481055f,0x1972481196644ce0,0x2908342811982481,0x8149c91861560524,0x272c0cd901561855,0x9ccd8649cbf33619,0x204157a5864]) (lf 34 [0x1927290841083060,0x6426192729085426,0x6188a337a5862248,0xa4336192728cce04,0xf8cdca618920a49c,0xa0472d8633618ed2,0x221098649ca421d0,0x18ed2fccd8649ca4,0x93364527314a3426,0x8518649ccd8649cc,0x27308a4428419124,0x14cd27450c433711,0x11563d24244cd143,0xf15630553149c919,0x36a4559115640558,0x433640558649cc83,0xcce10644920e63d2,0x71455c2156f58649])) (br [v48,v78,v98,v122,v292,v486] (lf 34 [0x4d8649ca41083060,0x4855bd156d18c248,0x56d190248398f248,0x4492131584055c21,0x6a491b464892106,0x1098649cc52c90a1,0x246185581490c52d,0x55ae605243364527,0x3644ed314be42838,0x1863b4cd863b4c93,0x310bf42841912485,0xcd9149cc53349d14,0x4314c1428419149c,0x81127450c44249d1,0x143364527334c542,0x57a59149cce04659,0x2107a59149d0a041,0x1e86d12146108109,0x3a4b4]) (lf 35 [0x99241e8621383060,0x46d055ae490a4337,0xdb449cb033709272,0x29068426d1272fcc,0x5242907a426d127,0xc0cd9049c9186156,0x98649cbf33619272,0x13d458649ca420d0,0xfc7a426d1272fc62,0xca41885151619272,0x273d8c529109b449,0x27a5b41886114945,0x87a33811b41b4624,0x7ec55e649090e92f,0x243a4ad224ce1715,0xce046d08a337a5b4,0xe490a43379924258,0x577855dc156d055a,0x46d12624840560e1,0x6f5272])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g22 : t5g22.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g23 : BankTree := (br [v48,v93,v98,v122,v185,v233] (br [v48,v82,v122,v164,v292,v385] (lf 34 [0x927290621483060,0x449cb033725b4247,0x927246b9242d0cdb,0x3b490e9314be336b,0xae490bf3384055b4,0xb3156b927246d055,0xcde6490c53384055,0x66b924336b924334,0x66d09203157a455e,0x44a4ce03157a455e,0x91e9725b433811b,0xb449ca41a10a0473,0xa890fc2907a1b509,0x4200ce0461890e92,0x8ce1049ca4333a4a,0xe9314bf333d8ed2b,0x10f6314ce103b490,0x8]) (lf 35 [0x5242907a1483060,0x3619322463127246,0xd8149c9181490b43,0x6052724605242fcc,0x81490cd336197824,0x55e91579981490cd,0x560524290964280c,0x442619272fccd861,0xc91861560524314a,0x156b981490cd9149,0x27314b44283855b4,0x2618ed314be42619,0xcc53349cf6310bf4,0xa41e86d155458649,0x92907a1b456513a4,0x3a4bf1e86216544e,0xbf1e909b43b4bf33,0x41e86217145863b4,0x450ed314a4423a4b,0x5d513d8ed314b442,0x41e8ce046d06a188,0x470a])) (br [v48,v93,v106,v191,v197,v233] (lf 34 [0xa4b91e8621743060,0x48110524414bf243,0xe248111224811112,0xc83337ed24247a51,0x210ce043d890e92f,0x8633810f6243a4bf,0x46d11c290ce046d0,0x370c55c2156f5272,0x1272c4cdb449cb03,0x49c91ae490b4336d,0xed2e4ce046d091ae,0xc55c23b4bf336d0,0x46d114336b90c247,0x86842811c46d0ce0,0x33810f6243a4bf1e,0xd0ed2fccdb449ca4,0xa337a5b41b46a426,0x84127290ce046187]) (lf 35 [0xa4c52fc6a1743060,0x43d8c533840ed243,0x890e92907a1ad0a0,0x426d0ed290cde93d,0x187a423a4c52d06d,0x1933b4a433811862,0xcb033640558c49c9,0x33619272c4cd8649,0x918149c9181490b4,0x3618ed2e4ce04618,0xd8143091903b4bf3,0x645863381186450c,0x83427a597644ce04,0x63b4bf3361927290,0xccd8649ca4211098,0x27314a442618ed2f,0xd10a106452733645,0x4c42fd098649cc52,0x33644ed314cd143b,0xd07a1854610644ed,0xed30c96426195d2,0xe6490961a8625145,0x1])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g23 : t5g23.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g24 : BankTree := (br [v48,v98,v148,v191,v276,v295] (br [v48,v98,v122,v292,v345,v507] (lf 34 [0x71242906a1883060,0x41e50a046d178337,0x490961e90a045e11,0xa43379924278cdfb,0x7891784709177450,0x55bc556d49091784,0x433565242c0cde11,0xddc155bc5559490b,0x5e111245e1052fcc,0x2457522245e11324,0xcd6f490cd335bd24,0x45e1053356524354,0x1083381178418ce0,0x2480d76430ce045e,0xce045e1113381178,0x45e1133381178448,0x1782480d76450ce0,0x20478c921e1581]) (lf 34 [0xed594907a1883060,0x57996f247ed5d247,0xd89203157ec55e91,0xf247e56d49ccdfb5,0xce045e14e337ed6,0x42811c424811915e,0xd8bf335652429083,0x442811783d8cd783,0x5e0f6335e0f62fc8,0xcde6490962190a04,0x3810f6243a4bf288,0x4f62f8cddc490a43,0x5e0ce0478cf63357,0x74f62fc8842811b4,0xe333a4b425889425,0xccde93d890e92909,0xbf2788a42574f62e,0xd8b933810f6243a4,0x342574f62e8cd5d3,0x711272909])) (br [v48,v98,v150,v180,v292,v436] (lf 34 [0x9d142fc941883060,0x64249d1429095424,0x414a433799242789,0x2444491244309124,0x1c24498552445091,0x9d1e2449d1d2449d,0x552d242449d1f244,0x3c5571155bc554e1,0x55c4157045591156,0xfd157ec55e215784,0xc21570455bd49c91,0x3385055d91571055,0x90e92c0cd27450ab,0xe490b433490f6244,0x1a]) (lf 35 [0xd1242d0961883060,0xb4be337ac55e6156,0x524488ed2fccd143,0x127154910c2449d0,0x912744c91274449,0x644554e49c912445,0x244910c334cdc415,0xd933711272449114,0x579924430cd27450,0x31579924450ce031,0x127337ede6490ce0,0x2909c4281055e971,0x2724490f624490e9,0x7909273d8bf33709,0x924290cce92fca22,0xdde1577055b4156b,0x3d8ed2f8c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g24 : t5g24.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g25 : BankTree := (br [v48,v109,v122,v180,v376,v390] (br [v48,v98,v191,v276,v376,v436] (lf 34 [0xd1272fc9e1883060,0x2423d8ed2fca0426,0x49cb43371127290a,0xbf333d8ed2e4cdb4,0xc490b429109c43b4,0x10c335bd24314cdd,0x3377124450cddc49,0xb96f490cdb45e11c,0x85ae2477055b4156,0x3785dc24771c1247,0xd2470855bd575273,0x5be156f578246f56,0x1e06f491c3157085,0xc55dd71091dc7049,0x3356524314b44278,0x91ae57491ae56524,0xf909dc6b891ae5d8,0x15d3d8c92]) (lf 35 [0xd178450bf1883060,0x44281178450c5426,0x6d17842811b45e11,0xd8b42286651811c4,0x527450a4259095d3,0x33565242907a1a14,0x11783d8cd783d8bf,0x624490e929096428,0x8bf336d12724490f,0xb45752729109273d,0x586d1a945b45e091,0x9782fc7a423a4bf2,0x2590a04619783361,0x27246185581490a4,0x91098649cbf33841,0x15d49ccd59490c52,0x6597833841782484,0x95d3d8c52f909b4,0x631509783d8c52fd,0x2907a1ad46045e0f,0x74f62908a425e0f6,0x24249cf629096425,0x1e86c513d8ed290a,0xb4bf259095d3d8bf,0xf63])) (br [v48,v134,v150,v164,v292,v385] (lf 34 [0x19782d07a1b43060,0x7336452729096426,0x644ed2fcccf63b4b,0xb4423d8ed2909f42,0xf2187a515e0f6314,0x811865e0cd865e0b,0xb433631272909642,0x1490a42790981490,0xccd815bd24291098,0x5b49190156315d49,0x33640558c5e0918c,0x981565c559664578,0x749181565242d109,0x42fd09815d891815,0x65d91574cd865e11,0x7845109916197833,0x4645865e10a04619,0x6195d49ca420d460,0x2729084516197824,0xd2908921945865e1,0x6195d2fc8a426195,0x619272909342]) (lf 35 [0x524290962183060,0x4278965160527246,0x490b42910981490a,0x143360524430cd81,0x163d81490cd81491,0xccd965e114314a45,0x4264578246455d49,0x4578338419157527,0x7a1b4420d982106,0xa41e86d14944e92d,0x42286210837603a4,0x3d8b422862513a4b,0x8127450a4259095d,0xde64907a188420e5,0xc91b4156b924290c,0x55c2156d055ae49,0x2fccdb449cb03384,0x55e96d127336d127,0x26d1272906842810,0x18615605242907a4,0xd9015618558149c9,0x619272c0c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g25 : t5g25.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g26 : BankTree := (br [v60,v66,v197,v205,v295,v390] (br [v58,v93,v98,v122,v246,v516] (lf 34 [0x19272fc7a1083960,0x281055e961927336,0x4a44261927290834,0xb461927336192731,0x9ca41884e5184055,0x58649ca41e909b44,0x516d127290621494,0xd890e92fc7a1885d,0xf336d127290ce043,0x49ca41e909b43b4b,0x6251618ed2fccd86,0x62fccd59490a41e8,0x90a045e0f6335e0f,0x243d891243a4a425,0x9cf62fccdb449c91,0x8246d15d49ca4424,0x575272907a516d17,0x420e981865e09186,0x72fccdb449ca4188,0x90a046d127336d12,0x272fccd8649ca41e,0x7546046192733619,0x3a4bf1e8621]) (lf 34 [0x10f61e8621743a60,0xf1e909b43b4bf338,0x2fc7a18945863b4b,0xa045e0f6335e0f6,0x20ed81273d8bf259,0x1e909b449ca41884,0x83f0f1818649ca4,0x5861e8cde96d0621,0x423a4a425862427a,0x7440516195d2907a,0x5861e8cde96d0621,0x51619782907a427a,0xe909b449ca418841,0x8c5291098649ca41,0x241e86210945273d,0x5091d449ca43385d,0xd336d127328cdb45,0x109ae49c91ae490c,0xa41cd09b449ca41c,0xf49ca41e90a1049c,0x927328cd86550919,0x49c9181490cd3361,0x98649ca42350981,0x549ccda549cc5291,0x841a])) (br [v62,v93,v122,v164,v237,v390] (lf 34 [0x1927334c51083c60,0xe92907a1885c516,0x6d0ed290cde93d89,0xa442618ed2907a42,0xa1885d513d8ed314,0x2907a18944e93647,0xcd784f8bf335dcf6,0x83d8d93356524334,0x13e33879783d8cd7,0x273d8a42550a045e,0xf85538490a425909,0xe49cbf3375d27244,0xf624490e9334cd3,0x3d8d9336d1272449,0x45b45e1552910927,0xd6061978554a41e9,0x426d127290621083,0x907a423a4a41e86d,0x4a42586d51619272,0x8a188420f980f63b,0x26d127290cce9290,0x85d51619272907a4,0xe93d890e92907a18,0x6d0ed290cd]) (lf 35 [0x18ed2907a1743e60,0x9783d8a41e862516,0x259095d3d8a42290,0xb4a428909273d8a4,0x47a188420fd80f63,0xb41e86213144e935,0x93347a18852513a4,0x3a4a41e86216d44e,0xb43b4a4337a4f624,0x35753e2d07a18945,0x4a4259095d3d8d53,0x60450ed334cd4e3b,0x3480a41e86210840,0x9e93d890e9290883,0x3d890e92907a1b10,0x8a41e86214945e9,0x93d890e929081334,0x890e92907a19d09e,0xa41e86216545e93d,0x885a517a4f6243a4,0x5e93d890e92907a1,0x513a4d51e8621754,0x54cd784f8b41e862,0x92729096425e0f63,0x2810927450cd3353,0xf63b4a4])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g26 : t5g26.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g27 : BankTree := (br [v66,v98,v122,v205,v276,v292] (br [v66,v98,v122,v164,v295,v330] (lf 34 [0xd8ed290961b04060,0x1272907718841603,0x15539272907a426d,0xd127290731a945a9,0x351695272907a426,0x291099149ca41e87,0x907a1dd4527450c5,0xcf6314a442619272,0xa9619272907a5149,0x904b10981a564491,0x8621494527450c52,0xae490cd3385d241e,0x814581490cd1e909,0x7a426d127290731,0x7a1cc61516952729,0x53b4b41e908e92d0,0x86251450ed384cda,0x24334ce174907a1a,0x37ed241e873426b9,0x43370855bd49ca43,0x49ca41d909ae490b,0xce17490861e909b4,0x9c914c1551d24290,0x1491552055474]) (lf 35 [0x29272907a1884260,0x554f15534554c155,0xa715548555115540,0x4e2451d28246a055,0xe1242c0cd541554d,0xc8cd4c49c913e154,0x538490b4334f9272,0x71569455a3154f85,0x7244f92524864561,0xd534f8914c1551d2,0x51d27244f9202fcc,0x49cca33534554c15,0xcd3349d14330cd4e,0x4491244309124414,0x1244])) (br [v66,v98,v122,v288,v318,v516] (lf 34 [0x91143347a1884260,0x8491274809125154,0x748c912748891274,0xf15538554b490912,0x5644558f155c4556,0xf455fb1571055c11,0x1d2724874561c157,0x554e15530554b155,0x90e934ccdd9156a4,0x35312724490f6244,0x7154f85538490d53,0xd4e49cd933864561,0x491143385d24430c,0x217]) (lf 35 [0x113e4807a1884260,0x487055fb4e124338,0xb2485d4b247ed3e2,0xd2733872172485df,0xc5604157e455e951,0x85d4b24811482486,0x5349204157a54c24,0x4287856185389204,0x90834249d1433481,0x849c913e154e1242,0x3694554c154f8553,0x9272d0cd3e49cb03,0x334cd3e49cbf334f,0x2724490f624490e9,0x1055e94f927334f9,0x5424f92729084428,0x4f9272908])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g27 : t5g27.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g28 : BankTree := (br [v66,v104,v122,v295,v318,v489] (br [v66,v98,v164,v295,v337,v436] (lf 34 [0xa4cd224861884260,0x7290cd3e49ca3333,0x4be337293e247592,0x3349cf6330cd3e3b,0x27246d055ae490cd,0x1d0a0472d3e3375d,0xca4221093e49ca42,0x334f8ed2fccd3e49,0xd8ed364cd273d8cd,0xd334f8ed2ec89423,0x49ccd22909c43b4c,0x8d423d8ed35ccdc4,0x72908e4253927290,0x4910c33496427112,0x27324a3424911424,0x551d27314a4424f9,0x7334f927320cd4c1,0x1c71570855bd4f92,0x14c246f455b451c9,0x1c2156d]) (lf 34 [0xd15149ca41884260,0x4424f927314b2426,0x4cd3e154e124314b,0x490cdb4156b92433,0xbe426b93e246b938,0x4330c5424f8ed324,0x9124430cd3349d1,0x325094e49c912445,0x90d533509273d8cc,0x4336b924430cdae4,0x705ae490cdae4911,0x4527450cd1e86751,0x6426d127290731a1,0x2907a426d1272907,0x3849c913e154e124,0x15694554c154f855,0xb4334f9272c0cda8,0x34f9272fccd3e49c,0x1243d891243a4cd3,0x13e49c9])) (br [v66,v106,v180,v197,v295,v318] (lf 34 [0xa53e49c7a1a04260,0xe49ca420d0a04157,0xcd3e49cc5291093,0xb44f927334f92732,0x14f9272907a1a545,0xcde64907a1cc6a5,0x49c91b4156b92429,0xb449cbf3384055ae,0xa04157a5b449ccd,0x469455a3490a41e9,0x72fccda51568d272,0x85581490cd336952,0x6952733695272461,0x46593e3381055e9,0x91093e49cc528d0a,0x7244f85538490c52,0x13e49ccda5154e12,0x210156d1a52484]) (lf 35 [0xf927314b41a84260,0xf424f8ed314be424,0x330c5424f927314b,0x91243a4cd3349cf6,0x9ccd3e49c91243d8,0xa1ad4604157a53e4,0x3348a424f9272907,0x9ca41e86c513d8ed,0xd334f8ed2fccd3e4,0x3d8ed364cd273d8c,0xcda549cb41e86d51,0x63b4d63364527334,0x108f63b4cd21d08f,0xcd315093e49cc52d,0x72907a1c14527450,0x450a41e872515392,0x4127290771cd4527,0x43349d1428c7a428,0x4558f4909180450a,0xc558c155f9272464,0xe141564455901563,0x49cf62c8c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g28 : t5g28.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g29 : BankTree := (br [v66,v122,v164,v295,v421,v532] (br [v66,v115,v178,v197,v246,v295] (lf 34 [0x5242d07a1cc4260,0xf8cd9149c9186156,0xd9149cbf33450ed2,0x645273381196450c,0x27290834281055e9,0x349cf628c8642619,0x8ed2f8ce1049ca43,0x3349d14314a3423d,0x50ac29109273d8c9,0xc2449d05314cd274,0x1274449127154910,0x4554e49c91244509,0xe141571055a91564,0x49cc93349cf6320c,0x1049d143384055b4,0x9210156d19149cce,0x40921071092146d0,0x2148]) (lf 35 [0x9cf6314b21cc4260,0x624490e9314b4424,0x4be4249d1424490f,0xf63b4c933450ed31,0x150927450c52fd08,0x527450cd27450cd3,0x2907a1d94604157a,0xc529109901561927,0x149cf6320cd273d8,0x4553e49cc5290775,0x5149cf6334c54269,0x910981490cd2187a,0xd8f490cda549cc92,0x4f92733695912468,0x51c919415640558c,0x156194c246305586,0xa8618918653c9190,0x91a363c91a763091,0x9591246a055a5640,0x6])) (br [v77,v109,v122,v180,v237,v246] (lf 34 [0x51a549ca41e84260,0x61560524334b4428,0x53e2460538490cd8,0x49cbf4268d812460,0x524354cd4269591,0x4450cd814910c336,0xd098f60524336052,0x5181055e96959149,0x1891864f92729083,0x9272908e21945a56,0x334f927308a44261,0x41a549ccda549cc5,0xda549cc9314a4518,0x4f9273369527450c,0x246954e246a45591,0x14426a5a52469591,0x14f92742841a549d,0x55b469591338419,0x84092106a5a53384,0x50cd1e8621298214,0xa41e86213581274,0x12745]) (lf 35 [0xd8ed2d07a1b44d60,0x1242907a1884e603,0xcd4c49c913e154e,0x3e49cb4334f9272c,0xa4cd334f9272fccd,0x420d09243d891243,0x2907a1a1453e49ca,0xfc7a1884f604f927,0x7318851604f9272,0xa41e873516d12729,0x73d8c5291098649c,0x2907a1cc61149812,0xed290cde93d890e9,0x64907a1cc62516d0,0xdb4156b924290cde,0x2907a426d1272fcc,0x4749c91a3154e124,0xe1242d0cd534f891,0x8490bf334e127244,0xd784f8913849c913,0x4553e154e124334c,0x15f1556])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g29 : t5g29.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g30 : BankTree := (br [v93,v98,v122,v191,v237,v333] (br [v89,v98,v122,v217,v237,v246] (lf 34 [0xf9273647a1885260,0x57a455e64e124334,0x4290964285c56031,0x9272fccd3e154e12,0x3d891243a4cd334f,0xcd38490c52910924,0xa945b4156b938490,0xc6d516d127290731,0x43d890e92fc7a1c,0xb4bf336d127290ce,0x5242907a1cd45b43,0xcd9149c91861560,0xf63b4be33619272d,0x14a442619272fccc,0x424490f624490e93,0x49cf6314b44249d1,0xbf423d8ed314be42,0x42907a5149cf6314,0x581a360491814e12,0x80f63b4cd1e86d15,0x13e3b4bf1e862165]) (lf 35 [0xd8ed3647a1885960,0x4b41e8731885c603,0x243a4a41e877423a,0x9b43b4a4337a4f6,0x36a4554e3b4a41e9,0xd33694553e3b4b43,0x3d8ed354cd143b4c,0x90e92907a1cc6a51,0x26d0ed290cde93d8,0x87351694ed2907a4,0xed2d0cd913b4a41e,0x2450ed314a442618,0x877513d8ed314b44,0xc529109863b4a41e,0x63b4a41e944f63b4,0x85d6069591246a58,0x2724548ed2907a18,0xf9272c0cd4c1551d,0x42d0cd3e49cb1334,0x53849c913e154e12,0x8ed2e4cda5154f45,0x14c3b4bf334f])) (br [v93,v106,v115,v122,v246,v516] (lf 34 [0x34ed2fc7a1885d60,0x7450cb334e10c245,0xd0524478ed334cd2,0x49127154910c2449,0x4509127448912744,0x15644554e49c9124,0xd53349cf634ccdc4,0x5ccd3e49c90e9364,0xd4e3b4d9333d8ed3,0x29083428113e450c,0xcd3e3b4bf334f927,0x7290844249cf6334,0x4cd3e3b4bf334f92,0x27334864249cf633,0x34f927314b4426d1,0xcd31509b449ccd3,0x272907a1a1452745,0x34cd3e3b4bf334f9,0x47a1b46a5149cf63,0xe92fc7a1cd08e933]) (lf 35 [0x10f61e8731a85d60,0xd2fccdb449ca4338,0x695272907a426d0e,0x27334cda53b4bf33,0x24f927314a442619,0x4c5424f8ed314bf4,0xa41e86b5149cf633,0x13d8ed334cd3e3b4,0x908e92d07a1cc6d5,0xed334cda53b4b41e,0x24f8ed314b442644,0x87251450ed334c54,0xf62d0cd27450a41e,0xcd45143b4bf3349c,0xcb433645272907a1,0x42644ed2fccd8649,0x14b44249d14314a4,0xed314bf4249cf63,0xa5645272907a5145,0xfd098649ccd2d109,0x86218581a5644ed2,0xcd259095d4f8b41e,0x62d07a1cd45143b4,0x450ed2909642574f,0xe13e2fc7a1a86260,0x84f8cd59490cd335,0x8117])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g30 : t5g30.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g31 : BankTree := (br [v98,v134,v150,v205,v295,v318] (br [v98,v122,v164,v334,v341,v376] (lf 34 [0xe124290961a86260,0x43d891243a4cd334,0x5e13e2d07a1b5452,0x735149d143349642,0xf4909177450a41e8,0x11433565242d0cd6,0x27450a42550a045e,0x509124430a425909,0x42fccdc449c91244,0x3d8a41e8775149d1,0x45273d8a42550977,0xd335e13e2fc861e9,0x811784f8cd59490c,0x96425753e2d08942,0x8490b43351d27290,0x114244910c334cd3,0x2909e42539272449,0x9d14334a2424e124,0x7335bd38490a4424,0x178155b4555d51d2,0xd4e335e0555d5309,0x15d54]) (lf 35 [0xe155538a41e86260,0x25e157245e156245,0x1243356524334b44,0x891761557455594e,0x4cd761557455594f,0x5d54d3e335e13e4a,0xf9142fd097855891,0xd425e14e4f8cd784,0x4910c3356524354c,0x5949114335d85559,0xcd6f56524335d855,0x510978155754e49c,0x14e4f90a045e13e4,0x3e49ca420d46045e,0x9ca4211457815575,0x8a422486515e13e4,0x5d4f8bf229095d4f,0x59093e49ca424d09,0xd3849c9138490a42,0x490f624490e9334c])) (br [v106,v109,v122,v164,v318,v376] (lf 34 [0xf927334962186260,0x95149cf6334a2424,0x22945143b4cd2588,0x588f5149d1433496,0x4962454527450cd2,0xcd258925149cf633,0x23d8ed354cd143b4,0x896513d8ed3349e4,0xe9334cd38490a427,0xd0a442490f624490,0x124430cd334e1242,0x4e124430cd244509,0x38490cd384911433,0x4490e9334b44252d,0xe9354cd42490f62,0x430e933490f62449,0xc3b4cd244509124,0x30f6334911424491,0x44308d2445091244,0x52949c91244508d2,0x49ca41e868604ac5,0x178155753e]) (lf 35 [0xe13e2907a1b46a60,0xd259095d4f8bf335,0x2907a1cd45273d8c,0xbf3356524245dcf6,0x2811783d8cd783d8,0x964249cf6290954,0x24490f624490e929,0x9273d8bf336d127,0x45e091b457527291,0x6955d49ca41e945b,0x965e13e336957824,0x55753e49cc529145,0x8b41e8731b581781,0x27450a425909783d,0xcc6f60450ed2fccd,0x8726049d142907a1,0x73605e127450a41e,0x44264527290961e8,0x575273365978450a,0x9621945915e09191,0x5290965161927290,0x49cf6324cd27450c,0x555d49d14314a451,0x1575272907a605e0,0x1a564578336959])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g31 : t5g31.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5_0 : BankTree := (br [v39,v98,v122,v213,v318,v376] (br [v39,v48,v93,v98,v451,v489] (br [v25,v66,v164,v197,v295,v421] (br [v25,v39,v150,v205,v349,v385] (br [v25,v39,v66,v419,v489,v526] t5g0 t5g1) (br [v25,v48,v98,v150,v190,v233] t5g2 t5g3)) (br [v39,v44,v98,v150,v205,v233] (br [v25,v98,v150,v205,v292,v385] t5g4 t5g5) (br [v39,v48,v78,v122,v400,v489] t5g6 t5g7))) (br [v39,v66,v106,v197,v233,v535] (br [v39,v48,v180,v345,v385,v526] (br [v39,v48,v122,v177,v376,v390] t5g8 t5g9) (br [v39,v61,v122,v164,v349,v390] t5g10 t5g11)) (br [v39,v82,v98,v142,v436,v489] (br [v39,v66,v164,v197,v268,v419] t5g12 t5g13) (br [v39,v96,v122,v164,v349,v421] t5g14 t5g15)))) (br [v48,v98,v106,v164,v292,v476] (br [v39,v115,v180,v197,v349,v421] (br [v39,v98,v156,v205,v237,v390] (br [v39,v98,v150,v205,v233,v401] t5g16 t5g17) (br [v39,v106,v115,v150,v205,v233] t5g18 t5g19)) (br [v48,v66,v122,v164,v295,v402] (br [v44,v48,v66,v164,v295,v528] t5g20 t5g21) (br [v48,v82,v98,v164,v295,v450] t5g22 t5g23))) (br [v66,v98,v134,v137,v205,v233] (br [v57,v66,v122,v191,v295,v390] (br [v48,v98,v158,v191,v295,v436] t5g24 t5g25) (br [v64,v108,v150,v164,v237,v246] t5g26 t5g27)) (br [v82,v98,v122,v217,v295,v318] (br [v66,v115,v122,v180,v292,v385] t5g28 t5g29) (br [v98,v106,v150,v164,v292,v312] t5g30 t5g31)))))
theorem safe5 : Safe 5 t5_0 := certify 4 t4_0 t5_0 safe4 (mergeOK (p := [v39,v98,v122,v213,v318,v376]) (mergeOK (p := [v39,v48,v93,v98,v451,v489]) (mergeOK (p := [v25,v66,v164,v197,v295,v421]) (mergeOK (p := [v25,v39,v150,v205,v349,v385]) (mergeOK (p := [v25,v39,v66,v419,v489,v526]) vfy_t5g0 vfy_t5g1) (mergeOK (p := [v25,v48,v98,v150,v190,v233]) vfy_t5g2 vfy_t5g3)) (mergeOK (p := [v39,v44,v98,v150,v205,v233]) (mergeOK (p := [v25,v98,v150,v205,v292,v385]) vfy_t5g4 vfy_t5g5) (mergeOK (p := [v39,v48,v78,v122,v400,v489]) vfy_t5g6 vfy_t5g7))) (mergeOK (p := [v39,v66,v106,v197,v233,v535]) (mergeOK (p := [v39,v48,v180,v345,v385,v526]) (mergeOK (p := [v39,v48,v122,v177,v376,v390]) vfy_t5g8 vfy_t5g9) (mergeOK (p := [v39,v61,v122,v164,v349,v390]) vfy_t5g10 vfy_t5g11)) (mergeOK (p := [v39,v82,v98,v142,v436,v489]) (mergeOK (p := [v39,v66,v164,v197,v268,v419]) vfy_t5g12 vfy_t5g13) (mergeOK (p := [v39,v96,v122,v164,v349,v421]) vfy_t5g14 vfy_t5g15)))) (mergeOK (p := [v48,v98,v106,v164,v292,v476]) (mergeOK (p := [v39,v115,v180,v197,v349,v421]) (mergeOK (p := [v39,v98,v156,v205,v237,v390]) (mergeOK (p := [v39,v98,v150,v205,v233,v401]) vfy_t5g16 vfy_t5g17) (mergeOK (p := [v39,v106,v115,v150,v205,v233]) vfy_t5g18 vfy_t5g19)) (mergeOK (p := [v48,v66,v122,v164,v295,v402]) (mergeOK (p := [v44,v48,v66,v164,v295,v528]) vfy_t5g20 vfy_t5g21) (mergeOK (p := [v48,v82,v98,v164,v295,v450]) vfy_t5g22 vfy_t5g23))) (mergeOK (p := [v66,v98,v134,v137,v205,v233]) (mergeOK (p := [v57,v66,v122,v191,v295,v390]) (mergeOK (p := [v48,v98,v158,v191,v295,v436]) vfy_t5g24 vfy_t5g25) (mergeOK (p := [v64,v108,v150,v164,v237,v246]) vfy_t5g26 vfy_t5g27)) (mergeOK (p := [v82,v98,v122,v217,v295,v318]) (mergeOK (p := [v66,v115,v122,v180,v292,v385]) vfy_t5g28 vfy_t5g29) (mergeOK (p := [v98,v106,v150,v164,v292,v312]) vfy_t5g30 vfy_t5g31)))))
def t6g0 : BankTree := (br [v20,v25,v39,v98,v150,v205,v233] (br [v10,v39,v48,v82,v98,v436,v489] (lf 35 [0x3496188270640070,0x621483009d84e93,0x3e2d07a18949e96d,0x450ed3349643575,0x3349618827064017,0xd0621483009d84e9,0x53e2d07a18949e96,0x70450ed334964357,0x9334961882706402,0x6d0621483009d84e,0x753e2d07a18949e9,0x370450ed33496435,0xe933496188270640,0x96d0621483009d84,0x5753e2d07a18949e,0x470450ed3349643,0x4e93349618827064,0xe96d0621483009d8,0x35753e2d07a18949,0x40570450ed334964,0x84e9334961882706,0x9e96d0621483009d,0x435753e2d07a1894,0x9c0670450ed33496,0xdc15d4f8b41e8620,0xa4cd2586209c1901,0x5b4188520c027613,0x5d4f8b41e862527a,0x21c1143b4cd2590d,0x3a4cd2586209c190,0xa5b4188520c02761,0xd5d4f8b41e862527,0x25c1143b4cd2590,0x7a5b4188520c027,0x33496188270640a7,0xe9]) (lf 36 [0xd0621483009c0a70,0x53e2d07a18949e96,0x70450ed334964357,0x933496188270640b,0x6d0621483009d84e,0x753e2d07a18949e9,0xc70450ed33496435,0x143b4cd2586209c0,0xd2586209c19035c1,0x188520c027613a4c,0xf8b41e862527a5b4,0x1143b4cd2590d5d4,0xed3349618827039c,0x6188270640f70450,0x1483009d84e93349,0xd07a18949e96d062,0xed33496435753e2,0x621483009c107045,0xa18827045c1e96d0,0x6412705753e2d07,0xc148e93349618827,0x442523a4a42586d0,0x961b548e93347a1b,0x20c027613d8ed334,0x1e862527a5b41885,0xb4cd2590d5d4f8b4,0x7a1b4420c185143,0xa41e86d14948e92d,0x61882706413703a4,0x2286210948e93349,0x88520c027613a4cd,0x8b41e862527a5b41,0x143b4cd2590d5d4f,0x92d08a188420c185,0x574f62d08a18948e,0x49d142909643])) (br [v21,v39,v48,v98,v122,v345,v486] (lf 35 [0x3496188270641470,0x4a42586210148e93,0xb4188520c027613a,0xd4f8b41e862527a5,0x185143b4cd2590d5,0x94e92907a1885210,0xd1e86210985e93d8,0x9c19055c127450c,0xc027613a4cd25862,0x5e916799ae188420,0x9fa167a459e66d09,0x1e9257a5c2258105,0x1e8d1e96d0683484,0xe661895e91679981,0x2581059fa167a459,0xd1e961883347a590,0x9618c5346b981290,0x1e9257a5b4618d1e,0x347a5b41884e4384,0xd0621490de96187a,0x1e96d0621750de96,0x7a5861e8d]) (lf 36 [0x647a1883009c1570,0x5163a4a4258d1e65,0x4e92fc94e92c0950,0x895e63a494e93349,0x270d1e96d095e63d,0xd1dc3a4a4343a4a4,0x425868437a5b4574,0x605592907a433a4a,0x6185981574958616,0x5e095865b8959016,0xbf346195d2c0d186,0x37a586574d186574,0x96436195d290834,0x25604ed25604e929,0x195d314a4436195d,0x284059b46195d346,0x8d1e96d062108395,0xa425862437a5861e,0x26195d2907a433a4,0x8d1e96d073188425,0x3a4cd1e])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g0 : t6g0.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g1 : BankTree := (br [v21,v39,v122,v164,v318,v349,v390] (br [v21,v39,v98,v122,v164,v332,v349] (lf 35 [0x347a1884209c1570,0x73a494e934c95053,0x496343a4cd20cd21,0x346b938290d0e933,0xb8e9334d0e9334c5,0x47a5b4256b8ed256,0x47a1a10de96d13e3,0xe96187a1cd0ce933,0x40ed253a4c5290d1,0x41e90de93d8c5348,0x604e9334d1814e0a,0x347a58625604ed25,0xa5a5618d1e96193e,0xd34694ed314a4437,0x3b4cd3150e10694e,0xa4cd1e8621394986,0x8e93347a1885d523,0x433a4a4258731894,0xe0a4343a4cd2587a,0x65653e2557459594,0x178165b8595d1]) (lf 36 [0x30a41e86209c1570,0xe2c0d1a5574955d5,0xcd15d4f8b4345753,0x593a4cd345753e2f,0xd15d4f895593d895,0xe29083437a55d4f8,0x3a4cd29096435753,0x254e0ed254e0e925,0xed163a4cd245753e,0x11163d8ed253d858,0x16618593e1645059,0x1649c59073d895b4,0xf63b4d3347a4595d,0x910cf63b4cd2710c,0x15d4f8d15d4f8c52,0x5d4f8a41e868526d,0xcd48f63b4cd2590d,0x96436195d2907a1,0xf6314a443618ed29,0x574])) (br [v21,v48,v98,v122,v164,v292,v345] (lf 36 [0x753e2907a09c1570,0x6169586574d1865,0x34799241e8621083,0x27256d059ae490a4,0x101670859b4166b9,0x9cbf346d1272c0d2,0x4167a5b449cd1b44,0x90db449ca41a10e0,0x256185981490a41e,0x3464059861660527,0x19272fcd18649cb0,0x381059e961927346,0x4a44361927290834,0xb461927346192731,0x9ca41884e5284059,0x98649ca41e90db44,0x526d127290621494,0xd894e92fc7a1885d,0xf346d127290d2043,0x49ca41e90db43b4b,0x618ed2fcd186]) (lf 36 [0x90a41e8620c01570,0x6345e0f62fcd1594,0x3a4a42590e045e0f,0xb449c95243d89524,0x9ca44349cf62fcd1,0xa526d178256d15d4,0x5e09586575272907,0x9ca4188420e58586,0x58649ca41e90db44,0xb449ca41cc621098,0xf85938490a41e90d,0x30593e164e127254,0x44f9272c0d1a5165,0x9272fcd13e49cb43,0x3d895243a4cd344f,0x3e49cd13e49c9524,0x9ca420d0e04167a5,0x13e49cc52910d3e4,0x1e868526d13e49cd,0x907a1cd493e49ca4,0xcf6314a443619272,0x864f9272907a5249,0x1a561895])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g1 : t6g1.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g2 : BankTree := (br [v24,v48,v66,v98,v164,v295,v436] (br [v23,v39,v48,v66,v98,v436,v489] (lf 35 [0x9ca41e8621381570,0xca41e862175853e4,0x344f8ed2fcd13e49,0x907a18985273d8cd,0x6705e0595d4f9272,0xe96d0621083009c1,0x885d437a5861e8d1,0xde96187a347a5b41,0x1e90ce9290961890,0x49865e09586574a4,0xd523a4cd1e862109,0x18948e93347a1885,0xd78165753e2907a,0x20c184f63b4cd259,0x1e90db449ca41884,0xe862175498649ca4,0x434810f6253a4bf1,0x6d0ed2fcd1b449ca,0xbf34619272907a43,0x62fc7a18949863b4,0x10e045e0f6345e0f,0xa41e949b45e12729,0xa18842616197849c,0x1885d614f9272907,0xb4bf344f9272907a,0x26149cf6334d13e3,0x5e13e49ca41e86]) (lf 36 [0xd0621083009c1770,0x96187a3481059e96,0x4a4258624381059e,0x2907a433a4bf253a,0x4986574bf346195d,0x2523a4cd1e862109,0x2fcd15d4f8a41e86,0xd8ed33496435753e,0x1272906210830613,0x49cd1b449cbf346d,0x19272907a43811b4,0x649cd18649cbf346,0x2fc7a1885d528118,0xed2fcd2043d894e9,0x2618ed2fc7a436d0,0x8d1783d8bf1e8625,0xf62fc9643811783d,0x72907a188426149c,0xcd13e49cbf344f92,0x7a1885d618113e49,0x9c18704f8ed2fc,0x1e8d1e96d0621083,0xa4a425862437a586,0x2526195d2907a433,0x18948e93347a1884,0x3496435753e2907a,0x3d8ed3])) (br [v25,v39,v48,v66,v98,v430,v507] (lf 35 [0x9ca4188420c01870,0x58649ca41e90db44,0x3e49ca41e8621098,0xd258620a827065c1,0x7a4420c02b523a4c,0x42433a4de290d210,0xd25862433a4cd314,0x3a4cd1e871433a4c,0xcd435753e314a443,0x21302e523d8ed378,0x334961890de96d06,0xa5b4188420bd48e9,0x21750de96187a347,0x7a5861e8d1e96d06,0x7a433a4a42586243,0x261978256195d290,0x8d1e96d062104305,0xe9314a4347a5861e,0xa4f6314d2103b494,0x4257907a18842437,0x4ae256a8ad256b4a,0x790c5256b4bf253a,0x6b89604167a5ad25,0x7a459e6]) (lf 36 [0xb8621083009c1970,0x105a03167f059fb6,0xa5b0258605a17168,0x57a5b2257a5b1257,0x46d09604167a5b32,0x679c59e61679459e,0xb859ea167a459e81,0x59f8167c059ef167,0x7168105a03167e8,0xb8257a5b5258585a,0xa5c2257a5ba257a5,0x57a5d4257a5cf257,0x425799de25799dc2,0x841e])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g2 : t6g2.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g3 : BankTree := (br [v25,v39,v48,v66,v164,v385,v430] (br [v25,v39,v48,v66,v122,v390,v487] (lf 35 [0x94621083009c1970,0x58405a0e79896107,0x683859f3167c5e92,0x418cd21081096101,0x4d1e96d064347a5b,0xe96d066347a5b419,0xd068347a5b419cd1,0xd34841e91a8d1e96,0x7a5b41c0d2107a46,0x861e4d2107a47334,0xe8c31e8d204167a5,0xec59e91679981255,0x5a041680c59fc167,0x95e960c96181685c,0x1895e961495e9610,0x1e61679459e46]) (lf 36 [0x187a1083009c1970,0xa859e9167a059e76,0x59f0167b859ed167,0x41680c59fa167e0,0x258585a07168185a,0x90257a58b257a589,0x21e9257a59f257a5,0x47a5861f0d20a168,0x5861f8d1e96187d3,0x200d1e96187f347a,0xd1e961881347a586,0x96188b347a58620c,0x496347a586234d1e,0x290d1e661895e660,0xed254b4c5253a4c4,0x412e258412d2583c,0x8])) (br [v25,v39,v48,v66,v390,v485,v528] (lf 36 [0x4a41083009c1970,0x930cac3477059ae6,0x4c22b4d1e961894e,0x2d0d1863b4ae343a,0x94e9310bf346b981,0x4d1ae604960f3b4,0x234840ed253a4c53,0x841e930cd1e96d0c,0x3481059e93d8c434,0x95e94bc96073d8c5,0x9586257a459e6604,0x4cd3481059e6167,0x916799ae604d1ae6,0x6257a459e66d095e,0x58234839e925839e,0x16799ae618d2107a,0x2581059e66d095e9,0x841e4]) (lf 36 [0x95861083009c1970,0x17a4961079896107,0x734842042584059f,0x841e9644d2107a58,0xe9694d2107a59734,0xa4d2087a5b434841,0xc258420b25842097,0x7a5b418843438420,0x621110de96187a34,0x37a5861e8d1e96d0,0x87a347a5b4188454,0xe96d0621190de961,0x210de96d06211d0d,0x5861e8d1e96d0621,0x347a5b418849437a,0xd0621290de96187a,0xe437a5861e8d1e96,0x6187a347a5b41884,0x59e66b8621490de9,0x960416799b4257a4,0x6799811e8d2107a4,0x1e91])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g3 : t6g3.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g4 : BankTree := (br [v25,v39,v48,v98,v150,v489,v528] (br [v25,v39,v48,v98,v150,v164,v301] (lf 35 [0x4a41483009c1970,0xd437a586314d1ae6,0x95e916799ae1885,0x841e92581059e66d,0x257a459e66047a34,0x81290d2041679986,0x18d1e9618c5346b9,0xe43841e9257a5b46,0x2585f437a5b41885,0xa5b41bc62433a4c3,0x656495582907a347,0x65d896171680c59e,0x5b424cd1e677095e,0x2fc94e929094347a,0xf6253a4a4254d0e9,0x9094e928c96347a4,0x858ff163f058e92,0x105164]) (lf 36 [0x90961883009c1970,0xa8597a164d0592d2,0x53a4a8253a4a5256,0xb253a4aa253a4a92,0x4b0253a4af253a4a,0x3a4c1253a4bf253a,0x253a4cd253a4ca25,0x316798e9253a4d9,0xe716798f62585c5a,0x2925799242580c59,0x995f257995925799,0x5799862579981257,0xe257a5ac257a5aa2,0x9e66d095e916799a,0x9de25799dc258105,0x79])) (br [v25,v39,v48,v98,v376,v436,v516] (lf 35 [0xa4961883009c1970,0x8343a4a425cd2107,0x3a4a4264d0e92909,0xb4278d0e92909c34,0x90d1e96d0a2347a5,0x425770e9253a4dc2,0x15b2577138257712,0x77181256cd5d256d,0x5d3d8ae34799dc25,0xcd5d25770e92fcd1,0x9334d1e6564c5346,0x4d1e6770e934770e,0xe6770f634799dc3b,0x95e916799ae564d1,0x99dc257a459e66d0,0x57a459e66b95d347,0x7a4960416799b42,0x178347a5b45c0d21,0x1e96d]) (lf 36 [0xd1781883009c1970,0x916799dc6b8d2046,0x5dd257a5da6d0d1e,0x2586443799dc247a,0xa4a425865433a4a4,0x7433a4a425866433,0x25868433a4a42586,0xa4c31e86f433a4a4,0x425870437a586253,0x4b4a41e871433a4a,0xb43b4c1343a4c125,0xfcd186574a41e50d,0x58624c7a436195d2,0x7a459e660496347a,0x58290d186574a334,0x9586166055925619,0x70958656c9586568,0x660c598157495865,0x2459861661459841,0x18b166])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g4 : t6g4.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g5 : BankTree := (br [v25,v39,v48,v150,v164,v301,v390] (br [v25,v39,v48,v122,v202,v349,v390] (lf 35 [0x74a41e83009c1970,0x28599f1667459905,0x561961256195e258,0x6256196425619622,0x56f256196e256196,0x6057625605702560,0x61859815e0958616,0x61895dd167718125,0x294d1db16670599b,0xd186574a6346195d,0x6574aa346195d29c,0x4af346195d2acd18,0x346195d2c0d18657,0xd1815749581564b4,0x74958616605592fc,0xd304d1865e095815,0x6195]) (lf 36 [0x74ca1e83009c1970,0xd2560559334d1865,0x459e660559346055,0x4d1e91679986257a,0x61895e9167998157,0x5e0d2061681059e6,0x9b618d204167a586,0x36195d2907b437a5,0x7d436195d2907c4,0x5d2907e436195d29,0x36195d2907f43619,0x81436195d290804,0x5d29083436195d29,0x36195d2908b43619,0x94436195d2908d4,0x863b4bf34618ed29,0xa494e9308a42590d,0x661059813b495813,0x1434958143095851,0x18149c9581490958])) (br [v25,v39,v48,v164,v197,v349,v385] (lf 36 [0xb4a42583009c1970,0x14e095864b895864,0x98156495814e4958,0x978256055d256185,0x59af166b9812561,0x5e91679859dd1677,0x604e92fcd21f6189,0x346195d25604ed25,0xa4f6308d1863b4c1,0x9334d1e9618c3347,0x4e934604ed25604e,0x34799813b4d1e660,0xde660491e6604f6,0x6574d186574c528d,0x6195d2b0a4438418,0xf6314d15d3d8c434,0x752f255752d2556c,0x1861660559255]) (lf 36 [0x74c52903009c1970,0x4619782569459815,0x1813a4d186574de3,0x3d8d1dc604ed3477,0xd2105752d3477181,0x7059b4166b981564,0xd059ae618960e167,0x55d3484059dc166,0x8960e166d059ae6,0x673859ae61896106,0x1c96201684059de1,0x65c961064496106,0x21082c9610694961,0x4d210166d1865e0d,0x2b50ddc15771ae60,0x74c52d10d5d3d8c2,0x1865])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g5 : t6g5.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g6 : BankTree := (br [v25,v39,v66,v98,v122,v205,v233] (br [v25,v39,v55,v98,v150,v164,v233] (lf 35 [0xd8c42fc3009c1970,0xd346195d314d15d3,0x4c14384059b46195,0xf63b4de34574f631,0x150cf63b4dc30d0c,0x586574d186574cd3,0x257a5b46195d437a,0xd0621083152841e9,0x2437a5861e8d1e96,0x10832523a4a42586,0xa5861e8d1e96d062,0xa433a4a425862437,0x10833526195d2907,0xa5861e8d1e96d062,0xa433a4a425862437,0x10834526195d2907,0xa5861e8d1e96d062,0x5526195d2907a437,0x1e8d1e96d0621083,0xa4a425862437a586,0x6526195d2907a433,0x1e8d1e96d0621083,0xa4a425862437a586,0x7526195d2907a433,0x1e8d1e96d0621083,0x7a586]) (lf 36 [0x90961883709c1970,0x986574a41e90ce92,0x347a5b4188420e54,0x90961890de96187a,0x986574a41e90ce92,0x523a4cd258620f14,0x548e93349618840,0x47a347a5b41cc621,0xe96187a1cd0ce933,0x40ed253a4c5290d1,0x61e90de93d8c5348,0x3b4c52910de96958,0x10694ed34694593e,0x948f63b4cd3150e,0x87a347a5b41884b1,0x253a4c5290d1e961,0xde93d8c534840ed,0x11e8d1e96d07317d,0x7a5b41b862433a4e,0x257a459e66b87334,0x107a4960416799b4,0x907a343a4cd1e4d2,0x933094e932c95372,0xe])) (br [v25,v39,v66,v98,v164,v419,v430] (lf 36 [0x347a1884209c1970,0x858ff163f058e93,0x5934164b45905164,0x94e933895aa165e8,0x4c94e934094e933c,0x73a494e937c94e93,0x5e94f49617490961,0x4961756495e54f89,0x1ecd2176b8961760,0xd0e93347c343a4cd,0x93347f343a4cd1f4,0x481343a4cd200d0e,0x343a4cd20cd0e933,0xa4cd234d0e93348b,0xd258d1e96d08e343,0xa43485ce9253a4c,0x20e1677059ae4e]) (lf 36 [0x8ca41884209c1970,0xd2b0d2176b895ae6,0xd13e3b4ae343a4c,0xae4e0bf346b9382d,0xa4cd253a4cc314d1,0x47953e2585ce9253,0x4de334d1b43b4cb3,0x859dc166b8e9253a,0x859b0166b8ed2583,0x495ae430960e166c,0x49c95ae49095ae43,0xae4e495ae4e095ae,0x95ae60895ae60495,0xb895b46ac95b46a8,0x605a17167a459e66,0xa4960416799b4258,0x2107])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g6 : t6g6.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g7 : BankTree := (br [v25,v39,v66,v115,v197,v246,v486] (br [v25,v39,v66,v114,v164,v237,v436] (lf 35 [0xd0e11884209c1970,0xd3485dae3a4d1e96,0x85dae3d8d2176b8e,0x167a459e66b93834,0x347a459e66d09617,0xb4257a459e66b93e,0xd2107a4960416799,0x4841e9257a5b4694,0x43485c5617799ae3,0x4961779895e9755b,0xe93347a18d0e197a,0x990ce93347a1950c,0x47a19d0ce93347a1,0xe93347a1a10ce933,0x14d1e96d0731a90c,0x5b41cc6d433a4cd3,0x1b90ce9334c5347a,0x347a1c10de96187a,0xde96d0731c50ce93,0x3d894e92907a1c90,0x1e9]) (lf 36 [0xb4a41c84209c1970,0x4e928c7a1cd0db43,0x895e53d8957a2909,0x60495e95f095e95e,0x1679986257a459e6,0xc528cd2107a49604,0xd210166d0ed253a4,0x53a4c5253a4ac290,0x16838e9253a4de2,0x1683859f33b4961,0x5b45ec961049c961,0x495ae60895ae6049,0x347a4f62b0d2107a,0xa4c52d0d0f63b4ae,0x3b494e9314bf343,0x8e9253a4cd314d21,0x1e53d895e91679])) (br [v25,v39,v66,v122,v205,v379,v390] (lf 36 [0xd8c51cc4209c1970,0x57a5862581059e63,0xd34841e9257a5b42,0x841e93d8d2107a4e,0xb4618d1e96d18234,0xa5b434841e9257a5,0xe1e90e107a492107,0x694ed28cd1e96188,0x814e095a43b4a434,0x95a55ec95a55e895,0x4605382d0d217604,0x4cd308d1814e0bf3,0x334d1863b4cb343a,0x8316604ed25604e9,0xd256050c2561459,0x527256052425605,0x5605392560538256,0xa256055d25605592,0x6197]) (lf 36 [0xeccd1e84209c1970,0x66bc59ae60495865,0x605a17167a459e61,0x7c5a041679986258,0x13a4d1e9618e1348,0x8d217604ed3485d8,0xe6605383485d813d,0xe66189617167a459,0x59e66053e347a459,0xd2041679986257a4,0x668d81347a5a55e8,0x71585de6257a459e,0x586347a5a5608d21,0x7a459e669495e966,0x7a49617798960416,0x8845a19])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g7 : t6g7.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g8 : BankTree := (br [v25,v39,v66,v197,v246,v421,v489] (br [v25,v39,v66,v164,v312,v385,v436] (lf 35 [0x95871e84209c1970,0x7347a5a5644d1e96,0x7a5a5680d1e96959,0xa42590e107a5a534,0x5604e9334d1814e0,0x3437a58625604ed2,0x694ed34694ed314a,0xd1a53b4ac2910e10,0x9384c5344f8ed310,0xd2569459a33a494e,0x72569459a3165a4e,0x538254f92e256952,0x4d1a557495821660,0xa53b4de346b98133,0x8ce934840ed384d1,0x33b4d210694960e6,0x62016841a525839a,0x841a549cd2218409,0x1ae6053834]) (lf 36 [0x5382904209c1970,0x46b9862583859b46,0x1a5574d1ae6053e3,0x694d1ae68d813484,0xf8ed30cac43841e9,0xd384d1863b4cd344,0x4f8ed308ad433d8e,0xbf43694ed314b443,0x53b4c5344f8ed310,0x4c143841a53b4d1a,0xed334c2434f8ed31,0x43a4cd314c3436d0,0x4cd3110e103b4cd3,0x863b4cc3150cf63b,0x4e9253a4e1334d1,0xbced256185982166,0x95a5166445981164,0x74958649c952e3d8,0xd37cd1e961895865,0x4d1e93d8e1343d8e,0x7a5a53b])) (br [v25,v39,v76,v112,v122,v164,v233] (lf 35 [0x94f63144209c1970,0x6257a5824f8d1e96,0x50de969586347a58,0x813a4d1863b4de33,0xb9813b4d20e166b9,0x46b9813d8d20e166,0x5e96d186346b9812,0x7a5a53b50e107a49,0xe107a5a53d90e10,0x7a495e96d1864f9,0x495e96d1a56190e1,0x52841e9694ce107a,0x1948e93347a18843,0x847523a4cd1e8621,0x6212148e93347a18,0xa18849523a4cd1e8,0x1e86212948e93347,0x90961884b523a4cd,0xe92907a1c50ce92,0x2907a436d0ed290d,0x18ed29096436195d,0xe34574f6314a4436,0x1e86213148f63b4d,0xe933496344d0a4]) (lf 36 [0x907a1c04c09c1970,0xd290d1e93d894e92,0x2907a1884d526d0e,0xed290d1e93d894e9,0x3618ed2907a436d0,0x84e523d8ed314a44,0x6214948e93347a18,0x933496347a5b41cc,0x873436b938290d0e,0xe9314a4347a5861e,0xa4f6314d2103b494,0xd52605382907a437,0x1e8d1e96d0731885,0xcd253a4cb254dca4,0xa53d2585ce9253a4,0x8290d0e933496347,0xcd0e9334c5346b93,0xae3a4cd346d0ed32,0xd1e96d095ae3b495,0x41e872437a5b44f8,0x4a4347a4f6253a4a,0xe96187a1cd0db43b,0x3a4c5290d1])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g8 : t6g8.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g9 : BankTree := (br [v25,v39,v98,v122,v164,v318,v374] (br [v25,v39,v98,v120,v150,v205,v233] (lf 35 [0xb4a41cc5d09c1970,0xa437a4f6314d2103,0x6053825690ed2907,0xe9334d1863b4cb34,0xa58625604ed25604,0x5618d1e96193e347,0x694ed314a4437a5a,0xcd3150e10694ed34,0xd2586217d49863b4,0x3a4a425873433a4c,0x96436955d2907a43,0x61a862523d8ed384,0x334961b50ce93349,0xce9290961b90ce9,0x61c50ce93347a1bd,0x2907a1cd0ce93349,0xa4254d1e65649558,0x9096347a4f6253a4,0x933494e92fc94e92,0x5e63d895e63a494e,0x770e9290d1e96d09,0xe96d15d346d15b25,0x1]) (lf 36 [0x34961e06209c1970,0x9435753e2b4d0e93,0x4f8bf345753e2907,0xd0e9334931e90d5d,0x485ce9253a4cd258,0x53e28cd0e9334a23,0x5e0595d4dca43457,0x5bc595d165653825,0x5978165d8597016,0xc955d4e895dd1677,0x4f4955d4f0955d4e,0x165613e255e0595d,0x570595b165685959,0x596216578595d16,0x16e1659859651659])) (br [v25,v39,v98,v122,v191,v312,v349] (lf 36 [0xf8a41e86209c1970,0x6c599c165e059764,0x5575422557540257,0x8255754c25575442,0x9a51668d59256955,0x5a556c96191685c5,0x99a165a459675749,0x82575859a51668c5,0x8d15d4f8a5346957,0x5d4f8a7345753e29,0xf8a9345753e2a0d1,0xb345753e2a8d15d4,0x5753e2bcd15d4f8a,0x382d0d15d4f8b034,0x59594f8955d16565,0xe0bf346955d255e0,0x1594]) (lf 36 [0xe0bf1e86209c1970,0x55e059594f8955d4,0x15d4f8c0346955d2,0x4f8ca345753e304d,0xcd34574f6330d15d,0x95dc165d859593a4,0x95761656859593d8,0xd095594a49559490,0x94e0955d4d8955d4,0x8165653e25574595,0x6166185981564957,0x58645a17167ac59e,0x15d4f8d5346955d2,0x564e9345753e364d,0xf63485d593b4d217,0x6799594e0d217564,0x1e91])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g9 : t6g9.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g10 : BankTree := (br [v25,v39,v98,v150,v191,v233,v312] (br [v25,v39,v98,v148,v164,v237,v318] (lf 35 [0x65381e86209c1970,0x67a459e657496175,0x916799594f8d2171,0x4167f059e657495e,0x95e09618168545a0,0x617799593481059e,0xd0de96955d3485c5,0xa41f10d5d4f8a41e,0xd4f8a41f50d5d4f8,0xd0d5d4f8a41f90d5,0xa42010d5d4f8a41f,0xd4f8a42050d5d4f8,0x90d5d4f8a420d0d5,0x962290ce93349621,0xd4f8a422d0ce9334,0x8d0e9334962310d5,0x3e2908d433d8ed38,0x390d5d3d8cd34575,0xde93d894e9290962,0x24d0ce93349623d0,0x1b43b4cd]) (lf 36 [0xb4a42506209c1970,0xd344f8ed2fcd13e3,0x3b4cd2550cf63b4c,0xd0e93349a2590cf6,0x9334a2343a4cd278,0x4e1253a4cd290d0e,0xc59a3164e0e9253a,0x593a164e0ed2585,0x4953843095a3164f,0x49c9538490953843,0x3e4d4953e4d09538,0x811657459594e095,0x166bc59ae1660859,0x165653e2577459dc,0xcd2b4d1a55749578,0xfcd0e9334b4343a4,0x3a4cd2])) (br [v25,v39,v98,v150,v205,v233,v430] (lf 36 [0xa4bf2586209c1970,0xd4f895383b495383,0x4c5343a4cd30cd15,0x344f8ed328d0e933,0xd8ed330d0f63b4cb,0x935494e9344cd343,0x4e936894e936494e,0x94e937894e93749,0x38894e938494e938,0x3d858ed163a454e9,0x590d1643058f916,0x9291649c59241645,0x9164f85939164e05,0x6604595f16574595,0x61859821]) (lf 36 [0xa4cd2586209c1970,0x7059b4166bc59ae3,0x59e61677859dd167,0x181685c59eb167a4,0xeb253d8ea258645a,0xc8ed253d8ec253d8,0x58f5163d058f3163,0xfa163e058f7163d8,0x1640458fe163ec58,0x4bc5911164305904,0x594e164e0593616,0x6445981165f])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g10 : t6g10.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g11 : BankTree := (br [v25,v39,v98,v164,v312,v345,v476] (br [v25,v39,v98,v150,v207,v237,v246] (lf 35 [0xb4cd2586209c1970,0x1059ae166b059a53,0x96101675c59d2167,0xc094f63bc94f63b8,0xd3d894f63c494f63,0x641c59031640058f,0x645935164b859241,0x59ab165ec5978165,0x1f1681059e616744,0x593e49c952745096,0x955d4f895b416618,0xd095e96189586574,0x3d8ed338d1e96]) (lf 36 [0xb4cf2586209c1970,0x3343d8ed340d0f63,0x4f8ed364d0f63b4d,0xf6384d0f63b4df34,0xd896173b4e9347a4,0x585c59e64e096173,0x63b4d2171585de62,0x21716799382585cf,0x85de625799383d8d,0x98433d8ed3349743,0xd33499433d8ed334,0x3d8ed3349c433d8e,0xa3436d0ed334a243,0xe2b0a4435753e314,0x459594e0c5345753,0x49578165653e2557,0x34770e9334d1a557,0x71383a4d15d4f8de,0x83d8d1dc4e0ed347,0x59ae56538347713,0x6d])) (br [v25,v39,v98,v318,v349,v436,v489] (lf 36 [0x65382906209c1970,0x56d059ae57495dc5,0x94f8d1dc15771ae2,0xd2577059b4166b95,0x1677859d3166b95,0x1a5574d1b45e0961,0x4f8c52d10e10166d,0xd15d4f8c52fd0d5d,0x6330c5436d15d4f8,0x895593a4cd34574f,0x4f8d15d4f895593d,0xd8ed370cd437a55d,0xd3a4d15d3d8de343,0x95925770f625770e,0x55dc6b895dc166b,0x56495dc3d8ed3477,0x593d8d1dc6b895ae,0x1dc166b9]) (lf 36 [0xd15d4f86209c1970,0x53e2907a18d49e96,0x5d4f8a41e8645257,0x35753e2907a19549,0x866523d8ed334964,0xcd2590d5d4f8a41e,0xe2907a19d48f63b4,0x3d8ed33496435753,0xd5d4f8a41e86852,0x31a948f63b4cd259,0x2907a433a4a42587,0x18ed33496436955d,0xd525753e314a4436,0x1e90ce9290961cc6,0xb4cd2590da5574a4,0x95d4f8c52910d863,0x526195d2907a1b94,0xd894e92907a1cc6f,0xa436d0ed290d1e93,0x3b4c334694ed2907,0xe134618ed334d13e,0xe2907a1c148f63b4,0x90d5d3d8cd345753,0xed334d13e3b4a425,0x9290961cc71523d8,0x4d1a5574a41e90ce,0xf63b4df346195d33,0x1a53b4a42590c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g11 : t6g11.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g12 : BankTree := (br [v25,v39,v122,v164,v344,v390,v421] (br [v25,v39,v115,v164,v197,v233,v345] (lf 35 [0xb4cd2587109c1970,0x4f62907a1c949863,0x3b4a42590d781657,0xa5862587a1cd48f6,0x6290d15d3d8a3347,0x586166055925670f,0x4597c574958656c9,0x574b434619782560,0x5d346195d2fcd186,0x63b4a42550de9619,0xd0f63b4a32590d8,0x253a4de253a4c529,0x25618598216604e9,0x166445981165f0ed,0x8649c957b3d89610,0xd1e9618958657495,0x93d8c534618ed2fc,0x10d5d3d8c528d0de,0x15d3d8ac29]) (lf 36 [0xa4c52907309c1970,0x6564f62557459593,0x55753e255e0595b1,0xd370d1a5166195d2,0x4d15d3d8de343d8e,0x10574f6348415d3b,0xd186256d182574d2,0xd3d8c52d10e10166,0x50d5d3d8c52fd0d5,0x5d3d8d15d3d8cd31,0x6574a42387a527a5,0x4d1814e0a42590d8,0x43604ed25604e933,0x74c5345753e308a4,0x61660559334d1a55,0x58616605594e0d18,0x53e3461859815749,0x6055d25618598156,0x1865e0959d16])) (br [v25,v39,v150,v164,v349,v390,v421] (lf 35 [0x19582907a09c1970,0x62568d81564d1a56,0x4d1a56195b346958,0x2568d81256196757,0x8725695862569582,0x9597256959125695,0x5695a0256959e256,0x834841a525695a12,0x5753e2fd0da56197,0xcd4369586574d186,0x1564ed34605593a4,0x55924605593d8d18,0x437a5865753e4360,0x9096527a5a56195d,0x5813b495813a4cd2,0x618ed384d1865749,0xa360495814e0e934,0x8d8125605383b4d1,0x14e091814e0f6346,0x6195d4f8d18]) (lf 36 [0x195d2909609c1970,0xcf63b4cd3090da56,0x3350d863b4cd30d0,0xd8ed36cd1863b4da,0x13d895813b4e9343,0x5813d8ed34604558,0xca45261982256045,0xed3150d5d4f8c530,0x46955d3d8d1a5574,0x51661859825753e3,0xda51569586574d1a,0x3d90e106955d3b50,0x195d4f90e106955d,0x56195d4384059b46,0x6106949210166d1a,0xe96d062108300a18,0x907a437a5861e8d1,0x47a18842526195d2,0x3e2907a18948e933,0x4188420c02961575,0x90de96187a347a5b,0xa41e90ce92909618,0xe2907a1894986574,0x5753])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g12 : t6g12.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g13 : BankTree := (br [v25,v48,v66,v98,v164,v295,v430] (br [v25,v48,v63,v98,v150,v164,v233] (lf 35 [0xd8cd258620a81970,0xca4108300ad85273,0x27314a41094a1049,0x4188420c02d614f9,0xd1e96187a347a5b,0x34840ed253a4c529,0x90961890de93d8c5,0xe92907a1c50ce92,0x2907a436d0ed290d,0x18ed29096436195d,0xe34574f6314a4436,0x1e86210948f63b4d,0xf8ed314a4433a4cd,0x2523d8ed334c5434,0x2590d5d4f8a41e86,0x347a1c548f63b4cd,0x621082f613d8ed3,0x272907a436d12729,0x92fc7a1885d52619,0x127290d2043d894e,0x1e90db43b4bf346d,0x18ed2fcd18649ca4,0x1783d8bf1e862526,0x49ca443811783d8d,0xe1272907a526d178,0x621083f0c185865,0x7a5861e8d1e96d]) (lf 36 [0x90961883f0c01970,0x986574a41e90ce92,0x347a5b41885d1014,0xe0a41e90de96187a,0x1272906210549865,0x43619272907a436d,0x74425249cf6314a4,0x1861e8d2046d0621,0x347a5b4188614381,0xde961894e930c7a,0xe1e8d2046d06d189,0x92425808f6253a4b,0x4893485c59fb1679,0x228d1e96d094e92b,0xb4253a4ab253fca4,0x8cd1e64909634811,0x4290d210166d1272,0xe1677059b4166b92,0x449496101683859d,0x1ad49c95b449895b])) (br [v25,v48,v66,v98,v191,v292,v430] (lf 36 [0x9ca4188420c01970,0xc859b1166c059ae4,0x59b5166d059b3166,0xba166e459b8166dc,0x1673c59c2166f459,0x8405a0e167cc59d4,0x256d154256d13325,0xca16725b4256d180,0x9ca6346d127294d1,0xa346d12729cd1b44,0x6d1272acd1b449ca,0x272bcd1273d8ae34,0xd0d1b449cb0346d1,0xe346b927256b9242,0x59b43b494e9314b,0x84]) (lf 36 [0x90bf188420c01970,0x66b927256d059ae4,0x449cc13484059b31,0x92425808f6314d1b,0x334d1b449cca3479,0x24346b927256b924,0x9603167a459e66b9,0xd203167a459e66d0,0x6799ae25811ad49c,0x5811b32581059e91,0x581059ef16799b42,0x9348420425841e92,0x811b44a8d2046d12,0xb4658d2046d17834,0x2c95e9725b434811,0x4734960473096047,0x1b449ca418d0e0])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g13 : t6g13.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g14 : BankTree := (br [v25,v48,v66,v122,v295,v385,v486] (br [v25,v48,v66,v122,v164,v295,v394] (lf 35 [0x9ca4190420c01970,0xdb449ca41950db44,0x290d0e92908a1990,0xd12729067436d127,0xa436d12729068436,0x1e86d43841272906,0x86253a4aa253f0a4,0x90d0e92908034811,0xf63b4ae34841272,0x840ed253a4c52fcd,0xa41c10e043d8c534,0x49ca41cd0db449c,0xcd18649ca41e50e1,0x46192734619272f,0x28d1e9618891e90e,0x18649ca334811862,0x495861660524290d,0x49c9586498958649,0x61459841660c5981,0x18916620598616]) (lf 36 [0x9ca41e8420c01970,0x40598c1662c598a4,0x193225828599f166,0x5619542561933256,0x62561980256197f2,0x8d18649ca5347298,0x8649ca7346192729,0x9cab34619272a8d1,0x34619272bcd1864,0x605242d0d18649cb,0x863b4be346052725,0x958616605242fcd1,0x4d1865e0958149c,0x18649cca34619273,0x605272560524334d,0x167a459e66052434,0x167a459e66189603,0x203])) (br [v25,v48,v66,v164,v197,v295,v385] (lf 36 [0x5271e8420c01970,0x189604167a459e66,0xa4d204167b459e66,0x2046192a34811864,0x6197f34811865e0d,0x972581196618d1e9,0x11cb258119825811,0xd43619272907c438,0x2907e43619272907,0x19272907f4361927,0x1436192729080436,0x2908343619272908,0x19272908b4361927,0x643619272908d436,0xcd18616605242909,0x27314a343619272f,0x910e106192734619,0x127308d18649cac2,0x310d21049cc3346d,0x95333d8c53449cf6,0xbd27256185981490,0x4]) (lf 36 [0x9cc5290420c01970,0x90d1a51664459814,0x583859b4166b9814,0x484059b4166b9862,0xe166d059ae605273,0x9ae6189610608960,0x61061c9610166dc5,0x8961064495b46209,0x660961065c961065,0x1082c96106949610,0xf90d8649cc52d10e,0x1863b4d1863b4c52,0x3449cf6310bf4384,0x41973b4d18649cc5,0x384059b461927348,0x8c44349cf6314c14,0x27334c543811273d,0x204658f634619])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g14 : t6g14.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g15 : BankTree := (br [v25,v48,v93,v98,v295,v436,v516] (br [v25,v48,v92,v98,v122,v246,v489] (lf 35 [0x1927314420c01970,0x4619274381059e96,0x6107a49604167a5b,0x2906210d4a108109,0x19272907a436d127,0xdb449ca418844526,0x115498649ca41e90,0x907a436d12729062,0xca41884652619272,0x272906211d49b449,0x449ca418848526d1,0x90ce92907a1b50db,0x62125498649ca41e,0x72907a436d127290,0x49ca41884a526192,0x498649ca41e90db4,0xa436d12729062139,0x1885252619272907,0xb924290d1e64907a,0x4059ae49c95b4166,0x449cd1b449cbf348,0xa41e90e04167a5b,0x2910d8149c958149,0xe862171498649cc5,0x3a4a41]) (lf 36 [0xd87a1885c0c01970,0xa436d0ed290d1e93,0x314a443618ed2907,0xd06d1885d523d8ed,0x6253a4bf1e4d1e96,0x494e92fc7a34810f,0x8105a033a494e936,0x49096041680cf625,0x461895e64a495e6,0xa4bf258d2046d096,0x56d059ae490a4343,0x46d09610166b9272,0x8e9253a4c52fcd20,0xc59ae3b495b4166b,0x95b449c9610166c,0x3d8c53481059e96d,0xf634811b43b4d204,0x7a5b449cd2046d0])) (br [v25,v48,v93,v191,v237,v390,v436] (lf 36 [0xd1271885d0c01970,0x4347a5b44a4d2046,0x86d4381056047a5b,0xe9314a4347a5861e,0xa4f6314d2103b494,0xa43618ed2fc79437,0xc958616605242907,0x2fcd204618958149,0x813b4958616604e9,0x9586574958649c95,0x1059e961895865e0,0x63d8d204618ed348,0x59e961927348118,0x618d1e9619293481,0x415811e9257a597,0x910d863b4bf2590e,0x1973b4d18649cc52,0x84059b4619273484,0xc5343d8ed310bf43,0x1863b4]) (lf 36 [0x18ed2fc5d0c01970,0x41885e5284059b46,0x2586218549b449ca,0x195d2907a433a4a4,0x2523d8ed30c96436,0x1bd0ce92fc961b46,0xd8bf1e50db449ca4,0xa43811783d8d1783,0x2fca234799242587,0xf6290d2043d894e9,0x596f1656524255dc,0xf8d159490b434770,0x9763a4bf34574f62,0x578165d8f6255e05,0x895594a495594909,0x334d1865e095784f,0xd1783d8d93456524,0x4811782580d763a4,0xa045e096035d8f63,0x11434811e3258785,0x2045e])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g15 : t6g15.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g16 : BankTree := (br [v25,v48,v98,v164,v237,v292,v476] (br [v25,v48,v98,v150,v164,v292,v478] (lf 35 [0x65241e8620c01970,0x749603167a459e65,0x949cd1e65d895e65,0xd2045e13e347995,0x43811b425811865e,0xa4f6253a4a425889,0x62290d5d3d8ad347,0xcd2043d894e92fc9,0x272909343574f62a,0x349cf62fc94436d1,0x8964349cf6290954,0x243a4a4343a4bf28,0xff2549859243d895,0x910c2549d012549c,0x64e1242549114254,0x4595f16564593e1,0x59b4166b85986166,0x770]) (lf 36 [0x90a4258620c01970,0x9c95eb1679859de4,0x4059d71671059ae4,0x72d0d1273d8ab348,0xcd0f63b4be346d12,0x4a4592716490e92f,0x450957816490f625,0x16618593e49c9527,0xf625490e9334d1b4,0xd8d9346d12725490,0x316799243a4d1273,0xf634799243b4d20,0x799242480c59e649,0x4381059e96d12734,0x90a2436d1272909e,0xdb43b4bf346d1272,0x3a4d159490c52910,0x77124])) (br [v25,v48,v98,v191,v297,v349,v436] (lf 35 [0x90ed290620c01970,0x434771243d8d1dc4,0x5dc166d059ae5652,0x976256d059ae5749,0x55dc6b895b4166b,0x6d059ae565273477,0x58c9610166b95d25,0xae5e095b45c095b4,0xb45e49610166d059,0x59dd6d095dc6b895,0xa8d1b45e1293478c,0x1b45e155346d1784,0x811b4256d1965e0d,0xbf43574f6314be43,0x45e0ed345e0f6314,0x527346d1783d8d1b,0x1b45e095b457]) (lf 36 [0x75292fc620c01970,0xe045e0f63150db45,0x3d90e046d1783b50,0xd15d49d0e046d178,0x96d1783481059e96,0xa046d1783381059e,0x43574f62908a1994,0xe86d5249cf629096,0x95d2fcd1865e0a41,0x3461927290964361,0x18ed2fcd0f63b4aa,0x4433d8ed29098436,0x314bf435e0f6314a,0x9ca41e86f52574f6,0x95d290891e949864,0x436195d2fc8a4361,0x9096436192729093,0x4436052725605242,0x5652434619782fca,0x166055d256185981,0x3461859815d89586,0x5d25618598156527,0x6196125605])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g16 : t6g16.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g17 : BankTree := (br [v25,v64,v98,v122,v164,v318,v376] (br [v25,v48,v164,v295,v376,v390,v528] (lf 35 [0xe1272907a0c01970,0x65e1293461859815,0x53234619784a8d18,0x3461978554d18657,0x981665c599661978,0x19783b4bf4381059,0xd49cd1865e0f6346,0x5293461978256195,0x2561978574d18657,0xed43619782465d86,0x65e0f643811865e0,0x7a58657527438118,0x167a5865e0d20416,0x9652811865e0ce04,0x43b4d181490e9290,0x9181490f6346052,0x783d8c5291498149,0xe095865752734659,0x9b46195d49d0d865,0x1b461978348405]) (lf 36 [0x197849ca40c01970,0xca4188420c986106,0x8649ca41e90db449,0x449ca4188420cd85,0x1858649ca41e90db,0xdb449ca4188420d,0x20d5858649ca41e9,0x1e90db449ca41884,0x88420d9858649ca4,0x7a1b50db449ca41,0x8649ca41e90ce929,0x13d8ed290961b549,0x3a4a422862108376,0xa41e90db449ca434,0x62908a189498649c,0x49cf62909643574f,0xd127290621083961,0xf61619272907a436,0x523a4cd1e8621083,0xd894e92907a1884c,0x2526d0ed290d1e93,0x334d15d4f8a41e86,0xf8ed2909643574f6,0x210184f63b4cd344,0x204d1022907a1884,0x67437a4f6253a4a4,0x27a4f6253a4a41e8,0x894e92907a1884a5,0xcd1e86217549e93d,0x3a4])) (br [v25,v66,v98,v121,v295,v318,v516] (lf 36 [0xf8a41e8621001970,0x6435e0f6334d1784,0x3d8cd344f9272909,0x48f63b4a42650d27,0x1613d8ed2909619d,0x436d127290731884,0x49a5164f9272907a,0x443619272907a1cd,0x2907a5249cf6314a,0x884b10985a561927,0xca41e90db449ca41,0x273d8c52910d8649,0x36d1272907317d49,0x86152695272907a4,0x7a1cd0ce93347a18,0x90d1e93d894e9290,0x4ed2907a436d0ed2,0x334d13e3b4c33469,0x48f63b4e134618ed,0x3436d1272906e189,0x490a434799241e87,0x166b927256d059ae,0x27346d1272fcd210,0x90794381059e96d1,0x13e49cbf344f9272]) (lf 36 [0xf9271e4621081970,0xe9334891e90e044,0x490a4344f92728cd,0x69459a3164f85938,0x4f925258645a1716,0x164dd27254f92625,0x4f0593b164e85938,0x45940164f8593d16,0x9441650c59421650,0xa165a4594c1651c5,0x575859a51668c599,0x41654d3e254f9332,0x7294d1ca16600595,0x4f92])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g17 : t6g17.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g18 : BankTree := (br [v25,v66,v98,v122,v295,v421,v516] (br [v25,v66,v98,v122,v205,v292,v430] (lf 35 [0x9ca61e8621081970,0x8344f92729cd13e4,0x4f9272a4d13e49ca,0x272acd13e49caa34,0xc0d13e49caf344f9,0x938490b4344f9272,0x1a5164e127254f85,0x490bf344f8ed2f8d,0x164e127254f85938,0x27300d1784f895a5,0x28d13e49cc1344f9,0x1273d8cc344f9273,0x490f625490e9334d,0x4109527408952516,0x2445095244309527,0x59164f8593849095,0x61859811657c59]) (lf 36 [0x90cd1e8621081970,0xac59e6166d059ae4,0xe127258645a17167,0xd1d716694594e164,0xe49cd9344f927354,0xed3485d243a4d13,0x3485d243d8d21749,0x3167a459e64e124,0xe9167993e2585c5a,0x171585de62580c59,0x59e9167993849cd2,0x59e64f8961716810,0x51681059fc167dc,0xe9694961e168605a,0x1])) (br [v25,v66,v98,v164,v292,v312,v436] (lf 35 [0x95271e8621081970,0xa348113e4a4d2046,0x811784f8d2044f92,0x43811cb258119625,0x907d434f9272907c,0x9272907e434f9272,0x434f9272907f434f,0x9081434f92729080,0xd273d8cd344f9272,0x2250d3e49ca420d0,0xd0ed334d13e3b4ad,0x346d1273348a436,0x49ca422d0cf63b4d,0xd3e49ca42350d3e,0x42590db449ca4239,0xcbf344f85938490a,0x25490e9334d13e49,0xf927314a343490f6,0x5344f9272b0a4434,0x127254f85938490c,0x6b924334d1a5164e,0x6b938490d1b416]) (lf 36 [0xe124290621081970,0x46d059ae4f895b44,0xe256d059ae4e1273,0x32584059b9166b93,0xe10166d1a5256d14,0x2f90d3e49cc52d10,0x9cc52fd0d3e3b4c5,0x5436d13e49cd13e4,0x3a4cd3449cf6330c,0x3e49c95243d89524,0xe04167a53e49cd1,0x43b4d1ae490e9335,0x91ae490f6346b92,0xe96d13e49d0dae49,0x9ca41e8635281059,0x9272907a191493e4,0x3e49ca41e865524f,0x34f9272907a19949,0x867523d8ed3348a4,0xf6334d13e49ca41e,0xe49ca41e8685249c,0x6d127290731a9493])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g18 : t6g18.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g19 : BankTree := (br [v25,v66,v122,v164,v295,v318,v385] (br [v25,v66,v115,v164,v197,v233,v292] (lf 35 [0x9ca41e86a1081970,0x93e49cc52910da54,0x253a4bf1e8731b54,0xd1b449ca434810f6,0x72907a436d0ed2fc,0x4d1a53b4bf346952,0xf63b4cf346192733,0x910cf63b4cd2010c,0x4c52fd0d3e49cc52,0x273d8cd3150d3e3b,0x2619272907a1b949,0x5493e49ca41e8705,0x7a436d127290731c,0x41e8725269527290,0x28c7a1cd49273d8a,0x95803d8a43449cf6,0xf127256185981490,0xd210166445981165,0x63b4be34619272d0,0x8f634619272fcd0f,0x167a58649cd20465,0xd273d8c528d0e04,0x1273d8ac291]) (lf 36 [0xa4c5290731081970,0x5490f62549c59243,0x6164f9272549d142,0x484059b416694598,0x1273d8d21049ced3,0x61895b4609273484,0x256d1962584059b4,0xc52d10e1015841b4,0x63b4c52f90d273d8,0x50d273d8c52fd0cf,0x273d8d1273d8cd31,0x908e1e94a04167a5,0x927308a443619272,0x334d1a549cc5344f,0x38490d1861660524,0x59814f8958616605,0x95862568d8125618,0x61859814e127346])) (br [v25,v66,v164,v295,v318,v390,v528] (lf 36 [0xf9272907a1081970,0x5619412562859814,0x625695822568d812,0x5912569587256958,0x6959725695962569,0x25695a0256959825,0x95973b4bf43841a5,0x561895864f927346,0x4d181490e93350da,0x81490f634605243b,0x193e49d0d8149091,0x9695863481059e96,0xcc530ca45281059e,0xa549ced3150d3e49,0xf92734695273d8d1,0x9459961661859824,0xb50da51569586256,0x5273d90e10695273,0xb46193e49d0e1069,0x1]) (lf 36 [0x193e49ca41081970,0x166d1a5618d2106,0x86210d8610694921,0x62111853e49ca41e,0x2115853e49ca41e8,0x121853e49ca41e86,0xb5493e49ca41e862,0x849613d8ed3347a1,0x4a614f9272907a18,0xd344f9272907a188,0x1e86213585273d8c,0x907a1b549273d8a4,0x7a1884e613d8ed2,0x7318852614f92729,0x42907a436d127290,0xccd344e127254e12,0x272907a1cd493e49,0x149cf6314a443619,0x3a4a41e8731885c6,0xb43b4a4347a4f625,0x94593e3b4a41e90d,0xa1cd48f63b4cd346,0x314a443618ed2907,0x18ed2907a523d8ed,0x47a1b46217585a56,0xe92fc7a1cd0ce933,0xd127290d2043d894,0xf1e50db43b4bf346,0x13e3b4b])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g19 : t6g19.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g20 : BankTree := (br [v25,v98,v115,v122,v246,v376,v516] (br [v25,v93,v98,v164,v295,v318,v436] (lf 35 [0x90a41e8621741970,0x64e127254f859384,0xe49cb434694593d1,0xe9253a4cd2fcd13,0x459383b4953e164e,0x8953e49c95a5164f,0x3d8cb345e0595d4f,0xe9253a4d9334d127,0xf6254a4592716490,0x9527450960416490,0xd1b416618593e49c,0x44f8ed344f8ed364,0x927348113e3d8d20,0x4f9293481059e94f,0xd3e3b4bf2590de9,0x7334d13e49cc5291,0x6d12]) (lf 36 [0xf927290621741970,0x13e3b4c52fd0db44,0x4f8ed346d0ed334d,0x49273d8cd3150db4,0x6253a4a41e8731b5,0x90db43b4a4347a4f,0xed334d1a53b4a41e,0x34f8ed314a443618,0x872523d8ed334c54,0xed2fcd1273d8a41e,0x649ca41e873523d8,0x4a443618ed2fcd18,0xed314bf4349cf631,0x649ccd2907a523d8,0x92734695973b4d18,0x2fd0da561895864f,0x193e3b4d1863b4cd,0xa188616169586256,0x33496435753e2907,0xd8a41e873523d8ed,0x4f63b4a42590d5d3,0x784f8a41e86d1898,0x3496435753e2fcd1,0xca41e86f5249cf63,0xf62907a1cd493e49,0xd8bf3456524255dc,0x1783])) (br [v25,v98,v122,v164,v297,v318,v376] (lf 35 [0xe0f61e8731881970,0xd273d8a42550e045,0x3d895243a4a42590,0xf62fcd1b449c9524,0x56d15d49ca44349c,0x8a42247a526d1782,0x5d4f8bf2290d5d4f,0x590d3e49ca424d0d,0x13849c9538490a42,0x490f625490e9334d,0xf6334a2434f92725,0x45e13e2fca44349c,0x538490d159490cd3,0x53e255d8595d1656,0xd27345d8595d1656,0x57459594e095784d,0x4f895784f4957816,0x5749578165945959,0x1a55e095a5]) (lf 36 [0xf9292907a1881970,0xe345e13e4a8d1784,0x89578554955d54d3,0x5e0957855c957855,0x3e49cb4438105996,0xf8ed2fd0d7816575,0x7345e13e3d8d1784,0x929345e0595d4f92,0x155e15d4f8d15d4f,0x5959490e93350d78,0xd8d159490ed345d8,0x9490917616565243,0xd78165753e49cd15,0x3d90e045e13e3b50,0x753e49d0e045e13e,0x67a5782581059e95,0x952811784f8ce041,0x22948f63b4cd2588,0x588f5249cf633496,0x49624949273d8cd2,0x3d8ed33])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g20 : t6g20.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g21 : BankTree := (br [v30,v39,v66,v98,v122,v205,v233] (br [v26,v39,v48,v98,v150,v164,v233] (lf 35 [0xa4cd290961881970,0x43a4d1243d895243,0x8d138490ed344e12,0x434e124244e1243d,0x90f625490ed3a4cd,0x4490f63b4d124154,0x4524a52725490f62,0x5e0595d4f927314a,0x78256d15d4f92743,0x62907a1cc6d616d1,0x90d5d3d8bf345e0f,0xed2fcd1273d8a425,0x62907a1cc6f613d8,0x3d8a41e8726149cf,0x90961e873615e127,0x9783d8a443619272,0x5e09586575273465,0x9cf6314a42594986,0x95d49cf6314a4524,0x4f9272907a615e05,0x5d3461978256195d,0x695865e0d1a5619,0x6d0621083009c1a7,0x7a5861e8d1e9]) (lf 36 [0x90961883009c1a70,0x986574a41e90ce92,0x523a4cd1e8621094,0x590d5d4f8a41e862,0x2706dc0f63b4cd2,0x7a347a5b4188420c,0x9290961890de9618,0x94986574a41e90ce,0x62523a4cd1e86210,0xd2590d5d4f8a41e8,0x188420c184f63b4c,0x9ca41e90db449ca4,0xca41e86210985864,0x420c027071c13e49,0x96187a347a5b4188,0x90ce9290961890de,0x621094986574a41e,0x41e862523a4cd1e8,0x3b4cd2590d5d4f8a,0x88420c027075c0f6,0xde96187a347a5b41,0x1e90ce9290961890,0xe8621094986574a4,0x8a41e862523a4cd1,0xf63b4cd2590d5d4f,0x449ca4188420c184,0x9858649ca41e90db,0xc13e49ca41e86210,0x5b4188420c027079,0x1890de96187a347a,0x74a41e90ce929096,0x1865])) (br [v33,v48,v109,v150,v164,v237,v246] (lf 36 [0x347a1884209c1e70,0x53e2907a18948e93,0x613d8ed334964357,0x36d1272906210830,0x84261619272907a4,0x1f704f9272907a18,0x1e96d0621083009c,0x25862437a5861e8d,0x195d2907a433a4a4,0x8e93347a18842526,0x435753e2907a1894,0x830613d8ed33496,0x7a436d127290621,0x7a18842616192729,0x9c20704f927290,0x1e8d1e96d0621083,0xa4a425862437a586,0x2526195d2907a433,0x18948e93347a1884,0x3496435753e2907a,0x6210830613d8ed3,0x272907a436d12729,0x72907a1884261619,0x1083009c21704f92,0xa5861e8d1e96d062,0xa433a4a425862437,0x18842526195d2907,0x907a18948e93347a,0x8ed33496435753e2,0x272906210830613d,0x33a4a41e86d436d1,0x619272907a4]) (lf 36 [0xb4a42586d0c02170,0xca41e86210984f63,0xed3347a1b5493e49,0x21083009c22703d8,0x7a5861e8d1e96d06,0x7a433a4a42586243,0xa18842526195d290,0x2907a18948e93347,0xd8ed33496435753e,0x1272906210830613,0x433a4a41e86d436d,0x586d52619272907a,0x86210984f63b4a42,0x7a1b5493e49ca41e,0x9c23703d8ed334,0x1e8d1e96d0621083,0xa4a425862437a586,0x2526195d2907a433,0x18948e93347a1884,0x3496435753e2907a,0x86210830613d8ed3,0xb449ca4343a4a422,0x75498649ca41e90d,0x4f6253a4a41e8621,0x1e90db43b4a4347a,0x907a18949863b4a4,0x4f62908a435e0f62,0x4349cf6290964357,0x8842613d8ed290a2,0x48a434f9272907a1,0x3d8ed33])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g21 : t6g21.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g22 : BankTree := (br [v39,v44,v48,v66,v164,v237,v528] (br [v37,v66,v98,v122,v191,v237,v318] (lf 35 [0xb4a41e8621742370,0x4703d8ed334d13e3,0xe96d0621083009c2,0x5862437a5861e8d1,0x95d2907a433a4a42,0xe93347a188425261,0x35753e2907a18948,0x830613d8ed334964,0xa4343a4a42286210,0x649ca41e90db449c,0x574f62908a189498,0x426149cf62909643,0xa434f9272907a188,0x9c25703d8ed3348,0xe8d1e96d06210830,0x4a425862437a5861,0x526195d2907a433a,0x8948e93347a18842,0x496435753e2907a1,0x6210830613d8ed33,0x4810f6253a4bf1e8,0xed2fcd1b449ca43,0x34619272907a436d,0xfc7a18949863b4bf,0x8ed2fc9643574f62,0xa41e86210840613d,0x5862527a4f6253a4,0x86210984f63b4a42,0x13e49ca41e]) (lf 36 [0xb4bf1e8621082570,0x93449cf6334d13e3,0xc027099c0f63b4d,0x187a347a5b418842,0xce9290961890de96,0x1094986574a41e90,0xe862523a4cd1e862,0x4cd2590d5d4f8a41,0xa4188420c184f63b,0x649ca41e90db449c,0x2907a18842101858,0x9618949e93d894e9,0xa18842613d8ed290,0x3d8cd344f9272907,0x88520c02a09dc127,0x8b41e862527a5b41,0x143b4cd2590d5d4f,0x9314b4108300ad85,0x8d1e96d0621490ce,0xe9314a4347a5861e,0xa4f6314d2103b494,0x443450ed378a4437,0x2d04252574f6314b,0xb4cd3150d3e3b4c5,0x53e2d07a18949143,0x52450ed334964357,0xb185143b4cd1e871,0x8d1e96d062108300,0xe9314a4347a5861e])) (br [v39,v48,v56,v98,v150,v164,v233] (lf 36 [0xb4a4108300b02770,0x2437a4f6314d2103,0x2907a433a4a42586,0x18ed29096436195d,0x252574f6314a4436,0x2910ce93347a1884,0xb4cd3150d3e3b4c5,0x53e2907a18948f63,0x613d8ed334964357,0x27a5b4188520c02e,0x8d1e96d0621083c5,0xa425862437a5861e,0x26195d2907a433a4,0x148e93547a188425,0x52523a4b41e86213,0x216d48e93347a188,0x7a4f6253a4a41e86,0x7a18949b43b4a434,0xd3d8d5345753e2d0,0x4d14e3b4a42590d5,0x621082f61450ed33,0xa18852523a4b41e8,0xd1e93d894e92907,0x7a1885d526d0ed29,0x62d07a18948e92d0,0x4a42590d7816574f,0x62108380c185143b,0x7a5861e8d1e96d0]) (lf 36 [0x9096188380c02770,0x986574a41e90ce92,0x347a5b4188420e54,0x90961890de96187a,0x986574a41e90ce92,0x16799ae188420f14,0x2581059e66d095e9,0x59e66047a34841e9,0xd2041679986257a4,0x9618c5346b981290,0x1e9257a5b4618d1e,0x437a5b4188524384,0x187a347a5b41885d,0x1e65647a1890de96,0x3a4bf253a4a4258d,0x25798e9253a4cd25,0xa4347a5b425798f6,0x37a5b4574d1dc3a4,0x58616605592907a4,0xcd1865e095815749,0x6195d2f])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g22 : t6g22.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g23 : BankTree := (br [v39,v48,v66,v98,v122,v213,v233] (br [v39,v48,v66,v98,v106,v489,v528] (lf 35 [0x195d1e83c0c02770,0x5813a4a42590de96,0x10d8657495813b49,0x86574d186574c529,0x88521014a10166d1,0x7a18841527a5b41,0x143b4c52910ce92d,0x948f63b4c52d10d,0x87a347a5b41884e1,0xe66b8621490de961,0x416799b4257a459,0x99811e8d2107a496,0x1059e661895e9167,0x6314d1ae604a4348,0x495e96d186347a58,0xe96d06216d0e107a,0x8860437a5861e8d1,0xde96187a347a5b41,0x1a8d1e96d0681890,0xe66d095e916799ae,0x81059]) (lf 36 [0xa46a188420c02770,0x7347a5b41d4d2107,0x3a4bb1e0d1e96d07,0xa41e8d0e92d07934,0x2016470591816414,0xb12541458e92c095,0xa4b3253a4b2253a4,0xfc58fc163a4b4253,0x592d164145902163,0xb5256a8597a164d0,0xa4b7253a4b6253a4,0x53a4b9253a4b8253,0xd253a4bc253a4ba2,0x4c625414bf253a4b,0x3a4d225414cd253a,0x3a4d325])) (br [v39,v48,v66,v98,v131,v233,v489] (lf 36 [0x547a188420c02770,0x67ec59f93a494e93,0x641495f93d8961c1,0x581059f9167a459e,0x67e859e916799112,0x545095e944896041,0x5e947895e946895e,0x495fb49095e94889,0x6b895e964095fb60,0xb41ecd1e970895fb,0xf8d0e92d07d343a4,0xe92d080343a4b41,0x6d082343a4b4204d,0x5163a4a420cd1e9,0x94e92d094e92c095,0xa494e933494e92fc,0x1e63]) (lf 36 [0xa483188420c02770,0x67a459e63d895e93,0x57a5112581059fa1,0x2257a5b4257a5862,0x894e929084347a5c,0x253a4a4214d1e93d,0x94e928c86347a4f6,0xa895e53d895aa290,0x66b895e96b095e96,0x416799b4257a459e,0x4a421cd2107a4960,0x29088347a4f6253a,0xb422cd1e93d894e9,0x44d0e92d08d343a4,0x50529096347a5b42,0x3a4a4270d0e92c09,0xc928cd1e96d09e34,0x710ed253a4])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g23 : t6g23.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g24 : BankTree := (br [v39,v48,v66,v98,v197,v213,v233] (br [v39,v48,v66,v98,v176,v263,v436] (lf 35 [0xb4a3188420c02770,0x825414c5290d2143,0x5c2166f4e9253a4c,0x9c31670859bd3b49,0x52584c59c8167185,0x7256f459b4166b90,0x60e166b90c257090,0x859bd49c95b44709,0x6b98f256b94b2570,0x25711ab25711aa25,0xac347a5c2257edae,0x4450ed2b8d0e92d0,0x9ae3a494e9314b03,0x9b4166b8ed256d05,0x210167085]) (lf 36 [0x1cb0188420c02770,0x96d095b449c95b44,0x1b43b4b1347e859e,0x314b4343a4c52c8d,0x2583859ae3a494e9,0x166c459b0166b8ed,0xae43495ae430960e,0x95ae49c95ae49095,0x495ae4e495ae4e0,0x46a895ae60895ae6,0x9e66b895b46ac95b,0x4257f059fb167a45,0x2107a4960416799b,0x3b4b9346d0ed2dcd,0xbc347a5b42ecd1b4,0x5708ed2fcd1b43b4,0x6b90c2])) (br [v39,v48,v66,v98,v426,v452,v489] (lf 35 [0x54c5188420c02770,0x944495fb3a494e93,0x5b431cd1e545095e,0x324d1e93d8c8347a,0xe9257a5b425794f6,0x54d1ae430cd34841,0x4256b8ed256b8e93,0x4d1e96d0e3347a5b,0xfb6b8ed347edae3a,0xedae3d8d1e970895,0x66b90c347a5c2257,0x66d095fb167a459e,0x5e96d111347a459e,0x799ae450d1e97089,0x81059e66d095e916,0xe96d14e34841e925,0xd191347a5b45c4d1,0x2107a495e96]) (lf 36 [0x11aa188420c02770,0x916799c16b8d1e97,0xf347ec55fb79895e,0x7a5bb6d0d1e9711a,0x16799c4257a5c225,0x257a5d92581059e9,0xe9257ede6257a5e2,0xb6348505a00167f5,0x10d1e970891e9711,0xe257a5d7257a5cc7,0x1e934841e9257a5d,0xe92d07a18d0e1484,0x990ce92d07a1910c,0x7a19d0ce92d07a1,0xe92907a1a10ce92d,0xb4253a4b02541458,0xa4cd253a4bf253a4,0x1e916798e9253])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g24 : t6g24.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g25 : BankTree := (br [v39,v48,v66,v107,v122,v246,v489] (br [v39,v48,v66,v106,v122,v385,v486] (lf 35 [0xd87a1a0420c02770,0x1059fa167a459e63,0x57a586257a511258,0x3347a5b4257a5902,0x8d1e93d894e92908,0xe9314a4343a4a425,0x59ae3a494e932094,0x59b4166b8ed256d0,0x72584c5a1016708,0xa5b4256d127256d1,0xd2fcd1b43b4b0347,0xd1e93d8c5346d0e,0xe96d0ed347a4f632,0xa5b4247a5b43d8d1,0x6253a4a41e869437,0x90db43b4a4347a4f,0xb41ccd1e96d06d1a,0x7a5]) (lf 36 [0x47a1a8420c02770,0x679986257a459e66,0x528cd2107a496041,0x4a434840ed253a4c,0x8405a0e3a494e931,0x49c961016838ed25,0xae60895ae6049610,0xa4c52d0d2107a495,0x3b494e9314bf343,0x8e9253a4cd314d21,0x859e53d895e91679,0x95e961896041679,0x3b4d2107a495e96d,0xd2107a4f634841e9,0x96d186347a5b4608,0x1e96d0d2107a495e,0x1e86b43841e92484,0x3a4a4])) (br [v39,v48,v66,v122,v164,v331,v385] (lf 36 [0xd87a1ac420c02770,0xc436d0ed290d1e93,0x7a4f6253a4a41e86,0xb41b50db43b4a434,0x92d07a1c10ce9314,0x50ce9314b41cd0ce,0x7a1dd0de96187a1d,0x53a4c5290d1e9618,0xde93d8c534840ed2,0x1e90de9618861e10,0xa58620cd1e961882,0x57a459e660486347,0x6244d20416799862,0xd1e96189e347a58,0x3b4959016630e929,0x654599316640598c,0x6305986166050525,0x256050c256410725,0x9016631272561918,0x1]) (lf 36 [0x2ca41e8420c02770,0x15bc959057495815,0x257ec59c1604958,0x859813a4b0347a59,0x598616604ed2561,0x6192725619072564,0x167a586256195d25,0xb434618ed2c4d1fa,0xb495813a494e9308,0x3095841660c59813,0x1490958143495814,0x5814e0958149c958,0x4958156495814e49,0x5ec95865e8958157,0x166bc59ae6049586,0x7a459e6])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g25 : t6g25.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g26 : BankTree := (br [v39,v48,v66,v131,v390,v489] (br [v39,v48,v66,v122,v369,v390,v489] (lf 35 [0x4b41e8420c02770,0x679986257f059fb6,0x63b4b73487c5a041,0x8bb34618ed2e4d18,0x34618ed2f0d1e961,0xd18143095903b4bf,0x9618c9347a58631c,0x4d5346050c334d1e,0x61895813b495813a,0xe9347a58638cd1e9,0x57ed813b4d1fb604,0x5fb604f6347a5902,0x79981430d1e96409,0x79986257ec59e916,0x257a586444d1e916,0x59e660514347a590,0xd2041679986257a4,0x7a586538]) (lf 36 [0x19711e8420c02770,0x1347a5865f4d1e96,0xde6257a459e663d8,0x7a591608d1fb157e,0xe664495e96418634,0xe96989604167a459,0x95e971095e96a495,0x4459fd7a495fb798,0x47a59161cd214168,0x5e965d91347a5902,0xd0e107a495e96949,0x2561859813a4a420,0x25640598616604ed,0x5d25619272561907,0xb4b0347a58625619,0xd34618ed2fcd1863,0x7a5863d8d1e9618e])) (br [v39,v48,v66,v164,v197,v237,v400] (lf 36 [0xa58620c420c02760,0x543618ed29084437,0x2288643618ed2908,0xd1e96188f347a586,0x63b4a3347a586258,0x8ed253a4c2290d18,0x895af166b9812582,0x347a4f6308d1ab61,0xa5af618d1e9618c5,0x3841e9257a5b4257,0x8843618ed290874,0xed2909643618ed29,0xb4b0346050c25640,0xc437a5862d0d1863,0x314a343618ed2909,0xd1863b4c934644ed,0x38419125851863b4,0x4c2346b9812d0a44,0x34450ed310d1c43b,0x598f3a494e931cc5,0x18f164c4ed25644]) (lf 36 [0xb4c5290420c02770,0x3095a91664459903,0x54b9142560859814,0x2103b4c734645272,0x4d19016618ed320d,0x3484191258398f3a,0x8f2584c59c2618ed,0x59c2166d19025839,0x9610644961316840,0x30d21184096106a4,0x583859b4166b9814,0x1ae60514346b9862,0x6455d348419149cd,0xae256b98f604d210,0xb10e107a59134705,0xed30cd1863b4b42,0x43450ed308ad4345,0x618ed314b0])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g26 : t6g26.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g27 : BankTree := (br [v39,v48,v78,v98,v122,v246,v506] (br [v39,v48,v66,v197,v205,v237,v401] (lf 35 [0x18ed2c0420c02770,0xd314b24384059b46,0x6d0ed308b443618e,0x103b494e9314c334,0x1cc5343d8ed310d2,0x660859813a494e93,0x6604592f3b495861,0x54b8f62569459911,0x6256195d25619272,0x859ae604e9347a58,0x83859ae604ed3483,0xae60491ae604f634,0x41e9257a5b4618d1,0xf433d8ed308bb438,0x3b4c534450ed310b,0xc143841913b4d191,0xd318c543450ed314,0x4d1e93d8c7343d8e,0x7a58632]) (lf 36 [0xb4cd314420c02770,0xd34618ed354d1913,0x7a5913d8d1e9644e,0xe961895e96091434,0x44ed437a591618d1,0x1e9644f643841e96,0x257a5b4619144384,0xa5b46458643841e9,0x9711b434841e9257,0x59133852107a4d1e,0xb41e86210d4a107a,0x92d07a18844523a4,0x3a4b41e86211548e,0x48e92d07a1884652,0x8523a4b41e86211d,0x12548e92d07a1884,0x884a523a4b41e862,0x85213148e92d07a1,0xe96187a347a5b418,0x63a4a41e86213949,0x92d094e92c095051,0x4e933494e92fc94e,0x8f6257a459e63a49,0x1e91679])) (br [v39,v48,v78,v122,v164,v366,v390] (lf 36 [0xd87a1884e0c02770,0x57a5112581059fa3,0x3347a5b4257a5862,0x8d1e93d894e92908,0xe92909c343a4a425,0xb8e9253a4c5290d0,0xd059ae3b495b4166,0xd1072584059c2166,0x47a5b4256d127256,0xed2fcd1b43b4b03,0x3b4d1e93d8c5346d,0x91e96d0f6347a5b4,0x92907a1a10de96d0,0xed290d1e93d894e,0x16604e92907a436d,0x1661859813b49586,0x8649c958641c9590,0x18657495]) (lf 36 [0xb8a41e84e0c02770,0xd2c0d1e961895865,0x4d1863b4bf34618e,0xe9618f6347a5863b,0xb4a420d0de961891,0xd863b4a42590d863,0x2910d863b4a42710,0xd1863b4d1863b4c5,0x41e86213d4a10166,0x4f6253a4bf253a4a,0x6d0ed290d204167a,0xa41e90db43b4bf34,0x2618ed2fcd1863b4,0x894e92907a188505,0x526d0ed290d1e93d,0xd894e92907a18851,0x4436d0ed290d1e93,0x16c52523d8ed314a,0xd0621750de96d062,0xe437a5861e8d1e96,0x1885f437a5b41885,0xa5b41a862437a5b4,0x41c4d1e96d06d347,0x7a5b])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g27 : t6g27.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g28 : BankTree := (br [v39,v48,v82,v98,v122,v345,v486] (br [v39,v48,v82,v98,v122,v233,v486] (lf 35 [0xd073188520c02770,0x8347a5b41d4d1e96,0x4d1e96d094e92b47,0x253a4bf253a4a41e,0xa31e8d204167a4f6,0x58fc163a4a4253a4,0x2d164145902163fc,0x256a8597a164d059,0xa7253a4a6253a4a5,0xa4a9253a4a8253a4,0x53a4ab253a4aa253,0x4253a4b0253a4af2,0x4c0253a4bf253a4b,0x3a4ca253a4c1253a,0x253a4d5253a4cd25,0x3a4d9]) (lf 36 [0xa47a188520c02770,0xf059fb167a459e63,0x5a17168105a03167,0xa4f3257a4f225860,0x57a4f5257a4f4257,0x679c59e616794f62,0xb859ea167a459e81,0x59fa167e059f0167,0x161681c5a041680c,0x95e93e095e93dc96,0x1095e940495e93f8,0x649095e944495e94,0x5e94bc95e64a495e,0x1e94d89])) (br [v39,v48,v82,v98,v141,v246,v489] (lf 35 [0x647a188520c02770,0x95e895e657c95e65,0x9e660495e95f095e,0x6041679986257a45,0x895e96b095e96a89,0x799b4257a459e66b,0x1ecd2107a4960416,0x94e92907c343a4a4,0x53a4a41f4d1e93d8,0x4e92907e347a4f62,0x3a4a41fcd1e93d89,0xe929080347a4f625,0xa4a4204d1e93d894,0x929083347a4f6253,0x5b4218d1e93d894e,0x22cd1e96d08a347a,0x8d347a4f6253a4a4,0xe9290]) (lf 36 [0xd88d188520c02770,0x6347a5b423cd1e93,0x494e92fc94e92909,0x3d895e63a494e933,0xb4278d1e96d095e6,0xb494e9314a3347a5,0x92b0a43484059b43,0x4e937894e931494e,0x9dc166d059ae3a49,0xa258405a0e167785,0xec256d0eb256d0e,0x459b0166b8ed256d,0x9b4166cc59b2166c,0x2166e859b8166d45,0x1d41673c59c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g28 : t6g28.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g29 : BankTree := (br [v39,v48,v82,v98,v233,v430,v486] (br [v39,v48,v82,v98,v171,v237,v436] (lf 35 [0xb4a4188520c02770,0xbc96101683859f33,0x43c495b43c095b43,0x5b43fc95b43f495b,0xc95b440c95b44009,0x43495ae43095b441,0x256d059ae49095ae,0xb44b89610166b927,0x95ae4e095b44d495,0x495b45ec95ae4e4,0x46a895ae60895ae6,0x9e66b895b46ac95b,0x60416799b4257a45,0x6d0ed294d2107a49,0xed29cd1b43b4a634,0x1b43b4aa346d0]) (lf 36 [0xb4ab188520c02770,0xd347a4f62b0d1b43,0x3d8ed2b8d1e96d0a,0xed2c0d1b43b4af34,0xa494e9314b4346d0,0x96d095ae3b495ae3,0x8e9253a4c52fcd1e,0xc59ae3b495b4166b,0x95b449c9610166c,0x3b4c13481059e96d,0xc5347a5b430cd1b4,0xa459e63a494e9334,0x1059e616794f6257,0x57a5b4257a586258,0x1b43b4ca34841e92,0x6b8ed256b8e9334d,0xe96d0da347a5b425,0x7a5b438cd1])) (br [v39,v48,v82,v98,v436,v471,v489] (lf 36 [0xb8e9188520c02770,0x6799b4257a459e66,0x916799ae3b4d1e91,0x92581059e66d095e,0x459e66b8f634841e,0x4960416799b4257a,0x347a5b43e4d2107a,0xa5b4450d1e96d10d,0x481059e96d127347,0x5b44e4d1e96d1293,0x574d1e96d13e347a,0xd1e96d15f347a5b4,0x96d171347a5b45c0,0x186347a5b4608d1e,0x6a8d2107a495e96d,0xe915799ae247a5b4,0xd9b4347a5b46bcd1,0x973095e971095e96,0x1e]) (lf 36 [0x5db4188520c02770,0x978895e977895e97,0xc167ade92579855e,0x67d459f4167c859e,0x405a091681059fc1,0x56221687c5a18168,0xe86343841e924810,0x4347a4f6253a4a41,0x2907a1910db43b4a,0xed290d1e93d894e9,0x53a4a41e866436d0,0xdb43b4a4347a4f62,0x3d894e92907a19d0,0x68436d0ed290d1e9,0x47a4f6253a4a41e8,0x4a41a90db43b4a43,0x437a4f6314d0e931,0x7a5861e86d])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g29 : t6g29.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g30 : BankTree := (br [v39,v48,v82,v164,v195,v237,v528] (br [v39,v48,v82,v122,v164,v390,v543] (lf 35 [0x14a41b4520c02770,0x6314d2103b494e93,0x3a4a41e870437a4f,0xb43b4a4347a4f625,0xcd0de96187a1c50d,0x4c5290d1e96187a1,0x3d8c534840ed253a,0xd1e9618961e90de9,0x5604e9253a4c2290,0x5610598316604ed2,0x4256050d256050c2,0x92d2560527256052,0x60538256192e2561,0x1660559256053925,0x815bc95815749586,0x95865e095815c095,0x59e6166bc59ae604,0x7a4]) (lf 36 [0x18a41e8520c02770,0xd25604e92d0d21f6,0x495813a4bf34604e,0x304d18657495813b,0xd1e93d8c234618ed,0x9618c5347a58630c,0x4ed25604e9334d1e,0x3a4d1e9618da3460,0x813b4d1e91679981,0x99813d8d1e916799,0x47a586574d1e9167,0x6608d1e915799812,0xc5a097a586347a58,0x43618ed2908b4387,0x958616604e929096,0x74958649c95813b4,0xd2fcd1e961895865,0x618ed314a343618e,0xc3346d0ed308a443,0xe9314])) (br [v39,v48,v82,v197,v390,v489] (lf 36 [0xb4c3290520c02770,0x5343d8ed310d2103,0x5861660859813a4c,0x99116604592f3b49,0x927254b8f6256945,0x7a586256195d2561,0x813a4d1863b4de34,0xed3483859b4166b9,0x960e166d059ae604,0x46b9813d8d210608,0x12484059b46195d3,0x3d8ed308ad436b98,0xbf43618ed314b443,0x63b4c5343d8ed310,0xd0cf63b4c53050d8,0xcd3150de93d8c530,0x47a5863b4d1863b4,0x5e961895e9608f63,0x2097a49]) (lf 36 [0xa586314520c02760,0x4e92907a18853527,0x6d0ed290d1e93d89,0x94e92907a1885452,0x26d0ed290d1e93d8,0x894e92907a188555,0x436d0ed290d1e93d,0x885652618ed2907a,0x1e93d894e92907a1,0x18857526d0ed290d,0xd1e93d894e92907a,0xd2907a436d0ed290,0x2907a1885852618e,0xed290d1e93d894e9,0x92907a18859526d0,0xed290d1e93d894e,0x52618ed2907a436d,0xd894e92907a1885a,0xb526d0ed290d1e93,0x1e90ce9290961885,0xb4a42590d86574a4,0x5b41a86217549863,0x2c095052907a347a,0xe92d094e92c494e9])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g30 : t6g30.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g31 : BankTree := (br [v39,v48,v98,v122,v150,v176,v233] (br [v39,v48,v93,v122,v276,v390,v489] (lf 35 [0x547a1885d0c02770,0x944495fb3a494e93,0x4a420cd1e944895e,0x29084347a4f6253a,0xb4218d1e93d894e9,0xc59c23b4a4347a5,0x43b4b0346b90c257,0x4b4346d0ed2c4d1b,0x3b495ae3a494e931,0xb4450d1e96d095ae,0xa10de9711b4347a5,0x1e93d894e92907a1,0x1e86a436d0ed290d,0x94e9314a4347a586,0x37a4f6314d2103b4,0x4a4347a5862187a4,0x2c0d18143095903b,0xd1863b4b134618ed,0x5604ed25604e92d0,0x7a5862]) (lf 36 [0x19141e85d0c02770,0x3437a591618d1e96,0x2908443618ed2908,0x44ed314a443618ed,0x52d10e10644ed346,0x1e86217949863b4c,0x74b41e85f523a4b4,0x9143b4c32590d865,0x433a4a4258621814,0xa062526195d2907a,0x47a1a90ce9290961,0x253a4a4258d1e656,0xe9253a4cd253a4bf,0xa5b425798f625798,0x4574d1dc3a4a4347,0x3a4b41e86f437a5b,0xf6253a4a41e87443,0xd50db43b4a4347a4,0x961dd0ce9290961,0xe92d0961e10ce929,0xa4f6253a4a4278d0,0x41e50d5d3d8bb347,0x564861e90d5d3d8b,0x96343a4b424cd1e6,0x105290])) (br [v39,v48,v98,v122,v164,v286,v349] (lf 36 [0xc0961e8620c02770,0x935494e92d094e92,0x1e944495fb3a494e,0x7a4f6253a4a426cd,0xe93d894e92909c34,0xa4b4253a4a4278d1,0x53a4cd253a4bf253,0x63d895e916798e92,0x96189604167a459e,0x4b4288d1e96d095e,0x5bc596d3a4a4343a,0x414956d3d895e116,0x5e0596d165745959,0x5b8595d165651125,0x450955d44c957816,0x15d468955b]) (lf 36 [0x78a41e8620c02770,0xf490955d488955d4,0x55d530956f4e0956,0xd1815bc95905749,0x3d8955d16564e92c,0x5e0596e165745959,0x255753e255751125,0x595d3d8b1346195d,0xccd15d3d8b2345e0,0x9593a4b434574f62,0x6165c0596f165745,0x577459dc165e0597,0x425574f325574f22,0x4f625574f525574f,0x15c1656c595a1656])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g31 : t6g31.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g32 : BankTree := (br [v39,v48,v98,v122,v268,v345,v489] (br [v39,v48,v98,v122,v181,v246,v349] (lf 35 [0xd8b41e8620c02770,0x90596216578595d3,0x5976165b85966165,0xfa2576c599c165e0,0x74fe25574fb25574,0x5575042557501255,0x9255652425575112,0x52f255752d255652,0x5753625575342557,0x4f8955d165653825,0x1660559255e05959,0x57495eb167985986,0x6b059a516604597c,0x6197825]) (lf 36 [0xd8b51e8620c02770,0x734574f62d8d15d3,0x574f62e0d15d3d8b,0xf62e8d15d3d8b934,0xf4d15d3d8bc34574,0x56f3a4bf34574f62,0x8d15d44c955d4449,0x6f3a4cd34574f631,0x74f6348d15d44495,0x9354d15d3d8d3345,0x9593d8955d16564e,0x55d4f89578165745,0x7ed593a4d1865749,0x167996f257ed5d25,0xfb564ed347ec59e9,0xf6347ec59e65bc95,0xbc95fb57495fb564,0x65650c347a459e65,0x1e])) (br [v39,v48,v98,v131,v164,v318,v349] (lf 35 [0x650c1e8620c02770,0x47a459e657495e95,0x959450d1e9575113,0x59e657495e91679,0x59e95e096181681,0x5754e347a5dd2581,0xe6257996f564d1e9,0x1095e96455d347ed,0xd5d3d8b41ed0de97,0x1f90d5d3d8b41f50,0xd8b42010d5d3d8b4,0xd5d3d8b42050d5d3,0x3d894e9290962090,0x94e92909620d0de9,0x53a4a4270d1e93d8,0x9593a4a4347a4f62,0x95d16564f6255745,0x15d4449578165b85]) (lf 36 [0xf8a420c620c02770,0x62c0d186574955d4,0xcd15d3d8b434574f,0x5d3d8cd34574f62f,0x9084437a55d3d8d1,0x42150d7816574f62,0x290932190d5d3d8a,0xa4258d1e93d894e9,0xa4cd253a4bf253a4,0xd895e916798e9253,0x57a5862581059e63,0x1e96d09e347a5b42,0x7a4f6253a4a4288d,0xe9290d15d3d8a334,0x95db3d895dd16770,0x47a5dd3d8d1ac574,0x8a421d0de96d15d3,0x5d3d8a42210d5d3d,0x78d0e92d0962290d,0x7a4f6253a4a42])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g32 : t6g32.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g33 : BankTree := (br [v39,v48,v98,v150,v164,v237,v334] (br [v39,v48,v98,v150,v164,v233,v331] (lf 35 [0xd8b422c620c02770,0xd5d3d8b42350d5d3,0x278d0e92d09623d0,0x91437a4f6253a4a4,0x37a4f6253a4a4258,0x4b434710ed290934,0x143b4a42510db43b,0x909543450ed2fcd1,0xcf63b4b434450ed2,0x278d0e92909c2590,0xcd253a4bf253a4a4,0x98f625798e9253a4,0x9290a1347a5b4257,0xa434450ed28cd0e,0x2ec94e92d094e92c,0xe932494e931c94e9,0x94e938c94e935494,0xa494e939494e9390,0x5059111643059053,0x4]) (lf 36 [0xa4a4258620c02770,0xc4596f16538594b3,0x59c116644598f165,0xfb1678859e116710,0xeb25450ea257f459,0x14ed25450ec25450,0x590f16438590c164,0x1316448591116440,0x1645c59151645059,0x47c591e1646c591a,0x859311648c592216,0x530594b1651])) (br [v39,v48,v98,v150,v164,v276,v309] (lf 36 [0xb4a4258620c02770,0x40598f165f8594e3,0x59bc166a45991166,0xd91671059c216704,0xf025450ee2585059,0x50fd25414f625450,0x5451032545100254,0x1c95271645059051,0x64910c2545059114,0x45939164e059271,0x95af166b85982166,0x95e9165745927444,0x4b85924450]) (lf 36 [0x50a4258620c02770,0x9c95ab165ec59354,0x94d1c416644594e4,0x1143b4a834450ed2,0x3b4aa34450ed2a4d,0xad34450ed2acd114,0x4450ed2bcd0e92d0,0x53d858ed163a4b02,0x64505911163d8ed2,0xd895b416618593e1,0xa4595d1649c59073,0x43d8ed2ccd1fa167,0x4e930c94e92fcb43,0x494e933494e93149,0x859b4166bc59ae3a,0x79])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g33 : t6g33.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g34 : BankTree := (br [v39,v48,v98,v156,v164,v246,v295] (br [v39,v48,v98,v150,v205,v237,v401] (lf 35 [0xa4b4258620c02770,0x66b0ed257ac59e93,0xd896101675c59ae1,0x9c96041679859ab3,0x96d095e961895b44,0x4b9343d8ed2dcd1e,0x347a4f62ecd0f63b,0x30e92fcd0f63b4bc,0x44590c3b49514164,0x5991165385913164,0xb4c13449d1425710,0x9347a4f631cd1143,0x450ed328d1e93d8c,0xc3a494e9354cd34,0x1116430ed2545059,0x53859]) (lf 36 [0xb4cd258620c02770,0x449d142571059913,0xed354d0f63b4d33,0x3b4d9347a4f6256d,0x14257990c3a4d114,0x30ed347ede625799,0x971095e645095e64,0x914257990c3d8d1e,0x7ede6257a5c42579,0xe96d114347f5e925,0x9097437a5c46d0d1,0xed2909843450ed2,0x43450ed290994345,0x909b433a4a42789a,0x8e92909c336d0ed2,0x8f63b494f6163b45,0x6164f85914164445,0x73d895c2166d0598,0x10])) (br [v39,v48,v98,v162,v180,v237,v436] (lf 35 [0xd8a4270620c02770,0xa4596e1657459273,0xd2fcd0f63b4b0347,0x50cf63b4cd343d8e,0xa22790cf63b4a427,0x43d8ed28cd0e9290,0x4e937894e9314a43,0x9b4166bc59ae3a49,0xd2577859dd167705,0x7166d059ae166b0e,0x7256acf62584059d,0x4bf347a5b4256d12,0x347a4f6314d1b43b,0xa5b43b4d1b43b4cd,0x96d091e96d0f6347,0x10cf63b4a427d0de,0xa42890cf63b4a428,0x1c43b4]) (lf 36 [0xb4b4288620c02770,0xd5d3d8c928d0db43,0x314d1dc3a4b42910,0xc83457511255bce9,0x4450ed370d15d3d8,0x5dc45095dc430e93,0x5dc166d059ae5bc9,0x95dc70495e16b89,0x257710c3b4d1e177,0x6f257095d2577114,0x95e16b895b4166b9,0xd8d1dd71095dc704,0xf257095d257710c3,0x959430d1dc166b96,0x59ae57495b4166b,0x771ae256b96f256d,0x3470859b45751134,0x1ae56514])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g34 : t6g34.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g35 : BankTree := (br [v39,v48,v104,v150,v164,v246,v295] (br [v39,v48,v100,v122,v180,v246,v349] (lf 35 [0x6514290620c02770,0x584059ae57495b45,0x1b45754e346d1782,0x9610166d191574d,0x5d3d8b42b10dfd6d,0xb4d15d3d8c52c10d,0xdb4574f6346d15d3,0x2d10d5d3d8c52c90,0xf62557459593a4c5,0x955d4f8957816564,0x56b9593a4d186574,0xd34771ae256b95d2,0x895ae57495ae564e,0x3d8d1dd6d095dc6b,0x5d346b95d256b959,0x4575142fd0de96d1,0xd15d3d8d53150db,0xb457514437a55d45,0x27a5c46d15d437a5,0x15d3d8b41e8635]) (lf 36 [0xd8b41e8640c02770,0x9143b4a42590d5d3,0x52450ed290961954,0x590d5d3d8b41e866,0x7a19d49143b4a42,0xed2909643574f62d,0x9290961e86852450,0x4e9290d1e93d894e,0x459593d8955d1656,0x511255e0596e1657,0x6195d255753e2557,0x34574f62c0d19016,0x74f62fcd15d3d8b4,0xd3d8d15d3d8cd345,0x574f629083437a55,0x163b458e92909633,0x1644458f63b494f6,0x6405986164f85914,0x1073d895b416])) (br [v39,v48,v106,v150,v205,v237,v390] (lf 36 [0xd8a4258680c02770,0xc0d1e91657459273,0xf63b4bf343d8ed2,0x2909c433d8ed334d,0x74f6314a4433d8ed,0xd3b4d15d3d8c8345,0x549b4574f6346d15,0x9643574f62907a1a,0x61b46a523d8ed290,0x290961cd0ce92909,0xd1e9618961e90ce9,0x7495861660559290,0x4619782569459815,0x95d334d186574bf3,0x2590de96195d3461,0x59813a494e9314a4,0x59813b4958616608,0x958649c961016694,0xfcd1e96189586574,0x1e93d8c534618ed2]) (lf 36 [0xb4cd2586a0c02770,0xd5d3d8c528d0d863,0x57459593a4c52910,0x4f8957816564f625,0x5d3b4d186574955d,0x74d210574f634841,0x166d186256d1825,0xd0d5d3d8c52d10e1,0xcd3150d5d3d8c52f,0x27a55d3d8d15d3d8,0x90d5d3d8a41e86b5,0x7a1b148f63b4a425,0xd2909643574f6290,0x574b41e86d523d8e,0xd913b4a42590d86,0xa1bd495d3d8c52d1,0x3b4c334618ed2d07,0x74f62d07a1c14914,0x152450ed29096435,0x304d186574b41e87,0x74b41e87352450ed,0xd913b4a42590d865,0x1d5495d3d8c52d10,0x9096436195d2907a,0x4a41e87752618ed2,0x18657])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g35 : t6g35.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g36 : BankTree := (br [v39,v48,v122,v176,v349,v390] (br [v39,v48,v122,v164,v268,v349,v385] (lf 35 [0xb4a4258770c02770,0x95d3d8c52910d863,0x526195d290861e14,0xd0d86574a42087a,0x4a42190d86574a42,0x6055d25618598156,0x86574bf346197825,0x9091437a586574d1,0x50c29096436195d2,0x3b495813a4b43460,0x95813a4a42790d81,0x910d8657495813b4,0x5592d0d186574b02,0x958157495861660,0x346195d2ecd1865e,0x195d324d186574c7,0xd38cd186574d5346,0x4d1815bce9346195,0x346056f256415d3b,0xd1815bc9590574f6,0x1861660559430]) (lf 36 [0x750c2907a0c02770,0x46056f2561859815,0x4346405986575113,0x55d2561859815651,0x5753034619782560,0x59346195d538d186,0x3d812561859815bd,0x65c55d3464586256,0x591608958f604958,0x9a61664459906189,0x1167f459c4166a45,0x1564587258505a1,0x166945997644959,0x5865e0d1815bc921,0x436195d2d0ad4364,0x74f6346195d3b4b0,0x1865])) (br [v39,v48,v134,v164,v349,v390,v436] (lf 35 [0x195d2c07a0c02760,0x2346195d2fcb4436,0x6195d30cd15d3d8c,0x5d334d186574c534,0xa4d186574da34619,0xd346055d25605593,0x8d1815749581564e,0x246055d25605593d,0x82256055d2460559,0x59e9166798625619,0x46195d450bf4387c,0x95d4510d916195d3,0xe9645865750de961,0x46195d3b4a420d49,0x9865749186574f63,0x436195d2908a2194,0x9093436195d2908f,0x4e92909643618ed2,0x6195d25604ed2560,0xc534574f6308a443,0x6bd86574d186574]) (lf 36 [0x195d290860c02770,0x594a101677459b46,0x4ed25604e92909e2,0x2d0a4436195d2560,0x5d25604ed25604e9,0x1cd1143b4c234619,0x1863b4e334618ed3,0x60514256050c3a4d,0x81430ed3463d8125,0x958f604958145095,0x46050c3d8d191608,0x18657514346050c2,0x308b44364586574d,0x49863b4c3343d8ed,0x4523d8ed308a4279,0x574d186574c52d0a,0xc73150e10166d186,0x46195d324d15d3d8,0x55d3d8d191574ed3,0x6185982575143464,0x1916195d34])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g36 : t6g36.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g37 : BankTree := (br [v39,v57,v66,v98,v131,v246,v489] (br [v39,v53,v98,v122,v180,v246,v349] (lf 35 [0x455d3b4a40c02770,0xe106455d3d90e106,0x84059b46195d4510,0x10166d1916195d43,0x921484095c46d096,0x6314c32d14a10644,0x574f631cc543574f,0x5d3d8d186574ed34,0x8586574918616609,0x8e92d07a188420c5,0x253a4a41e8621494,0x49b43b4a4347a4f6,0x261450ed29096189,0x523a4b41e8621083,0x590d5d3d8b41e862,0x8420cd85143b4a42,0x6214948e92d07a18,0x47a4f6253a4a41e8,0x7a18949b43b4a43,0xed2909643574f62d,0x41e8621083461450,0x2907a18852523a4b,0xed290d1e93d894e9,0xd3d8b41e862526d0,0x2d07a188420d5855,0xe9]) (lf 36 [0xd8b41e8620d42770,0x5143b4a42590d5d3,0xe92d07a188420d98,0x53a4a41e86214948,0x9b43b4a4347a4f62,0x43574f62d07a1894,0x83761450ed29096,0x852523a4b41e8621,0xe93d894e92907a18,0xe862526d0ed290d1,0x4a42590d5d3d8b41,0x7a188420e185143b,0xe2907a18948e9334,0x90d5d3d8cd345753,0xed334d13e3b4a425,0x41e86210839613d8,0x4e92c09505163a4a,0x494e92fc94e92d09,0x3a494e934c94e933,0x16798f6257a459e6,0x4449604167e859e9,0xe96d095e961895e9,0x3a4a420cd1])) (br [v39,v57,v66,v150,v164,v237,v390] (lf 36 [0xd883188420e42770,0x4343a4a4258d1e93,0x59ae3a494e9314a,0x859b4166b8ed256d,0xc95b441c96101670,0x2c0d1e96d095b449,0xd1b43b4bf346d0ed,0x96d0ed347a4f6314,0x5b4247a5b43d8d1e,0x253a4a41e868437a,0xdb43b4a4347a4f6,0x561859813a4a41e9,0x5640598616604ed2,0xd256192725619072,0x4b0347a586256195,0x34618ed2fcd1863b,0xa5863d8d1e9618ed,0xd29083437a586247,0x618e]) (lf 36 [0xb4a4258420e42770,0x1863b4c52910d863,0x94a10166d1863b4d,0xf6253a4a41e86213,0xe90db43b4a4347a4,0x86214949863b4a41,0x347a4f6253a4a41e,0xe86217549b43b4a4,0x4347a4f6253a4a41,0x3b4a41e90db43b4a,0xa4a42587a1894986,0x93a4a4347a4f6253,0xd16564f625574595,0xd4449578165b8595,0x55d530955d4f8955,0x574f62c0d1865749,0xf62fcd15d3d8b434,0x4cd15d3d8cd34574,0xde9574f634574f63,0x258cd5d3d8a420d0,0xed163a4a4])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g37 : t6g37.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g38 : BankTree := (br [v39,v60,v66,v98,v205,v233,v430] (br [v39,v58,v98,v150,v164,v237,v246] (lf 35 [0xa4a4258620e42770,0x644458f63b494f63,0x18594c164f859141,0x9c59073d895b4166,0xb4b0347a4595d164,0xd343d8ed2fcd0f63,0x3d8ed34cd0f63b4c,0xa4433d8ed2909c43,0x4574ed34574f6314,0x868526d15d3d8d1b,0xa42590d5d3d8a41e,0xd3b4a41e948f63b4,0x49186574f6346195,0x7a188420e9858657,0xd894e92fc94e9290,0x43b4a43481059e93,0x7a436d0ed2fcd1b,0x863b4bf34618ed29,0x4574f62907a18949,0x15d3d8bf3]) (lf 36 [0xb4a4258620e82770,0xb613d8ed2fcd0f63,0x253a4a41e8621083,0xdb43b4a4347a4f6,0xa18949863b4a41e9,0x2909643574f62907,0x88421003c613d8ed,0xde96187a347a5b41,0x1e90ce9290961890,0xe8621054986574a4,0x4347a4f6253a4a41,0x3b4a41e90db43b4a,0x48f63b4c52910d86,0xa347a5b41cc62109,0x494e932895342907,0x3a494e936494e933,0x25858f6258605a17,0x94e92908d347a536,0x47a5b423cd1e93d8,0xed290d0e9334963,0x6b938256d1352575,0xe9334c5346b93925,0x6d0ed328d0])) (br [v39,v60,v98,v122,v164,v310,v349] (lf 36 [0xa4cd188420f02770,0x96d095ae3b495ae3,0x13e347a5b44e4d1e,0x257a5d76d0d1e96d,0xa4a41e87043861e9,0x43b4a4347a4f6253,0xd1e96187a1cd0db,0x34840ed253a4c529,0x188f1e90de93d8c5,0x52567ced290d1e96,0x5392560538256193,0x334d1863b4ca3460,0x8625604ed25604e9,0xf8d1e961939347a5,0x5e969586347a5864,0x3b4a42350e187a49,0xd1a53b4c52910d86,0xd334c543841a53b4,0x3347a1885d52618e,0xa4a42587318948e9,0x4343a4cd2587a433,0x15d4d0955b3d8a]) (lf 36 [0xd8a41e8620f02770,0x557459594e0955d4,0x55749578165653e2,0x8bf345753e2d0d1a,0x34574f6328d15d4f,0xf62557459593a4cd,0x955d4f8957816564,0x45753e354d186574,0x15d3d8d15d3d8d93,0x2350de95753e3486,0x909623d0d5d3d8a4,0x42550de93d894e92,0x334a42590cf63b4a,0x164e459383a494e9,0x164e059363b4953e,0x254d4f62575c59a5,0xbf345753e254f927,0x3d8ed328d13e3b4])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g38 : t6g38.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g39 : BankTree := (br [v39,v66,v82,v98,v122,v205,v233] (br [v39,v62,v66,v122,v164,v237,v390] (lf 35 [0xa4cd258620f02760,0x50ed253d858ed163,0x598616538593e164,0x595d1649cf6256d0,0x910cf63b4d9347a4,0x15d4e4d15d4f8c52,0x3150db45753e346d,0x907a1c1495d3d8cd,0x8ed2909643574f62,0x86574a41e873523d,0x910d863b4a42590d,0x8f1e9495d3d8c52,0x5d334a4436195d29,0xf8d1865753934619,0x5a56195d346195d4,0xe92907a188420f58,0xd0ed290d1e93d894,0x252618ed2907a436,0x2590d5d3d8a41e86,0x88420f984f63b4a4,0x1e93d894e92907a1,0x6d0ed290d]) (lf 36 [0xb4a41e8420f82770,0x4f62907a18949863,0x613d8ed290964357,0x23a4d51e86210840,0x948e93347a188525,0xd5345753e2d07a18,0xe3b4a42590d5d3d8,0x84161450ed334d14,0x77433a4b41e87318,0x47a4f6253a4a41e8,0x4a41e90db43b4a43,0x3b4b4346a4594e3b,0x143b4cd34694593e,0xcc6a523d8ed354d1,0x1e93d894e92907a1,0x2907a436d0ed290d,0xb4a41e87352694ed,0x443618ed2d0d1913,0x314b443450ed314a,0xb4a41e877523d8ed,0x8f63b4c52910d863,0x256a5863b4a41e94,0xe86212c426169591,0xed314a4433a4b41,0x523d8ed314b44345,0x4948e93347a1884e,0x7a5b41cc621])) (br [v39,v66,v98,v106,v150,v205,v233] (lf 36 [0x347a188521082770,0xd258d2173a494e93,0x4d1ae4e0a4343a4c,0xae3a4cd343a4cd31,0xd1e96d095ae3b495,0x61e873437a5b44f8,0x494e9314a4347a58,0x437a4f6314d2103b,0xa4cd34605382907a,0x961895813b495813,0x586347a5864f8d1e,0xa53b4c52910de969,0x34c543841a53b4d1,0x47a1885b52618ed3,0xb41e87317d48e933,0x4694ed2d07a433a4,0x86218149143b4e13,0xa41e873433a4cd1e,0xb4a4347a4f6253a4,0x1a53b4a41e90db43,0x1a06252618ed334d,0xd0731a90ce93347a,0x9253a4cd1e8d1e96,0x85ce]) (lf 36 [0x34961a8621082770,0x5346b938290d0e93,0x6b8e9334d0e9334c,0x347a5b4256b8ed25,0xd07a1b90de96d13e,0x1e96d0771cd0ce92,0x3a4b025414a41e8d,0x253a4d5253a4b425,0x83347a511257ece9,0x18d1e93d894e9290,0x5c23b4a4347a5b42,0x6d0ed2c0d1ae4309,0xae3a494e9314b434,0xd1e96d095ae3b495,0x9711b4347a5b4450,0x90ce93347a1d50de,0xe93d894e92907a1d,0xe877436d0ed290d1,0x4cd21878433a4cd1,0x334d13e3b4bb343a,0xf8ed2d07943710ed,0x4])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g39 : t6g39.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g40 : BankTree := (br [v39,v66,v98,v122,v180,v237,v419] (br [v39,v66,v98,v122,v176,v211,v233] (lf 35 [0xb4cd1e4621082770,0xe9334821e90d143,0x33486343a4cd20cd,0xb4238d2173a494e9,0x44d0e93548f343a4,0xe93349e343a4cd2,0x3a4d325414cd290d,0x3b4954c1651ce925,0x540594d165305947,0x4e105256a0595216,0x531072551c593e16,0x48095a3164e10c25,0x25530594749c953e,0x3825539352553934,0x4c25704598f165bd,0xe9334b034575]) (lf 36 [0x4cb01e8621082770,0x54f859383a494e93,0x6530593e164e0ed2,0xe49c953e41c95a51,0x8ed2c4d15d4f8953,0x2ccd13e3b4b2344f,0x94e9334b4344f8ed,0xf859383a494e9384,0x5a171669459a3164,0xf8eb254f8ea25864,0x64e0ed254f8ec254,0xf4593c164ec593a1,0x594216500593e164,0x9a165a4594c16510,0x1])) (br [v39,v66,v98,v122,v185,v237,v318] (lf 35 [0xb4b41e8621082770,0xb895d61669459a33,0xe3c4953e3bc953e3,0x53e400953e3f4953,0xc953e40c953e4089,0x4349538430953e41,0x254f859384909538,0x3e4b895a5164e127,0x953e4d4953e4d095,0x59811657459594e0,0x3e256bc59ae16608,0xab165ec597816565,0xf8ed2d4d1a557495,0xd2dcd13e3b4b6344,0x13e3b4b8344f8e]) (lf 36 [0xb4b91e8621082770,0xb344f8ed2e8d13e3,0x4f8ed2f0d0e9334b,0xed2fcd13e3b4bd34,0xd138430954d16530,0x9334c7344f8ed318,0x4ca343a4cd324d0e,0x34450ed32cd14e3b,0xa4d3334d1143b4cc,0x53a4d8253a4d5253,0x7253a4e6253a4e32,0x90c16414e9253a4e,0xe1652c5914164445,0x663c5971165bc594,0xec59c41670459911,0x21d1687059fd167])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g40 : t6g40.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g41 : BankTree := (br [v39,v66,v98,v122,v211,v233] (br [v39,v66,v98,v122,v205,v237,v532] (lf 35 [0xa8cd1e8621082770,0x43b095143ac95143,0xe1643059053b4951,0x644459101643c590,0x5459141644c59121,0x591b164685917164,0x2316488591f16478,0x1652c5946164c459,0x63c597e16538594c,0x59a916644599016,0x9c41670859c1166f,0x7645]) (lf 36 [0xb4cd1e8621082770,0x43c095143b896143,0x5143f495053d8951,0x4551440c95144009,0x5072549c59141641,0xc592443095141644,0x981164e459381649,0x1256bc59ae166085,0x4257a4595d1649d1,0xb164d4592e164911,0x11653927256ac597,0x1143b4ce34710599,0x3b4d034450ed33cd,0xd2343a4d5344d114,0x13e3b4])) (br [v39,v66,v98,v122,v233,v268,v535] (lf 36 [0xa4d31e8621082760,0xd8ed253d858ed163,0x593e164505911163,0xf6256d0598616530,0xe91657459271641c,0xd0f63b4d4347e859,0x53a4e1253a4d9354,0x64f85939164e0e92,0xb49619168605a171,0x94593e164e059363,0x9c95353d895d7166,0xd358d15d4f8953e4,0x4d0f63b4d7343d8e,0x143b4df34538ed36,0x1]) (lf 36 [0x30e91e8621082770,0xb4e0961745096174,0xb257ed3e2587059f,0x2172585dfb2585d4,0x4509617430ed3487,0x2587059fb4e09617,0x4c2585d4b257ed3e,0x30f6348614e257a5,0x953095fb4e096174,0x938430d2177ec95e,0x617167ec59e91679,0x911347a459e64f89,0x450d1e953095e94f,0xe64f895e91679938,0x3e347a5a52581059,0x1095e964495e95c5,0x1e97])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g41 : t6g41.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g42 : BankTree := (br [v39,v66,v98,v135,v164,v237,v318] (br [v39,v66,v98,v131,v205,v237,v450] (lf 35 [0x95911e8621082770,0x13e3b4b41ed0de96,0x3347c43450ed334d,0xf8ed2d07d43450ed,0x41f90d143b4cd344,0x3b4cd1fd0d3e3b4b,0xd13e3b4b42010d14,0xd2d08143450ed334,0x90d143b4cd344f8e,0xa420d0db43b4cd20,0xf859383a494e9334,0x30593e164e0ed254,0x9c953e41c95a5165,0xd2c0d15d4f8953e4,0xcd13e3b4b4344f8e,0x163a4cd244f8ed2f,0x163d8ed253d858ed,0x618593e164505911,0x1b416]) (lf 36 [0xb4cd20c621082770,0x649c59073d895c23,0x63b4d3347a4595d1,0x8f6347a53e3b4d0f,0x3e3b4a42110de94f,0x9085433d8ed334d1,0xcf63b4cd344f8ed2,0x238d0e93348a2190,0x8f347a4f6253a4a4,0x43a4cd258d0e9334,0x8ed290d13e3b4a33,0x895af166b9382575,0x343a4cd314d1ab4f,0xb8e9334d0f63b4cc,0xb0ed256d059af166,0x96101675c59ae166,0xd095b449c95ab3d8,0x4257a5af4f8d1e96,0x7a5b])) (br [v39,v66,v98,v164,v205,v237,v450] (lf 36 [0xb4a421c621082770,0x8433d8ed334d13e3,0x3b4cd344f8ed2908,0xdc43b4cd2290cf6,0xd334d13e3b4b422d,0x538ed2908d43450e,0xed334d13e3b4b434,0x390cf63b4d534450,0xed2d0d1c43b4a42,0x343a4cd27896436d,0xd138430954c3b4a4,0x9334b4344f8ed2c0,0xe9253a4d5334d0e,0x4590c3b495141643,0x5c416644594e1644,0x3d8ed34cd1274509,0xcd344f8ed2909c43,0x43b4cd2790cf63b4,0x10d3e3b4c928d0db,0xed314d1ae4e0b429,0xb4c8344e10c25530,0x13e3]) (lf 36 [0xb4cd290621082770,0xd34cd1ae43095c23,0x95c24f8ed346d0e,0x4e10c3470859b453,0x346b93e256d059ae,0xb94b4e0d1ae4e114,0xd2d0ac43705ae256,0x10d143b4cd344f8e,0xed334d13e3b4c52c,0xb4d1b43b4d3346d0,0x8ed314b2436d13e3,0x253a4cd314b4434f,0x383b4953e164e0e9,0x3e254f9272569459,0xd059ae3a4cd34575,0x9c9610166b8ed256,0xd384d1e96d095b44,0x895ae4e0e9346d0e,0x6b9383b4d1ae4f])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g42 : t6g42.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g43 : BankTree := (br [v39,v66,v104,v122,v191,v237,v318] (br [v39,v66,v98,v205,v237,v430,v449] (lf 35 [0xf8ed2d0621082770,0x8246b9383d8d1ae4,0xd0de96d13e346b93,0xc93150db43b4cd2e,0x4450ed330d0e9334,0x90c3a494e9354cd3,0x91116430ed254505,0x4167105991165385,0x8ed34cd127450961,0x450d13e3b4d5343d,0xd0ed334c7437a53e,0x9433d8ed334c8436,0x3b4cd343d8ed330c,0xe9354cd4384059b4,0xa5b4256b8ed256b8,0xd38cd1143b4de347,0x95ae430e9346d0e,0x3b4d1c16b895ae45,0x6b914256b90c]) (lf 36 [0xb8ed334621082770,0xc3d8d1c46bc95c16,0x114346b90c246b90,0x437a5c46d0d1e96d,0x393e437a5b44f914,0x9e9711b4347a5b45,0x344f8ed2d07a18d4,0xd07a19149143b4cd,0x4cd1e865524f8ed2,0xed2d07a19949143b,0x9d49143b4cd344f8,0x4cd344f8ed2d07a1,0xa41e8731a149143b,0xb4a4347a4f6253a4,0x4e92907a1d90db43,0x6d0ed290d1e93d89,0xe9253a4cd2907a43,0x59383b4953e164e0,0xa816694594c164f8,0x953e49c953e41c95,0x44f8ed2c0d15d4f8,0x13e3b4b43])) (br [v39,v66,v106,v115,v122,v233,v489] (lf 36 [0xb4bf1e8681082770,0x63b458e9334913e3,0x644458f63b494f61,0x405986164f859141,0x9c59073d895b4166,0xb4d3347a4595d164,0x6347a53e3b4d0f63,0x3b4a420d0de94f8f,0x96433d8ed334d13e,0x63b4cd344f8ed290,0xd13e3b4c52910cf,0xb43b4cd344f8ed32,0x34c5436d13e3b4d1,0x8ed334c8433d8ed3,0x3e3b4a41e869523d,0xb46a523d8ed334d1,0x7a1cd0ce93347a1,0x2fc94e92d094e929,0xe63a494e933494e9,0x1]) (lf 36 [0xa47a1cc6a1082770,0x581059e63d895e93,0x6347a5b4257a5862,0x3a4c5290d0e92909,0x3b495b4166b8e925,0x256d1272584059ae,0xd1b43b4bf347a5b4,0x96d0ed347a4f6314,0x5b4247a5b43d8d1e,0x1668ce92907a437a,0x2569459a33b495a5,0x8216605382569527,0x94ed2fcd1a557495,0x9334d0e9334c5346,0xd25618598216604e,0x72584059a516604e,0x6195d256192])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g43 : t6g43.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g44 : BankTree := (br [v39,v66,v115,v122,v164,v237,v532] (br [v39,v66,v106,v197,v237,v318,v489] (lf 35 [0x18cd1e86a1082770,0x6347a5a53b4d1e96,0x7a5824f8d1e9694f,0xe969586347a58625,0x34d1a53b4a42590d,0x8ed314a343618ed3,0x253a4cd314a4434f,0x383b4953e164e0e9,0x3e254f9272569459,0xb4d2103b4cd34575,0x166d1a5258413e3,0xd0d3e3b4c52d10e1,0xcc3150d3e3b4c52f,0xb458e933490f63b4,0xf859143b494f6163,0x59b4166445986164,0x595d1649cf625840,0x7a4]) (lf 36 [0xf8ed3146a1082770,0xb527a53e3d8d1e94,0x334d13e3b4a41e86,0xb4a41e86c523d8ed,0xd523d8ed334d13e3,0x1e90ce92d07a1cc6,0x44ed334d1a53b4b4,0x5434f8ed314b4436,0x1e86e52450ed334c,0x907a1c149863b4b4,0x13e3b4b434538ed2,0x3b4d534450ed334d,0xa4b41e8731c548f6,0x252694ed2d07a433,0x2d0d1143b4a41e87,0x907a1d473523d8ed,0xd290d1e93d894e92,0x7a5861e877436d0e,0x103b494e9314a434,0x187a437a4f6314d2,0x1143b4a3347a5862,0x63ce9253a4c9290d,0x63c597e3b4959116,0x644599016])) (br [v39,v66,v115,v164,v180,v197,v233] (lf 35 [0xb4a41e8731082770,0x5608598143096143,0x3464527255ed142,0x3d8ed2c8d1863b4b,0x813a494e9314b434,0x7c3b495861660859,0x2584059911660459,0x5d2561927255ecf6,0xb4bf347a58625619,0xd347a4f6324d1913,0x7a5913d8d1e9644e,0xe961895e96091434,0x9083437a591618d1,0x8ed28c8643618ed2,0x3b494e9314a4343d,0x96437a4f6314d210,0xd314a343644ed290,0x10cf63b4c934450e,0x1143b4ac29]) (lf 36 [0x14b4290731082770,0x9314d2103b494e93,0x51416430e9253a4c,0x94e16444590c3b49,0x41671059a9166445,0x8ed320d127450961,0x84059b43b4c9343d,0x143b4d1143b4de34,0x9610166d19125841,0x40961071096146d0,0xcf63b4b42b10e148,0x2c90cf63b4c52c10,0xa4c52d0ccf63b4c5,0x50ed253d858ed163,0x59a516618593e164,0x1273d89610166d0])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g44 : t6g44.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g45 : BankTree := (br [v39,v66,v122,v180,v312,v385] (br [v39,v66,v122,v164,v237,v400,v421] (lf 35 [0xd8c52d0731082770,0xd314bf437a4595d3,0x7a4f6324c543450e,0xed354d1143b4cd34,0xd8d1e9450ed343d8,0x4a41e875527a5143,0x52618ed334d1a53b,0x4059863b4a41e876,0x8343d8ed314a4436,0x314a41dd48f63b4c,0xcd3150da5164f8ed,0x8290861e948f63b4,0x495813a4cd346053,0x4f8d1e961895813b,0xde969586347a586,0xd324d1814e0b4291,0x95903b4cd34694e,0x34618ed34cd18143,0xd1a564495a363ce9,0x66194c256413e3b4,0x363c95a861895901,0x1a]) (lf 36 [0x40ed2907a1082770,0x569591256a059a56,0x8430d21416699a52,0x5814f89586166053,0x60538450d1a36049,0x4b4e0d1a56452734,0x455d3463d8125605,0x437a5a5644d1a56,0x3b4d334618ed334b,0x86256193e3b4d186,0x44f8ed308b443695,0x4e9334d1a53b4c53,0xc95813b495861660,0x6189586574958649,0xe934618ed384d1e9,0x495814f895814e0,0xe25605383b4d1a36,0x5822568d81256053,0x1814e0f63469])) (br [v39,v66,v134,v142,v164,v237,v390] (lf 36 [0x5382d07a1082760,0x5618d1e96193e346,0x618ed334bb437a5a,0xc243695913b4bf43,0xd334c543450ed334,0x618ed334c743644e,0xcd43618ed334c943,0x5604ed25604e9354,0x1863b4e3347a5862,0x60514256050c3a4d,0x81430ed3463d8125,0x958f604958145095,0x46050c3d8d191608,0x1e961914346050c2,0x644ed437a591618d,0xa5a5644f6437a5a5,0x6347a5864f914437,0x6194e4f90de96958,0x86437a591618d1e9,0x96a5a5347a5a5645,0x83527a5a5644cde,0x3e3b4d1863b4cd29,0x6958625619]) (lf 36 [0xb4a4238861082770,0x13e3b4c22910d863,0x694ed34694ed314d,0xcf63b4cd3090e10,0x425949863b4cd315,0x334b443695913b4a,0xb4c52d0a452618ed,0x543841a53b4d1a53,0x3b4c9344f8ed31cc,0xe134644ed334d1a5,0x5695143b4d1143b4,0x553895a9166453e2,0xda969495a564495a,0x3b50e10644ed3350,0x41914f8d21069514,0x484059b469591348,0xa1484096106a5a53,0x434f8ed314c32d14,0xb4cd344f8ed31cc5,0xd343d8ed384d1863,0x859824f895a53d8e,0x1a561895a51661])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g45 : t6g45.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g46 : BankTree := (br [v39,v78,v98,v122,v205,v246,v349] (br [v39,v75,v113,v122,v164,v237,v276] (lf 35 [0x94ed314b41082760,0x166d1863b4cd436,0x450ed334c530d4a1,0xcf63b4cd31cc552,0x53350d863b4cd325,0x450ed384d1863b4d,0xf63b4d0f63b4e734,0x5986166091425644,0xd91156458625644,0x210d84f63b4e1355,0x334d13e3b4b41e86,0xd07a1884461450ed,0x7a18845614f8ed2,0x7a18846614f8ed2d,0xa1884761450ed334,0x1884861450ed3347,0xb4cd344f8ed2d07a,0x4b41e86212585143,0x61450ed334d13e3b,0x44f8ed2d07a1884a,0x85212d85143b4cd3,0xe93d894e92907a18,0x907a436d0ed290d1,0x8ed314a443618ed2,0x5d3d8b41e862523d,0x1143b4a42590d]) (lf 36 [0xb4a41e87112c2770,0x47a1885213185143,0x3e2d07a18948e933,0x2450ed3349643575,0xd1143b4a41e8705,0x7a1884d613d8ed2d,0x63b4b434450ed290,0x2907a1cc6213984f,0xed290d1e93d894e9,0x53a4cd2907a436d0,0x83b4953e164e0e92,0x5694594c164f8593,0xe254f927254f9072,0x8ed2c0d16e165753,0x2fcd13e3b4b4344f,0xed163a4cd244f8ed,0x11163d8ed253d858,0x16618593e1645059,0x49c59073d895b4])) (br [v39,v82,v98,v110,v122,v246,v489] (lf 36 [0xd8cd1e8621382770,0x4cd1e9165b8595d3,0x1e94f8ed343d8ed3,0x29083437a53e3d8d,0xcf63b4cd344f8ed,0xd334d13e3b4a4259,0x4f8ed2909c433d8e,0xc52910cf63b4cd34,0x46d0ed334d13e3b4,0x4cd3150db44f8ed3,0xed2907a1a148f63b,0xcd48f63b4cd344f8,0x4a443618ed2907a1,0xcd2907a523d8ed31,0x56193e3b4d1863b4,0x7a1884f61695862,0x3e3b4bf344f8ed29,0x63b4cd1e86214185,0x2907a1cc6214584f,0xed290d1e93d894e9,0x63b4a41e873526d0,0x984f63b4c52910d8,0x48e93347a1885d14,0x6253a4a41e87317d,0x949b43b4a4347a4f,0x3a4a41e86e18]) (lf 36 [0xd87a1b8621482770,0x1436d0ed290d1e93,0x1e873433a4cd1e87,0xbf253a4b4253a4a4,0x98e9253a4cd253a4,0x1059e63d895e9167,0x47a5b4257a586258,0x4c5290d0e9290963,0x495b4166b8e9253a,0x6d1272584059ae3b,0xb43b4bf347a5b425,0xd0ed347a4f6314d1,0x4247a5b43d8d1e96,0x3a4a42387a437a5b,0xe93348f347a4f625,0xa4a4343a4cd258d0,0x64e0ed2568c59383,0x1a3164ec593a1])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g46 : t6g46.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g47 : BankTree := (br [v39,v82,v98,v150,v205,v246,v349] (br [v39,v82,v98,v122,v205,v246,v309] (lf 35 [0x30a41e8621482770,0x8490953843495384,0x53e4d0953849c953,0x459594e0953e4d49,0x981165c0596f1657,0xe256bc59ae166085,0x1a55749578165653,0x4e0ed254e0e92d0d,0x383a4bf345753e25,0xd15d4f895383b495,0x63b4cc344f8ed328,0x939164e0e9334d0f,0xf165745959164f85,0x5164e059363b4955,0x75c59a]) (lf 36 [0xd8cd1e8621482770,0x9c95781656459353,0x6574955d4f8953e4,0xe9344f8ed364d18,0x4d217167a459e64e,0x85c59e916799383b,0xe64e0f6348613e25,0xde95753e347a459,0xd334d13e3b4a4235,0x6d0ed2908e433d8e,0xe9253a4cd2909643,0x59383b4953e164e0,0x753e254f92725694,0x9334913e3b4bf345,0x43b494f6163b458e,0x56d05986164f8591,0x49cf62])) (br [v39,v82,v115,v122,v164,v233,v385] (lf 36 [0xd8cd258621482770,0x9314a4437a4595d3,0x53e254e0ed254e0e,0x3a4d13e3b4de3457,0x383b4d1b4166b938,0xb9383d8d1b4166b9,0x45753e346b938246,0x4d0f63b4cc3150db,0x43574f6254f8ed33,0xcc6a523d8ed378cd,0x1e93d894e92907a1,0x1cc6d526d0ed290d,0xd1e93d894e92907a,0x41e870526d0ed290,0x3d8ed334d13e3b4a,0x94e92907a1cc7152,0x36d0ed290d1e93d8,0x4cd34694ed2907a4,0xed2907a1c949863b,0x92907a1d473523d8,0xed290d1e93d894e,0x343d8ed28c7a436d,0xe9314a4]) (lf 36 [0xa4a41e8731482770,0xb495861660859813,0x40599116604597c3,0x561927255ecf6258,0x4347a586256195d2,0x618ed2fcd1863b4b,0x863b4d1e93d8c534,0x1895e9608f6347a5,0x42590de961891e96,0x3b4c528d0d863b4a,0x90f63b4ac2910cf6,0x94f6163b458e9314,0x5986164f859143b4,0xf62584059b416694,0xde347a4595d1649c,0x5840f63b4d0f63b4,0x6d1822])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g47 : t6g47.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g48 : BankTree := (br [v39,v93,v104,v122,v164,v237,v318] (br [v39,v93,v98,v122,v164,v237,v332] (lf 35 [0x18ed290731482770,0x5841b42584059b46,0xcf63b4c52d10e101,0x3150cf63b4c52fd0,0xa4f63b4d0f63b4cd,0xd2907a527a4f6247,0x605383a4d186574c,0x814e0ed3468d8125,0x5383d8d1a360495,0x65753e3460538246,0x965269586574d18,0x3e3b4d1863b4cd29,0x8855616958625619,0x4cd344f8ed2907a1,0xa41e86215d84f63b,0x13d8ed334d13e3b4,0x4f8ed2907a188596,0x6216d84f63b4cd34,0x6334d15d4f8a41e8,0x4f8ed2909643574f,0x7a1c148f63b4cd34,0xa1885d613d8ed290,0x1e873433a4cd1e86,0xa4cd2187a433a4b4,0x3]) (lf 36 [0xb4a41e8621742770,0xd2c0d138430954c3,0xd13e3b4b1344f8e,0x164e0e9253a4cd2d,0x164f459383b4953e,0x5d4f8953e49c95a5,0xd1143b4cb345e059,0x6430e9253a4d5334,0x6444590c3b495141,0x1059911653859121,0x63b4d33449d14257,0x914344f8ed354d0f,0x3e3b4a420d0de94f,0x9084433d8ed334d1,0xcf63b4cd344f8ed2,0x2590db43b4cd2190,0xb4c52d10d143b4cd,0x5436d0ed334d13e3,0x450ed334c])) (br [v39,v98,v106,v122,v191,v318,v349] (lf 35 [0xb4a41e8681742770,0xa523d8ed334d13e3,0x3d894e92907a1cc6,0x7a436d0ed290d1e9,0x63b4cd34694ed290,0x50d3e3b4c52910d8,0x7a1c948f63b4cd31,0x63b4b434450ed290,0x644ed2907a1cd48f,0xc52910d863b4b434,0x63b4c52d10d143b4,0x695913b4a41e948f,0x5f61618ed334b443,0x6435753e2d07a188,0x1e87352450ed3349,0xb4a42590d5d3d8b4,0x8a41e86218185143,0xf63b4cd2590d5d4f,0x3574f62907a1cd48,0x62613d8ed290964,0x96435753e2907a1a,0x61cc6a523d8ed334,0x334961e90ce92909,0x5d1656538290d0e9,0x5d255e059594f895,0x15d4f8b434695]) (lf 36 [0xf8bf1e86a1882770,0x625564e9334d15d4,0x53e345753e25564f,0xe9334a42590de957,0x95383b495383a494,0xb458e9334915d4f8,0xf859143b494f6163,0x95b4166445986164,0xde91657459273d8,0xd4f8d15d4f8c5291,0x4f8b41e86d526d15,0x49143b4cd2590d5d,0x643574f62d07a1b9,0x1e86f52450ed2909,0x50ed334d13e3b4b4,0xd5d4f8b41e871524,0x1cd49143b4cd2590,0x587a433a4a425877,0x4e92909e343a4b42,0x5bce9290d1e93d89,0x5751125])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g48 : t6g48.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g49 : BankTree := (br [v39,v98,v122,v143,v213,v246,v349] (br [v39,v98,v115,v164,v276,v349,v436] (lf 35 [0x50a41e8731882770,0x434574f62c0d15b4,0x4f62557459593a4b,0x53e255e0595b1656,0x4d1a5166195d2557,0xe95751434574f635,0x190d5d3d8a420d0d,0xde93d894e9290962,0x2d0d1143b4a42550,0xa4a427896433d8ed,0xc3a494e92d0a4343,0x116430ed25450590,0x66a4599116538591,0xd2c0d12745095c41,0x895b43b4b4343d8e,0x34450ed2fcd1e93d,0xb4a42710d143b4cd,0x1b43b4a42790cf63]) (lf 36 [0x7514290731882770,0x95d3d8c52d10db45,0x345753e2907a1d54,0xb4a42590d5d3d8cd,0x6523d8ed334d13e3,0x2590d5d3d8a41e87,0x907a1dd48f63b4a4,0xd255753e2556cf62,0x50d5d3d8cd346955,0xa42590cf63b4a425,0xb4cd34694593e3b4,0x53e2d07a1e148f63,0x435753e290864357,0x87a52450ed33496,0x8a420d0d5d4f8a42,0xe9334962190d5d4f,0x955d1656538290d0,0x955d255e059594f8,0xe2fcd15d4f8b4346,0x895593a4cd345753,0x4f8d15d4f895593d,0x753e2d08a437a55d,0xf43574f62d08e435,0x5753e2d08])) (br [v39,v98,v122,v164,v199,v318,v349] (lf 36 [0xd8d523c7a1882770,0x15d4f8a42450d5d3,0x2d09343574f6334d,0xd143b4cd344f8ed,0xc290d0e93349e259,0x494e9334b4344e10,0x4f895383b495383a,0xe9253a4d5334d15d,0x590c3b4951416430,0xc416644594e16444,0xd8ed34cd12745095,0xd2710d3e3b4d5343,0x3a4a42790cf63b4c,0x5d4f895383b49538,0x74f6254f8ed334d1,0x443450ed334a2435,0x4e0b4345753e2c0a,0x165653e255745959,0x3e2ecd1a55749578,0x575]) (lf 36 [0xf8c72907a1882770,0x5345753e324d15d4,0x5753e38cd15d4f8d,0x383b4d16f4e0e934,0xe0f6345754c255bd,0x8430d15d530956f4,0xe255bc595d165653,0x53e444d15d165653,0x4e114345754c2557,0x165653e255745959,0x4e4d0d1a55749578,0x74595952d3834575,0xe4d16f155bd59255,0x55d5153e345754e4,0x45959538955d5309,0x4956f56495781657,0x191165d0597157])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g49 : t6g49.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g50 : BankTree := (br [v39,v98,v122,v180,v318,v349,v477] (br [v39,v98,v122,v180,v237,v318,v345] (lf 35 [0x753e2907a1882770,0xf459d91671059a95,0x45754e4fcd21d167,0x55d5594e345754c2,0x2191675c59a55749,0x6a5a52569591574d,0xb0435753e2d0ad43,0xd4f8f6345753e3b4,0x8bb2d10d5d4f8915,0x345753e2fcd15d4f,0x753e30cd15d4f8c0,0xe31cd15d4f8c5345,0x895593a4cd345753,0x354d15d4f895593d,0xd15d4f8da345753e,0x94e0e9345753e38c,0xd165653e25574595,0x15d16565383b4d15]) (lf 36 [0xf8ed2d07a1882770,0x46955d255e059594,0xe2557459594e0f63,0x1a55749578165653,0x4f90d345753e3e4d,0x27345753e450d15d,0xf929345e0595d4f9,0x8245753e4d0d15d4,0x53e4e4d15d155653,0x538955d4fd3e3457,0x25564555d558955d,0x165a059601657d5d,0x5e05970165ac596a,0x4599e16618598216,0x1d7166d059af1669])) (br [v39,v98,v130,v150,v205,v237,v246] (lf 35 [0x753e2d07a1882770,0xf059eb167a459dd5,0x5a1d1686459fd167,0x5d345e056221687c,0x50bf4369455a5619,0xd5d5393e345753e4,0x3d895593a4d53350,0xc3a4d15d4f89559,0xbd59255651425565,0x94509559430ed345,0x50c3d8d15d538955,0x5754e25565142556,0x345c55d255bd5925,0x754e4f8d15d4f914,0x6345753e3b4d5435,0x10d5d4f8915d4f8f,0x4e4f90de95753e45,0x1e9575]) (lf 36 [0xb4cd258821882770,0x8ed3349620d48f63,0x433d8ed3349c433d,0xf8f6345753e3b4a4,0xa219495d4f8915d4,0x2908e435753e2908,0x753e2908f43574f6,0x424d0d5d3d8cd345,0x3d8ed334d13e3b4a,0xe9253a4cd2909643,0x753e254e0ed254e0,0xd858ed163a4cd245,0x18593e16450ed253,0x9cf62571059b4166,0x34a2437a4595d164,0x53e314a4433d8ed3,0x6d059af5753e3457,0x2588a5277459d716,0x349623149143b4cd,0xf63b4d534450ed3])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g50 : t6g50.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g51 : BankTree := (br [v39,v98,v150,v191,v205,v237,v276] (br [v39,v98,v150,v164,v205,v237,v268] (lf 35 [0xb4cd2788c1882770,0xed2909623948f63,0x2790cf63b4b43445,0x349623d48f63b4a4,0xcf63b4d534450ed3,0x24148f63b4cd2790,0x5891523d8ed33496,0x49a25948f63b4cd2,0xed3349c43450ed33,0x53a4cd2909e433d8,0xe254e0ed254e0e92,0x8ed163a4cd245753,0x914163d8ed253d85,0x6256d05986164f85,0x1437a4595d1649cf,0x334a2433d8ed334a,0xa4cd2d0a443450ed,0x54e0ed254e0e9253,0x4e9354cd345753e2,0x450590c3a49]) (lf 36 [0xb4cd290961882770,0x44594e16444590c3,0x4cd12745095c4166,0x13e3b4d5343d8ed3,0x3b4e334450ed384d,0x14254e10c3a4d13e,0x30ed3452d38254e1,0xb4e0953845095384,0x10c3d8d14e4e4954,0x4f914344e10c244e,0xad435754e4f8d15d,0xd334b043450ed334,0xccf63b4d3343d8e,0x3d858ed163a4cd2d,0x618593e16450ed25,0x57459273d895b416,0x433d8ed384d1e916,0x3d8ed334bb])) (br [v39,v98,v150,v205,v233,v268] (lf 36 [0xb4cd2fc961882770,0xd143b4cd30d0d143,0x31d0d143b4cd3150,0xb4cd3250cf63b4cd,0x1143b4d13350cf63,0x3a4d5243d8ed34cd,0x3d8ed253d858ed16,0x5986164f8591416,0x4595d1649cf6256d,0x364d0f63b4d8347a,0xd1143b4da34450ed,0x43b4de34450ed374,0x4e134450ed380d11,0x34450ed388d1143b,0xd8ed390d0f63b4e3,0xd398d0f63b4e5343,0xd0f63b4e7343d8e,0xc3b4e9343d8ed3a,0x1416430f62545059,0x1]) (lf 36 [0x30e9334961882760,0x6430f63b4d114154,0x4459711653859111,0x59fd1678859c4166,0x950c15450f925874,0x5914254445514434,0x592b164a45927164,0x5d16538593e164e4,0x1660859711657c59,0x6d059af166445986,0x859de1677459c416,0x7ac59e91678])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g51 : t6g51.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g52 : BankTree := (br [v39,v106,v115,v150,v164,v237,v401] (br [v39,v98,v180,v197,v237,v318,v349] (lf 35 [0x50ed334961882770,0x745a191686059fd4,0x18954e155393e258,0x5711b42564455916,0xd1649d143d8d1c41,0x14349d14247a4595,0x3b4d3333d8ed354d,0xd0f63b4d93550cf6,0x83d8ed343d8ed384,0x4cd2789a528645a1,0xed334a427148f63b,0x7948f63b4cd333d8,0x8cd433d8ed334a22,0xdd3d8ed343d8ed37,0xf8c52d0a45277859,0x5436d15d4f8d15d4,0x4f914345753e324c,0x14435754e4f8d15d,0xd5393e436d15d4f9,0x1c46d15d346d15]) (lf 36 [0xf8ed314b41882770,0xe245753e3d8d15d4,0x2907a1cc68615753,0xd8ed2909643574f6,0xd5d3d8a41e876523,0x1e948f63b4a42590,0xb4a4433d8ed33496,0x15d4f8f6345753e3,0x334a4259495d4f89,0x84f63b4cd333d8ed,0xd5d4f8a41e86d1a9,0x1cd48f63b4cd2590,0xa4f6253a4a42587a,0x557459593a4a4347,0x55e0595b16564f62,0x5166195d255753e2,0x8bf34574f62d0d1a,0x34574f6334d15d3d,0xb4a42550de9574f6,0xd163a4a4258ccf63,0xe16450ed253d858e,0x618593])) (br [v39,v115,v117,v122,v164,v246,v349] (lf 35 [0xb4a4258731a82770,0xd895b41669459913,0xfcd1e91657459273,0xcf63b4cd343d8ed2,0x3b4d15d3d8c52910,0x49b4574f6346d15d,0x443618ed334961e9,0x574ed345753e314a,0x3e346955d3d8d1a5,0xd1a5166185982575,0x5949a51569586574,0x4c543618ed334a42,0xf63b4cd433d8ed33,0xa452618558616608,0xe3d8d15d4f8ed314,0xc6d615753e245753,0x9643574f62d07a1c,0xa1cc6f61450ed290,0x3b4b434450ed2907,0xd8b41e8731c584f6,0x5143b4a42590d5d3,0xf63b4a41e8741cd8]) (lf 36 [0xd8a41e8751cc2770,0x8f63b4a42590d5d3,0x436195d2907a1dd4,0x14a443618ed29096,0x4a42187a52574f63,0x913b4a42590d8657,0x909e43618ed2d0d1,0x95d2d0a443618ed2,0x3b4d15d3d8c93461,0xd191574f6346455d,0x74d186166095d450,0x4f6314b443645865,0x3d8d186574ed3457,0x246785986166095d,0xb4a425886526195d,0x95d3d8c52910d863,0x43618ed2909e2594,0xb4c534618ed2d0a4,0xe343d8ed324d1143,0x3d8ed394d1143b4d,0x8245095913d8ed34,0x9161895911661859,0x64455])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g52 : t6g52.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g53 : BankTree := (br [v48,v56,v66,v122,v164,v295,v390] (br [v42,v48,v82,v98,v164,v295,v436] (lf 35 [0xb4c52d0961cc2770,0x8ed314a427948f63,0x29148f63b4de343d,0x24c543574f6314b4,0x15d450ed34574f63,0x314b452575143d8d,0x855d3d8915d3d8ed,0x1865753e290861e9,0x2d0a45269586574d,0x9586574d1865753e,0x64369591574ed436,0x4f9144369591574f,0xda56195d346195d,0x6574d1865754e4f9,0x695916195d436458,0x7069591246a5a525,0x92d07a188420c028,0x574f62d07a18948e,0xf8ed2d07a1884261,0xa5c1143b4cd344,0x253a4a41e8621483,0x49b43b4a4347a4f6,0xa70450ed29096189,0x52907a188420c02,0xa4f6253a4a420cd1,0x6253a4a41e868437,0x7a4f]) (lf 36 [0x9ca4188520c02a70,0x4f62908318949b44,0x5249d14290964357,0xe5855d3d8a41e868,0x894e92907a188420,0xf62907a18949e93d,0x72d07a1884261574,0xdc127450cd344f92,0x9d14314a4108300a,0xca4188420c02c704,0x8649ca41e90db449,0x985273d8c52910d,0x5c13e49ca41e8621,0xa4b41e862108300b,0x443450ed314a4433,0x18852523d8ed314b,0xd1e93d894e92907a,0xd2907a436d0ed290,0x3d8ed314a443618e,0xd5d3d8b41e86252,0xa1c549143b4a4259,0x1884261450ed2907,0xb4cd344f8ed2d07a,0x621083c0b9c1143,0x272907a436d12729,0x72907a1884261619,0x1e8621082f705392,0xe8621758527450a4,0xcf62d0d127450a41,0x18985143b4bf3449,0xc1c17849d142907a,0x6d12729062108380])) (br [v48,v60,v122,v164,v295,v349,v390] (lf 36 [0x9ca41e8420e03070,0xca4188420e585864,0x8649ca41e90db449,0x64907a188420f185,0x5b4166b924290d1e,0xcbf3484059ae49c9,0x167a5b449cd1b449,0x5981490a41e90e04,0x9cbf346052725618,0x4167a58649cd1864,0xcd18649cc52910e0,0x1494a10166d18649,0x885d526d12729062,0x2043d894e92fc7a1,0x3b4bf346d127290d,0xd18649ca41e90db4,0x41e86252618ed2fc,0x5e0f62fcd159490a,0xa42590e045e0f634,0x9c95243d895243a4,0x44349cf62fcd1b44,0x6d178256d15d49ca]) (lf 36 [0x75272907a0f03070,0x20fd85865e095865,0x14948e92d07a1884,0xa4f6253a4a41e862,0xa18949b43b4a4347,0x2909643574f62d07,0x90621484061450ed,0x7a1885d526d1272,0xf62d07a18948e92d,0x149d1429096435e0,0x49d142907a188416,0x99241e8621484261,0x46d059ae490a4347,0xa41e90db449cbf3,0x49cbf34618598149,0xd127290621814986,0x152619272907a436,0x1e90ce92d07a1886,0x50ed30cd1863b4b4,0xdb449ca41a062524,0x290d1e64907a1a90,0xae49c95b4166b924,0xd1b449cbf3484059,0xdd0e04167a5b449c,0xca41e10db449ca41,0x1c449])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g53 : t6g53.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g54 : BankTree := (br [v48,v66,v98,v122,v164,v295,v452] (br [v48,v66,v98,v122,v164,v282,v295] (lf 35 [0x50a41e4621083070,0x43449d142fcd1274,0x490861e90e0449d1,0xa3343a4b4224d1e6,0x649105290d127450,0x549d06254a059271,0xa2549d092549d082,0x10c2549d0b2549d0,0xc952743895271649,0x4449527440952743,0x2549d122549c5924,0x2516491142549d13,0x164cc59271649859,0x45495ca166005954,0x27460952745c9527,0x12746495]) (lf 36 [0x68a41e8621083070,0x7470952746c95274,0x5274789527474952,0x49527480952747c9,0x48c9527488952748,0x16538594b4909527,0x644598f165c4596f,0x459fb1671059c116,0xc5946164c527257f,0x94e16530594b1651,0x1663c598c165f85,0x66f059a916644599,0x1c21670459bd1])) (br [v48,v66,v98,v122,v180,v295,v334] (lf 36 [0x9ca41e8621083070,0x94d2141676459c44,0x127450a63449d142,0x450a83449d1429cd,0xaa3449d142a4d127,0x449d142acd127450,0xe92c0d127450af3,0x49d1125490f62549,0x273d8b23449d1425,0x90f625490e92d0d1,0x3095274149525164,0x549d112549c59244,0xe164e12425491142,0x6604595f16564593,0x9859b4166b859861,0x1fd167ec59eb167]) (lf 36 [0x9cb41e8621083070,0xf8d1c416644594e4,0x5223b4bf34450ed2,0xc592443095274149,0x49d132549d112549,0x1653927254911425,0x27450c0347105991,0x50ca3449d14304d1,0xc2549d05334d1274,0x5274449527164910,0x4594e49c95244509,0x490e9354d1c41664,0x2549d1425490f625,0xd127450d93453927,0xb490ed347ed243a4,0xd05347ed243d8d1f,0x204167e459e949])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g54 : t6g54.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g55 : BankTree := (br [v48,v66,v98,v134,v164,v295,v528] (br [v48,v66,v98,v124,v164,v276,v295] (lf 35 [0x9d081e8621083070,0x91679924430d2044,0x649c9603167ec59e,0x481059fb167a459e,0x33481059e949d113,0x79924450d20449d1,0x799272580c59e916,0x45a04167f059f916,0x129258785a181681,0x81178258112a2581,0x34811cb258119625,0x27347ec55fb79924,0xa5912581059e9539,0x1059e97109604167,0x8]) (lf 36 [0x50a41f0621083070,0xd27450a41f50d274,0x1fd0d27450a41f90,0x50a42010d27450a4,0xd27450a42050d274,0x20d0db449ca42090,0xf62549c59243a4a4,0x9527444952716490,0x18593e49c9527450,0xd8b03470859b4166,0xf3449cf62d0d1273,0x49cf6334d1273d8b,0x4381059e949cf634,0x90854349cf629084,0x4a4224864349cf62,0x2fc8a347a4f6253a,0xf628cd2043d894e9,0x9095ca3d8a43449c,0x66b127256d059ae4,0x75c59ae1])) (br [v48,v66,v98,v164,v197,v276,v292] (lf 36 [0x9ca4218621083070,0xf343d8ed2f8d2104,0x6d127334d1b449cb,0xb449cd20472cf634,0xd8a421d0e04167a5,0x1273d8a42210d273,0x29089433d8ed2fcd,0xd1143b4ad34710ed,0x63b4bb346d0ed2d0,0xd1c449ca42290cf,0xf63b4b9346d1272d,0xb4bf343d8ed2e8d0,0xd27450a422d0dc43,0x23d0d27450a42350,0x9ca42450dc449ca4,0x524430a42590db44,0xcd1c449c95244509,0x14314a34349d142f,0x910d273d8c93449d,0x9242d0d127450ac2,0x49d05314d1b4166b,0x4449527164910c25,0x127]) (lf 36 [0x50c5290621083070,0x6644594e49c95244,0x73d8c83485059c41,0x210166d127324d12,0x8d1c2166f5273b4d,0x414d1c2166f5273d,0x24430d1bd166d127,0x59ae49c95b4166b9,0x859b449d11346d0,0x56d059ae49114347,0x484059bd166b9272,0x127474d1b449d1c3,0x6d095c16b924346d,0x91256d14e49cd1c4,0x95c16b89610166d1,0x1059c26d095c46bc,0x7])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g55 : t6g55.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g56 : BankTree := (br [v48,v66,v106,v122,v164,v295,v528] (br [v48,v66,v101,v122,v164,v276,v295] (lf 35 [0xd127290621083070,0x5711b62585059d96,0x672dc42570855bd1,0x7859d71673459cc1,0xc90e148409610167,0x4c52d10d273d8c52,0x45095243d895243a,0xed346b9243a4d127,0x46b9243d8d1ae490,0xed314be436b9242,0x2fd0cf63b4c93445,0x31c43b4d127450c5,0x449cd1b449d14347,0x49d14334c543711b,0x4381059e949d1434,0xe04167a5b449d14,0x281059e9711b449d,0x14927450a41e8635,0x49d142907a19]) (lf 36 [0x50a41e8651083070,0xd142907a19949274,0x523d8ed2d08a4349,0xa14927450a41e867,0x52716490e92907a1,0xd112549c59243d89,0x4f9272549d142549,0xd1b416640598616,0x273d8b43449cf62c,0xd8cd3449cf62fcd1,0x4167a5273d8d1273,0x10d273d8a420d0e0,0xf6320d1273d8c529,0xd8d1b449ced3449c,0x9526d127246d1273,0x1a949273d8a41e86,0x10f6253a4bf1e86d,0xd2fcd1b449ca4348,0x6d12729073436d0e,0x8616605242907a43,0x694598149c95])) (br [v48,v66,v109,v122,v180,v295,v390] (lf 35 [0x9ca41e86a1083070,0xd34619272fcd2104,0x811963d8d18649cc,0x4381059e96192734,0x14a44349cf6314a3,0x43d8952716490e93,0x93e49c9527450952,0x166d05991166185,0xcf634841273b4d21,0x256d18249cd21049,0xb46589610166d186,0xb44384056106d095,0xd314be4349cf6314,0x49cf6314bf433d8e,0xf63449cf6334c543,0xe86b5281059e949c,0x4a42290d273d8a41,0xf62907a1b148f63b,0xb548f63b4bf3449c,0x645272907a1]) (lf 36 [0x9cb41e86d1083070,0x8343d8ed2dcd1864,0x644ed2fcd0f63b4b,0x87433d8ed2d08043,0x4314a4433d8ed290,0x49cf6314b44349d1,0x7052450ed314bf43,0xa1cd4927450a41e8,0x314a443645272907,0x9ca41e8775249d14,0x9273d8c52910d864,0x5261927290861e14,0xd0d8649ca42087a,0xa42190d8649ca42,0x6052725618598149,0x8649cd18649cbf34,0x9ca42450e04167a5,0x981490b42910d864,0x4d127450c2346185,0x8649cc9346452731,0xd19016631273b4d1,0x14d19016631273d8,0x4430d18c16619274,0x6052])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g56 : t6g56.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g57 : BankTree := (br [v48,v66,v164,v295,v390,v528,v532] (br [v48,v66,v122,v191,v295,v390,v401] (lf 35 [0x910c2907a1083070,0x4618598149c95864,0x434640598649d113,0x5272561859814911,0x61927460d18c1660,0x81490d18649d1934,0x392734645862563d,0x1608958f60495865,0x9166445990618959,0x161c96141671059a,0x6644959015630559,0x669459981665c599,0x181490e92d10e101,0x490f634605243b4d,0xed2fd0d814909181,0x61927450d197644]) (lf 36 [0x19272fc7a1083070,0x9e9619274510d916,0x7a59161927438105,0x273b4a420d4a0416,0x9c918649cf634619,0x8ed2908921949864,0x34619272908a4361,0x9ca423d0d863b4bf,0xd8649ca42590d864,0x314d1273d8c22910,0x59af619273461927,0xa45284059cb166d0,0x93150d27450c530c,0x645273b4d18649cc,0x27450d19149cf634,0x9616644598616609,0xd91156458649cd1,0x73d90e10645273b5,0x619274510e106452,0x91619274384059b4,0x1c46d09610166d1])) (br [v48,v82,v98,v122,v138,v191,v233] (lf 36 [0x418649ca41083070,0x210d861064492148,0x1118527450a41e86,0x158527450a41e862,0x98527450a41e8621,0x8527450a41e86211,0x527450a41e86211d,0x27450a41e8621218,0x13d8ed2d07a1b549,0x49d142907a188496,0x9d142907a1884a61,0xe92907a1884e614,0x49d1125490f62549,0x273d8b03449d1425,0xd8bf3449cf62d0d1,0x9273d8a420d0d273,0x6149cf62907a1a14,0x149cf62fc7a1884f,0x49cf62907a188516,0xa4bf1e8621745261,0xf1e90db43b4bf343,0x1e86218549863b4b,0xa4347a4f6253a4a4,0x72906a18949b43b4,0x3a4bf1e86d436d12,0xb449ca434810f625,0xfc79436d0ed2fcd1,0x4a42247a4349cf62,0x7a4f6253a]) (lf 36 [0xfc8a1e8621483070,0x9290d2043d894e92,0x52616490f625490e,0xc592443095274149,0x491142549d112549,0x564593e164e12425,0x45971165bc595f16,0x9b4166b859861660,0x94e49c95eb167985,0xcf62c0d1c4166445,0x49c59243a4b43449,0x2549d1425490f625,0x346d05986164f927,0x90e92fcd0f63b4be,0x127164])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g57 : t6g57.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g58 : BankTree := (br [v48,v86,v109,v122,v164,v237,v246] (br [v48,v82,v98,v164,v197,v233,v292] (lf 35 [0xa4bf1e8621483070,0x55e059243d895293,0x6164f9272549d142,0x1273d8c0346d0598,0x490f625490e9334d,0x273d8d53449d1425,0x90e93449cf6364d1,0xb4d203167a459e64,0x9e6490f634799243,0x2044a49603167a45,0x9204167a527450d,0x273d8a420d0de649,0x250db449ca42190d,0x8ed2b4d1b43b4a42,0x346d1272908a433d,0xa4a42590db43b4bf,0x62fcd1243d895243,0x6d1272d0a44349cf,0x1b449cbf34]) (lf 36 [0xa4c5290621483070,0x745095243d895243,0x1b4166b9243a4d12,0x8d1b4166b9243b4d,0x450d1b4166b9243d,0xb4156b924246d127,0x11b4256d12949cd1,0x73d8c52d10dcc167,0xd0cf63b4c52f90d2,0x273b4d1273d8c52f,0x31b4256d129256d1,0x449c91b449cf6347,0x49cf62907a1a149b,0x49273d8c52906a52,0xa34619272907a1b5,0x618ed2fcd0f63b4a,0xa4433d8ed2908043,0xd314bf4349cf6314,0x490e92907a523d8e,0xf634605243b4d181,0x5585814909181490,0xf63b4a41e86d1])) (br [v48,v93,v98,v122,v191,v233,v276] (lf 36 [0xb4a41e86d1583070,0x4bf1e86216584f63,0xa41e86217184f63b,0x13d8ed2d0d1143b4,0x3a4bf1e86a1885d6,0xb449ca434810f625,0xe86d436d0ed2fcd1,0xed2fc79433a4b41,0x253a4bf2187a4345,0x951e3b4a434810f6,0x9c59244309527414,0x549d122549d11254,0x1165392725491142,0x1273d8b034710599,0x2fcb43449cf62c4d,0x1649c59243a494e9,0x2581059243d89529,0x86164f9272549d14,0xd0f63b4b9346d059,0x430e92fc]) (lf 36 [0xa4bf1e8621743070,0x6444590c3b495143,0x44594e1644c59121,0x34d12745095c4166,0x1273d8d53449d143,0x450ed34450ed364d,0x1434811143d8d204,0xa5292581059e949d,0xf3449cf629083437,0x3d8a42110cf63b4b,0x86433d8ed2fcd127,0x43b4bf346d127290,0x10d143b4bf2590db,0x14314d1b449cb429,0x9cd1b449d143449d,0xed2fcb443711b44,0x2fd0d273d8c5346d,0xd1143b4d1143b4c5,0x41e86852711b4256,0x3d8ed2fcd1273d8a,0xe92907a1b46a52])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g58 : t6g58.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g59 : BankTree := (br [v48,v98,v122,v164,v261,v295,v365] (br [v48,v98,v109,v150,v191,v237,v276] (lf 35 [0xd87a1b46a1743070,0xa436d0ed290d1e93,0x3b4bf34619272907,0xd273d8c52910d86,0xa1ad48f63b4c52fd,0x1e86d523d8ed2907,0x18ed2d0d1913b4a4,0x443450ed314a4436,0x2187a523d8ed314b,0x18ed2fcd18649ca4,0xd34619272d0a4436,0x61927450d197644e,0xbf2d10d916192734,0x6450ed2fd0d863b4,0x8621798591618958,0xf62d0d127450a41e,0x62d07a188616149c,0x450ed2909643574f,0x65242907a1a86261,0x83d8d1783d8bf345,0x490e929096438117,0x346d12725490f625,0x75272910d273d8bf,0xa1b549b45e095b45,0x29096435e0f62d07,0x49d14]) (lf 36 [0xb4bf2586d1883070,0xd142907a1bd49143,0x59490a42187a5249,0xe0f6345e0f62fcd1,0xd5d3d8b42250e045,0x2590d27450a424d0,0x59244309527414a4,0x91142549d112549c,0x1059911653927254,0x43d895243a4b4347,0xd142fcd127450952,0x450d127450cd3449,0xa42790e04167a527,0x5095243d895243a4,0x62d0d1c449c95274,0x90d273d8bf3449cf,0xf62d0d127450a428,0x910d143b4bf3449c,0xd243a4d159490b42,0x3d8d16f490ed345b,0x15d49d05345bd24])) (br [v48,v98,v122,v164,v295,v376,v452] (lf 36 [0x9d052907a1883070,0x849d06345e0596d4,0x95d1656524430d17,0x95949c9576165bc5,0x1345e0596f165745,0xd12345e0595d49d1,0x1656524450d17849,0x1656527255d8595d,0x5e45978165c0596d,0x5e1292578c59dd16,0x255e155255e12a25,0x59490d2041665978,0x754e49cd16f155bd,0x1059915749578165,0x64578257]) (lf 36 [0xe1272907a1883070,0x959490e92d10dc45,0x5243b4d176165745,0x5745959490f63456,0x450d1784a4957616,0x5949091781657527,0xd8d178450ed2fd0d,0x95d49d14345e1143,0xcd4357529255e05,0x3b50d78165752745,0xe1143d90e045e114,0x9e9575274510e045,0x204167a578258105,0x2909620d4a045e09,0x9cf62909c4349cf6,0x816575273d8a4434,0x5e1273d8a4211497,0xd5d3d8a42248652,0x424d0d5d3d8bf229,0x3a4a42590d273d8a,0x49c5924])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g59 : t6g59.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g60 : BankTree := (br [v48,v106,v122,v150,v164,v295,v390] (br [v48,v98,v150,v164,v197,v276,v295] (lf 35 [0xd8a4258861883070,0xe49c952745095243,0x471059b416618593,0xcf6334d1273d8bf3,0x81059e949cf63449,0xa2436d1272909e43,0x63b4bf3449cf6290,0xc59dd49cf62910cf,0x5e095b4575273478,0x50ed2909622549b4,0x42790cf63b4b4344,0x2909622948f63b4a,0xd1273d8b43449d14,0x62909e43450ed2fc,0xd48f63b4bf3449cf,0x915249d142909623,0xe25949273d8a4258,0x490f625490e92909,0xbf2890d273d8bf34,0x7450ad2910d143b4,0xf625490e92d0d12,0x127450bf3449]) (lf 36 [0x50c5290961883070,0x93449cf6324d1274,0x4d1244509524430e,0x2549114254910c3b,0x9524430f63471127,0x3091c449c9524450,0x949c952445091244,0x471059b4164ac592,0xf4371055c46d1273,0x8d1291649d143b4b,0x5249d142449d143d,0x9148f63b4bf2889e,0xd781657527450c52,0x5e095b4575274510,0xd1c46d15d49d0db4,0x61e86861711b45e0,0x3d8a44349cf62909,0x6d1a985781657527,0x62fcd1783d8a41e8,0x49cf62909643574f,0xf63b4bf34])) (br [v57,v66,v98,v122,v191,v246,v295] (lf 35 [0x9ca42587a1a83070,0x1965e0f62910d864,0x61978256195d49cd,0x49273d8c52909652,0x816575273d8c5291,0x57527290861e9857,0x1429149865e09586,0x361978256195d49d,0x9783464586575274,0x7a188420c9c19161,0x2108337049d14290,0xd1c127450a41e86,0x49d142907a18842,0x450a41e862108357,0x907a188420d9c127,0x4b41e86d5249d142,0xa41e86d14984f63b,0xa188420ddc0f63b4,0x2d08a4349d142907,0xe86210838703d8ed,0x8420e5c13e49ca41,0x2716490e92907a18,0x112549c59243d895,0xf9272549d142549d,0xd1b416618594c164,0x73d8b43449cf62c0,0x12]) (lf 36 [0xd8bf1e8621083970,0x33449cf6334d1273,0x7a5273d8d1273d8d,0x273d8a420d0e0416,0xb4d1273d8c52910d,0x1b449cf6346d1273,0x2907a1a149b449c9,0x9ced2907a5249cf6,0x724619273d8d1864,0x2907a1884e616192,0x907a188526149cf6,0x7a1885d6149cf62,0xf63b4bf3449cf629,0x73d8a42587a18984,0x595d49cf62910d2,0xa41e8621083a705e,0x449cf62fcd1273d8,0x862175860449cf63,0x420edc0f63b4bf1e,0xc7049cf62907a188,0xe92907a188420fc3,0xd0ed290d1e93d894,0x252618ed2907a436,0x2590d5d3d8a41e86,0x884210184f63b4a4,0xca41e90db449ca41,0xa41e862175498649,0x7a4f6253a4])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g60 : t6g60.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g61 : BankTree := (br [v63,v76,v98,v122,v180,v237,v246] (br [v60,v66,v98,v164,v295,v318,v436] (lf 35 [0xb4a41885d1003c70,0x9863b4a41e90db43,0x435e0f62907a1894,0x88416149cf629096,0x8426149cf62907a1,0x7a436d1272907318,0x64e12425550f6290,0x64e0593649c953e1,0xe49cb43475c59a51,0x8ca344f9272fcd13,0x16490e9334d1273d,0x2745095243d89527,0x8616538593e49c95,0xd13e49cd5346d059,0x849cf63449cf6364,0x9e94f927348785a1,0x49cf62908d438105,0xa4436d1272908f43,0x449ccd344f927314,0x6d13949cd1b]) (lf 36 [0xf927290621083c70,0x76d095b455495b44,0x149273d8cd3150dd,0x735249cf62907a1c,0x52910d8649ca41e8,0x2908f1e949273d8c,0x1927334a44361927,0x64f895864e527346,0x5a56189586554958,0xf63b4a41e8621718,0xe49ca41e86217584,0x8cd344f8ed2fcd13,0x613d8ed364d1273d,0x44f927290961e862,0x4f62910d273d8cd3,0x165753e49cd17855,0x595d49cf63350d78,0x73d8a42588f525e0,0x2907a188420f5c12,0xb4a41e86d5249cf6,0x7a188420f9c0f63,0xed2908a4349cf629,0xd2907a1885d613d8,0x1e8621083f703d8e,0xf8ed2d0d14e3b4a4,0xd354d1143b4cd344,0x2907a1884c613d8e,0x450ed])) (br [v66,v97,v98,v122,v180,v237,v318] (lf 36 [0xb4b41e8621303f70,0x4a41e86214984f63,0x613d8ed334d13e3b,0x3d8ed2907a1885b,0x49ca41e862108407,0xcd344f9272d0d14e,0x349cf6354d127450,0x86c523d8ed290884,0x6214984f63b4a41e,0x6334d13e49ca41e8,0x3d8ed290814349cf,0x84f63b4a41e86752,0x4f63b4a41e862165,0xf63b4a41e8621698,0xe3b4a41e86217584,0x4cd344f8ed2d0d14,0x703d8ed354d1143b,0x7450a41e87318841,0x49cf62907a1dd492,0x9cf62907a1cc6a61,0xa41e86212c42704,0xcd1e862131852745,0x41e8621498527450,0xcb4344f85938490a,0x344f9272fcd13e49,0x85243d895243a4cd,0x13e49cb41e862175,0x1cc5f6149d14334d,0x88606149d142907a,0x873524f9272907a1,0x1273d8a41e]) (lf 36 [0xb4b41e8621844270,0x352450ed334d13e3,0x2d0d1143b4a41e87,0x907a1a062613d8ed,0xca41cc6a524f9272,0x38490a41e90db449,0xa5164e127254f859,0x9cbf344f9272d0d1,0x625490e9334d13e4,0x927344f92725490f,0x314a44381059e94f,0x49b44f927344f927,0xd344f9272d07a1b5,0x2907a1b94927450c,0x9ca41dc735249d14,0x527414a41e90db44,0xd112549c59244309,0x5392725491142549,0xd1c4166a4599116,0x25490f625490e92d,0x127450bf3449d14])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g61 : t6g61.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g62 : BankTree := (br [v66,v98,v122,v164,v295,v327] (br [v66,v98,v122,v164,v180,v292,v312] (lf 35 [0x50cd1e8731884270,0x4167a527450d1274,0x90d273d8a420d0e0,0xc52910db449ca421,0x46d127450d127450,0x7a1d949c46d1273,0xa41e8775249cf629,0xd8cd34694593e49c,0x927290861e149273,0x3e49ca42087a524f,0x190d3e49ca420d0d,0x7254f85938490a42,0x9272d0d1a5164e12,0x334d13e49cbf344f,0x2725490f625490e9,0x1059e94f927344f9,0xd344f8ed2d089438,0x49cb42290d143b4c,0x8e4349d14334d13e,0x72908f4349d14290,0x50d27450cd345392,0xf6334d13e49ca424,0x49c]) (lf 36 [0x90b42907a1884270,0xe49cc9344f859384,0x114254910c334d13,0x49ced34539272549,0x4749cf6345305947,0x593e49d053453059,0xf859384910c3451c,0x44d13e164e127254,0x4450d14c164f9274,0x93849c953e164e12,0x927480d1a51651c5,0x490d13e49d21344f,0x27345393e2552d38,0xf8954e4e4954b4e1,0xa4599116538594c4,0x393f2576459c4166,0x5])) (br [v66,v98,v122,v205,v268,v292] (lf 36 [0x1d272907a1884260,0x585955538954c155,0x59d7166945957165,0xa5a5256959125864,0x625490e9334b4436,0x85938490e934490f,0x4f85938490ed344f,0x344f85938490f634,0x5538490913e49d14,0xf8953e4a527344f8,0x7450bf43558594e4,0x50d4e4f927344f92,0x243d895243a4d533,0x9114254910c3a4d1,0x44509524430ed344,0x10c3d8d14e49c952,0x5392725491142549]) (lf 36 [0x910c3347a1884260,0x64a5272549114244,0x9cd14e164f8592b1,0x74510d4e155393e4,0x9274381059e94f92,0x20d4a04167a54e4f,0x9cf6344f9273b4a4,0x9219493e49c913e4,0x3b4cd344f8ed2908,0xd13e49ca42290cf6,0x73d8cd344f8ed2fc,0xd0d273d8a42390d2,0xf6334d13e49ca423,0x34f927290964349c,0x927344f927314a44,0xc59cb166d059af4f,0x3e49cc9314a45275,0xf927344f927450d1,0xdb44f9274510d4e4,0x6d095b45393e49d0,0xd8a41e8731a185c4,0x1273])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g62 : t6g62.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g63 : BankTree := (br [v82,v93,v98,v122,v191,v237,v318] (br [v66,v106,v164,v197,v246,v295,v318] (lf 35 [0xd8a41e8761a04270,0x9273b4a41e949273,0x49c913e49cf6344f,0x9ca41e86d1a9853e,0xd344f8ed2fcd13e4,0x2907a1cd49273d8c,0x243d8952716490e9,0x593e49c952745095,0xb416694599116618,0xd8bf3449cf62d0d1,0x63449cf6334d1273,0x4a44381059e949cf,0xb449ced3449cf631,0xd127246d1273d8d1,0x13e49cc52907a526,0x49cf634695273b4d,0x86166093e49cd1a5,0xa561895a51665859,0x9ced314a45269455,0x13e4]) (lf 36 [0x9cf6314a41a84270,0x31b5853e49c913e4,0x2d0d127450a41e87,0x85143b4bf3449cf6,0x527450a41e8731c5,0x8649ca41e8771cd8,0xe949273d8c52910d,0x4a44361927290861,0x273d8c93449d1431,0x9cf634645273b4d1,0x61660927450d1914,0x649cd19616644598,0x4a42194991156458,0xc9314a45249cf631,0x449d143b4d1273d8,0x5274509127450f63,0x864f927290861e98,0x9ced29149a561895,0x59149cf643695914,0x256193e49d144369,0x194e4f9274369586,0x5645863464586256,0x1a564491a969495a,0xf62907a1cc62145c,0x49c])) (br [v93,v98,v122,v180,v237,v295,v318] (lf 36 [0xb4bf1e8621745270,0x4a41e873185853e3,0xa41e87318984f63b,0x5095243d895243a4,0xf3449cf62d0d1274,0x3a4a41e949273d8b,0xd138490ed344e124,0x14e124244e1243d8,0x49cf62907a1cc6a6,0x9cf62907a1cc6d61,0x2171c0f63b4bf344,0x34450ed2907a1cc6,0x907a1dd48f63b4b4,0x7a1cc6a613d8ed2,0x6a1885d703d8ed29,0xd2fcd13e49ca41e8,0x549273d8cd344f8e,0xcd344f8ed2d07a1b,0x42907a1cd49143b4,0xcd1273d8b43449d1,0xa42187a52450ed2f,0x44f8ed2fcd13e49c,0xcb42910d273d8cd3,0x3449d14334d13e49,0xf927450d156538ed,0xf2d10d4e4f927344,0x49cf6334d13e3b4b]) (lf 36 [0x9ced2d07a1885d70,0x64f8953e4a4953e4,0x927244f9273d8d15,0x34450ed334bf434f,0xd4e4f8953e450ed,0xd364d1273d8d5335,0x45927450ed34450e,0x4509127450f6344a,0x84f63b4d93550d27,0x13e3b4a41e86d1a9,0x1e873523d8ed334d,0xd8ed2fcd1273d8a4,0xed2907a1cc6d613,0x189c0f63b4b43445,0x65753e49ca41e86a,0xa42587a1cd85781,0x5d49d142910d2745,0xd8a425886525e059,0x927290861e985273,0x450a4525e0595d4f,0x27435e0595d4f927,0xa9c178165754e4f9,0x49cf6290961e8731,0x7816575273d8a443,0x1])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g63 : t6g63.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6_0 : BankTree := (br [v39,v48,v98,v122,v180,v246,v349] (br [v25,v48,v98,v122,v292,v345,v486] (br [v25,v39,v66,v122,v391,v421,v489] (br [v25,v39,v48,v82,v164,v385,v430] (br [v21,v78,v98,v122,v164,v295,v318] (br [v21,v39,v66,v98,v122,v205,v261] t6g0 t6g1) (br [v25,v39,v48,v66,v98,v485,v528] t6g2 t6g3)) (br [v25,v39,v48,v191,v196,v246,v349] (br [v25,v39,v48,v122,v164,v349,v400] t6g4 t6g5) (br [v25,v39,v66,v98,v225,v436,v489] t6g6 t6g7))) (br [v25,v39,v113,v150,v205,v237,v390] (br [v25,v39,v98,v122,v312,v345,v535] (br [v25,v39,v93,v115,v164,v237,v528] t6g8 t6g9) (br [v25,v39,v98,v150,v205,v237,v421] t6g10 t6g11)) (br [v25,v48,v66,v100,v164,v295,v436] (br [v25,v42,v98,v150,v205,v246,v295] t6g12 t6g13) (br [v25,v48,v66,v197,v295,v390,v489] t6g14 t6g15)))) (br [v39,v48,v66,v98,v163,v237,v532] (br [v25,v93,v98,v122,v164,v292,v312] (br [v25,v66,v98,v122,v166,v295,v318] (br [v25,v48,v122,v164,v295,v376,v385] t6g16 t6g17) (br [v25,v66,v106,v122,v164,v295,v421] t6g18 t6g19)) (br [v35,v93,v98,v122,v164,v237,v318] (br [v25,v98,v150,v164,v205,v233,v292] t6g20 t6g21) (br [v39,v48,v60,v122,v349,v390,v489] t6g22 t6g23))) (br [v39,v48,v82,v98,v115,v436,v489] (br [v39,v48,v66,v122,v180,v385,v507] (br [v39,v48,v66,v104,v122,v246,v486] t6g24 t6g25) (br [v39,v48,v66,v176,v237,v390,v436] t6g26 t6g27)) (br [v39,v48,v82,v109,v164,v197,v233] (br [v39,v48,v82,v98,v164,v237,v499] t6g28 t6g29) (br [v39,v48,v93,v98,v122,v213,v233] t6g30 t6g31))))) (br [v39,v82,v115,v164,v237,v390,v436] (br [v39,v66,v98,v121,v205,v237,v276] (br [v39,v48,v119,v150,v164,v237,v390] (br [v39,v48,v98,v150,v180,v233,v489] (br [v39,v48,v98,v139,v180,v246,v349] t6g32 t6g33) (br [v39,v48,v98,v164,v276,v345,v436] t6g34 t6g35)) (br [v39,v57,v98,v150,v164,v233,v246] (br [v39,v48,v164,v237,v349,v401,v528] t6g36 t6g37) (br [v39,v60,v98,v150,v205,v233] t6g38 t6g39))) (br [v39,v66,v106,v122,v205,v390,v489] (br [v39,v66,v98,v122,v401,v421,v489] (br [v39,v66,v98,v122,v205,v234,v276] t6g40 t6g41) (br [v39,v66,v98,v180,v237,v318,v430] t6g42 t6g43)) (br [v39,v66,v180,v197,v237,v421] (br [v39,v66,v115,v180,v197,v246,v349] t6g44 t6g45) (br [v39,v82,v98,v122,v164,v268,v312] t6g46 t6g47)))) (br [v48,v66,v98,v164,v295,v436,v473] (br [v39,v98,v150,v205,v237,v276,v509] (br [v39,v98,v122,v164,v318,v349,v425] (br [v39,v98,v115,v122,v164,v276,v347] t6g48 t6g49) (br [v39,v98,v140,v158,v205,v237,v246] t6g50 t6g51)) (br [v48,v66,v98,v121,v164,v276,v295] (br [v39,v115,v150,v180,v197,v237,v246] t6g52 t6g53) (br [v48,v66,v98,v122,v264,v295,v516] t6g54 t6g55))) (br [v48,v98,v134,v150,v164,v246,v292] (br [v48,v82,v98,v122,v191,v233,v297] (br [v48,v66,v122,v164,v268,v292,v390] t6g56 t6g57) (br [v48,v93,v106,v109,v122,v246,v489] t6g58 t6g59)) (br [v66,v98,v115,v122,v205,v276,v295] (br [v60,v64,v93,v98,v164,v237,v436] t6g60 t6g61) (br [v66,v104,v118,v122,v164,v246,v295] t6g62 t6g63))))))
theorem safe6 : Safe 6 t6_0 := certify 5 t5_0 t6_0 safe5 (mergeOK (p := [v39,v48,v98,v122,v180,v246,v349]) (mergeOK (p := [v25,v48,v98,v122,v292,v345,v486]) (mergeOK (p := [v25,v39,v66,v122,v391,v421,v489]) (mergeOK (p := [v25,v39,v48,v82,v164,v385,v430]) (mergeOK (p := [v21,v78,v98,v122,v164,v295,v318]) (mergeOK (p := [v21,v39,v66,v98,v122,v205,v261]) vfy_t6g0 vfy_t6g1) (mergeOK (p := [v25,v39,v48,v66,v98,v485,v528]) vfy_t6g2 vfy_t6g3)) (mergeOK (p := [v25,v39,v48,v191,v196,v246,v349]) (mergeOK (p := [v25,v39,v48,v122,v164,v349,v400]) vfy_t6g4 vfy_t6g5) (mergeOK (p := [v25,v39,v66,v98,v225,v436,v489]) vfy_t6g6 vfy_t6g7))) (mergeOK (p := [v25,v39,v113,v150,v205,v237,v390]) (mergeOK (p := [v25,v39,v98,v122,v312,v345,v535]) (mergeOK (p := [v25,v39,v93,v115,v164,v237,v528]) vfy_t6g8 vfy_t6g9) (mergeOK (p := [v25,v39,v98,v150,v205,v237,v421]) vfy_t6g10 vfy_t6g11)) (mergeOK (p := [v25,v48,v66,v100,v164,v295,v436]) (mergeOK (p := [v25,v42,v98,v150,v205,v246,v295]) vfy_t6g12 vfy_t6g13) (mergeOK (p := [v25,v48,v66,v197,v295,v390,v489]) vfy_t6g14 vfy_t6g15)))) (mergeOK (p := [v39,v48,v66,v98,v163,v237,v532]) (mergeOK (p := [v25,v93,v98,v122,v164,v292,v312]) (mergeOK (p := [v25,v66,v98,v122,v166,v295,v318]) (mergeOK (p := [v25,v48,v122,v164,v295,v376,v385]) vfy_t6g16 vfy_t6g17) (mergeOK (p := [v25,v66,v106,v122,v164,v295,v421]) vfy_t6g18 vfy_t6g19)) (mergeOK (p := [v35,v93,v98,v122,v164,v237,v318]) (mergeOK (p := [v25,v98,v150,v164,v205,v233,v292]) vfy_t6g20 vfy_t6g21) (mergeOK (p := [v39,v48,v60,v122,v349,v390,v489]) vfy_t6g22 vfy_t6g23))) (mergeOK (p := [v39,v48,v82,v98,v115,v436,v489]) (mergeOK (p := [v39,v48,v66,v122,v180,v385,v507]) (mergeOK (p := [v39,v48,v66,v104,v122,v246,v486]) vfy_t6g24 vfy_t6g25) (mergeOK (p := [v39,v48,v66,v176,v237,v390,v436]) vfy_t6g26 vfy_t6g27)) (mergeOK (p := [v39,v48,v82,v109,v164,v197,v233]) (mergeOK (p := [v39,v48,v82,v98,v164,v237,v499]) vfy_t6g28 vfy_t6g29) (mergeOK (p := [v39,v48,v93,v98,v122,v213,v233]) vfy_t6g30 vfy_t6g31))))) (mergeOK (p := [v39,v82,v115,v164,v237,v390,v436]) (mergeOK (p := [v39,v66,v98,v121,v205,v237,v276]) (mergeOK (p := [v39,v48,v119,v150,v164,v237,v390]) (mergeOK (p := [v39,v48,v98,v150,v180,v233,v489]) (mergeOK (p := [v39,v48,v98,v139,v180,v246,v349]) vfy_t6g32 vfy_t6g33) (mergeOK (p := [v39,v48,v98,v164,v276,v345,v436]) vfy_t6g34 vfy_t6g35)) (mergeOK (p := [v39,v57,v98,v150,v164,v233,v246]) (mergeOK (p := [v39,v48,v164,v237,v349,v401,v528]) vfy_t6g36 vfy_t6g37) (mergeOK (p := [v39,v60,v98,v150,v205,v233]) vfy_t6g38 vfy_t6g39))) (mergeOK (p := [v39,v66,v106,v122,v205,v390,v489]) (mergeOK (p := [v39,v66,v98,v122,v401,v421,v489]) (mergeOK (p := [v39,v66,v98,v122,v205,v234,v276]) vfy_t6g40 vfy_t6g41) (mergeOK (p := [v39,v66,v98,v180,v237,v318,v430]) vfy_t6g42 vfy_t6g43)) (mergeOK (p := [v39,v66,v180,v197,v237,v421]) (mergeOK (p := [v39,v66,v115,v180,v197,v246,v349]) vfy_t6g44 vfy_t6g45) (mergeOK (p := [v39,v82,v98,v122,v164,v268,v312]) vfy_t6g46 vfy_t6g47)))) (mergeOK (p := [v48,v66,v98,v164,v295,v436,v473]) (mergeOK (p := [v39,v98,v150,v205,v237,v276,v509]) (mergeOK (p := [v39,v98,v122,v164,v318,v349,v425]) (mergeOK (p := [v39,v98,v115,v122,v164,v276,v347]) vfy_t6g48 vfy_t6g49) (mergeOK (p := [v39,v98,v140,v158,v205,v237,v246]) vfy_t6g50 vfy_t6g51)) (mergeOK (p := [v48,v66,v98,v121,v164,v276,v295]) (mergeOK (p := [v39,v115,v150,v180,v197,v237,v246]) vfy_t6g52 vfy_t6g53) (mergeOK (p := [v48,v66,v98,v122,v264,v295,v516]) vfy_t6g54 vfy_t6g55))) (mergeOK (p := [v48,v98,v134,v150,v164,v246,v292]) (mergeOK (p := [v48,v82,v98,v122,v191,v233,v297]) (mergeOK (p := [v48,v66,v122,v164,v268,v292,v390]) vfy_t6g56 vfy_t6g57) (mergeOK (p := [v48,v93,v106,v109,v122,v246,v489]) vfy_t6g58 vfy_t6g59)) (mergeOK (p := [v66,v98,v115,v122,v205,v276,v295]) (mergeOK (p := [v60,v64,v93,v98,v164,v237,v436]) vfy_t6g60 vfy_t6g61) (mergeOK (p := [v66,v104,v118,v122,v164,v246,v295]) vfy_t6g62 vfy_t6g63))))))
def t7g0 : BankTree := (br [v5,v39,v48,v66,v98,v122,v180,v233] (br [v2,v39,v48,v98,v122,v180,v246,v349] (lf 52 [0x88420c0270640080,0x1e96187a357a5b41,0x1e910e9290961891,0xe8621094d86574a4,0x8a41e862533a4cd1,0xf63b4cd259115d4f,0x449ca4188420c188,0x9898649ca41e911b,0xc53e49ca41e86210,0x4b41e8621083009d,0xe92907a18852533a,0xd0ed290d5e93d898,0x15d3d8b41e862536,0x10989143b4a42591,0x34d53e3b4b41e862,0x8621083071450ed3,0x190060127450a41e,0x5e96d0621083009c,0x25862447a5861e8d,0x195d2907a443a4a4,0xce93347a18842536,0x445753e2907a1894,0x830623d8ed33496,0x7a446d127290621,0x7a18842626192729,0x20c027714f927290,0x1494ce92d07a1884,0xa4f6263a4a41e862,0xa1894db43b4a4357,0x2909644574f62d07,0xd07a1884262450ed,0x5143b4cd354f8ed2,0x142907a188420c1c,0x20c027064028049d,0x6187a357a5b41884,0x10e92909618911e9,0x21094d86574a41e9,0x1e862533a4cd1e86,0xb4cd259115d4f8a4,0xca4188420c188f63,0x8649ca41e911b449,0xe49ca41e86210989,0x1e8621083009dc53,0x907a18852533a4b4,0xd290d5e93d898e92,0x6d0e]) (lf 53 [0xd07a1883009c0280,0xed2909644574f62,0xed2d07a188426245,0xc1c5143b4cd354f8,0x49d142907a188420,0x88420c0270640380,0x1e96187a357a5b41,0x1e910e9290961891,0xe8621094d86574a4,0x8a41e862533a4cd1,0xf63b4cd259115d4f,0x449ca4188420c188,0x9898649ca41e911b,0xc53e49ca41e86210,0x4b41e8621083009d,0xe92907a18852533a,0xd0ed290d5e93d898,0x15d3d8b41e862536,0x10989143b4a42591,0x34d53e3b4b41e862,0x8621083071450ed3,0x190120127450a41e,0x5e96d0621083009c,0x25862447a5861e8d,0x195d2907a443a4a4,0xce93347a18842536,0x445753e2907a1894,0x830623d8ed33496,0x7a446d127290621,0x7a18842626192729,0x20c027714f927290,0x1494ce92d07a1884,0xa4f6263a4a41e862,0xa1894db43b4a4357,0x2909644574f62d07,0xd07a1884262450ed,0x5143b4cd354f8ed2,0x142907a188420c1c,0x20c027064058049d,0x6187a357a5b41884,0x10e92909618911e9,0x21094d86574a41e9,0x1e862533a4cd1e86,0xb4cd259115d4f8a4,0xca4188420c188f63,0x8649ca41e911b449,0xe49ca41e86210989,0x13])) (br [v10,v25,v39,v48,v122,v164,v349,v390] (lf 52 [0xe8621083009c0580,0x7a18852533a4b41,0x290d5e93d898e929,0xd8b41e862536d0ed,0x9143b4a4259115d3,0x3e3b4b41e8621098,0x83071450ed334d5,0xa0127450a41e8621,0xd8b41e8620c02701,0x83009c1901e015d3,0x861e8d5e96d06210,0x43a4a425862447a5,0x842536195d2907a4,0x7a1894ce93347a18,0xd33496445753e290,0x2906210830623d8e,0x19272907a446d127,0x9272907a18842626,0x7a188420c027714f,0x41e8621494ce92d0,0x4a4357a4f6263a4a,0xf62d07a1894db43b,0x2450ed2909644574,0x4f8ed2d07a188426,0x420c1c5143b4cd35,0x88049d142907a188,0xb4188420c0270640,0x8911e96187a357a5,0x4a41e910e9290961,0xcd1e8621094d8657,0xd4f8a41e862533a4,0x188f63b4cd259115,0x11b449ca4188420c,0x2109898649ca41e9,0x9dc53e49ca41e86,0x33a4b41e86210830,0x898e92907a188525,0x536d0ed290d5e93d,0x59115d3d8b41e862,0x86210989143b4a42,0xed334d53e3b4b41e,0x41e8621083071450,0xc0270260127450a,0x2a01e93d87a18852,0x6d0621083009c190,0x62447a5861e8d5e9,0x3a4a4258]) (lf 53 [0x907a0c0270640a80,0x47a18842536195d2,0x3e2907a1894ce933,0x23d8ed3349644575,0x6d12729062108306,0x4262619272907a44,0x7714f9272907a188,0xe92d07a188420c02,0x63a4a41e8621494c,0xdb43b4a4357a4f62,0x44574f62d07a1894,0x884262450ed29096,0x4cd354f8ed2d07a1,0x7a188420c1c5143b,0x70640b8049d14290,0x357a5b4188420c02,0x909618911e96187a,0xd86574a41e910e92,0x533a4cd1e8621094,0x59115d4f8a41e862,0x8420c188f63b4cd2,0xa41e911b449ca418,0x41e862109898649c,0x1083009dc53e49ca,0x8852533a4b41e862,0x5e93d898e92907a1,0x1e862536d0ed290d,0xb4a4259115d3d8b4,0x4b41e86210989143,0x71450ed334d53e3b,0x7450a41e86210830,0x258620c027032012,0x9c1903601143b4a4,0x8d5e96d062108300,0xa425862447a5861e,0x36195d2907a443a4,0x94ce93347a188425,0x96445753e2907a18,0x210830623d8ed334,0x2907a446d1272906,0x907a188426261927,0x8420c027714f9272,0x621494ce92d07a18,0x57a4f6263a4a41e8,0x7a1894db43b4a43,0xed2909644574f62d,0xd2d07a1884262450,0x4f8e])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g0 : t7g0.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g1 : BankTree := (br [v21,v25,v66,v98,v122,v164,v295,v318] (br [v19,v25,v39,v66,v98,v122,v205,v233] (lf 52 [0x347a1884209c0d80,0x8621083071450ed3,0x2703a0127450a41e,0x1143b4cd1e862108,0x621083009c1903e0,0x47a5861e8d5e96d0,0x7a443a4a4258624,0x7a18842536195d29,0xe2907a1894ce9334,0x3d8ed33496445753,0xd127290621083062,0x262619272907a446,0x714f9272907a1884,0x92d07a188420c027,0x3a4a41e8621494ce,0xb43b4a4357a4f626,0x4574f62d07a1894d,0x84262450ed290964,0xcd354f8ed2d07a18,0xa188420c1c5143b4,0x9c108049d142907,0x6d0ed2906214830,0x2d07a1884209c118,0xc02706412804f8ed,0x87a357a5b4188420,0xe92909618911e961,0x94d86574a41e910,0x862533a4cd1e8621,0xcd259115d4f8a41e,0x4188420c188f63b4,0x2907a1b511b449ca,0x4d8649ca41e910e9,0x2623d8ed290961b5,0x534f9272907a1884,0x9dc4f63b4cd1e86d,0x3a4b41e862108300,0x98e92907a1885253,0x36d0ed290d5e93d8,0x9115d3d8b41e8625,0x6210989143b4a425,0xd334d53e3b4b41e8,0x1e8621083071450e,0xd07a1b54d27450a4,0x7a1b452623d8ed2,0x2706413803d8ed29,0xa357a5b4188420c0,0x2909618911e96187,0x186574a41e910e9]) (lf 53 [0xe862108270641380,0x8a41e862533a4cd1,0xf63b4cd259115d4f,0x92908a188420c188,0x7a446d127290d4e,0xa422862536192729,0x73d8a4259115d3d8,0x49ca41e862109892,0xc4f63b4cd229113e,0x4b41e8621083009d,0xe92907a18852533a,0xd0ed290d5e93d898,0x15d3d8b41e862536,0x10989143b4a42591,0x34d53e3b4b41e862,0x8621083071450ed3,0xb42291127450a41e,0x9c1905200f63b4,0x1e8d5e96d0621083,0xa4a425862447a586,0x2536195d2907a443,0x1894ce93347a1884,0x3496445753e2907a,0x6210830623d8ed3,0x272907a446d12729,0x41e8621084062619,0x862537a4f6263a4a,0x6210988f63b4a425,0x6334d53e49ca41e8,0x188420c0277149cf,0xe8621494ce92d07a,0x4357a4f6263a4a41,0x2d07a1894db43b4a,0x50ed2909644574f6,0x8ed2d07a18842624,0xc1c5143b4cd354f,0x149d142907a18842,0x3b4a41e862148407,0x83009c1905600f6,0x5861e8d5e96d0621,0x443a4a425862447a,0x8842536195d2907a,0x7a1894ce93347a1,0xed33496445753e29,0x72906210830623d8,0x619272907a446d12])) (br [v21,v39,v48,v66,v150,v164,v237,v390] (lf 53 [0x907a188420641580,0x8420c027714f9272,0x264145ce92907a18,0xbf263a4b4263a4b0,0x98e9263a4cd263a4,0xa45de63d899e9177,0xa511268105dfa177,0x57a5b4267a586267,0x5e93d898e9290833,0x314a4353a4a4258d,0x266d05dae3a498e9,0x177085db4176b8ed,0xb449c99b441c9a10,0xd0ed2c0d5e96d099,0x6314d5b43b4bf356,0x8d5e96d0ed357a4f,0x447a5b4257a5b43d,0xa4f6263a4a41e868,0x41e911b43b4a4357,0x4ed266185d813a4a,0x907266405d861760,0x6195d26619272661,0x863b4b0357a58626,0x18ed35618ed2fcd5,0x6257a5863d8d5e96,0x618ed29083447a58]) (lf 53 [0x90961083009c1580,0x8ed314a444618ed2,0x8405db4618ed3561,0x98e92907a1884e53,0x46d0ed290d5e93d8,0x85253618ed2907a4,0xe93d898e92907a18,0x885d536d0ed290d5,0x5e93d898e92907a1,0x2907a446d0ed290d,0x90961e86253618ed,0x9290d5e93d898e92,0xd593d8995d17564e,0x1265e05d6e175745,0x95d265753e265751,0x2d0d55d3d8b03561,0xd55d3d8bf35574f6,0x9574f635574f6334,0x8d15d3d8a420d11e,0x3d85ced173a4a425,0x4505d11173d8ed26,0x899b4176185d3e17,0x45d5d1749c5d073d,0x2fcd4f63b4b0357a,0x10f63b4cd353d8ed,0x529110f63b4a4271,0x6d15d3b4d55d3d8c,0x7a1a14db4574f635,0x574f6290])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g1 : t7g1.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g2 : BankTree := (br [v21,v66,v98,v122,v164,v237,v295,v318] (br [v21,v39,v66,v115,v122,v164,v237,v390] (lf 52 [0x90961a03009c1580,0x4ed2907a533d8ed2,0x256195d3d8d58657,0xe86210839626195d,0x4357a4f6263a4a41,0x3b4a41e911b43b4a,0x74f62907a1894d86,0x2623d8ed29096445,0x263a4a41e8731884,0x11b43b4a4357a4f6,0x83a498e9334a41e9,0xe174e0ed264f85d3,0xe41c99a5175305d3,0x55d4f8993e49c993,0x3b4b4354f8ed2c0d,0xcd254f8ed2fcd53e,0xed263d85ced173a4,0x3e174505d11173d8,0x73d899b4176185d,0x357a45d5d1749c5d,0xa53e3b4d4f63b4d3,0x420d11e94f8f6357,0x3d8ed334d53e3b4a,0xcd354f8ed2909644,0xe3b4c529110f63b4,0x8ed356d0ed334d53,0xf63b4cd31511b44f,0x54f8ed2907a1a14c,0xf63b4cd3]) (lf 53 [0x907a1cc4209c1580,0x8ed314a444618ed2,0x863b4cd2907a533d,0x9586266193e3b4d5,0x8ed2907a1884e626,0x17588f63b4cd354f,0x34d53e3b4a41e862,0x7a1cc62623d8ed3,0xed2909644574f629,0x63b4cd2587a533d8,0x8d55d4f8ed29110f,0x535753e255753e3d,0x34d0f63b4cd29096,0x8420c02a713d8ed3,0xe93d898e92907a18,0x1574f62907a1894d,0x3a4a41e862108307,0x17490f62649c5d24,0x2745099274449927,0xb4176185d3e49c99,0xd8b43549cf62c0d5,0xd3549cf62fcd5273,0x7a5273d8d5273d8c,0x273d8a420d120417,0xb4d5273d8c529111,0x5b449cf6356d1273,0x2907a1a14db449c9,0x9ced2907a5349cf6,0x725619273d8d5864,0x2907a1884e626192,0x907a188526249cf6,0x7a1885d6249cf62,0xf63b4bf3549cf629,0x73d8a42587a18988,0x5d5d49cf6291112,0xa41e86210839715e,0xa1cc62109c5273d8,0x49cf62907])) (br [v25,v39,v42,v48,v122,v164,v349,v390] (lf 53 [0xb4a41e8621081580,0x53e49cf6354f9273,0xc02705a013e49c9,0xd898e92907a18842,0xa446d0ed290d5e93,0x1885d53618ed2907,0xd5e93d898e92907a,0xd2907a446d0ed290,0x3d8a41e86253618e,0xed29096445e05d5d,0xd2907a18842623d8,0x588f63b4cd354f8e,0xd53e3b4a41e86217,0x210830713d8ed334,0x17589273d8a41e86,0xfcd5273d8a41e862,0x8a41e862623d8ed2,0x3009c17805e1273d,0xf263a4a41e862108,0x604177a4f6263a4b,0x3b4bf356d0ed290d,0xd5863b4a41e911b4,0x41e86253618ed2fc,0x574f62fcd55d3d8a,0xbf353d8ed2909644,0x41e86210988f63b4,0x4f8ed2fcd53e3b4a,0x420c1c4f63b4cd35,0xf3549cf62907a188,0x811273d8d5273d8b,0xd8ed2fc7a1885d62,0x8621083009c18803,0x357a4f6263a4a41e,0xb4a41e911b43b4a4,0x4f62907a1894d863,0x623d8ed290964457,0x54f8ed2907a18842,0x8420c1c4f63b4cd3,0x198049cf62907a18,0x5b4188420c02a09c,0x18911e96187a357a,0xe929096]) (lf 53 [0x907a0c02a09c1980,0x47a18842536195d2,0x3e2907a1894ce933,0x23d8ed3349644575,0x7a5b4188420c02b6,0xc5290d5e96187a35,0xd8c535840ed263a4,0xe92909618911e93,0x290d4e92907a1c51,0x195d2907a446d0ed,0x444618ed29096446,0x3b4de35574f6314a,0xa4cd1e8621094cf6,0x5444f8ed314a4443,0x1e862533d8ed334c,0xb4cd259115d4f8a4,0x8ed3347a1c54cf63,0xb4188420c02e623d,0x8911e96187a357a5,0x4a41e910e9290961,0xcd1e8621094d8657,0x92907a1884c533a4,0xed290d5e93d898e,0x5d4f8a41e862536d,0x909644574f6334d5,0x8f63b4cd354f8ed2,0xe92907a188420bd8,0xd0ed290d5e93d898,0xd53618ed2907a446,0x3d898e92907a1885,0x7a446d0ed290d5e9,0x41e86253618ed290,0x96445e05d5d3d8a,0x420f030623d8ed29,0x96187a357a5b4188,0x910e92909618911e,0x421014d86574a41e,0x96187a357a5b4188,0x910e92909618911e,0x186574a41e])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g2 : t7g2.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g3 : BankTree := (br [v25,v39,v48,v66,v98,v125,v164,v233] (br [v25,v39,v48,v66,v98,v122,v233,v489] (lf 52 [0xe8621043009c1980,0x4357a4f6263a4a41,0x3b4a41e911b43b4a,0x4cf63b4c52911186,0xa357a5b41884c109,0x6d06214911e96187,0x5d447a5861e8d5e9,0x96187a357a5b4188,0x8d5e96d06217d11e,0x447a586263a4c31e,0xd06d357a5b41a862,0x3357a5b41c4d5e96,0x3a4ad1e0d5e96d07,0xe929079357a5b426,0x5de93d898e92fc98,0x9098e928c7a35810,0x85cff173f05ce92,0x5d34174b45d05174,0x98e929499aa175e8,0xa098e929c98e9298,0x92a898e92a498e92,0x8e92bc98e92ac98e,0xc98e92d098e92c09,0x30498e930098e92f,0xe933498e932898e9,0x98e936498e935498,0x1e63a4]) (lf 53 [0xe8621083009c1980,0x77f05dfb177a4e91,0x605e17178105e031,0x67a4f3267a4f2268,0x6267a4f5267a4f42,0x81779c5de617794f,0x77b85dea177a45de,0xc5dfa177e05df01,0x9a161781c5e04178,0xf899e93e099e93dc,0x941099e940499e93,0x9e649099e944499e,0x899e94bc99e64a49,0x57c99e656499e94d,0xe95f099e95e899e6,0x86267a45de660499,0x99e96a89a0417799,0xa45de66b899e96b0,0xa49a0417799b4267,0xc353a4a41ecd6107,0x1e93d898e92907])) (br [v25,v39,v48,v66,v98,v164,v237,v526] (lf 53 [0xf4621083009c1980,0xe357a4f6263a4a41,0xcd5e93d898e92907,0x357a4f6263a4a41f,0xd5e93d898e929080,0x57a4f6263a4a4204,0x5e93d898e9290833,0x6d08a357a5b4218d,0xf6263a4a422cd5e9,0xd898e92908d357a4,0x6357a5b423cd5e93,0x498e92fc98e92909,0x3d899e63a498e933,0xc528cd5e96d099e6,0xd610176d0ed263a4,0x63a4c5263a4ac290,0x4176b8e9263a4de2,0x78385dde177705db,0x43ac99b43a89a101,0xdae3b499b43b099b,0x3176c85db1176c05,0x76e05db5176d05db,0x505dcf177085dba1,0x1f3177]) (lf 53 [0x90621083009c1980,0x43bc9a1017838ed2,0x9b43c499b43c099b,0x99b43fc99b43f49,0x41c99b440c99b440,0xae43499ae43099b4,0x27266d05dae49099,0x99b44b89a10176b9,0xe499ae4e099b44d4,0xe60499b45ec99ae4,0x9b46a899ae60899a,0x45de66b899b46ac9,0x49a0417799b4267a,0x356d0ed294d6107a,0xd0ed29cd5b43b4a6,0xd2acd5b43b4aa356,0x4d5e93d8ac356d0e,0xf63b4ae357a5b42b,0xb4b0356d0ed2bcd4,0x9263a4c52d0d5b43,0x5b4266b8ed266b8e,0x3a498e9314bf357a,0x176b8ed266d05dae,0x266d127268405db3,0x204177a5b4])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g3 : t7g3.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g4 : BankTree := (br [v25,v39,v48,v66,v122,v143,v390,v489] (br [v25,v39,v48,v66,v98,v436,v486] (lf 52 [0x4621083009c1980,0x5e96d0c3356d0ed3,0x798e9263a4cd314d,0x7985de53d899e917,0x6d099e96189a0417,0xed328d6107a499e9,0xb499ae3a4cd356d0,0x4368d5e96d099ae3,0x45de66b8e9357a5b,0x4d5e917799b4267a,0x6d099e917799ae3b,0x35841e9268105de6,0xb4267a45de66b8f6,0xd6107a49a0417799,0x96d10d357a5b43e4,0x127357a5b4450d5e,0x6d129358105de96d,0x3e357a5b44e4d5e9,0x57a5b4574d5e96d1,0x5b4608d5e96d15f3,0x7a499e96d186357a,0xae257a5b46a8d610,0xa5b46bcd5e916799,0x971099e96d9b4357,0x9e975c99e973099e,0x1e97789]) (lf 53 [0xd0621083009c1970,0x77b05deb7a499e66,0xf05df5177d05df21,0x5e10178245e04177,0xe9258105a1f17860,0x63a4a41e86344841,0x1b43b4a4357a4f62,0x3d898e92907a1911,0x65446d0ed290d5e9,0x57a4f6263a4a41e8,0x7a19911b43b4a43,0x290d5e93d898e929,0xa4a41e867446d0ed,0x43b4a4357a4f6263,0x898e92907a1a111b,0x446d0ed290d5e93d,0x14a4357a5861e86a,0x6314d6103b498e93,0x7a5861e86d447a4f,0x103b498e9314a435,0xe870447a4f6314d6,0x4357a4f6263a4a41,0x6187a1c511b43b4a,0xd5e96187a1cd11e9,0x5840ed263a4c5290,0x87a1e111e93d8c53,0x863b4a41e511e961,0x187a44618ed2fcd5,0x1e96188a357a5862])) (br [v25,v39,v48,v66,v122,v166,v237,v390] (lf 53 [0x3c7a1083009c1980,0x5e961896357a5862,0x308a435618ed28cd,0x266185d813a498e9,0xec26618eb26618ea,0x5d8317604ed26618,0x89176185d8517610,0x1767c5d901762c5d,0x863bc99863b89a0a,0x99863c499863c099,0x99863f499863f0,0x641c998640c99864,0x9814349981430998,0x527266185d814909,0x6192e266192d2660,0x2660538266193526,0x8617605592660539,0x99865e0998157499,0x499865ec99865e8,0xa45de6176bc5dae6,0x105de6176ad86267,0x618ed294d61f178]) (lf 53 [0x987a1083009c1980,0x5863b4a735618ed2,0x3b4ab35618ed2a8d,0xaf357a5862b4d586,0x5618ed2c0d5863b4,0x9813b499813a4b43,0x604e92fcd5e96189,0x49c99813b4998617,0xe961899865749986,0xd5863b4c1358105d,0x9618c3357a4f6308,0x4ca357a586314d5e,0x26604e9334d5863b,0xda357a58626604ed,0x7799813a4d5e9618,0x57a45de661899e91,0x6267a45de6604ed3,0x9813d8d604177998,0x5de661899e91779,0x434d5e9618f93581,0xd5e961914357a586,0xa4d604177a58649c,0x5e961939357a5864,0x6195d357a5864f8d,0x7a357a58657cd5e9,0xa459e660495e9619,0x7618d5e961982357,0x7a58])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g4 : t7g4.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g5 : BankTree := (br [v25,v39,v48,v67,v98,v164,v237,v436] (br [v25,v39,v48,v66,v164,v197,v349,v390] (lf 52 [0x187a1083009c1980,0x267a597267a5916,0x5af267a5a5267a5a,0x499e6167a5b4267a,0x5df2177b05deb7a,0xe0b178245e04177f,0xf178605e10178305,0x8ed2907b448105a1,0x44618ed2907c4461,0x907e44618ed2907d,0x8ed2907f44618ed2,0x44618ed290804461,0x908344618ed29081,0x8ed2908b44618ed2,0x44618ed2908d4461,0x998617604e929096,0x74998649c99813b4,0xd2fcd5e961899865,0x618ed314a344618e,0xac2911210618ed35,0x56d0ed308d5863b4,0x6103b498e9314c33,0x3a4c5353d8ed310d,0x3b49986176085d81,0x6945d91176045d2f,0x61927264b8f626]) (lf 53 [0x14a41083009c1980,0xe357a586266195d3,0x6b9813a4d5863b4d,0x6b986268385db417,0x604ed358405db417,0x6089a0e176d05dae,0x177785dae6189a10,0x2684187268805e10,0xa526841972684191,0x4f6358420b26841,0x176d18649cd5ae6,0x610176d186574d61,0x7a5b4618d5ae6049,0xed30cac44841e926,0x43d8ed308ad443d8,0xbf44618ed314b44,0x863b4c5353d8ed31,0x1210176d1863b4d5,0x530d10f63b4c5305,0x3b4cd31511e93d8c,0xf6357a5863b4d586,0xa499e961899e9608,0x63b511e961896097,0x912107a499e96d18,0x107a499e96d1863d,0x41e9257a5b4618d2,0x8e92907a18843538,0x1e93d89])) (br [v25,v39,v48,v82,v98,v191,v237,v436] (lf 53 [0x906210c3009c1980,0x8ed2907a446d0ed2,0xe92907a188445361,0xd0ed290d5e93d898,0x553618ed2907a446,0x3d898e92907a1884,0x7a446d0ed290d5e9,0xa1884653618ed290,0xd5e93d898e92907,0x7a18847536d0ed29,0x90d5e93d898e9290,0x7a18848536d0ed2,0x290d5e93d898e929,0x18ed2907a446d0ed,0x8e92907a18849536,0x6d0ed290d5e93d89,0x4a53618ed2907a44,0x93d898e92907a188,0x7a446d0ed290d5e,0x961884c53618ed29,0x6574a41e910e9290,0x94d863b4a4259118,0xf6263a4a41e86213,0xe911b43b4a4357a4,0x8621494d863b4a41,0x263a4b4263a4a41e,0xe9263a4cd263a4bf,0x5de63d899e917798,0xa5b4267a58626810,0x5290d4e929096357,0x9b4176b8e9263a4c,0x127268405dae3b49,0x7a5b4266d]) (lf 53 [0xfc621483009c1980,0x5e93d8c5356d0ed2,0x6d0f6357a5b43b4d,0xa41e911e96d095e9,0x7499813b499813a4,0x1863b4a425911865,0x1754d863b4c52911,0xa4b4263a4a41e862,0x63a4cd263a4bf263,0x63d899e917798e92,0x4267a586268105de,0xd4e929096357a5b,0x176b8e9263a4c529,0x268405dae3b499b4,0xbf357a5b4266d127,0x57a4f6314d5b43b4,0x5b43d8d5e96d0ed3,0x2907a447a5b4257a,0x813b4998617604e9,0x9986574998649c99,0xfcd5e961899865e0,0x5e9618ed35618ed2,0x7a586257a5863d8d,0xa444618ed2909644,0x4618ed35618ed314,0x7a1885e538405db,0x290d5e93d898e929,0x90961885f536d0ed,0x186574a41e910e92])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g5 : t7g5.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g6 : BankTree := (br [v25,v39,v48,v98,v122,v205,v233,v345] (br [v25,v39,v48,v98,v122,v164,v246,v374] (lf 52 [0xc9617c3009c1980,0x961a862533d8ed3,0xe9290961b510e929,0xd898e92907a1bd10,0x1446d0ed290d5e93,0x25873443a4a42587,0xa4a425878443a4a4,0xd3d8ad357a4f6263,0xcd55d3d8a41e5115,0xa424c7a44574f62f,0x9096357a4f6263a4,0x92fc98e92d098e92,0xde63a498e933498e,0xa0417798f6267a45,0x8d5e96d099e96189,0x357a4f6263a4a427,0xd5e93d898e9290a2,0x93a4a435574f628c,0x75c05d6f175745d5,0x745ddc175e05d761,0x6574f326574f2267,0x626574f526574f42,0xc1756c5d5a17564f,0x75885d5e175745d5,0x16e175985d641]) (lf 53 [0x907a1883009c1980,0x76705d78175d8f62,0xd3ec995d3e899db1,0x95d404995d3f8995,0x995d444995d4109,0x4b499594a4995949,0x5d4d0995d4bc995d,0x5d594e0995d4d899,0x9978175653e26574,0x5de6176185d81564,0x5d81175f15d267ac,0xd5865e099ac17694,0xd3d8a635574f6294,0x8a835574f629cd55,0x35574f62a4d55d3d,0x74f62acd55d3d8aa,0x62c0d55d3d8af355,0x45d593a4b435574f,0x8997817564f62657,0x2fcd586574995d4f,0x593d8995d17564e9,0x5d265753e265e05d,0x4d55d3d8c035619,0x15d3d8ca35574f63])) (br [v25,v39,v48,v98,v150,v164,v180,v233] (lf 53 [0x347a1883009c1980,0x93d8995d17564e93,0xd265753e265e05d5,0x4d55d3d8d5356195,0xe6564e935574f636,0xe9177995d267a45d,0x64f635799593b4d5,0x77995d267a45de65,0xc09a18178105dfc1,0x68105de95e099e95,0x5e957514357a5dd2,0x79959257a55d4f8d,0xe96d099e96195d35,0xf1115d3d8a41ed11,0x8a41f5115d3d8a41,0x5d3d8a41f9115d3d,0x1115d3d8a41fd11,0x8a4205115d3d8a42,0x5d3d8a420d115d3d,0xd898e92909621911,0x8e92909622911e93,0x3d8a422d11e93d89,0x115d3d8a4235115d,0x93d898e92909623d,0x111b43b4a424d11e,0xed2fcd4f63b4a425,0x43d8ed29095443d8,0x9e353a4a4268964,0x353a4a4288d4e929,0xa4ad290d4f63b4a3,0x3]) (lf 53 [0x90961883009c1980,0x3263a4bf263a4b42,0x4cd263a4c5263a4c,0x3a4dd263a4da263a,0x3b45ce9163a4de26,0x45d0c173e45cf617,0xd27174905d141743,0xe174e45d38174a45,0x757c5d5d175645d3,0xb85d86176085d811,0x5ddc176d05daf176,0xe9177985dde17774,0xeb263d8ea267ac5d,0xc8ed263d8ec263d8,0x5cf5173d05cf3173,0xfa173e05cf7173d8,0x174045cfe173ec5c,0x111174305d04])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g6 : t7g6.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g7 : BankTree := (br [v25,v39,v48,v98,v164,v233,v349,v430] (br [v25,v39,v48,v98,v150,v191,v237,v276] (lf 52 [0x90961883009c1980,0x74e05d36174bced2,0x445d81175f05d4e1,0x5dae176b05da5176,0xee268405dd717710,0xd8f0263d8ef263d8,0x73f4f6263d8f1263,0x905d071740c5d001,0x5d59174d45d2e174,0xe6176ac5d7b175e0,0x274509a1f178105d,0xb4176185d3e49c99,0x9986574995d4f899,0x94d5e96d099e9618,0x4f63b4a8353d8ed2,0x3b4aa353d8ed2a4d,0xad353d8ed2acd4f6,0x53d8ed2bcd5e93d8,0xed2d0d4f63b4b03,0x3a4bf257a4f6266d,0x3d85ced17]) (lf 53 [0xfc961883009c1980,0x76185d3e17450ed2,0x75745d273d899b41,0x63b4c1358105de91,0x8c5357a4f630cd4f,0x253d8ed328d5e93d,0x263d85ced173a4cd,0x176185d3e17450ed,0x175745d273d899b4,0xe9353d8ed364d5e9,0x9859e63d899e63b4,0x96d099e63d8ed357,0x9e6167a5b43d8d5e,0xd11e96d095eb7a49,0xa426110f63b4a425,0x63b4a426510f63b4,0x910f63b4a427110f,0xa428911b43b4a427,0xd3d8c528d11b43b4,0x4d55d3d8ac291115,0x3d8995d17564e931,0x265753e265e05d59,0xd4f63b4dc356195d,0xc3b4e935574f6378,0xdae56499dc3d899d,0x1dc176d05])) (br [v25,v39,v48,v106,v122,v164,v349,v390] (lf 53 [0xa4a41883009c1980,0xc6b899b4176b95d3,0x9dc3d8ed3577059d,0x95d266d05dae5649,0x99b45c09a10176b,0x6d099dc6b899b45e,0xb4176b9593d8d5dd,0xde176b95d267705d,0xf9356d178268405d,0x56d15d434d5b4574,0x15d49cd5b4575143,0x57529356d178266d,0x3e356d15d4e4d5b4,0x66d182574d5b4575,0x96d09a10176d1862,0x4f6314b4447ac5de,0x35574f6314bf4457,0xd15d3d8d5b4574ed,0x635574f6334c5446,0x6d15d3b511e9574f,0xd1e96d15d3d911e9,0x41e863537a5b4574,0x2907a1914d5d3d8a,0xd8ed2909644574f6,0x15d3d8a41e865533,0x1994cf63b4a42591,0x909644574f62907a,0x8a41e867533d8ed2,0xf63b4a4259115d3d,0x4574f62907a1a14c,0x3d8ed290964]) (lf 53 [0x907a1a83009c1980,0x8ed29096446195d2,0x53574f6314a44461,0x591186574a41e86d,0x8c529111863b4a42,0xed2907a1bd4d5d3d,0xc14cf63b4c335618,0x9644574f62907a1,0xa41e871533d8ed29,0x43d8ed304d586574,0x87353618ed290964,0xa42591186574a41e,0xd3d8c529111863b4,0x6195d2907a1e14d5,0x1186574a42187a53,0x423d1186574a4229,0x3b4a424d1186574a,0x99813a4a42591186,0x91118657499813b4,0x95d2d0d586574ad2,0x308d586574bf3561,0xd586574c335574f6,0x6574cd356195d314,0x4e9356195d368d58,0x6055d266185d8156,0x17605593b4d58617,0x865e099815749986,0x998617605593d8d5,0xe4d5865e09981574,0x5865750d356195d3,0x57527356195d450d,0x5d4a4d5865e09986,0xe4d5865752d35619,0x1865753e356195d4])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g7 : t7g7.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g8 : BankTree := (br [v25,v39,v64,v66,v98,v122,v205,v233] (br [v25,v39,v48,v164,v349,v390,v436] (lf 52 [0x64a41e83009c1970,0x657d5d3561859815,0x9865a09986580998,0x459865e099865c09,0x61d8626619822660,0x5d9e1765c5d9117,0xdaf176945da11768,0xb177a45ddd176d05,0x587c5e101782c5de,0x95d3b4bf44619782,0x5749586574f63561,0x11e96195d3b51186,0x6574d1e96195d3d9,0x3b4c229096537a58,0xda35618ed30cd4f6,0x6604ed3a4d5863b4,0x63b4d58116604f62,0x981166195d26604f,0x6195d3d8d5866089,0xc530ca4536195d25,0x6574ed315115d3d8,0x586176095d3d8d58,0x6195d3b511865749,0x86574f6448405db4,0x210176d1]) (lf 53 [0x195d2903009c1970,0x2108316284059b46,0x7a4f6263a4a41e86,0xa41e911b43b4a435,0xd290961894d863b4,0x1e86210832623d8e,0xa4357a4f6263a4a4,0x63b4a41e911b43b4,0x574f62907a1894d8,0x33623d8ed2909644,0x6263a4a41e862108,0x911b43b4a4357a4f,0x7a1894d863b4a41e,0xd2909644574f6290,0x1e86210834623d8e,0xa4357a4f6263a4a4,0x63b4a41e911b43b4,0x574f62907a1894d8,0xa4a41e8621083562,0x43b4a4357a4f6263,0x94d863b4a41e911b,0x9644574f62907a18,0x210836623d8ed290,0x7a4f6263a4a41e86,0xa41e911b43b4a435,0x62907a1894d863b4,0x3d8ed2909644574f,0xa4a41e8621083762,0x43b4a4357a4f6263,0x94d863b4a41e911b,0x9644574f62907a18,0x210839623d8ed290,0x7a4f6263a4a41e86,0xa41e911b43b4a435,0x62907a1894d863b4,0x3d8ed2909644574f,0xa4cd1e8621083c62,0x55d4f8a41e862533,0x2909644574f6334d,0xf63b4cd354f8ed])) (br [v25,v39,v66,v98,v115,v164,v436,v489] (lf 53 [0xe8621084009c1980,0x8a41e862533a4cd1,0x44574f6334d55d4f,0xb4cd354f8ed29096,0x7a1cc6210588f63,0x290d5e93d898e929,0xf8ed2907a446d0ed,0x33d8ed334d5a5174,0x111863b4a41e8735,0xa41e94cf63b4c529,0x212c4262695863b4,0x7a4f6263a4a41e86,0xa41e911b43b4a435,0x63b4c529111863b4,0x3a4cd1e8621314cf,0x4ce93347a1885253,0xf533a4cd1e862175,0x1cd10e93347a1885,0xd5e93d898e92907a,0xd2907a446d0ed290,0x4d53e3b4c335694e,0xf63b4e135618ed33,0x43a4cd1e86a1894c,0x86e443a4cd1e86d4,0x357a4f6263a4a41e,0x347a1c511b43b4a4,0x8e92907a1cd10e93,0x498e92fc98e92d09,0x7a45de63a498e933,0x6189a0417798f626,0xa4258d5e96d099e9,0xa498e9314a4353a4,0x76b8ed266d05dae3,0x1b449c9a101]) (lf 53 [0x90731884209c1980,0x5b43b4bf357a5b42,0x6d0ed357a4f6314d,0xb4257a5b43d8d5e9,0x53a4cd1e878447a5,0xed334d53e3b4ad3,0x354f8ed29079446d,0xd8ed334d53e3b4bf,0xa353a4cd2187a443,0x3a4a4238d4e93348,0xe93348f357a4f626,0xb4a3353a4cd258d4,0x1263a4cd290d53e3,0xd3e174e0e9263a4e,0x91785c5da51768c5,0x93e3ac993e3a89a1,0x85d383b4993e3b09,0xd3d174f05d3b174e,0x4175085d40174f85,0x76685d69175305d4,0xb899d6176945da31,0xe3c4993e3bc993e3,0x93e400993e3f4993,0xc993e40c993e4089,0x13e41])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g8 : t7g8.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g9 : BankTree := (br [v25,v39,v66,v98,v122,v205,v237,v334] (br [v25,v39,v66,v98,v122,v205,v213,v233] (lf 52 [0x907a1884209c1980,0x4264e10d264e10c2,0xd3849c993e174e12,0x934264f92e266945,0x56538264f935264f,0x85d82176045d5d17,0x5d594f899af176b,0x55d266ac5d7b175e,0x298d53e3b4a53569,0xd53e3b4a7354f8ed,0xe3b4a9354f8ed2a0,0x4ab354f8ed2a8d53,0x353a4cd2b4d53e3b,0xf8ed2c0d53e3b4af,0x83a498e9334b4354,0x5174e0ed264f85d3,0x55d4f8993e49c99a,0x4e0e9263a4cd2fcd,0x6945d383b4993e17,0x355753e264f92726,0xf8ed304d53e3b4c0,0xd314d4e9334c3354,0xcd53e3b4ca353a4c,0xf63b4cc353d8ed32,0x3a4d1334d4]) (lf 53 [0x347a1884209c1980,0xa263a4d9263a4d53,0x4e1263a4e0263a4d,0xcf6173b45ce9163a,0x4174345d0c173e45,0x74a45d27174905d1,0x645d3e174e45d381,0x5d811757c5d5d175,0xaf176b85d8617608,0x177a45de6176d05d,0x8645e181785c5deb,0x263d8eb263d8ea26,0xf3173c8ed263d8ec,0x173d85cf5173d05c,0x3ec5cfa173e05cf7,0x5d04174045cfe17,0xd36174bc5d111743,0x4e05])) (br [v25,v39,v66,v98,v122,v237,v246,v535] (lf 53 [0x347a1884209c1980,0x76045d7c17538ed3,0xb85dac176945d911,0x9a101775c5dc4176,0xc098f63bc98f63b8,0xd3d898f63c498f63,0x741c5d03174005cf,0x645d35174b85d241,0x5dab175ec5d78175,0x142687c5e0417798,0x5d86174f9272649d,0x195d265753e266d0,0x57a5b4267a586266,0x8ed33cd4f63b4ce3,0x34cd4f63b4d0353d,0xd53e3b4d5353d8ed,0x63b4df354f8ed364,0x4e9357a4f6384d4f,0x4e09a173d89a173b,0x4f89a17177a45de6,0x1685de6267a45de6,0x217]) (lf 53 [0xb47a1884209c1980,0x917799382685cf63,0xc177993e2685c5de,0x96949a18178105df,0x9e917799383d8d5e,0x5a5268105de64f89,0x865e92685de6267a,0x3e434d5e94f8f935,0x9cd5e94f914357a5,0xe4a4d604177a53e4,0xc99e95753e357a53,0x61899e960899e957,0xe96d099e96bc99e9,0x907b447a5a5618d5,0xf63b4cd354f8ed2,0x334d53e3b4a41f11,0xf8ed2907d443d8ed,0x41f910f63b4cd354,0x3b4a41fd113e3b4a,0x80443d8ed334d53e,0x63b4cd354f8ed290,0x4d53e3b4a420510f,0xed29083443d8ed33,0x1910f63b4cd354f8,0x4cd22911b43b4cd2,0x3e3b4a422d11b43b,0x908d443d8ed334d5,0xf63b4cd354f8ed2,0x25911b43b4a42391,0x1383a498e9334a4])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g9 : t7g9.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g10 : BankTree := (br [v25,v39,v66,v109,v115,v122,v246,v489] (br [v25,v39,v66,v98,v180,v197,v237,v318] (lf 52 [0x90961884209c1980,0x5174e0ed264f8e92,0x55d4f8993e49c99a,0x3a4cd254f8ed2fcd,0x450ed263d85ced17,0x899b4176185d3e17,0xd11e9175745d273d,0xac291113e3b4c528,0x63a4cd314d53e3b4,0x83b4993e174e0e92,0xe264f927266945d3,0x5dae3a4cd355753,0xc9a10176b8ed266d,0x378d5e96d099b449,0xd5b43b4e1354f8ed,0xf899b4176b9383a4,0xe4e0ed356d05dae4,0xe176b93e266d05da,0x176d1a5268405dd,0x9383d8d6196d09a1,0x4e095b44f927356b,0xb4266d15d4f8d5ae,0x43d8ed334ac447a5,0x6d0ed334ad4]) (lf 53 [0x14b41884209c1980,0x1b43b4cd354f8ed3,0x334d53e3b4c52fd1,0x11b44f8ed356d0ed,0xc31511b43b4cd30d,0x45ce933494f63b4c,0x85d143b498f6173b,0xa10176d05d86174f,0x5e9175745d273d89,0x4f8f6357a53e3b4d,0xd5b43b4da33511e9,0xe3b4e9353d8ed378,0xd356b859ae3d899a,0x1af266b859ae3d8e,0x6d0f6357a5b4266d,0x3e3b511e96d095e9,0x96d13e3d911e96d1,0x863537a5b44f8d1e,0xed334d53e3b4a41e,0xe3b4a41e864533d8,0x4f8ed2907a1954d3,0x7a1994cf63b4cd35,0x63b4cd354f8ed290,0x4f8ed2907a19d4cf,0x7a1a14cf63b4cd35,0x63b4cd354f8ed290,0x3a4a41e8731a94cf,0xb43b4a4357a4f626,0x34d5a53b4a41e911,0x8ed314a444618ed3,0x533d8ed334c5444f,0xe92907a1cc6d])) (br [v25,v39,v66,v115,v164,v237,v390,v436] (lf 53 [0xe8731b44209c1980,0x1b43b4a4357a4f61,0x334d5a53b4a41e91,0xf8ed314a444618ed,0xe533d8ed334c5444,0x1c14d863b4a41e86,0xb4cd354f8ed2907a,0x4a41e8731c54cf63,0x3b4a4357a4f6263a,0xd5a53b4a41e911b4,0x41e87253618ed334,0x28c7a1cd4cf63b4a,0x98e9314a4353d8ed,0x9986176085d813a4,0x5d91176045d7c3b4,0x1927265ecf626840,0x57a586266195d266,0x8ed2fcd5863b4b43,0x3b4d5e93d8c53561,0x99e9608f6357a586,0x5911e961895e9618,0x4c528d11863b4a42,0xf63b4ac29110f63b,0xf6173b45ce931494,0x86174f85d143b498,0x268405db4176945d,0x357a45d5d1749cf6,0x40f63b4d4f63b4de,0x6d182268]) (lf 53 [0xb4a41cc4209c1980,0x6d09a10176d1863,0x8ed314b4448405a1,0x443d8ed314bf443d,0xd8ed353d8ed334c5,0xe1e94de93d895e93,0x308a444618ed2908,0xd5a53b4c5354f8ed,0xb4998617604e9334,0x6574998649c99813,0x8ed384d5e9618998,0x6185d814e0e93561,0x6049986176053e26,0x383b4d5a561899a3,0x99814f8998617605,0x1899a560899a3604,0x1c9a21178645da56,0x565c99a564499a56,0x61069499a568099a,0x4f92735605383d8d,0x814e095a56189986,0xa586266195d4f8d5,0x5618d5a56195d357,0x618ed334ad447a5a,0xbf44618ed334b444,0x64f8ed35618ed334,0x4cd30911a5618998,0x863b4cd30d10f63b,0x1])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g10 : t7g10.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g11 : BankTree := (br [v25,v39,v93,v98,v150,v164,v237,v318] (br [v25,v39,v74,v98,v122,v164,v237,v318] (lf 52 [0x34c51e84209c1980,0x8ed368cd44618ed3,0x3d899813b4e93561,0x813d8ed356045981,0x8626619822660459,0x1895e9618f6357a5,0x5e96193e3b511e96,0x4f8f6447a5a5618d,0xd1e969586357a586,0x969586347a5864f8,0x618ed334a42594de,0xa561899864f8ed35,0x44f8ed314c32914d,0x4e135618ed334c54,0x26694f63b4d4f63b,0x266945d86176093e,0xed33511a51669586,0xd8ed448405db4618,0xdb46193e35841a53,0x5db469586358405,0x314c353841a52584,0x84cd3154cf63b4cd,0xd823d8ed353d8ed3,0x86210d8986166185,0xed334d53e3b4a41e,0xd2907a18844623d8,0x2907a18845624f8e,0x347a18846624f8ed,0x47a18847623d8ed3,0x7a18848623d8ed33,0x63b4cd354f8ed290,0x3b4a41e86212588f,0x3d8ed334d53e]) (lf 53 [0x907a1884a09c1980,0x8f63b4cd354f8ed2,0x5d3d8a41e86212d8,0xc54cf63b4a425911,0x84c623d8ed2907a1,0xcd355753e2907a18,0xe3b4a4259115d3d8,0x870533d8ed334d53,0x6213588f63b4a41e,0x213988f63b4a41e8,0x334d53e3b4a41e86,0xe87318852623d8ed,0x4357a4f6263a4a41,0x3a4a41e911b43b4a,0x5d4f899383b49938,0x74f6264f8ed334d5,0xd354f8ed29096445,0x2907a1cd4cf63b4c,0xd8ed314a444618ed,0x4a41e8731885d623,0x3b4a4357a4f6263a,0x98e9334a41e911b4,0xe0ed264f85d383a4,0xf927266945d3d174,0xd0d578175753e264,0x53e3b4bf354f8ed2,0x3a4cd253d8ed32cd,0x450ed263d85ced17,0x899b4176185d3e17,0x45d78175745d273d,0x3d8d5e94f8ed357a,0x7a53e])) (br [v25,v39,v98,v115,v150,v164,v246,v489] (lf 53 [0x90961885d09c1980,0xf63b4cd354f8ed2,0x334d53e3b4c52911,0x11b44f8ed356d0ed,0xa1c94cf63b4cd315,0x1e873533d8ed2907,0xb4c529111863b4a4,0x8ed334a41e94cf63,0x61899864f8ed3561,0xf8a41e86217d89a5,0xcf63b4cd259115d4,0x44574f62907a1cd4,0xa862623d8ed29096,0x496445753e2907a1,0xa41e86d533d8ed33,0x63b4cd259115d4f8,0x574f62907a1b94cf,0x6f533d8ed2909644,0xd334d53e3b4a41e8,0x4f8a41e871533d8e,0x9644574f6334d55d,0x63b4cd354f8ed290,0x3a4a42587a1cd4cf,0x593a4a4357a4f626,0x5b17564f6265745d,0x5d265753e265e05d,0x74f62d0d5a517619,0x6334d55d3d8bf355,0x511e9574f635574f,0xa4258d0f63b4a425,0xed263d85ced173a4,0xa5176185d3e17450,0x5d1749cf6266d05d,0x1]) (lf 53 [0x90961cc6209c1980,0x4f63b4bf357a4f62,0x314a4443d8ed334d,0xd5b4574ed35574f6,0x41e878536d15d3d8,0x3b4cd259115d4f8a,0x753e290861e94cf6,0xe445753e2908a445,0x2908f44574f62908,0x115d3d8cd355753e,0xd334d53e3b4a424d,0x3a4cd29096443d8e,0x264e0ed264e0e926,0xed173a4cd255753e,0x3e17450ed263d85c,0x273d899b4176185d,0xcd28911e9175745d,0xd4f8ad29110f63b4,0x8bf355753e2d0d55,0x355753e30cd55d4f,0x64e9334d55d4f8c5,0x55753e26564f6265,0x5383a4d55d4f8da3,0x45d594f8995d1756,0x5745d594e0ed3557,0x5749978175653e26,0x5d17565383d8d5a5,0x5d265e05d594f899,0x695])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g11 : t7g11.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g12 : BankTree := (br [v25,v39,v98,v150,v205,v237,v246,v297] (br [v25,v39,v98,v122,v246,v318,v349,v489] (lf 52 [0xe4a41e86209c1980,0x55d4f90d355753e3,0x4f927355753e450d,0x5d4f929355e05d5d,0x6538255753e4d0d5,0x55753e4e4d55d165,0x95d538995d4fd3e3,0xd5d26564595d5589,0xd6a175a05d601757,0x2175e05d70175ac5,0x76945d9e176185d8,0x745dd7176d05daf1,0x5e19177ac5de9177,0x9586574d5781687c,0xd4f8ed2d111a5166,0x53e255753e3d8d55,0x355753e3b4bf4457,0x115d4f8955d4f8f6,0x93d899593b4e9335,0x9593d8ed35564595,0x5753e3d8d55d4f89,0x4f8955f574995916,0x1e95753e3b5115d]) (lf 53 [0xf8f61e86209c1980,0xde95753e347a55d4,0x533d8ed334962194,0x314cf63b4cd2588a,0x88e533d8ed334962,0x9623d4cf63b4a425,0xd26896533d8ed334,0x3b4cd27910f63b4c,0xd0f63b4cd28910f6,0xd85ced173a4cd290,0x185d3e17450ed263,0x745d273d899b4176,0x54f8ed368d5e9175,0xed3a4d4f63b4e13,0x4d538164e0f6264e,0x4e49938164e0f63b,0x3e3d8d55d4f8993e,0x34ad445753e25575,0x8ed334b4443d8ed3,0x443d8ed334bf443d,0x34c5443d8ed334c3,0x8ed344cd443d8ed3,0x364d4f63b4d5353d,0xd4f63b4da353d8ed,0x63b4de353d8ed374,0x4e1353d8ed380d4f,0x153d8ed388d4f63b,0x3d858f6173b458e9,0x174345cf93d8ed35,0x49c5d14])) (br [v25,v39,v122,v164,v318,v349,v390] (lf 53 [0xb4cd2586209c1980,0x74f85d39174a4f63,0x185d821757c5d5d1,0x5ddd176d05daf176,0x18177ac5de917778,0x164f85914168645e,0x1649cf6256d05986,0xed314a4537a4595d,0x55753e3d8d55d4f8,0x15d4f8ed445753e2,0x346d15d4f8f6446d,0xe8731a989b45753e,0x4a4259115d3d8a41,0xa41e8731b588f63b,0x63b4a4259115d3d8,0x3b4a41e8731bd88f,0xd8a41e8731c588f6,0x8f63b4a4259115d3,0x863b4a42587a1cd8,0xb4d55d3d8c529111,0xd82574f6356195d3,0xd86574959e176185,0x353d8ed314a42594,0x8f63b4d4f63b4de,0x14a4536185986176,0x95d3d8955d3d8ed3,0x865753e3b4a41e98,0xf8f64469586574d5,0x1a56195d356195d4]) (lf 53 [0x753e2907a09c1970,0x87169586574d1865,0xe92907a188420c02,0xd0ed290d5e93d898,0x253618ed2907a446,0x109895d3d8a41e86,0x34d53e3b4a41e862,0x8420c029713d8ed3,0xe93d898e92907a18,0x907a446d0ed290d5,0x8a41e86253618ed2,0xf63b4a4259115d3d,0xe3b4a41e86210988,0x29062108300a9c53,0x19272907a446d127,0x9273d8a425862536,0x3e49ca41e8621098,0xc02b7149cf6334d5,0x911b449ca4188420,0xc5291118649ca41e,0x41e86210989273d8,0x108300b5c53e49ca,0xa4f6263a4a41e862,0x41e911b43b4a4357,0x3b4c529111863b4a,0x74f62907a1894cf6,0x1533d8ed29096445,0x10988f63b4a41e87,0x34d53e3b4a41e862,0x8420c02e713d8ed3,0xa41e911b449ca418,0x41e862109898649c,0x188420bdc53e49ca,0x885d6249cf62907a,0x4bf3549cf62907a1,0xf62907a18988f63b,0x21083c0c1c57849c,0x2907a446d1272906,0xe8621083f6261927,0x4357a4f6263a4a41,0x3b4a41e911b43b4a,0x74f62907a1894d86,0x623d8ed29096445,0x446d127290621084,0x885d53619272907a,0xe92907a1])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g12 : t7g12.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g13 : BankTree := (br [v25,v48,v66,v98,v122,v180,v295,v390] (br [v25,v48,v66,v98,v122,v164,v246,v458] (lf 52 [0xe862174400c01980,0x1b43b4a4357a4f61,0x1894d863b4a41e91,0x9096445e0f62907a,0x7a188416249cf62,0x62130426249cf629,0x72907a446d127290,0x49ca418852536192,0x4d8649ca41e911b4,0x6263a4bf1e862175,0xcd5b449ca435810f,0x272907a446d0ed2f,0x7d4d863b4bf35619,0x7a446d127290621,0x7a18861536192729,0x90d5e93d898e9290,0x8ed2907a446d0ed2,0x1894cf63b4c33561,0xe86d446d1272906a,0x435810f6263a4bf1,0x6d0ed2fcd5b449ca,0x73446d1272907144,0x729078446d127290,0x49cf629079446d12,0x273d8d5273d8bf35,0x63a4a42247a44811,0x8e92fc8a357a4f62,0x49cf628cd6043d89,0x2649c5d243a4a435,0xf42649cf32649cf2,0x90f62649cf52649c,0x5d27174985d25174,0x6005d54174cc]) (lf 53 [0x907a188420c01980,0x82649cf726728f62,0xcfb2649cfa2649cf,0x49cfe2649cfc2649,0x2649d012649cff26,0x52649d042649d02,0x9927174910c2649d,0x9099244509927444,0x7c5d59174f85d384,0x5dae176185d81175,0x27267ac5de6176d0,0x4e174e05d36174bd,0x176445d81175f05d,0x7105dae176b05da5,0x3d8a5358405dd717,0xa73549cf6298d527,0x549cf62a0d5273d8,0xcf62a8d5273d8a93,0x2bcd5273d8ab3549,0xd5273d8b03549cf6,0xd8992717490e92d0,0xe49c992745099243,0x13])) (br [v25,v48,v66,v98,v122,v295,v436,v516] (lf 53 [0xd07a188420c01980,0xd2f8d5b417619272,0xc5d243a4bf353d8e,0x5d243d899291749,0x4f9272649d14265e,0x3d8c0356d05d8617,0xca3549cf6304d527,0x7490e9334d5273d8,0x745099243d899271,0x4176185d3e49c992,0x8d93549cf6354d5b,0x17799243a4d5273d,0x17799272680c5de9,0xe6490ed358105de9,0x5de917799243d8d5,0x5dfc17799272680c,0x1e178605e0517810,0x9a044a89a044a49a,0x2c9a046589a045e0,0x4177a527450d6047,0x53e49cd5e6490960,0x5de96189a04177a,0x7a5b42681]) (lf 53 [0x9c7a188420c01980,0xcf62907c44811b44,0x4449cf62907d4449,0x907f4449cf62907e,0xcf6290804449cf62,0x4449cf6290814449,0x90864449cf629083,0xed29089446d1272,0x22910f63b4ad356d,0xd8ed2acd5b449ca4,0x422d11b43b4bf353,0x3d8a423511273d8a,0x11b449ca423d1127,0x43d899243a4a4259,0xcf62fcd5b449c992,0x4449cf6314a34449,0x9cad3549cf62b0a4,0xf356d1272d0d5b44,0x6d12730cd5b449cb,0x2649c5d243a4c535,0x272649d1426490f6,0x10176d05d86174f9,0x9cda356d127334d6,0x4176b9243a4d5b44,0xd356d05dae49c99b,0x927266d05dae490e,0x6b9243d8d610176b,0x8405dae49c99b417,0x273fcd5b449cf935,0x50d5b449d0d356d1,0x6d1274])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g13 : t7g13.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g14 : BankTree := (br [v25,v48,v66,v122,v164,v295,v376,v390] (br [v25,v48,v66,v103,v122,v164,v246,v295] (lf 52 [0x90a4188420c01970,0x44a127356d059ae4,0x9b44a899b44a499b,0x499b44f899b44e49,0x57c99b457499b455,0xb460899b45e099b4,0x96268405db461899,0x99b46bc99ae166d1,0x5dcb177105db66d0,0xde1775c5dcd17730,0x177d05deb177a45d,0x2d11210168405e04,0xb4c52f911273d8c5,0x5273d8c52fd10f63,0x6d129266d1273b4d,0xb449cf635731b426,0xd8cd31511b449c95,0x4177a5273d8d5273,0x5de96d1273b5120,0x177a5b449cf64481,0x4167a5b449cd204,0x349cf62907a18d4e,0x54d273d8a41e8645,0x665349cf62907a19,0x422911273d8a41e8,0xf63b4a]) (lf 53 [0x907a19c420c01980,0x8a41e8685349cf62,0x272907a1a94d273d,0x349cf6314a444619,0x8d58649ca41e86d5,0x863b4bf353d8ed2a,0x9110f63b4a420111,0x4c52fd11273d8c52,0xf62907a1c14cf63b,0x649ca41e8715349c,0x619272907a1cd4d8,0x785349cf6314a444,0x61e94d8649ca41e8,0x2908944619272908,0x19272908a44618ed,0x423d11863b4bf356,0x49ca4259118649ca,0xd58649cad2911186,0x649cbf35619272d0,0xcc33549cf6308d58,0x3561927314d58649,0x1927368d58649ccd,0x66185d81490e9356,0x43b4d58617605272,0x58149c9986176052,0xc998617605243d8d,0x35619273e4d58149,0x1927434d58649cfc,0x1490958649d14356,0x9864a12735618598,0x499864a899864a49,0x55499864f899864e,0x8657c99865749986,0x1])) (br [v25,v48,v82,v98,v122,v164,v246,v292] (lf 53 [0x9ca41e8420c01980,0x6608998116619784,0x6176445d87618998,0x76805d981765c5d9,0x2c5db4176bc5da51,0x5e04177ac5de9177,0x9ced2fd12101782c,0x761899864a499864,0x92725619273d8d59,0x177a58649ced4461,0x5de9619273d91204,0x1059e96192734810,0x1273d8c530ca4538,0x3d8d58649ced3151,0x256585d861760927,0xd18649ced4461927,0x4619273d91210176,0x9b461927348405db,0x2907a18843628405,0x907a188446249cf6,0x7a188456249cf62,0x7a188466249cf629,0xa188476249cf6290,0x188486249cf62907,0xe86d5349cf62907a,0x86212588f63b4a41,0x6212989273d8a41e,0x213989273d8a41e8,0x14989273d8a41e86,0x9c5d243a4a41e862,0x4]) (lf 53 [0x907a188520c01980,0x72649d1426490f62,0x4356d05d86174f92,0x49cf62fcd5273d8b,0x273d8d5273d8cd35,0xd8c52911204177a5,0x6356d1273b4d5273,0x189b449c95b449cf,0x88f63b4a41e86217,0x8e92907a1b462175,0x6d0ed290d5e93d89,0x7a443d8ed2fc7944,0x7490e9263a4bf290,0x7490f6264a45d271,0xe49c99274509a041,0x62d0d5b4176185d3,0xced173a4bf2549cf,0xd3e17450ed263d85,0xd273d899b4176185,0x4177a45d78175745,0x4d93549cf6334d60,0x35810f63b4d4f63b,0x29268105de949cf6,0x120416811e9267a5,0xf29110f63b4bf259,0x49cf6314d5b43b4b])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g14 : t7g14.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g15 : BankTree := (br [v25,v48,v98,v150,v164,v246,v295,v297] (br [v25,v48,v98,v122,v164,v246,v292,v349] (lf 52 [0xb4a41885d0c01980,0x6356d129266d1273,0xd11b449c95b449cf,0xf63b4d4f63b4c52f,0x907a1b54db4166d0,0x8ed314a444618ed2,0x863b4bf2907a533d,0x192926619273b4d5,0x649cf63565d86266,0x8ed2fd118649c958,0x1885e6261859863d,0x88616249cf62907a,0x9644574f62907a1,0x7a1b462623d8ed29,0xd3d8bf355e0f6290,0xcd5273d8a4259115,0xa41e86f533d8ed2f,0x6290891e94d273d8,0x574f62fc8a44574f,0x964449cf62909344,0xd8992717490e9290,0xe49c992745099243,0x62d0d5b4176185d3,0x4d5273d8bf3549cf,0xe949cf63549cf633,0x9cf62909e448105d,0xf3549cf6290a2444,0x3d8bf29110f63b4b,0x5d17565243a4d578,0x5d1756527265d85d,0xd559490ed355e05d,0x565243d8]) (lf 53 [0xd8a41e8620c01980,0x949c997617575243,0x75e45d78175c05d5,0x65e1292678c5ddd1,0x8265e155265e12a2,0x527450d604176597,0xcd55949095781757,0x5749978175753e49,0x1761978266d05d86,0x5d5d49cf62d111b4,0x55e0f63b4bf445e0,0x9265e05d5d49cf63,0x178165e15d265752,0x5e05d5d49cf63351,0xf644811783d8ed44,0xe09a04177a55d49c,0x381178258105de95,0x54d273d8a4258865,0x8a533d8ed2909622,0xd2fcd5273d8a4258,0x3d8a42588f533d8e,0xd8ed2fca22594d27,0xf3549cf62b4a4443,0x49cf6314d5273d8b,0x243d899243b4e935,0x99243d8ed3549059,0x1243d895b449c])) (br [v25,v66,v97,v115,v122,v164,v237,v246] (lf 53 [0xd8a4258620c01980,0x449c95b4174a5273,0x45d273d8ed2fd11b,0x314a45349cf6254a,0xed445e05d5d49cf6,0x46d178266d15d49c,0x178266d15d49cf64,0x5e095b457527346d,0x75273b4a41e989b4,0x73d911865e099865,0xcd1865e099865752,0x7161978256195d49,0x73d8a41e86210832,0x2907a188420cdc52,0xe862108347149cf6,0x8420d5c5273d8a41,0x367149cf62907a18,0xd273d8a41e862108,0x713d8ed2907a1b54,0x73d8a41e86210837,0x5c4f63b4a4229112,0x9cf62907a188420e,0xca41e8621083c714,0x7149cf6334d53e49,0xe3b4a41e8621083f,0x84c623d8ed334d53,0x40713d8ed2907a18,0x53e49ca41e862108,0x290814449cf6334d,0xb4a41e867533d8ed,0x4a41e86212988f63,0xa41e86217588f63b,0x13d8ed334d53e3b4,0x3d8a41e873188417,0x907a1884b109c527,0x7a1884c6249cf62,0x273d8cd354f92729,0xe49ca41e86214989,0x49ca41e862175893,0xcd354f8ed2fcd53e,0x41e86217d89273d8,0x2907a1cd4d3e49ca,0x907a188616249cf6,0xf63b4cd354f8ed2]) (lf 53 [0x907a1cc611081980,0x7a1a862623d8ed2,0xa41e86d534f92729,0x54f8ed2fcd53e49c,0x7a1b94d273d8cd3,0xa41e8715349cf629,0x92907a1cd4d3e49c,0x9243d8992717490e,0x85d3e49c99274509,0x8b4356d05da51761,0x3549cf62fcd5273d,0xa5273d8d5273d8cd,0x73d8c52911204177,0xcf6356d1273b4d52,0x1e14db449c95b449,0x187a534f9272907a,0x4a4225113e49ca42,0x443d8ed334d53e3b,0xb4bf354f9272908a,0xe4449cf6334d53e3,0x2908f4449cf62908,0x11273d8cd354f927,0xd291113e49ca4259,0x4f9272d0d53e49ca,0x2730cd53e49cbf35,0x34d53e49cc5354f9,0x726490f626490e93,0x4d53e49cda354f92,0x49c993e174e1243a,0x38490ed354f85d38,0xa5174e127264f85d,0x4e1243d8d5])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g15 : t7g15.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g16 : BankTree := (br [v25,v98,v115,v122,v164,v246,v295,v349] (br [v25,v66,v98,v122,v205,v295,v318] (lf 52 [0xd8a41e8621081980,0x5174e127264f9243,0xd02354f9273e4d5a,0x354f927434d53e49,0x5938490953e49d14,0xa4993e4a127354f8,0x64e0593e4a8993e4,0xe174fd3e264f9392,0x755c5d56175545d4,0xe05d6a1757c5d5d1,0x5d96176185d82175,0xcb176d05daf17694,0x177ac5de91775c5d,0x1669586268645e04,0xd53e49ced2d111a5,0x44f927254f9273d8,0x929264f9273b4bf4,0x49c953e49cf6354f,0x99243b4e9335113e,0xd8ed3549059243d8,0x43d8953e49c99243,0x4f85d2949c992]) (lf 53 [0x9ccd1e8621081970,0xde94f9273b5113e4,0x7a53e49cf6448105,0x167a53e49cd20417,0xf9273b4c52914e04,0xe49c953e49cf6354,0x911b44f9273b5113,0x3e49cd1b44f9273d,0x62907a1cc6a626d1,0x2907a1cc6d6249cf,0x88f63b4bf3549cf6,0x9273d8a41e8731c5,0x273d8c52907a1cd8,0x9cf635619273b4d5,0x9c9596176185d824,0xcf63b4c52914d864,0x2907a6249cf62549,0x9586266193e49ced,0x6266193e49cf6446,0x895864f927346958,0x7a1cc62149c5a561,0x31885c7149cf6290,0x175c4f63b4a41e87,0x54f8ed2907a1b462,0x7a1cd4cf63b4cd3,0xf63b4bf3549cf629,0x54f8ed2fca41e94c,0x9273b4d5273d8cd3,0x5593e264f929264f,0x3e49c953e49cf635,0xb4d4f63b4cd2fd11,0x9335113e164f8f63,0x49cf63b4d4f63b4d,0x1b589273d8952917,0x89c4f63b4a41e873,0x49cf6290961e8731])) (br [v31,v39,v48,v66,v98,v164,v237,v436] (lf 53 [0xd8a41e8731881980,0x41e9897817575273,0x5e05d5d4f9273b4a,0x78175753e49cf644,0x178165753e49cd1,0x7a188420c02706a,0x290d5e93d898e929,0x18ed2907a446d0ed,0x15d3d8a41e862536,0x10988f63b4a42591,0x34d53e3b4a41e862,0x83009c1b803d8ed3,0xf6263a4a41e86210,0xe911b43b4a4357a4,0x7a1894d863b4a41,0xed2909644574f629,0xd2907a18842623d8,0x1c4f63b4cd354f8e,0x9cf62907a188420c,0x8621083009c1c804,0x357a4f6263a4a41e,0xb4a41e911b43b4a4,0x4f62907a1894d863,0x623d8ed290964457,0x54f8ed2907a18842,0x2707600f63b4cd3,0x98e92907a188420c,0x46d0ed290d5e93d8,0x86253618ed2907a4,0xa4259115d3d8a41e,0x41e86210988f63b4,0x3d8ed334d53e3b4a,0xd8a41e8621083071,0x8420c02707a01273,0xe93d898e92907a18,0x907a446d0ed290d5,0x8a41e86253618ed2,0xf63b4a4259115d3d,0xe3b4a41e86210988,0x830713d8ed334d53,0x1273d8a41e86210,0x7a188420c02707e,0x1e93d898e929]) (lf 53 [0x90621083009c1f80,0x8ed2907a446d0ed2,0x5d3d8a41e8625361,0x988f63b4a425911,0x4d53e3b4a41e8621,0x6210830713d8ed33,0x708201273d8a41e8,0xe92907a188420c02,0xd0ed290d5e93d898,0x253618ed2907a446,0x259115d3d8a41e86,0xe86210988f63b4a4,0x8ed334d53e3b4a41,0xa41e86210830713d,0x20c02708601273d8,0x3d898e92907a1884,0x7a446d0ed290d5e9,0x41e86253618ed290,0x3b4a4259115d3d8a,0xb4a41e86210988f6,0x713d8ed334d53e3,0x273d8a41e8621083,0x3d8ed2907a1b54d,0x1e8621083009c228,0xa4357a4f6263a4a4,0x63b4a41e911b43b4,0x574f62907a1894d8,0x42623d8ed2909644,0xd354f8ed2907a188,0x188420c1c4f63b4c,0xe86d5349cf62907a,0x2708e00f63b4a41,0x98e92907a188420c,0x46d0ed290d5e93d8,0x86253618ed2907a4,0xa4259115d3d8a41e,0x41e86210988f63b4,0x3d8ed334d53e3b4a,0xd8a41e8621083071,0x8f63b4a422911273,0xf63b4a41e8621758,0xa188420c02709200,0xd5e93d898e92907,0xed2907a446d0ed29,0xd3d8a41e86253618,0xf63b4a4259115])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g16 : t7g16.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g17 : BankTree := (br [v39,v48,v60,v66,v98,v164,v197,v233] (br [v39,v44,v48,v98,v150,v164,v237,v246] (lf 52 [0x907a1884209c2480,0x4f63b4cd354f8ed2,0xf62907a188420c1c,0x3d8ed2908a4449c,0x1e8621083009c258,0xa4357a4f6263a4a4,0x63b4a41e911b43b4,0x574f62907a1894d8,0x42623d8ed2909644,0xd354f8ed2907a188,0x188420c1c4f63b4c,0xb4bf3549cf62907a,0x7a18842101c4f63,0x3009c26803d8ed29,0x6263a4a41e862108,0x911b43b4a4357a4f,0x7a1894d863b4a41e,0xd2909644574f6290,0x2907a18842623d8e,0xc4f63b4cd354f8ed,0xcf62907a188420c1,0xa41e862108407149,0x20c02a09e00f63b4,0x1494ce92d07a1884,0xa4f6263a4a41e862,0xa1894db43b4a4357,0x2909644574f62d07,0xd07a1884262450ed,0x5143b4cd354f8ed2,0xb41e862108300adc,0x4450ed314a4443a4,0x852533d8ed314b44,0xe93d898e92907a18,0x907a446d0ed290d5,0x8ed314a444618ed2,0x5d3d8b41e862533d,0xc54d143b4a425911,0x84262450ed2907a1,0xcd354f8ed2d07a18,0x2108300b1c5143b4,0x7a4f6263a4a41e86,0xa41e911b43b4a435,0x63b4c529111863b4,0x574f62907a1894cf]) (lf 53 [0x9096188300b02780,0x7a18842623d8ed2,0xf63b4cd354f8ed29,0x41e862108300b9c4,0x2907a18852533a4b,0xed290d5e93d898e9,0xd3d8b41e862536d0,0x189143b4a4259115,0x98e92907a188420f,0x46d0ed290d5e93d8,0x86253618ed2907a4,0xa4259115d3d8a41e,0x41e86210988f63b4,0x4f8ed2d0d54e3b4a,0xed354d5143b4cd35,0xd2907a1884c623d8,0x988f63b4b435450e,0xd53e3b4a41e86214,0xa1885b623d8ed334,0x1082f713d8ed2907,0xd0d5143b4a41e862,0x7a18852623d8ed2,0x7a1885d623d8ed29,0x63b4b435450ed290,0x1e862108380c1c4f,0xa4357a4f6263a4a4,0x63b4a41e911b43b4,0x574f62907a1894d8,0x39623d8ed2909644,0x6263a4a41e862108,0x911b43b4a4357a4f,0x7a1894d863b4a41e,0xd2909644574f6290,0x1e8621083c623d8e,0xbf263a4b4263a4a4,0xa4d5263a4cd263a4,0xd899e917798e9263,0x67a586268105de63,0xe929096357a5b42])) (br [v39,v48,v60,v98,v150,v164,v237,v436] (lf 53 [0x90621083c0c02780,0x4176b8e9263a4c52,0x7268405dae3b499b,0x4bf357a5b4266d12,0x357a4f6314d5b43b,0xa5b43d8d5e96d0ed,0x92907a447a5b4257,0x9813b4998617604e,0x89986574998649c9,0x35618ed2fcd5e961,0xa5863d8d5e9618ed,0xd29096447a586257,0x618ed314a444618e,0x538405db4618ed35,0xd898e92907a18852,0xd536d0ed290d5e93,0x3d898e92907a1885,0x7a446d0ed290d5e9,0x61e86253618ed290,0xd5e93d898e92909,0x3d8995d17564e929,0x265753e265e05d59,0xd55d3d8b4356195d,0xd3d8cd35574f62fc,0x4f635574f6354d55,0x173a4a4258d1e957,0x17450ed263d85ced,0x186175385d3e]) (lf 53 [0x90961883c0c02780,0xd1749cf6266d0ed2,0x4f63b4bf357a45d5,0x314a4443d8ed334d,0xd5b4574ed35574f6,0xd2907a536d15d3d8,0x6195d3d8d586574e,0x6210840626195d25,0xa18852533a4b41e8,0xd5e93d898e92907,0xb41e862536d0ed29,0x43b4a4259115d3d8,0x3b4a41e862105891,0x42623d8ed2d0d514,0xe533a4b41e862130,0x3d898e92907a1884,0x7a446d0ed290d5e9,0xa1885253618ed290,0xc98e92d098e92907,0x3a498e933498e92f,0x17798f6267a45de6,0xe96d099e96189a04,0x14a4353a4a4258d5,0x66d05dae3a498e93,0x449c9a10176b8ed2,0xed2fcd5e96d099b,0x3b4d5e93d8c5356d,0x95e96d0f6357a5b4,0x13a4a41e911e96d0,0x726604ed266185d8,0x6195d266192])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g17 : t7g17.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g18 : BankTree := (br [v39,v48,v66,v98,v122,v164,v233,v449] (br [v39,v48,v66,v98,v117,v164,v237,v436] (lf 52 [0x907a148420c02780,0x5863b4bf357a5862,0x618f6357a5863b4d,0xa425911e961895e9,0x63b4c529111863b4,0xe10176d1863b4d58,0x263a4a41e86216d4,0x11b43b4a4357a4f6,0x21754d863b4a41e9,0x1885f533a4b41e86,0xb4b41e910e92d07a,0x53450ed30cd5863,0x3d898e92907a1886,0x7a446d0ed290d5e9,0xa1a06253618ed290,0xd5e93d898e92907,0xa41e86a446d0ed29,0xa4bf263a4b4263a4,0x7798e9263a4cd263,0x68105de63d899e91,0x6357a5b4267a5862,0x3a4c5290d4e92909,0x3b499b4176b8e926,0x266d127268405dae,0xd5b43b4bf357a5b4,0x96d0ed357a4f6314,0x5b4257a5b43d8d5e,0x443a4b41e86d447a,0xe873443a4b41e871,0x4a41e875443a4b41,0x7a4f6263a]) (lf 53 [0x9075188420c02780,0x4a41e877446d0ed2,0x3b4a4357a4f6263a,0xd4e92d07a1e111b4,0x57a4f6263a4a4218,0xed2b4d5c43b4a43,0x2ecd5b43b4b43545,0x50ed29079443d8ed,0xd2fcd4f63b4b4354,0x3a4a42087a44450e,0xe929083357a4f626,0xa4a4218d5e93d898,0x63a4bf263a4b4263,0x917798e9263a4cd2,0x6268105de63d899e,0x8a357a5b4267a58,0x353a4b423cd4e92d,0xd5e93d898e929091,0x92909e353a4b4258,0xed28cd5e93d898e,0x2d098e92c0a43545,0xe931c98e92ec98e9,0x98e935498e932498,0x305d053a498e938c,0x5d4b174505d11174,0x8f175c45d6f17538,0x6445d])) (br [v39,v48,v66,v98,v122,v164,v268,v312] (lf 53 [0x907a188420c02780,0x77ec5dc417704e92,0x43ac99143a899fd1,0xd053b499143b0991,0x1743c5d0e174305,0x744c5d12174445d1,0x685d17174545d141,0x5d1f174785d1b174,0x46174c45d2317488,0x175385d4c1752c5d,0x6445d901763c5d7e,0x85dc1176f05da917,0xa14177645dc41770,0x899143c099143b89,0x40099143f499053d,0x17414591440c9914,0x17445072649c5d14,0x49c5d244309914]) (lf 53 [0x907a188420c02780,0x76045d39174e10c2,0x4499af176b85d821,0x5099e9175745d274,0xec5d35174b85d244,0x445d4e49c99ab175,0x5450ed294d5c4176,0xed29cd5143b4a63,0x2a4d5143b4a83545,0xd5143b4aa35450ed,0x92d0ad35450ed2ac,0x4b025450ed2bcd4e,0x8ed263d85ced173a,0xd3e174505d11173d,0xd073d899b4176185,0xa177a45d5d1749c5,0x4b2353d8ed2c4d5f,0x353d8ed2ccd4f63b,0x98e92fc98e92ecb4,0x1498e930c98e9300,0x933498e931c98e93,0x8e936898e935498e,0xe938c9])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g18 : t7g18.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g19 : BankTree := (br [v39,v48,v66,v98,v122,v199,v246,v489] (br [v39,v48,v66,v98,v122,v180,v237,v421] (lf 52 [0xd07a188420c02770,0xe45cf6173b45ce92,0x5d14174345d0c173,0x38174a45d2717490,0x175645d3e174e45d,0x6085d811757c5d5d,0x5daf176b85d8617,0xdeb177a45de6176d,0xa267f45dfc177ec5,0x8ec263d8eb263d8e,0x5cf3173c8ed263d,0xcf7173d85cf5173d,0xe173ec5cfa173e05,0x74305d04174045cf,0xe05d36174bc5d111,0x5d81175f05d4e174,0x644]) (lf 53 [0xd07a188420c02780,0x76b85dac17694ed2,0xb89a101775c5dc41,0x63c098f63bc98f63,0xcfd3d898f63c498f,0x41741c5d03174005,0x75645d35174b85d2,0x985dab175ec5d781,0x9d142687c5e04177,0xd05d86174f927264,0x66195d265753e266,0x5357a5b4267a5862,0x3d8ed2d8d4f63b4b,0xed2e0d4f63b4b735,0xe8d4f63b4b9353d8,0x5e93d8bb353d8ed2,0x3b4bd353d8ed2f0d,0x1417430e92fcd4f6,0x13174445d0c3b499,0x267105d91175385d,0xd5143b4c03549d14,0x63b4c635450ed304,0xf])) (br [v39,v48,v66,v98,v122,v246,v276,v516] (lf 53 [0x1c7a188420c02780,0x5e93d8c9357a4f63,0x354cd35450ed328d,0x264505d0c3a498e9,0x175385d1117430ed,0x3549d14267105d91,0xd8ed34cd4f63b4d2,0xd85ced173a4d5253,0xf85d14173d8ed263,0x99b4176185d4e174,0xd5e9175745d273d8,0x93d8e335450ed364,0xcf6267eced3a4d5e,0xc5de9177990c267e,0x899e91779914267e,0x3d8ed357ec59fb79,0x177a45de643099fb,0xe645099e944499fb,0x268605e04177f05d,0xc4267a591267a54e,0xa45de6430f6357a5,0x79914267a511267]) (lf 53 [0xd87a188420c02780,0x1267a54e26811143,0x5c4267a591267a57,0x7f5e9267ede6267a,0xe944495e9450f935,0x9a04177a527450d5,0xf899e94e499e94a4,0x957c99e957499e94,0x9e961899e960899e,0x8d5e96d099e96bc9,0xe9711b4357a59161,0xd0d5143b4a41ed11,0xed2907c443d8ed2,0x35450ed2907d4445,0xb4a41f910f63b4b4,0xf443d8ed2d0d5143,0x2908044450ed2907,0x10f63b4b435450ed,0xd2d0d5143b4a4205,0x6d0ed29082443d8e,0x173b45ce92908334,0x174445cf63b498f6,0x6d05d86174f85d14,0x49c5d073d899c217,0x3b4b0357a45d5d17,0xbf353d8ed2d0d4f6,0x3d8ed334d4f63b4])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g19 : t7g19.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g20 : BankTree := (br [v39,v48,v66,v98,v164,v237,v431,v452] (br [v39,v48,v66,v98,v150,v180,v246,v489] (lf 52 [0xb483188420c02780,0x4447a4f6257a4f63,0x29085443d8ed2908,0xa4a422886443d8ed,0x92908f357a4f6263,0x4a4258d5e93d898e,0x3b4a3357a4f6263a,0xe9263a4c5290d4f6,0xed266d05daf176b8,0x101775c5dae176b0,0x99b449c99ab3d89a,0x56d0ed2fcd5e96d0,0xed334d5e93d8c53,0x3d8d5e96d0ed356d,0xb4257a5b4267a5af,0x43d8ed29087447a5,0x8a443d8ed290884,0xb43b4b435710ed29,0xd0d5143b4a422d11,0xed2908d443d8ed2,0x23d10f63b4b43545,0xd0ed2d0d5c43b4a4,0x6446d0ed29091446,0x2d0a4353a4a42789,0x264505d0c3a498e9,0x175385d1117430ed,0x3549d14267105d91,0xd0ed2d0d4f63b4b0,0x6]) (lf 53 [0xd096188420c02780,0x5143b4bf357a4f62,0x2909c44450ed334d,0xd0ed2909e443d8ed,0x935450ed314a3446,0x3b4ac29110f63b4c,0xb4356d0ed2c0d514,0xd05dae3a498e9314,0x9c9a10176b8ed266,0xd2ecd5e96d099b44,0x498e9324c5356d0e,0x430ed264505d0c3a,0x5d91175385d1117,0xcd5274509a141771,0xf63b4c8356d0ed31,0xd610176d0ed324d4,0x43b4de356d0ed354,0xe9356d0ed38cd51,0x6b914266d05dae43,0x6d099c16b899b417,0xc26708f63b4d5c4,0x5db444499b4176b9,0x5dde176b91426708,0xd171266d14e26840,0xb89a10176d191266,0x1c16])) (br [v39,v48,v66,v98,v191,v237,v276,v436] (lf 53 [0xb4a4188420c02780,0x417709b426711af3,0x77f45de2177645dc,0x6711b6268505e001,0x775c5dcc71099c21,0x585210268405dde1,0x5ae43095ae430f63,0x6d15d266d127450d,0xc46d127357a5b426,0xd0ac447a5c46d0d5,0xed2d0ad443d8ed2,0x353d8ed314b0446d,0xb2446d059b43d8ed,0xd2fcb4443d8ed314,0x495b43b4c3356d0e,0x498f6173b45ce931,0x5d86174f85d143b,0x45d273d89a10176d,0x6d0ed334d5e91757,0xed3a4d5b43b4da35,0xd5ae166b8f6266b8,0xbc99ae166b8f63b4,0x43d8d5e96d099b46,0x4bf447a5b4257a5b,0x450ed31]) (lf 53 [0xb4bf188420c02780,0x544711b4266d1143,0x3b4cd357a4f6324c,0xed353d8ed354d514,0x47a5143d8d5e9450,0x1b4357a5b4450ed4,0xe96d1143d911e971,0xd114347a5c46d0d5,0x3537a5c46d0d1e96,0x2d0d5143b4a41e86,0xb4a41e864533d8ed,0x5533d8ed2d0d5143,0x1994d143b4a41e86,0xb4b435450ed2907a,0xed2907a19d4cf63,0x1a10cf63b4b43545,0xf6173b45ce92907a,0x14174445cf63b498,0x176405d86174f85d,0x1749c5d073d899b4,0xf63b4b0357a45d5d,0xb4bf353d8ed2d0d4,0xd353d8ed334d4f63,0xd11e93d895e93d8e,0xa425910f63b4a420,0x63b4c529110f63b4,0x8ed353d8ed320d4f,0x1e869536d059b43d,0xe86d1a94cf63b4a4,0x4357a4f6263a4a41,0x2907a1cd11b43b4a,0xe9])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g20 : t7g20.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g21 : BankTree := (br [v39,v48,v66,v122,v164,v237,v390,v400] (br [v39,v48,v66,v113,v122,v180,v237,v390] (lf 52 [0xe8731a8420c02780,0x1b43b4a4357a4f61,0x3a498e9314a41e91,0x3b49986176085d81,0x49c9a10176945d81,0xe961899865749986,0xd8c535618ed2fcd5,0xd35618ed334d5e93,0x7a5823d8d5e9618e,0x447a586257a58626,0x14a344618ed29096,0xce9314a4343d8ed3,0xd143b498f6173b45,0x4176445d86174f85,0xd1749cf6268405db,0xa103d8ed357a45d5,0x5db461899b46089,0x1121016841b42684,0xc52fd10f63b4c52d,0x63b4cd31510f63b4,0x4f6257a4f63b4d4f,0xf63b4a41e86b537a,0x33d8ed2907a1b14c,0xd5913b4a41e86d5,0xed314a444618ed2d,0x33d8ed314b444450,0xd5143b4a41e8705,0x3d8ed2d]) (lf 53 [0xd07a1c4420c02780,0x4a41e87353618ed2,0x44618ed2d0d5913b,0x14b444450ed314a4,0x4a41e875533d8ed3,0xed2907a1dd4d863b,0x33d8ed314a444618,0x94d863b4a4218785,0x8344618ed290821e,0x92908644618ed290,0x9813b4998617604e,0x89986574998649c9,0x35618ed2fcd5e961,0xa5863d8d5e9618ed,0xd29091447a586257,0x618ed2909e44618e,0xb435618ed2c0a444,0x4ed266185d813a4,0x66195d2661927266,0x5863b4bb357a5862,0x3b4c535450ed308d,0xc935618ed31cd591,0x5618ed354d5863b4,0x50c3a4d5863b4e33,0x85d8145099861760,0x645862663d812661,0x8143099903d8ed35,0x901761911266185d,0x9986538998145099,0x8998f60499865c4,0x1916])) (br [v39,v48,v66,v134,v164,v197,v237,v390] (lf 53 [0xb4a41e8420c02780,0x76985d9117641863,0x445dfd177105da91,0x40599161c9a14178,0x405da51765d91266,0x14309581430f6358,0x95d2661927450d58,0x61927357a5862661,0x863564586574d591,0x63b4b42b511e9645,0x859863d8ed2c1118,0x35618ed2fcb44461,0x18ed30cd4f63b4c2,0xd334d5863b4c5356,0x4d5863b4da35618e,0x16604f626604ed3a,0x8116604f63b4d581,0xd5e9618998660899,0x47a586257a5863d8,0x58626619143b4bf4,0x357a586450ed4464,0x19143d911e964586,0x4347a591618d5e96,0x7a591618d1e96191,0x59863d8ed2908353,0x63b4a42288653618,0x911863b4a423d118,0xc229111863b4a425,0xf63b4]) (lf 53 [0x14a4218420c02780,0xdaf618ed35618ed3,0x9e2594e10176d05,0xed2d0a444618ed29,0x189986450ed35618,0x8ed314b42914d916,0x8405db4618ed3561,0xc544450ed314c344,0x63b4c9353d8ed31c,0x91426644f63b4d58,0x586266445d861760,0x644f63b511911664,0x10176d186450d610,0x9a10176d191618d6,0x44961484099c46d0,0x8ed314c32d14e106,0x353d8ed31cc5443d,0x86166185d823d8ed,0x43b4a41e86210d89,0x844623d8ed2d0d51,0xb435450ed2907a18,0x41e86211588f63b4,0x3d8ed2d0d5143b4a,0x50ed2907a1884662,0x211d88f63b4b4354,0x2d0d5143b4a41e86,0x907a18848623d8ed,0x8f63b4b435450ed2,0x143b4a41e8621258,0x884a623d8ed2d0d5,0x4b435450ed2907a1,0x7a1885213188f63b,0x90d5e93d898e9290,0x8ed2907a446d0ed2,0x61])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g21 : t7g21.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g22 : BankTree := (br [v39,v48,v82,v98,v122,v164,v233,v368] (br [v39,v48,v82,v98,v109,v122,v246,v489] (lf 52 [0xd07a1884c0c02780,0xed2909644574f62,0xe92907a1884e5245,0xf63b498f6173b45c,0x174f85d14174445c,0x1741cf6266d05d86,0x7a45d6e175745d27,0xed2d0d4f63b4b035,0x34d4f63b4bf353d8,0x5e93d8ed353d8ed3,0x3b4a420d11e93d89,0x10f63b4a425910f6,0x529110f63b4a4271,0x6d0f63b4d4f63b4c,0xed2907a1a14db416,0x63d8ed2907a533d8,0x7a1884f62618598,0xf63b4bf353d8ed29,0x63b4a41e86214188,0x3b4a41e86214588f,0x907a1885b14988f6,0xd290d5e93d898e92,0x2907a1885d536d0e,0xed290d5e93d898e9,0x3618ed2907a446d0,0x898e92907a1885e5,0x536d0ed290d5e93d,0xd898e92907a1885f,0x2536d0ed290d5e93,0x3d898e92907a1a86,0x6d446d0ed290d5e9,0x3a4a41e8]) (lf 53 [0xe86d188520c02780,0x1b43b4a4357a4f61,0x3d898e92907a1c51,0x73446d0ed290d5e9,0x57a4f6263a4a41e8,0x7a1d511b43b4a43,0x290d5e93d898e929,0xa4a41e878446d0ed,0x43b4a4357a4f6263,0x79443d8ed2b4d5b,0xf63b4bf353d8ed29,0xd898e9290861e910,0x6263a4a4228d5e93,0x898e92908f357a4f,0x263a4a4258d5e93d,0x98e92909e357a4f6,0x53d8ed28cd5e93d8,0x8e92d098e92b4a43,0x498e930c98e92fc9,0x36898e933498e931,0x173a458e938c98e9,0x4305cf9173d85ced,0xc5d24174505d0d17,0xd39174e05d291749,0xf175745d59174f85,0x5bc5d5])) (br [v39,v48,v82,v98,v122,v164,v246,v376] (lf 53 [0x907a188520c02780,0x76045d71175c0e92,0xbc5dae176185d821,0x5de9177985db4176,0xd8eb263d8ea267ac,0x73c8ed263d8ec263,0xd85cf5173d05cf31,0x5cfa173e05cf7173,0x4174045cfe173ec,0x174bc5d11174305d,0x5f05d4e174e05d36,0x5da5176445d8117,0xdd7177105dae176b,0x8ef263d8ee268405,0x3d8f1263d8f0263d,0x40c5d00173f4f626,0x45d2e174905d0717,0x159174d]) (lf 53 [0x907a188520c02780,0x76ac5d7b175e0f62,0x509a1f178105de61,0x76185d3e49c99274,0x6574995d4f899b41,0x5e96d099e9618998,0x3b4a6353d8ed294d,0xa8353d8ed29cd4f6,0x53d8ed2a4d4f63b4,0x8ed2acd4f63b4aa3,0x2bcd5e93d8ad353d,0x94f63b4b0353d8ed,0x98f6173b45ce92d0,0x5d86174f85d143b4,0x5d5d1749cf6266d0,0x5ced173a4bf257a4,0x5d3e17450ed263d8,0x5d273d899b417618,0xc0358105de917574,0x53d8ed304d4f63b4,0x4f6314d5e93d8c33,0x33494f63b4ca357a,0xf6173b45ce9])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g22 : t7g22.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g23 : BankTree := (br [v39,v48,v82,v98,v164,v233,v430] (br [v39,v48,v82,v98,v122,v390,v489] (lf 52 [0x347a188520c02780,0x76185d3e17450ed3,0x75745d273d899b41,0x9353d8ed354d5e91,0x7a4f6368d4f63b4d,0xed3a4d5e93d8e335,0x5de63d899e917798,0xed357a459e6167a4,0x5e04177f05de63d8,0xa53e267a51426860,0x57a5b4267a586267,0x9e943499e93e4f63,0x5de949c99e94509,0x7a539267a5292681,0x267a55d267a53e26,0x71267a570267a55f,0xa586267a582267a5,0x67a5b4267a5af267,0x77b05deb7a499e61,0x245e04177f05df21,0x5a221787c5e18178,0x810]) (lf 53 [0x187a188520c02770,0x41ed11e96d095e96,0x3b4a41f110f63b4a,0x10f63b4a41f510f6,0x41fd10f63b4a41f9,0x3b4a420110f63b4a,0x10f63b4a420510f6,0x421910f63b4a420d,0x3b4a422911b43b4a,0x10f63b4a422d11b4,0x423d10f63b4a4235,0x3a4a4258d1b43b4a,0x450ed263d85ced17,0x899b4176185d3e17,0xcd5e9175745d273d,0xf63b4cd353d8ed2f,0x8d11b43b4a427910,0x4ac29110f63b4c52,0x356d0ed2b4d4f63b,0xd0ed2fcd5b43b4b4,0x931495b43b4c3356,0x43b498f6173b45ce,0x76d05d86174f85d1,0x75745d273d89a101,0xa356d0ed334d5e91,0x3d8ed378d5b43b4d,0xed3a4d5b43b4e335,0x5dae3d899b4176b8,0x6d0])) (br [v39,v48,v82,v106,v164,v197,v237,v246] (lf 53 [0xa4a4188520c02770,0xe3d8ed356d059ae3,0x43e49a10177785da,0x9b445099b443499b,0x499b44a499b449c9,0x57499b44f899b44e,0xb45c099b457c99b4,0x99b460899b45c499,0x99ae168405db4618,0x105db66d099b46bc,0x5dde1775c5dcc177,0xf4177ac5de917788,0x273d8d610168405d,0xa5b4266d15d266d1,0x47a5b4256d127257,0x4bf443d8ed314b44,0xb43d8ed353d8ed31,0xd8ed334c5446d059,0x93d895e93d8ed353,0x95e96d0f63b511e,0x247a5b43d8d1e96d,0xb4a41e863537a5b4,0x8ed2907a1914cf63,0xf63b4a41e866533d,0x33d8ed2907a19d4c,0xf63b4a41e8685]) (lf 53 [0x14a41a8520c02780,0x4a41e86d533d8ed3,0xf63b4c529111863b,0x33d8ed2907a1c14c,0xd4d863b4a41e8715,0xa444618ed2907a1c,0x42587a533d8ed314,0x3b4c229111863b4a,0xc535618ed30cd4f6,0x5618ed368d5863b4,0x9813d899813b4e93,0x499813d8ed356045,0x6198226604598657,0x865749586574f635,0x6618f63b4a42594d,0x8ed314c32914d861,0x17608f63b4c5443d,0x7a18853626185986,0xa18854623d8ed290,0x18855623d8ed2907,0x8856623d8ed2907a,0x857623d8ed2907a1,0x58623d8ed2907a18,0x9623d8ed2907a188,0x623d8ed2907a1885,0x23d8ed2907a1885a,0x574f62907a1885b6,0x5d623d8ed2909644,0x6263a4a41e86a188,0x911b43b4a4357a4f,0xe93d898e9290861e,0x30e9263a4b4290d5,0x445d0c3b49914174,0x5d91175385d12174,0xb4b03549d1426710,0xf63])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g23 : t7g23.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g24 : BankTree := (br [v39,v48,v98,v122,v145,v164,v246,v349] (br [v39,v48,v98,v106,v122,v246,v349,v489] (lf 52 [0xc47a1885d0c02780,0xd173a4b4253d8ed2,0xe17450ed263d85ce,0x73d899b4176185d3,0x57a45d78175745d2,0xed334d5143b4bf3,0x3b4d4f63b4d53545,0x11e9450f6357a514,0x421110f63b4a420d,0x3b4a421910f63b4a,0x11143b4a425911b4,0xd314d5b43b4b4291,0x99b4450ed35450e,0xf63b4c52d111c46d,0x33d8ed2907a1a14c,0x111863b4a41e86a5,0x861e94cf63b4c529,0xd2d0a444618ed290,0x89986450ed35618e,0xa41e862179899161,0x23d8ed2d0d5143b4,0x574f62d07a1885f6,0x6062450ed2909644,0x644574f62907a188,0x1a062623d8ed2909,0x909644574f62907a,0x961e86a533d8ed2,0x290d5e93d898e929,0x593d8995d17564e9,0x5d265753e265e05d,0xfcd55d3d8b435619,0x15d3d8cd35574f62]) (lf 53 [0xd87a1a8620c02780,0xce929096347a55d3,0xd143b498f6173b45,0x4176445d86174f85,0x9175745d273d899b,0x4cd353d8ed2fcd5e,0x5d3d8c529110f63b,0x74f6356d15d3b4d5,0x4f62d07a1b54db45,0x53450ed290964457,0xd0d5143b4a41e86f,0x8b41e871533d8ed2,0x143b4a4259115d3d,0x4574f62d07a1cd4d,0x87453450ed290964,0x7a1d54cf63b4a41e,0xd2909644574f6290,0x3d8a41e877533d8e,0x4cf63b4a4259115d,0x644574f62d07a1e1,0x2909644574f62908,0x10f63b4b435450ed,0x21e94cf63b4a4279,0x2908344574f62908,0xa4a42588644574f6,0x92909e357a4f6263,0x4e9290d5e93d898e,0x5d593d8995d1756,0x6195d265753e265e,0xf62fcd55d3d8b435,0xd8d55d3d8cd35574,0x4f62d08a447a55d3,0x574f62d08f4457])) (br [v39,v48,v98,v122,v164,v180,v233,v349] (lf 53 [0x90911e8620c02780,0xed2909344574f62,0x25910f63b4b43545,0xd5e93d898e92909e,0x7430e9263a4b4290,0x74445d0c3b499141,0x5099c4176445d4e1,0x4253d8ed2c0d5274,0xd263d85ced173a4b,0x4176185d3e17450e,0x9175745d273d899b,0x4cd35450ed2fcd5e,0x353d8ed354d5143b,0xa5143d8d5e9450ed,0xc443d8ed2909b447,0x2909e343d8ed2909,0x3b498f6173b45ce9,0x6185d3e174505cf6,0x49cf6267105db417,0x3b4b4357a45d5d17,0xcd353d8ed2fcd4f6,0x57a4f63b4d4f63b4,0xed290a2447a4f62,0x29110f63b4b43545,0x64e92d0d55d3d8b0,0x5]) (lf 53 [0xd0a41e8620c02780,0x817564f626574e92,0x586574995d4f8997,0x3d8c735574f62ecd,0xd535574f6324d55d,0x5574f638cd55d3d8,0x96f3d8996f3b4e93,0x96f175745d594309,0xd59265745d594509,0x5bcf63b4d56f165b,0x5bc5d5d175650c26,0x1756514265751126,0x53899dd175e05d70,0x357105d91574995d,0x11265745d59430f6,0x9978175651426575,0x74996f564995d538,0xf45dc4176445d715,0xd444955d450f9357,0x9781757527450d55,0x8995d4e4995d4a49,0x6185d82574995d4f,0x6d05daf17])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g24 : t7g24.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g25 : BankTree := (br [v39,v48,v98,v143,v150,v180,v237,v246] (br [v39,v48,v98,v122,v180,v246,v349,v491] (lf 52 [0x50a41e8620c02780,0xe4f8d5eb177a55d4,0x511916195d355754,0xed2c1115d3d8b42b,0xd1115d3d8955d3d8,0x4f62fcd55d3d8bb2,0x30cd55d3d8c03557,0xd55d3d8c535574f6,0xd3d8cd35574f631c,0x8da35574f6354d55,0x35574f638cd55d3d,0xf6265745d593b4e9,0x5d16564595d17564,0x5d7017564f63b4d5,0x995d45099dd175e0,0xd05d86574995d4f8,0xd434995d3e4f6356,0xd5d49c995d450995,0x5392657529265e05,0x49959165753e2657,0x5d68175805d5f57,0xd86176085d78175c,0xd176d05daf176785,0x7a45dd]) (lf 53 [0xd8b41e8620c02780,0x77f45dfc177ad5d3,0xf89578168885e1f1,0xd2fd1186574955d4,0x575143d8d55d450e,0xed35574f6354cd44,0x4575143d8d55d450,0x4f625574f63b4d54,0x447a55d450ed4457,0x7514347a55d450f6,0x8ed290962094de95,0xf63b4a425883533d,0x9110f63b4a427110,0xd5d3d8955d3d8ed2,0x44574f62908a2194,0x909344574f62908f,0xce929096343d8ed2,0xd143b498f6173b45,0x4176d05d86174f85,0x9175745d273d899c,0x4cd353d8ed2fcd5e,0x257a4f63b4d4f63b,0xd0ed2909e447a4f6,0x4443d8ed290a2446,0x3d8ed35574f6314a,0x5d3d8d5b457499dd,0x8a537745db4176bd,0xd2d0d5143b4a4258,0x3d8ed2909e443d8e,0x1143b4a42588f53])) (br [v39,v48,v98,v150,v164,v237,v246,v273] (lf 53 [0xd09623c620c02780,0x8ed2909e443d8ed2,0xf63b4a425891533d,0x4450ed2909a2594c,0x9e343d8ed2909c4,0x498f6173b45ce929,0x85d3e174505cf63b,0x45d273d899b41761,0x3d8ed2fcd5e91757,0xa428510f63b4cd35,0x43b4a428910f63b4,0xd5143b4ad291111,0x173a4b4253d8ed2c,0x17450ed263d85ced,0x3d899b4176185d3e,0x2ecd5e9175745d27,0xd5143b4bf353d8ed,0x43b4c535450ed30c,0x4c9353d8ed31cd51,0x35450ed334d4f63b,0x50ed368d4f63b4d5,0xd378d5143b4dd354,0xd4f63b4e335450e,0xf63b4e5353d8ed39,0x991417430ed3a4d4,0x590c164505d0c3d8,0x10c3d8ed35450]) (lf 53 [0xb4a4258620c02780,0x75c45d4e17444f63,0xf45de2177105d911,0x34990c16450f9267,0x7459142644459144,0xe45d2b174a45d271,0x5d5d175385d3e174,0x86176085d711757c,0x176d05daf176445d,0x7885dde177745dc4,0x899fd177ac5de917,0x6458626538594e4f,0x71059c46d0999116,0x175745d27450f635,0xb42b5112745095e9,0x43d8ed2c0d0f63b4,0x4c3353d8ed2fcb44,0x353d8ed314d4f63b,0xbcf63b4d4f63b4cd,0x1eb177a45db4176])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g25 : t7g25.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g26 : BankTree := (br [v39,v57,v66,v98,v150,v164,v237,v246] (br [v39,v48,v122,v134,v164,v349,v390] (lf 52 [0xb4b4258620c02770,0xd2fd11e93d895b43,0x4cd4445059143d8e,0x143d8ed353d8ed35,0xb4a42789a5345059,0xcf63b4a42710cf63,0x443d8ed290a22794,0xb4de353d8ed314a4,0x4176bcf63b4d4f63,0x36d059de177745db,0x4d55d3d8c52d0a45,0xb4574f6356d15d3b,0xb4d55d3d8c931511,0x15d450f635575143,0x574d5b4575143b51,0xd15d450f644711b4,0xd450d1c46d15d356,0x3d8ed314b4536d15,0x7a1a1895d3d8955d,0xd29110f63b4a4258,0x90d5d3d8955d3d8e,0x6d1a988f63b4a425,0x4259115d3d8a41e8,0x2907a1cd4cf63b4a,0xd8ed2909644574f6,0x1863b4a42587a533,0x3b4d55d3d8c52911,0x5d82574f6356195d,0x9096536195d25618,0x8f63b4d4f63b4c52,0x4a45361859861760,0x5d3d8955d3d8ed31,0x6574ed290861e989,0x6195d3d8d58]) (lf 53 [0x74a42187a0c02770,0x95d3b4b42914d865,0x5749586574f63561,0xd586575143b51186,0xd450f64464586574,0xd1916195d356195,0x916195d346195d45,0xd2907a188420c5c5,0x988f63b4b435450e,0xc4f63b4a41e86214,0xed2907a188420c9,0xcdc4f63b4b43545,0x5450ed2907a18842,0x86214988f63b4b43,0x420d1c4f63b4a41e,0x435450ed2907a188,0x1e86214988f63b4b,0x88420d5c4f63b4a4,0x4b435450ed2907a1,0x7a188420d9c4f63b,0x63b4b435450ed290,0x3b4a41e86214988f,0x907a188420ddc4f6,0x8f63b4b435450ed2,0xf63b4a41e8621498,0xd2907a188420e1c4,0x584f63b4cd354f8e,0x5ce92907a188420e,0x5cf63b498f6173b4,0x4c174f85d1417444,0x73d899b4176185d,0x357a45d5d1749c5d,0xd8ed2d0d4f63b4b0,0xd334d4f63b4bf353,0x4d4f63b4d3353d8e,0x447a4f6257a4f63b,0x3d8ed29083])) (br [v39,v60,v66,v98,v122,v205,v246,v489] (lf 53 [0x9096188420e42780,0x8ed314a4443d8ed2,0x6d059b43d8ed353d,0x4cf63b4a41e86853,0x616618f63b4a41e9,0x3b4a41e862139898,0xb4a41e86214988f6,0x4a41e86217588f63,0xa42587a18988f63b,0xd3d8ed29110f63b4,0x4a42590d5d3d8955,0x7a188420e9c4f63b,0x63b4bf353d8ed290,0x2907a188420edc4f,0x88421003c713d8ed,0x5e93d898e92907a1,0x2907a446d0ed290d,0xd8a41e86253618ed,0x8f63b4a4259115d3,0xf63b4a41e8621058,0x92907a1cc6210988,0xed290d5e93d898e,0x263a4a423c7a446d,0x98e9334a4357a4f6,0x993e174e45d383a4,0x5da5174e05d363b4,0xf927264d4f62675c,0xe3b4b4355753e264,0x4ca354f8ed2fcd53,0x3b45ce933494f63b,0x4f85d143b498f617,0x899b4176185d4e17,0x5745d273d]) (lf 53 [0x347a188420f02780,0x53e3b4d5357a4f63,0x3d8ed353d8ed364d,0x393d8d5e94f89a18,0x61e9267a53e267a5,0xf443d8ed2908d448,0x29096446d0ed2908,0x10f63b4cd354f8ed,0xd334d53e3b4c5291,0x899b44e4ed356d0e,0x31511d76d099b44f,0x907a1c14cf63b4cd,0x4a41e873533d8ed2,0xf63b4c529111863b,0x4618ed2908f1e94c,0x4ed35618ed334a44,0x61899864f899864e,0xb4a41e86217589a5,0x2623d8ed334d53e3,0x44574f62907a1cc6,0x3c7a533d8ed29096,0x4a4259115d3d8a42,0x443d8ed334d53e3b,0xf8ed35574f6334a4,0xe26575393d8d55d4,0x4cd445753e255753,0x53574f625574f63b,0x594cf63b4a42588f,0x8ed353d8ed334a42,0x4d13e164f85d393d,0x621083d713d8ed33,0x20f9c4f63b4a41e8,0x713d8ed2907a1884,0xe3b4a41e86210840,0x4cd354f8ed2d0d54,0x623d8ed354d5143b,0x4f8ed2907a18852])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g26 : t7g26.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g27 : BankTree := (br [v39,v66,v98,v115,v122,v164,v237,v273] (br [v39,v66,v95,v115,v122,v164,v237,v276] (lf 52 [0x347a188521002780,0x87318841713d8ed3,0xed2d0d5143b4a41e,0x63b4a41e877533d8,0x3b4a41e8731a988f,0x907a1884b109c4f6,0x8f63b4b435450ed2,0x3e3b4b41e8621318,0x884e62450ed334d5,0x4cd354f8ed2907a1,0x7a1cc6214988f63b,0x90d5e93d898e9290,0x4cd2907a446d0ed2,0x4993e174e0e9263a,0x4f927266945d383b,0x3e3b4b4355753e26,0xa4cd254f8ed2fcd5,0x50ed263d85ced173,0x99b4176185d3e174,0xd5e9175745d273d8,0x94f8f6357a53e3b4,0x4d53e3b4a425911e,0xed314a4443d8ed33,0xb4d5b43b4cd354f8,0x8ed334c5446d13e3,0x863b4a41e873533d,0xe94cf63b4c529111,0x8ed35618ed334a41,0x16d89a561899864f,0x34d53e3b4a41e862,0x7a1885d623d8ed3,0x143b4cd354f8ed2d,0xe3b4b41e86217d89,0x450ed334d53]) (lf 53 [0x907a1cc5f1082780,0x8f63b4b435450ed2,0x3e3b4a41e8621818,0xe873533d8ed334d5,0x86818988f63b4a41,0xed334d53e3b4a41e,0x92907a1cc6a533d8,0xed290d5e93d898e,0x263a4cd2907a446d,0x383b4993e174e0e9,0x3e264f927266945d,0xfcd53e3b4b435575,0xd173a4cd254f8ed2,0xe17450ed263d85ce,0x66d05d91176185d3,0x57a45d5d1749cf62,0x53e3d8d5e94f8ed3,0x354f8ed29096447a,0xb4c529110f63b4cd,0xd356d0ed334d53e3,0x3b4cd31511b44f8e,0xf8ed2d07a1b54cf6,0xa1b94d143b4cd354,0x3b4b435450ed2907,0xf8ed2d07a1c54cf6,0x71cd4d143b4cd354,0x7a4f6263a4a41e87,0x861e911b43b4a435,0x90d5e93d898e9290,0x417430e9263a4b42,0x10c3b4991])) (br [v39,v66,v98,v122,v134,v191,v237,v318] (lf 53 [0x907a1cc621082780,0x76445d4e17444ed2,0x549d14267105da91,0xce92d094f63b4b03,0xd143b498f6173b45,0x4176945d86174f85,0x9175745d273d899b,0x4cd35450ed2fcd5e,0x353d8ed354d5143b,0xa5143d8d5e9450ed,0x6443d8ed29083447,0x29096446d0ed2908,0xd0ed2d0a444450ed,0x43b4d5143b4c5356,0x4b444711b4266d11,0xa41e875533d8ed31,0x33d8ed334d53e3b4,0xd4cf63b4a41e8765,0xa5174f8ed2907a1d,0xe878533d8ed334d5,0xed334d53e3b4b41,0x354f8ed290864445,0x90821e94cf63b4cd,0xf63b4cd354f8ed2,0x334d53e3b4a420d1,0xa4cd29086443d8ed,0xb4993e174e0e9263,0x64f927266945d383,0x13e3b4b4355753e2]) (lf 53 [0xfc861e8621082780,0xd173a4cd254f8ed2,0xe17450ed263d85ce,0x67105db4176185d3,0x57a45d5d1749cf62,0x53e3d8d5e94f8ed3,0x354f8ed2d08a447a,0xb4a423911143b4cd,0xf443d8ed2d0d5143,0x3b4b435538ed2908,0xd535450ed334d53e,0xe3b4a424510f63b4,0x96443d8ed334d53,0x143b4cd354f8ed2d,0x34d53e3b4a427911,0x8ed2c0a4443d8ed3,0x3a498e9334b4354f,0x174e0ed264f85d38,0x5d4f8993e49c99a5,0xb4c7354f8ed2ecd5,0xd354f8ed324d53e3,0x5d0c3a498e9354c,0x85d1117430ed2645,0xd14267105d911753,0x354d4f63b4d33549,0xd5143b4e1354f8ed,0x8430e9354f8ed38c,0x13])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g27 : t7g27.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g28 : BankTree := (br [v39,v66,v98,v122,v180,v295,v318] (br [v39,v66,v98,v122,v180,v205,v233] (lf 52 [0xa4a41e8621082780,0xe174e114264f90c3,0x54e4f8994b4e0993,0x4e10c26530f63b4d,0x5305d3e444993e17,0x8645da5174e11426,0x26539392652d3826,0x175c45d4e175313e,0x7105da9176445d74,0xc9a1d177f45dd917,0x5594e26530594e4f,0x49a191775c5da517,0x3d8d5a969499a564,0x14354e10c254e10c,0xa45d5d4f8993e49d,0xe4f8d54e4f927357,0x4f8ed2d0ad445754,0xcd2c111143b4cd35,0x53d8ed34cd4f63b4,0x4444f8593e3d8ed3,0x3b4bf354f8ed2ecb,0xc3354f8ed300d53e,0x54f8ed314d53e3b4,0x13e3b4c73]) (lf 53 [0x34b41e8621082770,0xb498f6173b45ce93,0xd05d86174f85d143,0xa45d5d1749cf6266,0xd368d53e3b4d5357,0xcd4f63b4e1354f8e,0x383b4e9354f8ed38,0x3e174e0f6264f85d,0xf63b4d53e164e059,0xf9268645da5174e0,0xf914264f90d264f8,0x64f929264f927264,0xf4f8993e4e499381,0x75745d56175385d3,0x185d82175a85d5f1,0x5db4176bc5da5176,0xfc177ac5de91775c,0x268745e19177f45d,0x273d8d5a51669586,0x1e9175753e264f9])) (br [v39,v66,v98,v122,v205,v237,v276,v313] (lf 53 [0x9cb41e8621082770,0xd2ed115d4f8953e4,0x3b4cd2fd10f63b4c,0x3e264f9143b4d514,0x4450ed334c344539,0x4c744450ed334c54,0xed334c9443d8ed33,0x5450ed344cd443d8,0xce935494f63b4d33,0xcf63b498f6173b45,0x4176185d3e174505,0x9175745d273d899b,0x4d9353d8ed360d5e,0x35450ed368d5143b,0x50ed384d5143b4e0,0xd398d4f63b4e3354,0x4d4f63b4e7353d8e,0x3d8991417430ed3a,0x450590c164505d0c,0x174445d0c3d8ed35,0x7105d91175c45d4e,0x450f9268745dfd17,0x4445914434990c16,0x4a45d27174591426,0x12b17]) (lf 53 [0xb4cd1e8621082780,0x75385d3e174e5143,0x85d711757c5d5d1,0x5daf176445d86176,0xeb177a45dc4176d0,0x178645e18177f45d,0x26538594e4f89a1d,0xc46d099911664586,0x5d27450f63571059,0x112745095e917574,0xd34cd0f63b4d5345,0x3d8ed364d5443d8e,0xf63b4d4f63b4e135,0x19178605d3e174e4,0xa53e450ed444f85a,0x43d911e95393e357,0x7a54e4f8d5e94f91,0xa420d4de94f91434,0xe3d8ed353d8ed334,0xcf63b4cd344f8593,0x354f8ed2908a2194,0xb4a423910f63b4cd,0x53e3b4a423d10f63,0x29096443d8ed334d,0xf63b4cd354f8ed])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g28 : t7g28.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g29 : BankTree := (br [v39,v66,v115,v122,v180,v237,v246,v390] (br [v39,v66,v106,v115,v122,v164,v237,v276] (lf 52 [0x14a4218621082780,0x5b43b4cd354f8ed3,0xc5db4176bd3e3b4d,0x443d8ed334c54475,0x59b4176bcf63b4cd,0xe3b4a427896536d0,0xa4443d8ed334d53,0x143b4cd354f8ed2d,0x393e264f9143b4d5,0xd443d8ed334b4445,0x3d8ed353d8ed354c,0xc52d0a4534505914,0x56d0ed334d53e3b4,0x4c931511b44f8ed3,0x35450ed334d53e3b,0x114e4f8993e450ed,0x43b4d5b43b4d5335,0xed44711b4266d11,0xb45393e356d13e45,0x34c52d14dc46d099,0x93e3d8ed353d8ed3,0x6d0f63b4cd444f85,0xed334c93154db416,0x53d8ed354cd443d8,0x86245059143d8ed3,0x533d8ed2907a1cc6,0xe94cf63b4a41e876,0x8ed353d8ed334a41,0x3b4cd344f8593e3d,0xb4a41e86d1a988f6,0x3433d8ed334d53e3,0x85ced173a4a41e87,0x3d]) (lf 53 [0x907a1cc6a1082780,0x76185d3e17450ed2,0xd899b4176945d911,0xd0d5e9175745d273,0x4f63b4bf353d8ed2,0x3d8ed353d8ed334d,0xa425911e93d895e9,0x63b4c529110f63b4,0xdb4166d0f63b4d4f,0x354f8ed314a41e94,0x94f63b4d5863b4cd,0x945d86176093e266,0x1511a51669586266,0x8ed33510f63b4cd3,0x14d86166185d823d,0xed353d8ed334c529,0x34c5434f8593e3d8,0x7a1cc6d623d8ed3,0xf63b4b435450ed29,0x43b4a41e8731c588,0x473623d8ed2d0d51,0x77533d8ed2907a1d,0x529111863b4a41e8,0x290861e94cf63b4c,0x18ed2d0a444618ed,0xd324d5143b4c5356,0x99913d8ed353d8e,0x89991176185d8245,0x314b444644599161,0x1823d8ed353d8ed])) (br [v39,v82,v98,v115,v122,v180,v237,v246] (lf 53 [0xb4b41e8731082780,0x42194d8616618f63,0x2d0a4533d8ed314a,0xb4c931510f63b4c5,0x416450f63b4d4f63,0x988f63b4c52d10d1,0xd5863b4cd290861e,0x369586266193e3b4,0x4d5863b4cd2d0a45,0x4469586266193e3b,0x50ed35618ed354cd,0x63b5119161899864,0x6193e450d5a5644f,0x865393e356958626,0x9591618d59161899,0x369591256a5a5266,0x859863d8ed334b45,0xa41e8621484b7161,0xa18852131c4f63b4,0x3b4cd354f8ed2907,0x907a1cc62139c4f6,0x4cd2907a533d8ed2,0x164f8f63b4d4f63b,0x51713d8ed334d13e,0x4f63b4a41e873188,0xed2907a1885d149c,0x7d88f63b4cd354f8,0x988f63b4a41e8731,0x4cf63b4a41e86e18,0xd354f8ed2907a1c5,0x2907a1cd0cf63b4c,0x3b498f6173b45ce9,0x6945d86174f85d14,0x5745d273d899b417,0x1e917]) (lf 53 [0xd07a1cc621482780,0x4f63b4bf353d8ed2,0x3d8ed353d8ed334d,0xa425911e93d895e9,0x63b4c529110f63b4,0xdb4166d0f63b4d4f,0x443d8ed2908e1e94,0xb4cd354f8ed2908f,0x53e3b4a425910f63,0x334a4443d8ed334d,0xda35574f6264f8ed,0x64e0ed3a4d53e3b4,0x63b4d538164e0f62,0x93e4e49938164e0f,0x5753e3d8d55d4f89,0xf63b4cd445753e25,0x5f175745d3e174e4,0x9653574f6254f859,0x63b4d4f63b4cd290,0x8ed334d13e164f8f,0xed2907a1cc6a623d,0xd2907a1cc6d623d8,0x2907a1cc71623d8e,0x907a1d473623d8ed,0x4c52907a533d8ed2,0x17608f63b4d4f63b,0xed314a4436185986,0x41e86a1885d713d8,0x3d8ed334d53e3b4a,0xd5143b4a41e87353,0x42187a533d8ed2d0,0x3d8ed334d53e3b4a,0xcd354f8ed2d0a444,0x1143b4])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g29 : t7g29.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g30 : BankTree := (br [v48,v60,v66,v98,v164,v197,v246,v295] (br [v39,v98,v122,v180,v237,v246,v318,v349] (lf 52 [0xb4a41e8621742780,0x4445393e264f9143,0x3d8ed353d8ed334b,0xed354cd444f8593e,0x5059143d8ed353d8,0x8ed2907a1cc6a624,0xa41e8731a862713d,0x63b4a4259115d3d8,0x3d8ed334961e94cf,0xf6355753e3b4a444,0x594d5d4f8955d4f8,0x4cd343d8ed334a42,0xa41e8771cd88f63b,0x63b4a4259115d3d8,0x574f6290861e94cf,0xb435450ed2909644,0x63b4a427910f63b4,0x4d55d3d8b429110f,0x5d450f635575143b,0xd8955d3d8ed2d111,0x8ed290962194d5d3,0xf63b4a427896533d,0xb4d4f63b4b429110,0x61e9891416450f63,0x29110f63b4cd2588,0x753e3d8d55d4f8ed,0xd27896535753e255,0x3b4cd29110f63b4c,0x10f63b4cd2d11114,0x63b4d4f63b4d5335,0x4b42914d1416450f,0x5d4f8f6355753e3b,0xf9143b5115d4f895,0x6445754e4f8d55d4,0x5393e355753e450f,0x3e345753e450d15d,0x15d539]) (lf 53 [0xd8ed2d07a1882780,0x6345753e255753e3,0x9895d4f8915d4f8f,0xd0f63b4cd2909621,0x427896623d8ed334,0x3b4cd343d8ed334a,0xd8ed334b42914cf6,0xd353d8ed354cd443,0x4b44345059143d8e,0xed354cd433d8ed33,0x5055143d8ed343d8,0x4a42587a1cc6a714,0x5d3d8ed29110f63b,0xb4a42590d5d3d895,0x862108300a200f63,0xed2d0d5143b4a41e,0xa188420c029803d8,0x1885262450ed2907,0xc02a803d8ed2907a,0x49d142907a188420,0xa420d11273d8b435,0xd2907a1a14cf63b4,0x2907a18852623d8e,0xe862108397149cf6,0x8300ae00f63b4a41,0x127450a41e86210,0x8a41e862108300b2,0x62108300b601273d,0xd2d0d5143b4a41e8,0x2907a18852623d8e,0x88420c02e803d8ed,0x83c7149d142907a1,0x1273d8a41e86210,0x8a41e862108380c2,0x7a188420e5c5273d,0x21083c7149cf6290,0x49c5d243a4a41e86,0x2649d1426490f626,0x176185d4e174f927,0xbf3549cf62d0d5b4,0x549cf6334d5273d8,0x5273d8d5273d8d53,0x204177a])) (br [v48,v66,v98,v109,v122,v180,v246,v295] (lf 53 [0x14a4188420f03080,0x5b449ced3549cf63,0x6d127256d1273d8d,0xd58649ced2907a53,0x26192725619273d8,0x49cf62907a188526,0x9cf62907a1885d62,0xa18988f63b4bf354,0x29111273d8a42587,0x3f715e05d5d49cf6,0x5143b4a41e862108,0x18852623d8ed2d0d,0x840713d8ed2907a,0xd527450a41e8621,0x7a188526249cf62d,0xa1885d6249cf6290,0x3b4b435450ed2907,0x907a1884c109c4f6,0x7a188526249d142,0x26490f626490e929,0xd5273d8b43549d14,0xa1885d6249cf62fc,0x3d8b43549d142907,0x5f62450ed2fcd527,0x6249d142907a188,0x6249cf62907a1886,0x5450ed2907a18861,0x86818988f63b4b43,0x7a1a94d273d8a41e,0xd8992717490e9290,0xe49c992745099243,0x56d05d91176185d3,0xcf62fcd5273d8b43,0x3d8d5273d8cd3549,0xc52911204177a527,0x56d1273b4d5273d8,0xdb449c95b449cf63,0x49d142907a1b54]) (lf 53 [0xd07a1b4621083080,0xd143b4bf3549cf62,0x5349d142907a1c54,0xdd4d27450a41e873,0x8785349cf62907a1,0xa42191127450a41e,0x6290821e94d273d8,0x49cf6290834449cf,0x2717490e92908644,0x992745099243d899,0x5db4176185d3e49c,0xfcd5273d8b435710,0x5273d8cd3549cf62,0x51204177a5273d8d,0xed2d0d5143b4a422,0x549d142908a443d8,0xed2fcd5273d8b43,0x4449d142908f4445,0x90964449cf629091,0xd142b4a44449d142,0x3d899243a4b43549,0x142fcd5274509924,0x14d527450c33549d,0x5273d8c93549d143,0x450da3549d14334d,0x27174910c3a4d527,0xed3549c5d2445099,0x9c5d244309927414,0x6491142649d11264,0x57105d9117539272,0x127414f63])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g30 : t7g30.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g31 : BankTree := (br [v48,v66,v122,v134,v164,v237,v295,v390] (br [v48,v66,v98,v122,v180,v246,v276,v295] (lf 52 [0xd8a41e8621083080,0x74449927174910c3,0xd4e49c9924450992,0xd143e4d5c4176445,0x49c5927451053549,0x434d527164910c25,0x143549d112549d14,0xa127264905927459,0x5d2b174a85d29174,0x4e174f85d39174b0,0x1757c5d5d175545d,0x6185d82175e05d71,0x5daf176585d9117,0xde91772c5dc4176d,0x7358105dfd177ac5,0x58626538594e4f92,0x59c46d099911664,0x26490ed3a4b44471,0xf63b4d52416490f6,0x49d1426490]) (lf 53 [0xd8b41e8621083080,0x949c99241649d143,0xed2fd1127450952,0x450f6354a45d2745,0xed33511274509527,0x549d143d8d527450,0x527450ed4449d142,0x49d143d91204177a,0xe949d14348105de9,0xd8ed290835381059,0x92194d273d895273,0x2908a443d8ed2908,0x10f63b4bf3549cf6,0x425911273d8a423d,0x3d8c529111273d8a,0xf6356d1273b4d527,0x95cb176d05daf49c,0x6324c52914db449c,0x8d527450ed3549cf,0x4449d142549d143d,0xd127356d127450ed,0x5b449d143d911c46,0x49d1434711b449cd,0x6862711b449cd1b4,0x62549cf63b4a41e8,0x2907a1b46a6249cf,0x4cf63b4bf3549cf6,0xa5349cf62907a1cd,0x3b4d5273d8c52907,0x5d8249cf63561927,0x4d8649c959617618,0x62549cf63b4c5291,0x49cf])) (br [v48,v98,v106,v122,v150,v164,v246,v295] (lf 53 [0xb4a42187a1083080,0x58649cf635619273,0x450ed2914d8649c9,0x1191619273561927,0x649cd58649d143d9,0xcd18649d14346458,0x6217452716458649,0x218588f63b4bf1e8,0x18988f63b4a41e86,0xb54d273d8a41e86a,0x4bf3549cf62907a1,0xf6290861e94cf63b,0x43d8ed290894449c,0x4bf3549cf62908a4,0x273d8b429110f63b,0xb4e93549cf62fcd5,0x549059243d899243,0x52745099243d8ed3,0xc99241649d143d8d,0x2d11127450952949,0x11273d895273d8ed,0x54a45d273d8ed2fd,0x86a1885d7149cf62,0xed2fcd5273d8a41e,0x43b4a41e86d533d8,0x87a533d8ed2d0d51,0xed2fcd5273d8a421,0x549cf62d0a4443d8,0xd143b4d5143b4bf3,0x49d143d8d5291749,0xed2fcb44449d1425,0xa45d273d8ed353d8,0x63b4bf4449cf6254,0x86d1a9891416450f,0xf63b4a41e]) (lf 53 [0x90961e86a1883080,0x5273d8a44449cf62,0x258861e989781757,0xd8a427911273d8a4,0xd5d49cf629111273,0x450ed29096535e05,0x142549d143d8d527,0xd49d143b4a45349d,0x527450f6445e05d5,0x57527450d1781757,0xed29096219897816,0xe601273d895273d8,0x3d8ed2907a188420,0x3f0f201273d89527,0x4f63b4a41e862108,0xf62907a18842101c,0xd2907a1885d6249c,0x1e87318842713d8e,0x908f1e94d273d8a4,0xcf6334a44449cf62,0x3d8d53e49ced3549,0x255545d3e174e527,0x9cf63b4cd444f927,0xa188428049cf6254,0x5349cf62907a1cc6,0xd8d53e49ced2907a,0x3624f927254f9273,0x5349cf62907a1dc7,0x9111273d8a42187a,0xd143d8d527450ed2,0x2187a6249d142549,0x9cf6354f9273b4a4,0xd2914d3e49c953e4,0x4f927354f927450e,0xd53e49d143d9114e,0xe49d14345393e49c,0xc6a715393e49cd13,0x95273d8ed2907a1c,0x1273d8])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g31 : t7g31.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7_0 : BankTree := (br [v25,v66,v98,v122,v164,v246,v292,v318] (br [v25,v39,v48,v122,v164,v345,v385] (br [v25,v39,v48,v66,v98,v193,v237,v436] (br [v21,v39,v48,v104,v150,v164,v237,v246] (br [v13,v39,v66,v98,v122,v205,v237,v276] t7g0 t7g1) (br [v25,v39,v48,v65,v98,v122,v164,v233] t7g2 t7g3)) (br [v25,v39,v48,v95,v150,v195,v237,v246] (br [v25,v39,v48,v66,v122,v390,v401,v489] t7g4 t7g5) (br [v25,v39,v48,v98,v150,v164,v237,v303] t7g6 t7g7))) (br [v25,v39,v98,v122,v164,v249,v318,v349] (br [v25,v39,v66,v98,v150,v164,v233,v318] (br [v25,v39,v66,v98,v122,v164,v268,v312] t7g8 t7g9) (br [v25,v39,v66,v122,v197,v205,v237,v390] t7g10 t7g11)) (br [v25,v48,v66,v98,v164,v292,v430] (br [v25,v48,v64,v93,v98,v122,v246,v489] t7g12 t7g13) (br [v25,v48,v93,v98,v164,v237,v295,v436] t7g14 t7g15)))) (br [v39,v48,v93,v98,v122,v177,v237,v246] (br [v39,v48,v66,v98,v131,v237,v246,v489] (br [v39,v48,v66,v82,v122,v164,v390,v489] (br [v36,v39,v66,v98,v122,v164,v237,v318] t7g16 t7g17) (br [v39,v48,v66,v98,v122,v180,v233] t7g18 t7g19)) (br [v39,v48,v76,v98,v122,v180,v246,v349] (br [v39,v48,v66,v106,v115,v122,v246,v489] t7g20 t7g21) (br [v39,v48,v82,v98,v122,v205,v237,v276] t7g22 t7g23))) (br [v39,v66,v98,v122,v164,v233,v268,v318] (br [v39,v48,v98,v150,v180,v237,v436] (br [v39,v48,v98,v122,v164,v276,v349,v489] t7g24 t7g25) (br [v39,v64,v82,v98,v122,v205,v237,v246] t7g26 t7g27)) (br [v39,v93,v98,v122,v164,v237,v276,v318] (br [v39,v66,v98,v134,v164,v197,v237,v318] t7g28 t7g29) (br [v48,v66,v98,v122,v164,v246,v268,v292] t7g30 t7g31)))))
theorem safe7 : Safe 7 t7_0 := certify 6 t6_0 t7_0 safe6 (mergeOK (p := [v25,v66,v98,v122,v164,v246,v292,v318]) (mergeOK (p := [v25,v39,v48,v122,v164,v345,v385]) (mergeOK (p := [v25,v39,v48,v66,v98,v193,v237,v436]) (mergeOK (p := [v21,v39,v48,v104,v150,v164,v237,v246]) (mergeOK (p := [v13,v39,v66,v98,v122,v205,v237,v276]) vfy_t7g0 vfy_t7g1) (mergeOK (p := [v25,v39,v48,v65,v98,v122,v164,v233]) vfy_t7g2 vfy_t7g3)) (mergeOK (p := [v25,v39,v48,v95,v150,v195,v237,v246]) (mergeOK (p := [v25,v39,v48,v66,v122,v390,v401,v489]) vfy_t7g4 vfy_t7g5) (mergeOK (p := [v25,v39,v48,v98,v150,v164,v237,v303]) vfy_t7g6 vfy_t7g7))) (mergeOK (p := [v25,v39,v98,v122,v164,v249,v318,v349]) (mergeOK (p := [v25,v39,v66,v98,v150,v164,v233,v318]) (mergeOK (p := [v25,v39,v66,v98,v122,v164,v268,v312]) vfy_t7g8 vfy_t7g9) (mergeOK (p := [v25,v39,v66,v122,v197,v205,v237,v390]) vfy_t7g10 vfy_t7g11)) (mergeOK (p := [v25,v48,v66,v98,v164,v292,v430]) (mergeOK (p := [v25,v48,v64,v93,v98,v122,v246,v489]) vfy_t7g12 vfy_t7g13) (mergeOK (p := [v25,v48,v93,v98,v164,v237,v295,v436]) vfy_t7g14 vfy_t7g15)))) (mergeOK (p := [v39,v48,v93,v98,v122,v177,v237,v246]) (mergeOK (p := [v39,v48,v66,v98,v131,v237,v246,v489]) (mergeOK (p := [v39,v48,v66,v82,v122,v164,v390,v489]) (mergeOK (p := [v36,v39,v66,v98,v122,v164,v237,v318]) vfy_t7g16 vfy_t7g17) (mergeOK (p := [v39,v48,v66,v98,v122,v180,v233]) vfy_t7g18 vfy_t7g19)) (mergeOK (p := [v39,v48,v76,v98,v122,v180,v246,v349]) (mergeOK (p := [v39,v48,v66,v106,v115,v122,v246,v489]) vfy_t7g20 vfy_t7g21) (mergeOK (p := [v39,v48,v82,v98,v122,v205,v237,v276]) vfy_t7g22 vfy_t7g23))) (mergeOK (p := [v39,v66,v98,v122,v164,v233,v268,v318]) (mergeOK (p := [v39,v48,v98,v150,v180,v237,v436]) (mergeOK (p := [v39,v48,v98,v122,v164,v276,v349,v489]) vfy_t7g24 vfy_t7g25) (mergeOK (p := [v39,v64,v82,v98,v122,v205,v237,v246]) vfy_t7g26 vfy_t7g27)) (mergeOK (p := [v39,v93,v98,v122,v164,v237,v276,v318]) (mergeOK (p := [v39,v66,v98,v134,v164,v197,v237,v318]) vfy_t7g28 vfy_t7g29) (mergeOK (p := [v48,v66,v98,v122,v164,v246,v268,v292]) vfy_t7g30 vfy_t7g31)))))
def t8g0 : BankTree := (br [v10,v25,v39,v66,v98,v122,v164,v237,v318] (br [v4,v25,v39,v48,v66,v122,v164,v237,v390] (lf 51 [0x88420c0270640090,0x9e93d89ce92907a1,0x2907a456d0ed290d,0xd8a41e86254618ed,0xcf63b4a4259155d3,0x3e3b4a41e8621098,0x830723d8ed334d9,0xe05273d8a41e8621,0xb4a41e8621083009,0x2633d8ed2d0d9143,0x903d8ed2907a1885,0xa188420c02706401,0xd9e93d89ce92907,0xed2907a456d0ed29,0xd3d8a41e86254618,0x98cf63b4a4259155,0xd93e3b4a41e86210,0x210830723d8ed334,0x9e05273d8a41e86,0x43b4a41e86210830,0x852633d8ed2d0d91,0x2903d8ed2907a18,0x7a188420c027064,0x290d9e93d89ce929,0x18ed2907a456d0ed,0x55d3d8a41e862546,0x1098cf63b4a42591,0x34d93e3b4a41e862,0x86210830723d8ed3,0x3009e05273d8a41e,0x9143b4a41e862108,0x18852633d8ed2d0d,0x6403903d8ed2907a,0x2907a188420c0270,0xed290d9e93d89ce9,0x4618ed2907a456d0,0x9155d3d8a41e8625,0x621098cf63b4a425,0xd334d93e3b4a41e8,0x1e86210830723d8e,0x83009e05273d8a4,0xd9143b4a41e8621,0x7a18852633d8ed2d,0x706404903d8ed290,0xe92907a188420c02,0xd0ed290d9e93d89c,0x6]) (lf 51 [0xe8420c0270640490,0x7a18951863b4a41,0xed2909645574f629,0xd2907a18842633d8,0x1c8f63b4cd364f8e,0x9cf62907a188420c,0x7a188420c027814,0xf63b4b436450ed29,0x63b4a41e8621498c,0x1083009c1901640f,0xa4f6273a4a41e862,0x41e915b43b4a4367,0x2907a18951863b4a,0xd8ed2909645574f6,0x8ed2907a18842633,0xc1c8f63b4cd364f,0x149cf62907a18842,0x2907a188420c0278,0x8cf63b4b436450ed,0xf63b4a41e862149,0x621083009c1901e4,0x67a4f6273a4a41e8,0x4a41e915b43b4a43,0xf62907a18951863b,0x33d8ed2909645574,0x4f8ed2907a188426,0x420c1c8f63b4cd36,0x78149cf62907a188,0xed2907a188420c02,0x498cf63b4b436450,0x240f63b4a41e8621,0xe8621083009c1902,0x4367a4f6273a4a41,0x3b4a41e915b43b4a,0x74f62907a1895186,0x2633d8ed29096455,0x364f8ed2907a1884,0x88420c1c8f63b4cd,0x278149cf62907a1,0x50ed2907a188420c,0x21498cf63b4b4364,0x2a40f63b4a41e86,0x41e8621083009c19,0x4a4367a4f6273a4a,0x863b4a41e915b43b,0x5574f62907a18951,0x3d8ed290964])) (br [v18,v25,v48,v66,v109,v122,v164,v237,v246] (lf 51 [0xe862108270640a90,0x8ed334d93e3b4a41,0xa41e86210830723d,0x21083009e05273d8,0x2d0d9143b4a41e86,0x907a18852633d8ed,0x270640b903d8ed2,0x9ce92907a188420c,0x56d0ed290d9e93d8,0x86254618ed2907a4,0xa4259155d3d8a41e,0x41e8621098cf63b4,0x3d8ed334d93e3b4a,0xd8a41e8621083072,0x8621083009e05273,0xed2d0d9143b4a41e,0xd2907a18852633d8,0xc0270640d903d8e,0xd89ce92907a18842,0xa456d0ed290d9e93,0x1e86254618ed2907,0xb4a4259155d3d8a4,0x4a41e8621098cf63,0x723d8ed334d93e3b,0x73d8a41e86210830,0x1e8621083009e052,0xd8ed2d0d9143b4a4,0x8ed2907a18852633,0x420c0270640f903d,0x93d89ce92907a188,0x7a456d0ed290d9e,0xa41e86254618ed29,0x63b4a4259155d3d8,0x3b4a41e8621098cf,0x30723d8ed334d93e,0x5273d8a41e862108,0xa41e8621083009e0,0x33d8ed2d0d9143b4,0x3d8ed2907a188526,0x88420c0270641290,0x9e93d89ce92907a1,0x2907a456d0ed290d,0xd8a41e86254618ed,0xcf63b4a4259155d3,0x3e3b4a41e8621098,0x830723d8ed334d9,0x1273d8a41e8621]) (lf 52 [0xe86d108300641290,0x83009e04f63b4a41,0xd9143b4a41e86210,0xa18852633d8ed2d0,0x6413903d8ed2907,0x92907a188420c027,0xed290d9e93d89ce,0x54618ed2907a456d,0x59155d3d8a41e862,0x8621098cf63b4a42,0xed334d93e3b4a41e,0x41e86210830723d8,0x3b4a422915273d8a,0xe8621083009e04f6,0x8ed2d0d9143b4a41,0xed2907a18852633d,0x20c02706414903d8,0x3d89ce92907a1884,0x7a456d0ed290d9e9,0x41e86254618ed290,0x3b4a4259155d3d8a,0xb4a41e8621098cf6,0x723d8ed334d93e3,0x273d8a41e8621083,0xd2907a18842101c9,0x188420c027813d8e,0xb4b436450ed2907a,0x4a41e8621498cf63,0x3009c1905640f63b,0x6273a4a41e862108,0x915b43b4a4367a4f,0x7a18951863b4a41e,0xd2909645574f6290,0x2907a18842633d8e,0xc8f63b4cd364f8ed,0xcf62907a188420c1,0x7a188420c0277149,0x9cf6183b460e9290,0x61141844460f63b4,0xf6276d06186184f8,0xe91857461271841c,0x1])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t8g0 : t8g0.rows.all (refuses 7 t7_0) = true := by decide +kernel
def t8g1 : BankTree := (br [v25,v39,v48,v66,v98,v113,v164,v237,v436] (br [v25,v39,v43,v66,v98,v122,v164,v237,v318] (lf 51 [0xe8621083009c1590,0x8ed2d0d8f63b4b01,0x334d8f63b4bf363d,0x99e93d8ed363d8ed,0x63b4a420d15e93d8,0x114f63b4a425914f,0xf63b4d8f63b4c529,0x907a1a151b4176d0,0x8ed2907a543d8ed2,0x1884e636185d863d,0x8852633d8ed2907a,0x85d633d8ed2907a1,0x62633d8ed2907a18,0x4453d8ed290961e8,0x574f626574f63b4a,0x39723d8ed2909644,0x8f63b4a41e862108,0xed2907a1cc62109c,0x63b4cd2907a543d8,0x53e174f8f63b4d8f,0xc02a813d8ed334d,0x13d8ed2907a18842,0x3b4a41e862108308,0x169049cf62649cf6,0x4a41e8621083009c,0xa41e8621758cf63b,0x20c02705e40f63b4,0x363d8ed2907a1884,0xc02706240f63b4bf,0x3d8ed2907a188420,0x88420c02a09c1990,0x9e93d89ce92907a1,0x2907a456d0ed290d,0xd8a41e86254618ed,0xcf63b4a4259155d3,0x3e3b4a41e8621098,0xc02b723d8ed334d9,0x89ce92907a188420,0x456d0ed290d9e93d,0x14a445618ed2907a,0x8a41e862543d8ed3,0xf63b4a4259155d3d,0x3d8ed2907a1c550]) (lf 51 [0xe8621082b09c1990,0x8ed334d93e3b4a41,0x7a188420c02e723d,0x90d9e93d89ce9290,0x8ed2907a456d0ed2,0x5d3d8a41e8625461,0x98cf63b4a425915,0x4d93e3b4a41e8621,0x7a1884c633d8ed33,0x21082f723d8ed290,0x1758cf63b4a41e86,0xc1c8f63b4a41e862,0x3a4a41e8621083c0,0xb43b4a4367a4f627,0x8951863b4a41e915,0x9645574f62907a1,0x6210840633d8ed29,0x67a4f6273a4a41e8,0x4a41e915b43b4a43,0xf62907a18951863b,0x33d8ed2909645574,0x3d8ed2907a188416,0xa4a41e8621304263,0x43b4a4367a4f6273,0x951863b4a41e915b,0xf6273a4a41e86214,0xe915b43b4a4367a4,0x86217551863b4a41,0x367a4f6273a4a41e,0xb4a41e915b43b4a4,0x4a41e86217d51863,0x3b4a4367a4f6273a,0xd9863b4a41e915b4,0xa1a862543d8ed30c,0xd9e93d89ce92907,0xa41e86d456d0ed29,0xb4a4367a4f6273a4,0xce92907a1c515b43,0x1e93d89])) (br [v25,v39,v48,v66,v98,v122,v164,v234,v246] (lf 51 [0xc4621083009c1990,0x7a1cd15b43b4a41,0x290d9e93d89ce929,0xa4a41e878456d0ed,0x43b4a4367a4f6273,0x79453d8ed2b4d9b,0xf63b4bf363d8ed29,0xd89ce9290861e914,0x6273a4a4228d9e93,0x89ce92908f367a4f,0x273a4a4258d9e93d,0xd8f63b4a3367a4f6,0x73a4b4273a4ad290,0x5273a4c3273a4bf2,0x4da273a4cd273a4c,0xf6183b460e9173a,0x418434610c183e46,0x84a4612718490611,0x64613e184e461381,0x61811857c615d185,0xaf186b8618618608,0x187a461e6186d061,0x1eb]) (lf 52 [0xe8621083009c1990,0xcf63ac9cf63a8a41,0xc60f23b49cf63b09,0xf7183d460f4183c,0xe183ec60fa183e06,0x843061041840460f,0xe06136184bc61111,0x6181185f0614e184,0xae186b061a518644,0x2784061d71871061,0xf0273d8ef273d8ee,0xf4f6273d8f1273d8,0x61071840c6100183,0x59184d4612e18490,0x186ac617b185e061,0x4509e1f1881061e6,0x18618613e49c9d27,0x15d4f89db4])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t8g1 : t8g1.rows.all (refuses 7 t7_0) = true := by decide +kernel
def t8g2 : BankTree := (br [v25,v39,v48,v66,v98,v139,v164,v237,v246] (br [v25,v39,v48,v66,v98,v122,v218,v246,v489] (lf 51 [0xe8621083009c1990,0xde96189d86574a41,0x3d8ed294d9e96d09,0xed29cd8f63b4a636,0xa4d8f63b4a8363d8,0x8f63b4aa363d8ed2,0x3d8ad363d8ed2acd,0xb0363d8ed2bcd9e9,0xb460e92d098f63b4,0xf861143b49cf6183,0x9cf6276d06186184,0xa4bf267a4615d184,0x50ed273d860ed183,0x9db418618613e184,0x61e91857461273d8,0x4d8f63b4c036810,0x9e93d8c3363d8ed3,0x3b4ca367a4f6314d,0x183b460e933498f6,0x184f861143b49cf6,0x1849cf6276d06186,0xf63b4d5367a4615d,0x3d8ed364d8]) (lf 51 [0xe8621083009c1990,0x8ed3a4d9e93d8da1,0x461e63d89de91879,0x8ed367a45de6177a,0x6204187f061e63d,0x7a53e277a5142786,0x367a5b4277a58627,0x9de94349de93e4f6,0x1061e949c9de9450,0x77a539277a529278,0xf277a55d277a53e2,0x586277a582277a55,0x7a5b4277a5af277a,0x7b061eb7a49de617,0x46204187f061f218,0xa041787c62181882,0xd15e96d099e96189,0xa41f114f63b4a41e,0x63b4a41f514f63b4,0xd14f63b4a41f914f,0xa420114f63b4a41f,0x63b4a420514f63b4,0x914f63b4a420d14f,0xa422915b43b4a421,0x1b43b4])) (br [v25,v39,v48,v66,v98,v164,v237,v349,v436] (lf 51 [0x2c621083009c1990,0x4a423514f63b4a42,0xb43b4a423d14f63b,0x60ed183a4a4258d5,0x613e18450ed273d8,0x61273d89db418618,0xd8ed2fcd9e918574,0x528d14f63b4cd363,0x3b4ac29114f63b4c,0xb4366d0ed2b4d8f6,0x66d0ed2fcd9b43b4,0xe931499b43b4c33,0x1143b49cf6183b46,0x186d06186184f86,0x91857461273d89e1,0x4da366d0ed334d9e,0x363d8ed378d9b43b,0xf6276d061ae3b4e9,0xb4176b85db4186b8,0x61de186b8f63b4d9,0xd10d276d0f927840,0x76d127276d114276,0xe276d139276d1292,0x6d13]) (lf 52 [0x90621083009c1990,0xdb457c9db4574ed2,0x61b46189db46089,0x9db46bc9dae1784,0xc61cc1871061b66d,0x1eb187a461de1875,0x6368405e10187d06,0x9db45749db449cf,0x6d099b449c99e96d,0x14f63b4c52d115e9,0x63b4d8f63b4c52fd,0x4cd31515b4176d0f,0x267a4f63b4d8f63b,0xa5b43d8ed457a4f6,0x96d0f6357a5b4267,0x7a18d51e96d095e,0xa41e864543d8ed29,0xd2907a19550f63b4,0x3b4a41e866543d8e,0xd8ed2907a19d50f6,0xf63b4a41e868543,0x45618ed2907a1a95,0xe86d543d8ed314a4,0x4c529115863b4a41,0xed2907a1c150f63b,0x63b4a41e871543d8,0x618ed2907a1cd518,0x78543d8ed314a445,0x61e951863b4a41e8,0x2908a45618ed2908,0x18ed2908f45618ed,0x618ed29096456])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t8g2 : t8g2.rows.all (refuses 7 t7_0) = true := by decide +kernel
def t8g3 : BankTree := (br [v25,v39,v48,v93,v98,v122,v237,v246,v489] (br [v25,v39,v48,v66,v164,v195,v197,v237,v246] (lf 51 [0x907a1083009c1990,0x8ed2d0d9863b4ad2,0x308d9863b4bf3661,0xd9863b4c3363d8ed,0x63b4cd36618ed314,0x4e936618ed368d98,0x604f62761861813b,0x4d986176045d8618,0x27618f927604f63b,0x272761914276190d,0x1939276192927619,0x76195d276193e276,0x66089d81176195f2,0x71864461876189d8,0x86bc61a518680619,0x2c61eb187a461b41,0x7619273d8da10188,0x7267a586276195d2,0x586266195d266192,0x17618f63b4bf457a,0x99e9618f63b51586,0x57a5863d8d5e9618,0x8ed29096547a5862,0x6185d863d]) (lf 52 [0xca41083009c1990,0x8ed31514f63b4c53,0x515861761861823d,0x2684061b4618f63b,0x6210d8e10176d186,0x21118cf63b4a41e8,0x1158cf63b4a41e86,0x198cf63b4a41e862,0xd8cf63b4a41e8621,0x8cf63b4a41e86211,0xcf63b4a41e862121,0xf63b4a41e8621258,0x63b4a41e8621298c,0x3d8a41e8621318cf,0x8cf63b4a4259155d,0xcf63b4a41e862139,0x183a4a41e8621494,0x18450ed273d860ed,0x3d89db418618613e,0x2d0d9e9185746127,0xd8f63b4bf363d8ed,0x93d8ed363d8ed334,0x4a425915e93d899e,0xf63b4c529114f63b,0x4db4176d0f63b4d8,0xd183a4a41e862175,0xe18450ed273d860e,0x73d89db418618613,0x67a4617818574612,0x8ed2fcd8f63b4b43,0xf63b4cd363d])) (br [v25,v39,v48,v98,v122,v164,v233,v237,v349] (lf 51 [0xe8621743009c1990,0x5e93d899e93d8ed1,0x29114f63b4a42591,0xd0f63b4d8f63b4c5,0x63b4a41e951b4176,0x8621798d8617618f,0x6217d8cf63b4a41e,0x4259155d3d8a41e8,0x1e86a1898cf63b4a,0xb4a4259155d3d8a4,0x4f62907a1b550f63,0x543d8ed290964557,0xc550f63b4a41e86f,0x9645574f62907a1,0xa41e873543d8ed29,0x63b4a4259155d3d8,0x574f62907a1e150f,0x7a543d8ed2909645,0x4229155d3d8a4218,0x3d8a423d155d3d8a,0xd4f63b4a424d155d,0xd860ed183a4a4258,0x18613e18450ed273,0x7461273d89db4186,0x63d8ed2d0d9e9185,0x8ed334d8f63b4bf3,0x3d899e93d8ed363d,0x14f63b4a427915e9,0xd29114f63b4a4289,0x574f62d0d95d3d8a,0xf630cd95d3d8bf36,0x34d95d3d8c536574,0x95d3d8da36574f63,0x564ed3a4d]) (lf 52 [0x907a1883009c1990,0x1593d89d5d3b4e92,0xd365745d59175746,0x178185c061593d8e,0x53e2757514277746,0x8d9b4186195d2757,0x275750d27574f93d,0x7818575272757514,0x9d5d4e49d5d4a49d,0x7d5d275645d5d4f8,0x6170185a06160185,0x9e186186182185e0,0x1877461b4186bc61,0x5e05e1f187ac61e9,0x456195d265753e26,0x74f626574f63b4b4,0x626574f63b4bf455,0x574f63b4cd45574f,0x5d3d8ed45574f626,0x1951e9574f6357a5,0x88a543d8ed290962,0x9623d50f63b4a425,0x426896543d8ed290,0x3b4a427914f63b4a,0xf6])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t8g3 : t8g3.rows.all (refuses 7 t7_0) = true := by decide +kernel
def t8g4 : BankTree := (br [v25,v39,v66,v98,v122,v134,v205,v237,v246] (br [v25,v39,v51,v66,v98,v122,v164,v237,v246] (lf 51 [0x88961883009c1990,0x4ad29114f63b4a42,0x363d8ed2d0d8f63b,0xd8ed30cd8f63b4bf,0xd334d8f63b4c5363,0x4d8f63b4da363d8e,0xf63b4de363d8ed37,0x173d860ed173a458,0xd183e4f63b4d8f6,0x184a461271845061,0x57c615d184f86139,0x61af18618618218,0x1e91877861dd186d,0x6174f85d14177ac6,0xd1749cf6266d05d8,0x4f63b4bf357a45d5,0x314a4543d8ed334d,0x155d3d8995d3d8ed,0x457499b4574f63b5,0x7a636d15d3d8d5b,0x5d266195d3d8ed29,0x749586574f635619,0x7a188420c5c9865,0x6210832723d8ed29,0xf63b4a41e8]) (lf 51 [0xe8621083309c1990,0x8420d1c8f63b4a41,0x35723d8ed2907a18,0x8f63b4a41e862108,0xed2907a188420d9c,0x41e86210837723d8,0x188420e5c8f63b4a,0x83c723d8ed2907a,0x4d93e3b4a41e8621,0x6210840723d8ed33,0xd334d93e3b4a41e8,0x1e87318841723d8e,0x884b109c8f63b4a4,0x84c633d8ed2907a1,0xcd364f8ed2907a18,0x41e8621498cf63b4,0x3d8ed334d93e3b4a,0xf8ed2907a1885d63,0x217d8cf63b4cd364,0x334d93e3b4a41e86,0xb4a41e873543d8ed,0x4a41e86a1898cf63,0x543d8ed334d93e3b,0x34d93e3b4a41e86d,0x4a41e86e543d8ed3,0xed2907a1c550f63b,0xcd10f63b4cd364f8,0x6183b460e92907a1,0x6184f861143b49cf,0x73d89db418694618,0xd2d0d9e918574612,0x4d8f63b4bf363d8e,0xe93d8ed363d8ed33,0xb4a425915e93d899,0x8f63b4c529114f63,0x151b4176d0f63b4d,0xcd364f8ed2907a1e,0xd290861e950f63b4,0x4f8e])) (br [v25,v39,v66,v98,v122,v164,v237,v318,v436] (lf 51 [0x187a1884209c1990,0x4a422914f63b4cd2,0x453d8ed334d93e3b,0x908f453d8ed2908e,0x4f63b4cd364f8ed2,0x334d93e3b4a42591,0xf8ed2b4a4453d8ed,0xd2fcd93e3b4b4364,0x4d93e3b4c3364f8e,0x183a4cd264f8ed31,0x18450ed273d860ed,0x3d89db418618613e,0x368d9e9185746127,0xd8f63b4e1364f8ed,0xd89d3e184e0ed3a4,0xf85d38174f861383,0x869461383d8ed364,0xe4349d3e3e49e191,0xd3e49c9d3e4509d3,0x939274e05d3e4a49,0x8614e184fd3e274f,0x16a1857c615d1855,0xf186946186186086,0x1a]) (lf 52 [0x907a1884209c1990,0x91875c61b44f8ed2,0x56189e19187ac61e,0xd3e49cf6366945da,0x927267a4615d4f89,0x334ad455753e264f,0xd8ed334b4453d8ed,0x54f85d3e3d8ed363,0x8ed363d8ed334bf4,0x334c3454f85d3e3d,0xd8ed334c5453d8ed,0x5363d8ed344cd453,0x3d8ed364d8f63b4d,0xed380d8f63b4da36,0xa458f63b4e1363d8,0xd8f6173d860ed173,0x50610d183e4f63b4,0x6139184a46127184,0x821857c615d184f8,0x186d061af1861861,0x8646218187ac61e9,0x5d86174f85d1417,0x6d])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t8g4 : t8g4.rows.all (refuses 7 t7_0) = true := by decide +kernel
def t8g5 : BankTree := (br [v25,v48,v66,v98,v122,v164,v246,v295,v298] (br [v25,v41,v48,v66,v98,v122,v164,v237,v246] (lf 51 [0x347a1884209c1980,0x57a45d5d1749cf63,0x53e267a53e3d8ed4,0x25951e94f8f6357a,0xd8ed363d8ed334a4,0x63b4cd354f85d3e3,0x3d8ed334c529150f,0x454f85d3e3d8ed36,0x15b4176d0f63b4cd,0x44f899b44f8f63b5,0x98cf63b4cd31511b,0x8cf63b4a41e8731a,0xcf63b4a41e8731b5,0xf63b4a41e8731c58,0x63b4c52907a1cd8c,0xd8618608f63b4d8f,0x3d8ed314a4446185,0x18f63b4cd2907a63,0x64f8f63b51586176,0x9864f899a56189d8,0x1cc62149c9a56189,0x885d723d8ed2907a,0x950f63b4a41e8731,0xed363d8ed334a41e,0xb4cd354f85d3e3d8,0x961e873189c8f63,0xf63b4a4453d8ed29,0x909644574f626574,0x4a42587a633d8ed2,0xf63b4cd353d8ed33,0x65753e3d8ed29150,0x55d4f8f6355753e2,0x334a42594d5d4f89,0x4f63b4cd343d8ed,0x4a41e862108300a2,0xf63b]) (lf 51 [0xe862108300a41990,0x8300aa04f63b4a41,0x5273d8a41e86210,0x8a41e862108300ae,0x62108300b605273d,0xba04f63b4a41e8,0x273d8a41e8621083,0x41e8621083c0c205,0x188420fdc9273d8a,0x840723d8ed2907a,0x58d273d8a41e8621,0xc8f63b4a41e86217,0xcf62907a1884c109,0xf62907a188526349,0x62907a1885d6349c,0xd8cf63b4bf3649cf,0x8d273d8a41e86217,0xcf63b4a41e862185,0x273d8a41e86a1898,0x649cf62907a1b551,0x7a1c550f63b4bf3,0xa41e8735449cf629,0x62907a1e151273d8,0x3d8a42187a5449cf,0x14f63b4a42251527,0xd2fcd9273d8a4229,0x49cf62908f453d8e,0xa44549cf62909645,0x73d8b43649cf62b4,0x8c33649cf62fcd92,0x3649cf6314d9273d,0x9cf6368d9273d8cd,0x749c61243b4e9364,0x74905d2718490f62,0x427490f63b4d9271,0x186184f9272749d1,0x49d273e4f6366d06,0x4905d274509d2743,0x129184a12727])) (br [v25,v48,v98,v122,v164,v237,v246,v295,v349] (lf 51 [0x907a188420c01990,0xe184e4612a49cf62,0x857c615d18554613,0x5861861860861781,0x61cb186d061af186,0x142681061eb187a4,0x5d86174f9272649d,0x649cf63b4b4456d0,0xcf63b4bf4549cf62,0x515273d899291849,0x273d899273d8ed33,0x1061e949cf63b515,0x48105de949cf6358,0x899273d8ed314a45,0xb449cf63b515273d,0xd1273d8d5b449c99,0xd2907a636d127256,0x6192726619273d8e,0x8649c958649cf635,0x63b4a41e862149c9,0x85d7249cf62649cf,0x50f63b4a41e86d18,0xd363d8ed2fca41e9,0xcf6264a461273d8e,0x189c8f63b4bf3549,0x649cf63b4a42587a,0x49cf62]) (lf 52 [0xb4a41e8620c01990,0x6355e0615d49cf63,0x842815e05d5d49cf,0x9cf63b4a41e87318,0xd2907a6349cf6264,0x4f927264f9273d8e,0x3e49c953e49cf635,0xa188420c02706a41,0x9c1b903d8ed2907,0x63b4a41e86210830,0x188420c02707240f,0x9c1d903d8ed2907a,0x3b4a41e862108300,0x88420c02707a40f6,0xc1f903d8ed2907a1,0xb4a41e8621083009,0x8420c02708240f63,0x21903d8ed2907a18,0x4a41e8621083009c,0x420c02708a40f63b,0x3903d8ed2907a188,0xa41e8621083009c2,0x20c02709240f63b4,0x903d8ed2907a1884,0x41e8621083009c25,0xc02709a40f63b4a,0x3d8ed2907a18842,0x1e862108300a8279,0xd8ed2d0d9143b4a4,0x8ed2907a18852633,0x7a188420c02b813d,0x63b4b436450ed290,0x3b4a41e8621498cf,0xe862108300b204f6,0x8300ba04f63b4a41,0xd9143b4a41e86210,0xa18852633d8ed2d0,0x1083c723d8ed2907,0xc204f63b4a41e862,0x3b4a41e862108380,0x907a188420e5c8f6,0x8621083c623d8ed2,0x3d860ed183a4a41e,0x538613e18450ed27,0x49cf6276d0618618,0x3b4b4367a4615d18,0xcd363d8ed2fcd8f6,0x63d8ed354d8f63b4,0x1e93d8ed3])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t8g5 : t8g5.rows.all (refuses 7 t7_0) = true := by decide +kernel
def t8g6 : BankTree := (br [v39,v48,v66,v98,v122,v150,v180,v237,v246] (br [v39,v48,v66,v98,v106,v122,v164,v237,v318] (lf 51 [0xe8621083c0c02780,0x8ed29096457a4f61,0x363d8ed314a4453d,0x7a546d05db43d8ed,0x36185d863d8ed290,0x3d8ed2907a188526,0xd8ed2907a1885d63,0x8ed290961e862633,0x26574f63b4a4453d,0xd8ed2909644574f6,0x4a41e86210840723,0x633d8ed2d0d9143b,0x23d8ed2907a18852,0x3b4a41e862130427,0x4e633d8ed2d0d914,0x2533d8ed2907a188,0x3b460e92907a1885,0x4f861143b49cf618,0x49cf6276d0618618,0x3b4b4367a4615d18,0xcd363d8ed2fcd8f6,0x67a4f63b4d8f63b4,0x8ed29096457a4f62,0x363d8ed314a4453d,0x7a546d05db43d8ed,0x36185d863d8ed290,0x3d8ed2907a1885b6,0x50ed2907a1885d63,0x217d8cf63b4b4364,0x2d0d9143b4a41e86,0x907a18860633d8ed,0x7a1a062633d8ed2,0xa41e86a443d8ed29,0xed273d860ed183a4,0x450]) (lf 51 [0xe86a188420c02790,0x118618613e3b4a41,0xd1849cf6276d0619,0x8f63b4b4367a4615,0x3b4cd363d8ed2fcd,0xf6267a4f63b4d8f6,0x53d8ed29096457a4,0x8ed363d8ed314a44,0x1e86d546d05db43d,0xd8ed2d0d9143b4a4,0x9143b4a41e871543,0x1e873543d8ed2d0d,0xd8ed2d0d9143b4a4,0xf63b4a41e875543,0x543d8ed2907a1dd5,0xd0d9143b4a41e878,0x8ed29086453d8ed2,0xf63b4a42087a543d,0x18d4f63b4a420d14,0x73d860ed183a4a42,0x8618613e18450ed2,0x849cf62771061b41,0x63b4b4367a4615d1,0x4cd363d8ed2fcd8f,0x267a4f63b4d8f63b,0x50ed2908a457a4f6,0x423d14f63b4b4364,0x3d8ed2d0d9143b4a,0x96453d8ed2909145,0x450ed290])) (br [v39,v48,v66,v98,v122,v164,v237,v276,v386] (lf 51 [0x587a188420c02790,0x4a427914f63b4b42,0x143b4ad29114f63b,0xa4b4263d8ed2c0d9,0x50ed273d860ed183,0x9db418618613e184,0xd9e91857461273d8,0x43b4bf363d8ed2ec,0x4c536450ed30cd91,0x363d8ed31cd9143b,0x50ed334d8f63b4c9,0xd368d8f63b4d5364,0x4d8f63b4e336450e,0x3d89d1418430ed3a,0x4505d0c17450610c,0x18444610c3d8ed36,0x7106191185c4614e,0x4305d143e49dfd18,0x4509d11174510d27,0x4ac61291849c6116,0x4614e184f8613918,0x5c4615f1857]) (lf 52 [0x907a188420c02790,0x1186186182450ed2,0x871061b4186bc619,0xf89dfd187ac61e91,0x764586275385d4e4,0x67105dc46d09d911,0x9185746127450f63,0x4b42b5152745099e,0x453d8ed2c0d4f63b,0xb4bf363d8ed2ecb4,0x3363d8ed300d8f63,0x3d8ed314d8f63b4c,0xed334d8f63b4c736,0x68d8f63b4d5363d8,0x8f63b4e3363d8ed3,0x6173d860ed173a45,0x10d183e4f63b4d8f,0x9184a46127184506,0x857c615d184f8613,0xd061af1861861821,0x61fc187ac61e9186,0x7f4])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t8g6 : t8g6.rows.all (refuses 7 t7_0) = true := by decide +kernel
def t8g7 : BankTree := (br [v39,v48,v82,v98,v122,v164,v237,v390] (br [v39,v48,v66,v122,v164,v237,v246,v276,v390] (lf 51 [0xd07a188420c02780,0x76185d3e17450ed2,0x75745d273d899b41,0xd143d8ed2fd15e91,0x3d8ed354cd454505,0x354505d143d8ed36,0x50f63b514f63b4d5,0x43d8d5e945099e94,0x3d8ed29083447a51,0x14f63b4a42288654,0x425914f63b4a423d,0x3b4c529114f63b4a,0xb4186bcf63b4d8f6,0xb4a427896546d05d,0x8f63b4b429114f63,0x1511417450f63b4d,0xed363d8ed314b429,0x24c5456d05db43d8,0xd143d8ed363d8ed3,0x6d1143d8ed454505,0x266d11426711b427,0xd8ed314b444711b4,0xcf63b4a41e868533,0xf63b4a41e86d1a98,0x43d8ed2907a1cd50,0x4d8f63b4c52907a5,0x6185d8618608f63b,0x7a633d8ed314a444,0x617618f63b4a4218,0x618f63b4b4291518,0x18617]) (lf 52 [0xb4a41e8420c02790,0x9916189d86450f63,0x1c99161899864509,0xd8ed2907a1885213,0x8ed2907a1884e623,0xa41e86216c52723d,0x41e8621758cf63b4,0x1e8621798cf63b4a,0xe86217d8cf63b4a4,0x86a1898cf63b4a41,0x7a1b550f63b4a41e,0x41e871543d8ed290,0x2907a1cd50f63b4a,0xb4a41e875543d8ed,0x8ed2907a1e150f63,0xf63b4a42187a543d,0x3d14f63b4a422914,0x4a425914f63b4a42,0xf63b4a427914f63b,0xd0d8f63b4ad29114,0x8f63b4bf363d8ed2,0x3b4c5363d8ed30cd,0xda363d8ed334d8f6,0x63d8ed38cd8f63b4,0xd85cf6183b45ce91,0x843460f93d8ed363,0xe461291849c61141,0x615f18574613e184,0x86186086171185c0,0x187a461b4186bc61,0x13e174505deb])) (br [v39,v60,v66,v98,v122,v164,v237,v246,v313] (lf 51 [0x907a188520c02780,0x73d899b417618ed2,0xd2d0d5e9175745d2,0x4d4f63b4bf353d8e,0xe93d8ed353d8ed33,0xb4a425911e93d895,0x4f63b4c529110f63,0x5c9b4166d0f63b4d,0xd8ed2907a1a86217,0x4f63b4a42187a543,0x3b4d8f63b4b42911,0xed2d0d51417450f6,0x42587a1a862723d8,0x3d8ed29114f63b4a,0xa4259115d3d8995d,0x4258861e98cf63b4,0x3b4a427914f63b4a,0x995d3d8ed29114f6,0xd2909e259515d3d8,0x3d8ed2d0a4453d8e,0x354505d143d8ed36,0xb4a427910f63b4b4,0x4f63b4b429150f63,0x3d8ed45574f62657,0xf635575142657514,0xd3d8ed2d1115d450,0x962194d5d3d8955,0xa427896533d8ed29,0x63b4b429110f63b4,0x51416450f63b4d4f,0xed2907a188420e5c,0xa188421003c813d8,0x18842723d8ed2907,0xe950f63b4a41e873,0x4a4453d8ed2908f1,0x3d8ed33]) (lf 52 [0x907a188420f02790,0xe174f861393d8ed2,0x842813d8ed334d53,0xd8ed2907a1cc6214,0x8f63b4cd2907a543,0x4d53e174f8f63b4d,0x731a862723d8ed33,0x41e950f63b4a41e8,0x3d8ed363d8ed334a,0xf63b4cd354f85d3e,0x63b4a41e8771cd8c,0x3d8ed290861e950f,0xed363d8ed2d0a445,0xb4b4354505d143d8,0x4cd290861e98cf63,0x174f8f63b4d8f63b,0xa4543d8ed334d53e,0x63b4d8f63b4cd2d0,0x4d5335153e174f8f,0x17450f63b4d8f63b,0x9d3e450f63b51514,0xf8993e450994e4f8,0x4f63b4cd2d1114e4,0x5113e164f8f63b4d,0xf63b4d4f63b4d533,0xe8731a9891416450,0xc62149c4f63b4a41,0x30903d8ed2907a1c,0x8ed2907a188420f0,0x10a05273d899273d,0x73d8ed2907a1a862,0x861e98d273d8992,0x273d899273d8ed29,0x649d143d8ed29151,0x527450f63549d142,0x1274509])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t8g7 : t8g7.rows.all (refuses 7 t7_0) = true := by decide +kernel
def t8_0 : BankTree := (br [v25,v39,v48,v98,v150,v162,v164,v237,v246] (br [v25,v39,v48,v66,v98,v122,v164,v349,v390] (br [v21,v39,v48,v66,v98,v122,v176,v237,v246] t8g0 t8g1) (br [v25,v39,v48,v66,v122,v164,v173,v237,v390] t8g2 t8g3)) (br [v39,v48,v60,v66,v98,v122,v246,v489] (br [v25,v39,v66,v98,v122,v205,v246,v295] t8g4 t8g5) (br [v39,v48,v66,v98,v122,v180,v237,v276] t8g6 t8g7)))
theorem safe8 : Safe 8 t8_0 := certify 7 t7_0 t8_0 safe7 (mergeOK (p := [v25,v39,v48,v98,v150,v162,v164,v237,v246]) (mergeOK (p := [v25,v39,v48,v66,v98,v122,v164,v349,v390]) (mergeOK (p := [v21,v39,v48,v66,v98,v122,v176,v237,v246]) vfy_t8g0 vfy_t8g1) (mergeOK (p := [v25,v39,v48,v66,v122,v164,v173,v237,v390]) vfy_t8g2 vfy_t8g3)) (mergeOK (p := [v39,v48,v60,v66,v98,v122,v246,v489]) (mergeOK (p := [v25,v39,v66,v98,v122,v205,v246,v295]) vfy_t8g4 vfy_t8g5) (mergeOK (p := [v39,v48,v66,v98,v122,v180,v237,v276]) vfy_t8g6 vfy_t8g7)))
def t9g0 : BankTree := (br [v25,v39,v48,v66,v98,v122,v164,v237,v246,v297] (lf 50 [0x88420c02706400a0,0x401a03d8ed2907a1,0x907a188420c02706,0x2706402a03d8ed2,0xd8ed2907a188420c,0x8420c02706403a03,0x4a03d8ed2907a18,0x7a188420c027064,0x2706405a03d8ed29,0x8ed2907a188420c0,0x420c02706407a03d,0x8a03d8ed2907a188,0x7a188420c0270640,0x70640aa03d8ed290,0xed2907a188420c02,0x20c0270640ba03d8,0xa03d8ed2907a1884,0xa188420c0270640d,0x640fa03d8ed2907,0xd2907a188420c027,0xc02706412a03d8e,0x3d8ed2907a18842,0x188420c02706413a,0x6414a03d8ed2907a,0x2907a188420c0270,0xc02706415a03d8ed,0x3d8ed2907a188420,0x907a188420c02781,0x2a09c19a03d8ed2,0xd8ed2907a188420c,0x7a188420c02b823,0x420c02e823d8ed29,0x823d8ed2907a188,0xed2907a188420f03,0x41e86210840733d8,0x1884c109ccf63b4a,0x8852643d8ed2907a,0x85d643d8ed2907a1,0x5f643d8ed2907a18,0x2643d8ed2907a188,0x553d8ed2907a1a86,0xc554f63b4a41e86d,0x873553d8ed2907a1,0x7a1e154f63b4a41e,0x42187a553d8ed290,0x3b4a422918f63b4a,0x18f63b4a423d18f6,0xd29118f63b4a4259,0x3d8ed2d0dcf63b4a,0xed30cdcf63b4bf37,0x34dcf63b4c5373d8,0xcf63b4da373d8ed3,0x6183d864ed183a45,0x50d193e4f63b4dcf,0x127194506]) (lf 51 [0xe8621083009c19a0,0x539194a4f63b4a41,0x21957c655d194f86,0x96d065af19618658,0xf86114187ac65e91,0x9cf6276d06186184,0xb4b4367a4615d184,0xd363d8ed2fcd8f63,0x7a4f63b4d8f63b4c,0xed29096457a4f626,0x63d8ed314a4453d8,0xa546d05db43d8ed3,0x6185d863d8ed2907,0xd8ed2907a1885263,0x8ed2907a1885d633,0xed290961e862633d,0x6574f63b4a4453d8,0x8ed2909644574f62,0xa41e87318842723d,0xd334a41e950f63b4,0x85d3e3d8ed363d8e,0xc204f63b4cd354f,0x73d8ed2907a18842,0x3009e41273d8992,0xd8ed2907a188420f,0x4a41e86214842723,0xa41e86a1898cf63b,0xd290861e950f63b4,0x3d8ed2d0a4453d8e,0x354505d143d8ed36,0xe86214988f63b4b4,0xf63b4a41]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t9g0 : t9g0.rows.all (refuses 8 t8_0) = true := by decide +kernel
def t9_0 : BankTree := t9g0
theorem safe9 : Safe 9 t9_0 := certify 8 t8_0 t9_0 safe8 vfy_t9g0
def t10g0 : BankTree := (lf 1 [0xe8621083009c1990,0xf63b4a41])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t10g0 : t10g0.rows.all (refuses 9 t9_0) = true := by decide +kernel
def t10_0 : BankTree := t10g0
theorem safe10 : Safe 10 t10_0 := certify 9 t9_0 t10_0 safe9 vfy_t10g0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem knownRoots : inputs.sublists.all (fun l =>
    decide (11 < l.length) || (!(cuts l == -1) || t10_0.contains (canon l))) = true := by decide +kernel
theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 10)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨S, hsub, hl⟩ := compress (get_build C hm hr)
  have hl3 : live basicOps goal 10 S := extend_live hs hl
  let l := inputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := live_card hl3
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hmem : l∈inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have row := List.all_eq_true.mp knownRoots l hmem
  have hc := cuts_full (hlS ▸ hl3)
  have room : ¬(11<l.length) := by omega
  have yy : t10_0.contains (canon l)=true := by simpa [room,hc] using row
  have pp : (canon l).Perm l := List.perm_insertionSort _ _
  have ez : (canon l).toFinset=l.toFinset := by
    ext v; simpa only [List.mem_toFinset] using (pp.mem_iff (a:=v))
  exact safe10 _ yy (pp.nodup_iff.mpr hnd) (ez.symm ▸ (hlS ▸ hl3))

theorem result : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (39262 : ℕ).testBit (5 * u.val + v.val)) 10) := by
  rintro ⟨C, hm, hs, hr⟩
  exact no_small C hm hs hr

end PEqualNP.Outside.L_meta_54378.Quotient

theorem PEqualNP.Outside.L_meta_54378 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (320958 : ℕ).testBit (6 * u.val + v.val)) 11) := fun h => PEqualNP.Outside.L_meta_54378.Quotient.result (PEqualNP.Outside.L_meta_54378.Short.drop 10 h)
