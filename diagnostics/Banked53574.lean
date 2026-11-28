import PEqualNP.Defs

-- Wire bypass lemmas from the published L_meta_1485.
namespace PEqualNP.Outside.L_meta_53574.Pin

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

end PEqualNP.Outside.L_meta_53574.Pin


namespace PEqualNP.Outside.L_meta_53574.Shrink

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

end PEqualNP.Outside.L_meta_53574.Shrink

namespace PEqualNP.Outside.L_meta_53574.Contraction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open PEqualNP.Outside.L_meta_53574.Pin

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

end PEqualNP.Outside.L_meta_53574.Contraction

namespace PEqualNP.Outside.L_meta_53574.Contraction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open PEqualNP.Outside.L_meta_53574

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

end PEqualNP.Outside.L_meta_53574.Contraction


namespace PEqualNP.Outside.L_meta_53574.Step0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.L_meta_53574.Contraction
def embed (v : Fin 5) : Fin 6 := if v.val < 0 then ⟨v.val, by omega⟩ else ⟨v.val+1,by omega⟩
def reducedPin (S t : Nat) : Nat := if t < 4 then t else if t = 4 then S else t - 1
theorem transport : ∀ (u : Fin 4) (v : Fin 5) (i : Fin 10), i.val ≠ 4 →
    (oneEach u (embed v)).getD i.val false = (oneEach u v).getD (reducedPin 0 i.val) false := by decide +kernel
theorem noPin : ∀ (u : Fin 4) (v : Fin 5), (oneEach u (embed v)).getD 4 false = false := by decide +kernel
theorem sameLabels : ∀ (u : Fin 4) (v : Fin 5), (fun (u : Fin 4) (v : Fin 6) => (849773 : ℕ).testBit (6 * u.val + v.val)) u (embed v) = (fun (u : Fin 4) (v : Fin 5) => (40406 : ℕ).testBit (5 * u.val + v.val)) u v := by decide +kernel
theorem drop (k : Nat) : RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (849773 : ℕ).testBit (6 * u.val + v.val)) (k+1) → RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (40406 : ℕ).testBit (5 * u.val + v.val)) k := by
  rintro ⟨C,hm,hs,hr⟩
  let S := 9 + C.size
  have routes (i : Nat) (hi : i < 10) : reducedPin S i < 9 ∨ reducedPin S i = 9 + C.size := by
    by_cases h : i < 4
    · left; simpa [reducedPin,h] using (show i < 9 by omega)
    · by_cases j : i = 4
      · right; simp [reducedPin,h,j,S]
      · left; simp only [reducedPin,if_neg h,if_neg j]; omega
  let x := oneEach (0 : Fin 4) (0 : Fin 6)
  let y := oneEach (0 : Fin 4) (1 : Fin 6)
  let z := oneEach (0 : Fin 4) (2 : Fin 6)
  have cmp (i : Nat) (other : i ≠ 4) (bit : x.getD i false = true) : y.getD i false = true := by
    by_cases b : i < 10
    · exact (show ∀ t : Fin 10, t.val ≠ 4 → x.getD t.val false = true → y.getD t.val false = true by decide +kernel) ⟨i,b⟩ other bit
    · have len : x.length = 10 := by decide
      rw [List.getD_eq_default _ _ (by omega)] at bit
      contradiction
  have px : C.eval x = true := by dsimp only [x]; rw [hr] <;> decide
  have ny : C.eval y = false := by dsimp only [y]; rw [hr] <;> decide
  have pz : C.eval z = true := by dsimp only [z]; rw [hr] <;> decide
  obtain ⟨D,md,cost,eval⟩ := contractProjection (n:=10) (m:=9) (j:=4) hm (by decide)
    (reducedPin S) routes (x:=x) (y:=y) (by decide) (by decide) cmp px ny (z:=z) (by decide) (by decide) pz
  refine ⟨D,md,by omega,?_⟩
  intro u v
  have lenA : (oneEach u (embed v)).length = 10 := by simp [oneEach]
  have lenB : (oneEach u v).length = 9 := by simp [oneEach]
  have agree (i : Nat) (hi : i < 10) : (oneEach u (embed v)).getD i false =
      (oneEach u v).getD (reducedPin S i) false := by
    by_cases h : i = 4
    · subst i
      rw [noPin]
      change false = (oneEach u v).getD S false
      exact (List.getD_eq_default _ _ (by dsimp [S]; omega)).symm
    · simpa [reducedPin,h] using transport u v ⟨i,hi⟩ h
  rw [eval _ _ lenA lenB (noPin u v) agree,hr]
  exact sameLabels u v
end PEqualNP.Outside.L_meta_53574.Step0

namespace PEqualNP.Outside.L_meta_53574.Step1
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.L_meta_53574.Contraction
def embed (v : Fin 4) : Fin 5 := if v.val < 1 then ⟨v.val, by omega⟩ else ⟨v.val+1,by omega⟩
def reducedPin (S t : Nat) : Nat := if t < 5 then t else if t = 5 then S else t - 1
theorem transport : ∀ (u : Fin 4) (v : Fin 4) (i : Fin 9), i.val ≠ 5 →
    (oneEach u (embed v)).getD i.val false = (oneEach u v).getD (reducedPin 0 i.val) false := by decide +kernel
theorem noPin : ∀ (u : Fin 4) (v : Fin 4), (oneEach u (embed v)).getD 5 false = false := by decide +kernel
theorem sameLabels : ∀ (u : Fin 4) (v : Fin 4), (fun (u : Fin 4) (v : Fin 5) => (40406 : ℕ).testBit (5 * u.val + v.val)) u (embed v) = (fun (u : Fin 4) (v : Fin 4) => (4970 : ℕ).testBit (4 * u.val + v.val)) u v := by decide +kernel
theorem drop (k : Nat) : RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (40406 : ℕ).testBit (5 * u.val + v.val)) (k+1) → RepSizeAtMost (fun (u : Fin 4) (v : Fin 4) => (4970 : ℕ).testBit (4 * u.val + v.val)) k := by
  rintro ⟨C,hm,hs,hr⟩
  let S := 8 + C.size
  have routes (i : Nat) (hi : i < 9) : reducedPin S i < 8 ∨ reducedPin S i = 8 + C.size := by
    by_cases h : i < 5
    · left; simpa [reducedPin,h] using (show i < 8 by omega)
    · by_cases j : i = 5
      · right; simp [reducedPin,h,j,S]
      · left; simp only [reducedPin,if_neg h,if_neg j]; omega
  let x := oneEach (0 : Fin 4) (1 : Fin 5)
  let y := oneEach (0 : Fin 4) (0 : Fin 5)
  let z := oneEach (0 : Fin 4) (2 : Fin 5)
  have cmp (i : Nat) (other : i ≠ 5) (bit : x.getD i false = true) : y.getD i false = true := by
    by_cases b : i < 9
    · exact (show ∀ t : Fin 9, t.val ≠ 5 → x.getD t.val false = true → y.getD t.val false = true by decide +kernel) ⟨i,b⟩ other bit
    · have len : x.length = 9 := by decide
      rw [List.getD_eq_default _ _ (by omega)] at bit
      contradiction
  have px : C.eval x = true := by dsimp only [x]; rw [hr] <;> decide
  have ny : C.eval y = false := by dsimp only [y]; rw [hr] <;> decide
  have pz : C.eval z = true := by dsimp only [z]; rw [hr] <;> decide
  obtain ⟨D,md,cost,eval⟩ := contractProjection (n:=9) (m:=8) (j:=5) hm (by decide)
    (reducedPin S) routes (x:=x) (y:=y) (by decide) (by decide) cmp px ny (z:=z) (by decide) (by decide) pz
  refine ⟨D,md,by omega,?_⟩
  intro u v
  have lenA : (oneEach u (embed v)).length = 9 := by simp [oneEach]
  have lenB : (oneEach u v).length = 8 := by simp [oneEach]
  have agree (i : Nat) (hi : i < 9) : (oneEach u (embed v)).getD i false =
      (oneEach u v).getD (reducedPin S i) false := by
    by_cases h : i = 5
    · subst i
      rw [noPin]
      change false = (oneEach u v).getD S false
      exact (List.getD_eq_default _ _ (by dsimp [S]; omega)).symm
    · simpa [reducedPin,h] using transport u v ⟨i,hi⟩ h
  rw [eval _ _ lenA lenB (noPin u v) agree,hr]
  exact sameLabels u v
end PEqualNP.Outside.L_meta_53574.Step1

namespace PEqualNP.Outside.L_meta_53574
open PEqualNP.Represents
theorem minor : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (849773 : ℕ).testBit (6 * u.val + v.val)) 11 → PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 4) => (4970 : ℕ).testBit (4 * u.val + v.val)) 9 := fun h => PEqualNP.Outside.L_meta_53574.Step1.drop 9 (PEqualNP.Outside.L_meta_53574.Step0.drop 10 h)
end PEqualNP.Outside.L_meta_53574

namespace PEqualNP.Outside.L_meta_53574.Minor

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

abbrev W := BitVec 126

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 63 := ((x >>> 63) &&& ~~~x).setWidth 63

def cuts (ws : List W) : BitVec 63 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 63) ++ (0 : BitVec 63)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [(BitVec.ofNat 126 ((0x1ffff * 2^64 + 0x80c06030180c0603) : Nat)), (BitVec.ofNat 126 ((0x7fffe0000 * 2^64 + 0x30180c06030180c) : Nat)), (BitVec.ofNat 126 ((0x1ffff800000000 * 2^64 + 0xc06030180c06030) : Nat)), (BitVec.ofNat 126 ((0x3fe0000000000000 * 2^64 + 0x70381c0e070381c0) : Nat)), (BitVec.ofNat 126 ((0x3fe00ff800000000 * 2^64 + 0x140a05028140a05) : Nat)), (BitVec.ofNat 126 ((0x1ff00003fe00ff * 2^64 + 0x9008040201008040) : Nat)), (BitVec.ofNat 126 ((0x7fc000000 * 2^64 + 0x2492492492492492) : Nat)), (BitVec.ofNat 126 ((0x1ff00 * 2^64 + 0x4a25128944a25128) : Nat))]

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

def differs (i : Fin 63) (w : W) : Prop :=
  w.getLsbD (63 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 63) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (63 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (63 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 63, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 63) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 126 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 63)[j]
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
  z == 0 || z == BitVec.allOnes 126 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 126) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 126) :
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
    · exact ⟨BitVec.allOnes 126, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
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
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 126 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 126 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 126 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 126 ∨ t ∈ available ∨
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
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 126) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 126 ∨ z ∈ av) : represents av (w ++ [z]) := by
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

def A : Fin 4 → Fin 4 → Bool := fun (u : Fin 4) (v : Fin 4) => (4970 : ℕ).testBit (4 * u.val + v.val)

def posL : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 3), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)]

def negL : List (Fin 4 × Fin 4) :=
  [(0, 0), (0, 2), (1, 0), (1, 3), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)]

def samp (k : Fin 126) : Fin 4 × Fin 4 :=
  if k.val < 63 then negL.getD (k.val % 9) (0, 0) else posL.getD ((k.val - 63) / 9) (0, 0)

theorem input_rows : ∀ k : Fin 126,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 126, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 126) :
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
def v1 : W := 0x40201008040201
def v2 : W := 0x80402010080402
def v3 : W := 0x100804020100804
def v4 : W := 0x201008040201008
def v5 : W := 0x402010080402010
def v6 : W := 0x804020100804020
def v7 : W := 0x1008040201008040
def v8 : W := 0x2010080402010080
def v9 : W := 0x28140a05028140a0
def v10 : W := 0x4020100804020100
def v11 : W := 0x4422110884422110
def v12 : W := (BitVec.ofNat 126 ((0xff * 2^64 + 0x8000000000000000) : Nat))
def v13 : W := (BitVec.ofNat 126 ((0x1ff00 * 2^64 + 0x0) : Nat))
def v14 : W := (BitVec.ofNat 126 ((0x1ff00 * 2^64 + 0x201008040201008) : Nat))
def v15 : W := (BitVec.ofNat 126 ((0x1ff00 * 2^64 + 0x804020100804020) : Nat))
def v16 : W := (BitVec.ofNat 126 ((0x1ff00 * 2^64 + 0x4020100804020100) : Nat))
def v17 : W := (BitVec.ofNat 126 ((0x1ff00 * 2^64 + 0x4a25128944a25128) : Nat))
def v18 : W := (BitVec.ofNat 126 ((0x1ff00 * 2^64 + 0x4b2592c964b2592c) : Nat))
def v19 : W := (BitVec.ofNat 126 ((0x1ff00 * 2^64 + 0x4e271389c4e27138) : Nat))
def v20 : W := (BitVec.ofNat 126 ((0x1ff00 * 2^64 + 0x5a2d168b45a2d168) : Nat))
def v21 : W := (BitVec.ofNat 126 ((0x1ff00 * 2^64 + 0x6a351a8d46a351a8) : Nat))
def v22 : W := (BitVec.ofNat 126 ((0x1ffff * 2^64 + 0x8000000000000000) : Nat))
def v23 : W := (BitVec.ofNat 126 ((0x1ffff * 2^64 + 0x80c06030180c0603) : Nat))
def v24 : W := (BitVec.ofNat 126 ((0x1ffff * 2^64 + 0x81c0e070381c0e07) : Nat))
def v25 : W := (BitVec.ofNat 126 ((0x1ffff * 2^64 + 0x84c26130984c2613) : Nat))
def v26 : W := (BitVec.ofNat 126 ((0x1ffff * 2^64 + 0xa0d068341a0d0683) : Nat))
def v27 : W := (BitVec.ofNat 126 ((0x1ffff * 2^64 + 0xca25128944a25128) : Nat))
def v28 : W := (BitVec.ofNat 126 ((0x1ffff * 2^64 + 0xcae572b95cae572b) : Nat))
def v29 : W := (BitVec.ofNat 126 ((0x3fe0000 * 2^64 + 0x0) : Nat))
def v30 : W := (BitVec.ofNat 126 ((0x3ffff00 * 2^64 + 0x4a25128944a25128) : Nat))
def v31 : W := (BitVec.ofNat 126 ((0x3ffffff * 2^64 + 0x80c06030180c0603) : Nat))
def v32 : W := (BitVec.ofNat 126 ((0x7fc000000 * 2^64 + 0x0) : Nat))
def v33 : W := (BitVec.ofNat 126 ((0x7fc000000 * 2^64 + 0x80402010080402) : Nat))
def v34 : W := (BitVec.ofNat 126 ((0x7fc000000 * 2^64 + 0x402010080402010) : Nat))
def v35 : W := (BitVec.ofNat 126 ((0x7fc000000 * 2^64 + 0x2010080402010080) : Nat))
def v36 : W := (BitVec.ofNat 126 ((0x7fc000000 * 2^64 + 0x2492492492492492) : Nat))
def v37 : W := (BitVec.ofNat 126 ((0x7fc000000 * 2^64 + 0x24d269349a4d2693) : Nat))
def v38 : W := (BitVec.ofNat 126 ((0x7fc000000 * 2^64 + 0x2c964b2592c964b2) : Nat))
def v39 : W := (BitVec.ofNat 126 ((0x7fc000000 * 2^64 + 0x349a4d269349a4d2) : Nat))
def v40 : W := (BitVec.ofNat 126 ((0x7fc000000 * 2^64 + 0x64b2592c964b2592) : Nat))
def v41 : W := (BitVec.ofNat 126 ((0x7fc0000ff * 2^64 + 0xa492492492492492) : Nat))
def v42 : W := (BitVec.ofNat 126 ((0x7fc01ff00 * 2^64 + 0x0) : Nat))
def v43 : W := (BitVec.ofNat 126 ((0x7fc01ff00 * 2^64 + 0x2492492492492492) : Nat))
def v44 : W := (BitVec.ofNat 126 ((0x7fc01ff00 * 2^64 + 0x4a25128944a25128) : Nat))
def v45 : W := (BitVec.ofNat 126 ((0x7fc01ff00 * 2^64 + 0x6eb75badd6eb75ba) : Nat))
def v46 : W := (BitVec.ofNat 126 ((0x7fc01ffff * 2^64 + 0x8000000000000000) : Nat))
def v47 : W := (BitVec.ofNat 126 ((0x7fc01ffff * 2^64 + 0x80c06030180c0603) : Nat))
def v48 : W := (BitVec.ofNat 126 ((0x7fc01ffff * 2^64 + 0x84c26130984c2613) : Nat))
def v49 : W := (BitVec.ofNat 126 ((0x7fc01ffff * 2^64 + 0xa0d068341a0d0683) : Nat))
def v50 : W := (BitVec.ofNat 126 ((0x7fc01ffff * 2^64 + 0xa492492492492492) : Nat))
def v51 : W := (BitVec.ofNat 126 ((0x7fc01ffff * 2^64 + 0xa4d269349a4d2693) : Nat))
def v52 : W := (BitVec.ofNat 126 ((0x7fc01ffff * 2^64 + 0xeef77bbddeef77bb) : Nat))
def v53 : W := (BitVec.ofNat 126 ((0x7fffe0000 * 2^64 + 0x0) : Nat))
def v54 : W := (BitVec.ofNat 126 ((0x7fffe0000 * 2^64 + 0x30180c06030180c) : Nat))
def v55 : W := (BitVec.ofNat 126 ((0x7fffe0000 * 2^64 + 0x341a0d068341a0d) : Nat))
def v56 : W := (BitVec.ofNat 126 ((0x7fffe0000 * 2^64 + 0xb0582c160b0582c) : Nat))
def v57 : W := (BitVec.ofNat 126 ((0x7fffe0000 * 2^64 + 0x2492492492492492) : Nat))
def v58 : W := (BitVec.ofNat 126 ((0x7fffe0000 * 2^64 + 0x2793c9e4f2793c9e) : Nat))
def v59 : W := (BitVec.ofNat 126 ((0x7fffe0000 * 2^64 + 0x432190c86432190c) : Nat))
def v60 : W := (BitVec.ofNat 126 ((0x7fffe00ff * 2^64 + 0x830180c06030180c) : Nat))
def v61 : W := (BitVec.ofNat 126 ((0x7ffffff00 * 2^64 + 0x0) : Nat))
def v62 : W := (BitVec.ofNat 126 ((0x7ffffff00 * 2^64 + 0x30180c06030180c) : Nat))
def v63 : W := (BitVec.ofNat 126 ((0x7ffffff00 * 2^64 + 0xb0582c160b0582c) : Nat))
def v64 : W := (BitVec.ofNat 126 ((0x7ffffff00 * 2^64 + 0x432190c86432190c) : Nat))
def v65 : W := (BitVec.ofNat 126 ((0x7ffffff00 * 2^64 + 0x4a25128944a25128) : Nat))
def v66 : W := (BitVec.ofNat 126 ((0x7ffffff00 * 2^64 + 0x4b2592c964b2592c) : Nat))
def v67 : W := (BitVec.ofNat 126 ((0x7ffffff00 * 2^64 + 0x6fb7dbedf6fb7dbe) : Nat))
def v68 : W := (BitVec.ofNat 126 ((0x7ffffffff * 2^64 + 0x8000000000000000) : Nat))
def v69 : W := (BitVec.ofNat 126 ((0x7ffffffff * 2^64 + 0x80c06030180c0603) : Nat))
def v70 : W := (BitVec.ofNat 126 ((0x7ffffffff * 2^64 + 0x830180c06030180c) : Nat))
def v71 : W := (BitVec.ofNat 126 ((0x7ffffffff * 2^64 + 0x83c1e0f0783c1e0f) : Nat))
def v72 : W := (BitVec.ofNat 126 ((0x7ffffffff * 2^64 + 0xa4d269349a4d2693) : Nat))
def v73 : W := (BitVec.ofNat 126 ((0x7ffffffff * 2^64 + 0xa7d3e9f4fa7d3e9f) : Nat))
def v74 : W := (BitVec.ofNat 126 ((0x7ffffffff * 2^64 + 0xcb2592c964b2592c) : Nat))
def v75 : W := (BitVec.ofNat 126 ((0x7ffffffff * 2^64 + 0xcbe5f2f97cbe5f2f) : Nat))
def v76 : W := (BitVec.ofNat 126 ((0x7ffffffff * 2^64 + 0xeff7fbfdfeff7fbf) : Nat))
def v77 : W := (BitVec.ofNat 126 ((0xff800000000 * 2^64 + 0x0) : Nat))
def v78 : W := (BitVec.ofNat 126 ((0xff80001ff00 * 2^64 + 0x0) : Nat))
def v79 : W := (BitVec.ofNat 126 ((0xff80001ff00 * 2^64 + 0x4a25128944a25128) : Nat))
def v80 : W := (BitVec.ofNat 126 ((0xff80001ffff * 2^64 + 0x80c06030180c0603) : Nat))
def v81 : W := (BitVec.ofNat 126 ((0xffffc000000 * 2^64 + 0x0) : Nat))
def v82 : W := (BitVec.ofNat 126 ((0xffffc000000 * 2^64 + 0x2492492492492492) : Nat))
def v83 : W := (BitVec.ofNat 126 ((0xffffc01ff00 * 2^64 + 0x2492492492492492) : Nat))
def v84 : W := (BitVec.ofNat 126 ((0xffffc01ff00 * 2^64 + 0x4a25128944a25128) : Nat))
def v85 : W := (BitVec.ofNat 126 ((0xffffc01ffff * 2^64 + 0x80c06030180c0603) : Nat))
def v86 : W := (BitVec.ofNat 126 ((0xffffc01ffff * 2^64 + 0xa4d269349a4d2693) : Nat))
def v87 : W := (BitVec.ofNat 126 ((0xffffffe0000 * 2^64 + 0x30180c06030180c) : Nat))
def v88 : W := (BitVec.ofNat 126 ((0xfffffffff00 * 2^64 + 0x30180c06030180c) : Nat))
def v89 : W := (BitVec.ofNat 126 ((0xfffffffff00 * 2^64 + 0x4b2592c964b2592c) : Nat))
def v90 : W := (BitVec.ofNat 126 ((0x1ff00000000000 * 2^64 + 0x0) : Nat))
def v91 : W := (BitVec.ofNat 126 ((0x1ff0000001ff00 * 2^64 + 0x4a25128944a25128) : Nat))
def v92 : W := (BitVec.ofNat 126 ((0x1ff0000001ffff * 2^64 + 0x80c06030180c0603) : Nat))
def v93 : W := (BitVec.ofNat 126 ((0x1ff00003fe00ff * 2^64 + 0x9008040201008040) : Nat))
def v94 : W := (BitVec.ofNat 126 ((0x1ff00003fe00ff * 2^64 + 0xb0180c06030180c0) : Nat))
def v95 : W := (BitVec.ofNat 126 ((0x1ff00003fe00ff * 2^64 + 0xd028140a05028140) : Nat))
def v96 : W := (BitVec.ofNat 126 ((0x1ff00003ffffff * 2^64 + 0x9008040201008040) : Nat))
def v97 : W := (BitVec.ofNat 126 ((0x1ff00003ffffff * 2^64 + 0x90c86432190c8643) : Nat))
def v98 : W := (BitVec.ofNat 126 ((0x1ff00003ffffff * 2^64 + 0xd028140a05028140) : Nat))
def v99 : W := (BitVec.ofNat 126 ((0x1ff00003ffffff * 2^64 + 0xda2d168b45a2d168) : Nat))
def v100 : W := (BitVec.ofNat 126 ((0x1ff007fc000000 * 2^64 + 0x2492492492492492) : Nat))
def v101 : W := (BitVec.ofNat 126 ((0x1ff007fc01ffff * 2^64 + 0xa4d269349a4d2693) : Nat))
def v102 : W := (BitVec.ofNat 126 ((0x1ff007fffe0000 * 2^64 + 0x30180c06030180c) : Nat))
def v103 : W := (BitVec.ofNat 126 ((0x1ff007fffe00ff * 2^64 + 0x9008040201008040) : Nat))
def v104 : W := (BitVec.ofNat 126 ((0x1ff007fffe00ff * 2^64 + 0x930984c26130984c) : Nat))
def v105 : W := (BitVec.ofNat 126 ((0x1ff007fffe00ff * 2^64 + 0xb0180c06030180c0) : Nat))
def v106 : W := (BitVec.ofNat 126 ((0x1ff007fffe00ff * 2^64 + 0xb49a4d269349a4d2) : Nat))
def v107 : W := (BitVec.ofNat 126 ((0x1ff007ffffff00 * 2^64 + 0x4b2592c964b2592c) : Nat))
def v108 : W := (BitVec.ofNat 126 ((0x1ff007ffffffff * 2^64 + 0x9008040201008040) : Nat))
def v109 : W := (BitVec.ofNat 126 ((0x1ff007ffffffff * 2^64 + 0xb49a4d269349a4d2) : Nat))
def v110 : W := (BitVec.ofNat 126 ((0x1ff007ffffffff * 2^64 + 0xb4da6d369b4da6d3) : Nat))
def v111 : W := (BitVec.ofNat 126 ((0x1ff007ffffffff * 2^64 + 0xda2d168b45a2d168) : Nat))
def v112 : W := (BitVec.ofNat 126 ((0x1ff007ffffffff * 2^64 + 0xdb2d96cb65b2d96c) : Nat))
def v113 : W := (BitVec.ofNat 126 ((0x1ffff800000000 * 2^64 + 0x0) : Nat))
def v114 : W := (BitVec.ofNat 126 ((0x1ffff800000000 * 2^64 + 0xc06030180c06030) : Nat))
def v115 : W := (BitVec.ofNat 126 ((0x1ffff800000000 * 2^64 + 0xc86432190c86432) : Nat))
def v116 : W := (BitVec.ofNat 126 ((0x1ffff800000000 * 2^64 + 0xe070381c0e07038) : Nat))
def v117 : W := (BitVec.ofNat 126 ((0x1ffff800000000 * 2^64 + 0x2c160b0582c160b0) : Nat))
def v118 : W := (BitVec.ofNat 126 ((0x1ffff800000000 * 2^64 + 0x4c26130984c26130) : Nat))
def v119 : W := (BitVec.ofNat 126 ((0x1ffff8000000ff * 2^64 + 0x8c06030180c06030) : Nat))
def v120 : W := (BitVec.ofNat 126 ((0x1ffff80001ff00 * 2^64 + 0x0) : Nat))
def v121 : W := (BitVec.ofNat 126 ((0x1ffff80001ff00 * 2^64 + 0xc06030180c06030) : Nat))
def v122 : W := (BitVec.ofNat 126 ((0x1ffff80001ff00 * 2^64 + 0xe070381c0e07038) : Nat))
def v123 : W := (BitVec.ofNat 126 ((0x1ffff80001ff00 * 2^64 + 0x4a25128944a25128) : Nat))
def v124 : W := (BitVec.ofNat 126 ((0x1ffff80001ff00 * 2^64 + 0x4c26130984c26130) : Nat))
def v125 : W := (BitVec.ofNat 126 ((0x1ffff80001ff00 * 2^64 + 0x4e271389c4e27138) : Nat))
def v126 : W := (BitVec.ofNat 126 ((0x1ffff80001ff00 * 2^64 + 0x6e371b8dc6e371b8) : Nat))
def v127 : W := (BitVec.ofNat 126 ((0x1ffff80001ffff * 2^64 + 0x8c06030180c06030) : Nat))
def v128 : W := (BitVec.ofNat 126 ((0x1ffff80001ffff * 2^64 + 0x8cc6633198cc6633) : Nat))
def v129 : W := (BitVec.ofNat 126 ((0x1ffff80001ffff * 2^64 + 0xce271389c4e27138) : Nat))
def v130 : W := (BitVec.ofNat 126 ((0x1ffff80001ffff * 2^64 + 0xcee773b9dcee773b) : Nat))
def v131 : W := (BitVec.ofNat 126 ((0x1ffff803fe0000 * 2^64 + 0xc06030180c06030) : Nat))
def v132 : W := (BitVec.ofNat 126 ((0x1ffff803fe00ff * 2^64 + 0x9008040201008040) : Nat))
def v133 : W := (BitVec.ofNat 126 ((0x1ffff803fe00ff * 2^64 + 0x9c0e070381c0e070) : Nat))
def v134 : W := (BitVec.ofNat 126 ((0x1ffff803ffff00 * 2^64 + 0x4e271389c4e27138) : Nat))
def v135 : W := (BitVec.ofNat 126 ((0x1ffff803ffffff * 2^64 + 0x9008040201008040) : Nat))
def v136 : W := (BitVec.ofNat 126 ((0x1ffff803ffffff * 2^64 + 0xde2f178bc5e2f178) : Nat))
def v137 : W := (BitVec.ofNat 126 ((0x1ffffffc000000 * 2^64 + 0x0) : Nat))
def v138 : W := (BitVec.ofNat 126 ((0x1ffffffc000000 * 2^64 + 0xc06030180c06030) : Nat))
def v139 : W := (BitVec.ofNat 126 ((0x1ffffffc000000 * 2^64 + 0xc86432190c86432) : Nat))
def v140 : W := (BitVec.ofNat 126 ((0x1ffffffc000000 * 2^64 + 0x2492492492492492) : Nat))
def v141 : W := (BitVec.ofNat 126 ((0x1ffffffc000000 * 2^64 + 0x2c160b0582c160b0) : Nat))
def v142 : W := (BitVec.ofNat 126 ((0x1ffffffc000000 * 2^64 + 0x2c964b2592c964b2) : Nat))
def v143 : W := (BitVec.ofNat 126 ((0x1ffffffc000000 * 2^64 + 0x6cb65b2d96cb65b2) : Nat))
def v144 : W := (BitVec.ofNat 126 ((0x1ffffffc0000ff * 2^64 + 0xac964b2592c964b2) : Nat))
def v145 : W := (BitVec.ofNat 126 ((0x1ffffffc01ff00 * 2^64 + 0xc06030180c06030) : Nat))
def v146 : W := (BitVec.ofNat 126 ((0x1ffffffc01ff00 * 2^64 + 0x2c964b2592c964b2) : Nat))
def v147 : W := (BitVec.ofNat 126 ((0x1ffffffc01ff00 * 2^64 + 0x4e271389c4e27138) : Nat))
def v148 : W := (BitVec.ofNat 126 ((0x1ffffffc01ff00 * 2^64 + 0x6eb75badd6eb75ba) : Nat))
def v149 : W := (BitVec.ofNat 126 ((0x1ffffffc01ffff * 2^64 + 0xac964b2592c964b2) : Nat))
def v150 : W := (BitVec.ofNat 126 ((0x1ffffffc01ffff * 2^64 + 0xacd66b359acd66b3) : Nat))
def v151 : W := (BitVec.ofNat 126 ((0x1ffffffffe0000 * 2^64 + 0xc06030180c06030) : Nat))
def v152 : W := (BitVec.ofNat 126 ((0x1ffffffffe0000 * 2^64 + 0xf0783c1e0f0783c) : Nat))
def v153 : W := (BitVec.ofNat 126 ((0x1ffffffffe0000 * 2^64 + 0x2c964b2592c964b2) : Nat))
def v154 : W := (BitVec.ofNat 126 ((0x1ffffffffe0000 * 2^64 + 0x2f97cbe5f2f97cbe) : Nat))
def v155 : W := (BitVec.ofNat 126 ((0x1ffffffffe00ff * 2^64 + 0x9008040201008040) : Nat))
def v156 : W := (BitVec.ofNat 126 ((0x1ffffffffe00ff * 2^64 + 0xbc9e4f2793c9e4f2) : Nat))
def v157 : W := (BitVec.ofNat 126 ((0x1fffffffffff00 * 2^64 + 0x4e271389c4e27138) : Nat))
def v158 : W := (BitVec.ofNat 126 ((0x1fffffffffff00 * 2^64 + 0x4f2793c9e4f2793c) : Nat))
def v159 : W := (BitVec.ofNat 126 ((0x3fe0000000000000 * 2^64 + 0x0) : Nat))
def v160 : W := (BitVec.ofNat 126 ((0x3fe0000000000000 * 2^64 + 0x1008040201008040) : Nat))
def v161 : W := (BitVec.ofNat 126 ((0x3fe0000000000000 * 2^64 + 0x2010080402010080) : Nat))
def v162 : W := (BitVec.ofNat 126 ((0x3fe0000000000000 * 2^64 + 0x4020100804020100) : Nat))
def v163 : W := (BitVec.ofNat 126 ((0x3fe0000000000000 * 2^64 + 0x70381c0e070381c0) : Nat))
def v164 : W := (BitVec.ofNat 126 ((0x3fe0000000000000 * 2^64 + 0x70b85c2e170b85c2) : Nat))
def v165 : W := (BitVec.ofNat 126 ((0x3fe0000000000000 * 2^64 + 0x72391c8e472391c8) : Nat))
def v166 : W := (BitVec.ofNat 126 ((0x3fe0000000000000 * 2^64 + 0x743a1d0e8743a1d0) : Nat))
def v167 : W := (BitVec.ofNat 126 ((0x3fe0000000000000 * 2^64 + 0x783c1e0f0783c1e0) : Nat))
def v168 : W := (BitVec.ofNat 126 ((0x3fe00000000000ff * 2^64 + 0x8000000000000000) : Nat))
def v169 : W := (BitVec.ofNat 126 ((0x3fe00000000000ff * 2^64 + 0xf0381c0e070381c0) : Nat))
def v170 : W := (BitVec.ofNat 126 ((0x3fe000000001ff00 * 2^64 + 0x0) : Nat))
def v171 : W := (BitVec.ofNat 126 ((0x3fe000000001ff00 * 2^64 + 0x201008040201008) : Nat))
def v172 : W := (BitVec.ofNat 126 ((0x3fe000000001ff00 * 2^64 + 0x804020100804020) : Nat))
def v173 : W := (BitVec.ofNat 126 ((0x3fe000000001ff00 * 2^64 + 0x1008040201008040) : Nat))
def v174 : W := (BitVec.ofNat 126 ((0x3fe000000001ff00 * 2^64 + 0x2010080402010080) : Nat))
def v175 : W := (BitVec.ofNat 126 ((0x3fe000000001ff00 * 2^64 + 0x4a25128944a25128) : Nat))
def v176 : W := (BitVec.ofNat 126 ((0x3fe000000001ff00 * 2^64 + 0x5a2d168b45a2d168) : Nat))
def v177 : W := (BitVec.ofNat 126 ((0x3fe000000001ff00 * 2^64 + 0x6a351a8d46a351a8) : Nat))
def v178 : W := (BitVec.ofNat 126 ((0x3fe000000001ff00 * 2^64 + 0x70381c0e070381c0) : Nat))
def v179 : W := (BitVec.ofNat 126 ((0x3fe000000001ff00 * 2^64 + 0x72391c8e472391c8) : Nat))
def v180 : W := (BitVec.ofNat 126 ((0x3fe000000001ff00 * 2^64 + 0x783c1e0f0783c1e0) : Nat))
def v181 : W := (BitVec.ofNat 126 ((0x3fe000000001ff00 * 2^64 + 0x7a3d1e8f47a3d1e8) : Nat))
def v182 : W := (BitVec.ofNat 126 ((0x3fe000000001ff00 * 2^64 + 0x7e3f1f8fc7e3f1f8) : Nat))
def v183 : W := (BitVec.ofNat 126 ((0x3fe000000001ffff * 2^64 + 0x8000000000000000) : Nat))
def v184 : W := (BitVec.ofNat 126 ((0x3fe000000001ffff * 2^64 + 0x80c06030180c0603) : Nat))
def v185 : W := (BitVec.ofNat 126 ((0x3fe000000001ffff * 2^64 + 0xca25128944a25128) : Nat))
def v186 : W := (BitVec.ofNat 126 ((0x3fe000000001ffff * 2^64 + 0xf0381c0e070381c0) : Nat))
def v187 : W := (BitVec.ofNat 126 ((0x3fe000000001ffff * 2^64 + 0xf0f87c3e1f0f87c3) : Nat))
def v188 : W := (BitVec.ofNat 126 ((0x3fe000000001ffff * 2^64 + 0xfa3d1e8f47a3d1e8) : Nat))
def v189 : W := (BitVec.ofNat 126 ((0x3fe000000001ffff * 2^64 + 0xfafd7ebf5fafd7eb) : Nat))
def v190 : W := (BitVec.ofNat 126 ((0x3fe0000003fe0000 * 2^64 + 0x0) : Nat))
def v191 : W := (BitVec.ofNat 126 ((0x3fe0000003fe0000 * 2^64 + 0x70381c0e070381c0) : Nat))
def v192 : W := (BitVec.ofNat 126 ((0x3fe0000003ffff00 * 2^64 + 0x4a25128944a25128) : Nat))
def v193 : W := (BitVec.ofNat 126 ((0x3fe0000003ffff00 * 2^64 + 0x7a3d1e8f47a3d1e8) : Nat))
def v194 : W := (BitVec.ofNat 126 ((0x3fe0000003ffffff * 2^64 + 0x80c06030180c0603) : Nat))
def v195 : W := (BitVec.ofNat 126 ((0x3fe00007fc000000 * 2^64 + 0x0) : Nat))
def v196 : W := (BitVec.ofNat 126 ((0x3fe00007fc000000 * 2^64 + 0x80402010080402) : Nat))
def v197 : W := (BitVec.ofNat 126 ((0x3fe00007fc000000 * 2^64 + 0x402010080402010) : Nat))
def v198 : W := (BitVec.ofNat 126 ((0x3fe00007fc000000 * 2^64 + 0x1008040201008040) : Nat))
def v199 : W := (BitVec.ofNat 126 ((0x3fe00007fc000000 * 2^64 + 0x2492492492492492) : Nat))
def v200 : W := (BitVec.ofNat 126 ((0x3fe00007fc000000 * 2^64 + 0x349a4d269349a4d2) : Nat))
def v201 : W := (BitVec.ofNat 126 ((0x3fe00007fc000000 * 2^64 + 0x4020100804020100) : Nat))
def v202 : W := (BitVec.ofNat 126 ((0x3fe00007fc000000 * 2^64 + 0x64b2592c964b2592) : Nat))
def v203 : W := (BitVec.ofNat 126 ((0x3fe00007fc000000 * 2^64 + 0x70381c0e070381c0) : Nat))
def v204 : W := (BitVec.ofNat 126 ((0x3fe00007fc000000 * 2^64 + 0x70b85c2e170b85c2) : Nat))
def v205 : W := (BitVec.ofNat 126 ((0x3fe00007fc000000 * 2^64 + 0x743a1d0e8743a1d0) : Nat))
def v206 : W := (BitVec.ofNat 126 ((0x3fe00007fc000000 * 2^64 + 0x74ba5d2e974ba5d2) : Nat))
def v207 : W := (BitVec.ofNat 126 ((0x3fe00007fc000000 * 2^64 + 0x7cbe5f2f97cbe5f2) : Nat))
def v208 : W := (BitVec.ofNat 126 ((0x3fe00007fc0000ff * 2^64 + 0xa492492492492492) : Nat))
def v209 : W := (BitVec.ofNat 126 ((0x3fe00007fc0000ff * 2^64 + 0xf4ba5d2e974ba5d2) : Nat))
def v210 : W := (BitVec.ofNat 126 ((0x3fe00007fc01ff00 * 2^64 + 0x0) : Nat))
def v211 : W := (BitVec.ofNat 126 ((0x3fe00007fc01ff00 * 2^64 + 0x2492492492492492) : Nat))
def v212 : W := (BitVec.ofNat 126 ((0x3fe00007fc01ff00 * 2^64 + 0x4a25128944a25128) : Nat))
def v213 : W := (BitVec.ofNat 126 ((0x3fe00007fc01ff00 * 2^64 + 0x70381c0e070381c0) : Nat))
def v214 : W := (BitVec.ofNat 126 ((0x3fe00007fc01ff00 * 2^64 + 0x74ba5d2e974ba5d2) : Nat))
def v215 : W := (BitVec.ofNat 126 ((0x3fe00007fc01ff00 * 2^64 + 0x7a3d1e8f47a3d1e8) : Nat))
def v216 : W := (BitVec.ofNat 126 ((0x3fe00007fc01ff00 * 2^64 + 0x7ebf5fafd7ebf5fa) : Nat))
def v217 : W := (BitVec.ofNat 126 ((0x3fe00007fc01ffff * 2^64 + 0x8000000000000000) : Nat))
def v218 : W := (BitVec.ofNat 126 ((0x3fe00007fc01ffff * 2^64 + 0x80c06030180c0603) : Nat))
def v219 : W := (BitVec.ofNat 126 ((0x3fe00007fc01ffff * 2^64 + 0xa4d269349a4d2693) : Nat))
def v220 : W := (BitVec.ofNat 126 ((0x3fe00007fc01ffff * 2^64 + 0xf4ba5d2e974ba5d2) : Nat))
def v221 : W := (BitVec.ofNat 126 ((0x3fe00007fc01ffff * 2^64 + 0xf4fa7d3e9f4fa7d3) : Nat))
def v222 : W := (BitVec.ofNat 126 ((0x3fe00007fffe0000 * 2^64 + 0x0) : Nat))
def v223 : W := (BitVec.ofNat 126 ((0x3fe00007fffe0000 * 2^64 + 0x30180c06030180c) : Nat))
def v224 : W := (BitVec.ofNat 126 ((0x3fe00007fffe0000 * 2^64 + 0x2492492492492492) : Nat))
def v225 : W := (BitVec.ofNat 126 ((0x3fe00007fffe0000 * 2^64 + 0x70381c0e070381c0) : Nat))
def v226 : W := (BitVec.ofNat 126 ((0x3fe00007fffe0000 * 2^64 + 0x73399cce673399cc) : Nat))
def v227 : W := (BitVec.ofNat 126 ((0x3fe00007fffe0000 * 2^64 + 0x74ba5d2e974ba5d2) : Nat))
def v228 : W := (BitVec.ofNat 126 ((0x3fe00007fffe0000 * 2^64 + 0x77bbddeef77bbdde) : Nat))
def v229 : W := (BitVec.ofNat 126 ((0x3fe00007fffe00ff * 2^64 + 0x830180c06030180c) : Nat))
def v230 : W := (BitVec.ofNat 126 ((0x3fe00007ffffff00 * 2^64 + 0x0) : Nat))
def v231 : W := (BitVec.ofNat 126 ((0x3fe00007ffffff00 * 2^64 + 0x30180c06030180c) : Nat))
def v232 : W := (BitVec.ofNat 126 ((0x3fe00007ffffff00 * 2^64 + 0x4b2592c964b2592c) : Nat))
def v233 : W := (BitVec.ofNat 126 ((0x3fe00007ffffff00 * 2^64 + 0x7a3d1e8f47a3d1e8) : Nat))
def v234 : W := (BitVec.ofNat 126 ((0x3fe00007ffffff00 * 2^64 + 0x7b3d9ecf67b3d9ec) : Nat))
def v235 : W := (BitVec.ofNat 126 ((0x3fe00ff800000000 * 2^64 + 0x0) : Nat))
def v236 : W := (BitVec.ofNat 126 ((0x3fe00ff800000000 * 2^64 + 0x140a05028140a05) : Nat))
def v237 : W := (BitVec.ofNat 126 ((0x3fe00ff800000000 * 2^64 + 0x1c0e070381c0e07) : Nat))
def v238 : W := (BitVec.ofNat 126 ((0x3fe00ff800000000 * 2^64 + 0x341a0d068341a0d) : Nat))
def v239 : W := (BitVec.ofNat 126 ((0x3fe00ff800000000 * 2^64 + 0x70381c0e070381c0) : Nat))
def v240 : W := (BitVec.ofNat 126 ((0x3fe00ff800000000 * 2^64 + 0x7178bc5e2f178bc5) : Nat))
def v241 : W := (BitVec.ofNat 126 ((0x3fe00ff8000000ff * 2^64 + 0x8140a05028140a05) : Nat))
def v242 : W := (BitVec.ofNat 126 ((0x3fe00ff80001ff00 * 2^64 + 0x0) : Nat))
def v243 : W := (BitVec.ofNat 126 ((0x3fe00ff80001ff00 * 2^64 + 0x140a05028140a05) : Nat))
def v244 : W := (BitVec.ofNat 126 ((0x3fe00ff80001ff00 * 2^64 + 0x4a25128944a25128) : Nat))
def v245 : W := (BitVec.ofNat 126 ((0x3fe00ff80001ff00 * 2^64 + 0x4b65b2d96cb65b2d) : Nat))
def v246 : W := (BitVec.ofNat 126 ((0x3fe00ff80001ff00 * 2^64 + 0x70381c0e070381c0) : Nat))
def v247 : W := (BitVec.ofNat 126 ((0x3fe00ff80001ff00 * 2^64 + 0x7a3d1e8f47a3d1e8) : Nat))
def v248 : W := (BitVec.ofNat 126 ((0x3fe00ff80001ff00 * 2^64 + 0x7b7dbedf6fb7dbed) : Nat))
def v249 : W := (BitVec.ofNat 126 ((0x3fe00ff80001ffff * 2^64 + 0x8000000000000000) : Nat))
def v250 : W := (BitVec.ofNat 126 ((0x3fe00ff80001ffff * 2^64 + 0x80c06030180c0603) : Nat))
def v251 : W := (BitVec.ofNat 126 ((0x3fe00ff80001ffff * 2^64 + 0x8140a05028140a05) : Nat))
def v252 : W := (BitVec.ofNat 126 ((0x3fe00ff80001ffff * 2^64 + 0x81c0e070381c0e07) : Nat))
def v253 : W := (BitVec.ofNat 126 ((0x3fe00ff80001ffff * 2^64 + 0xcbe5f2f97cbe5f2f) : Nat))
def v254 : W := (BitVec.ofNat 126 ((0x3fe00ff80001ffff * 2^64 + 0xf1f8fc7e3f1f8fc7) : Nat))
def v255 : W := (BitVec.ofNat 126 ((0x3fe00ff80001ffff * 2^64 + 0xfbfdfeff7fbfdfef) : Nat))
def v256 : W := (BitVec.ofNat 126 ((0x3fe00ff803fe0000 * 2^64 + 0x140a05028140a05) : Nat))
def v257 : W := (BitVec.ofNat 126 ((0x3fe00ff803ffffff * 2^64 + 0x81c0e070381c0e07) : Nat))
def v258 : W := (BitVec.ofNat 126 ((0x3fe00ffffc000000 * 2^64 + 0x0) : Nat))
def v259 : W := (BitVec.ofNat 126 ((0x3fe00ffffc000000 * 2^64 + 0x140a05028140a05) : Nat))
def v260 : W := (BitVec.ofNat 126 ((0x3fe00ffffc000000 * 2^64 + 0x2492492492492492) : Nat))
def v261 : W := (BitVec.ofNat 126 ((0x3fe00ffffc000000 * 2^64 + 0x25d2e974ba5d2e97) : Nat))
def v262 : W := (BitVec.ofNat 126 ((0x3fe00ffffc000000 * 2^64 + 0x70381c0e070381c0) : Nat))
def v263 : W := (BitVec.ofNat 126 ((0x3fe00ffffc000000 * 2^64 + 0x74ba5d2e974ba5d2) : Nat))
def v264 : W := (BitVec.ofNat 126 ((0x3fe00ffffc000000 * 2^64 + 0x75fafd7ebf5fafd7) : Nat))
def v265 : W := (BitVec.ofNat 126 ((0x3fe00ffffc01ff00 * 2^64 + 0x140a05028140a05) : Nat))
def v266 : W := (BitVec.ofNat 126 ((0x3fe00ffffc01ffff * 2^64 + 0x81c0e070381c0e07) : Nat))
def v267 : W := (BitVec.ofNat 126 ((0x3fe00ffffc01ffff * 2^64 + 0xa4d269349a4d2693) : Nat))
def v268 : W := (BitVec.ofNat 126 ((0x3fe00ffffc01ffff * 2^64 + 0xa5d2e974ba5d2e97) : Nat))
def v269 : W := (BitVec.ofNat 126 ((0x3fe00ffffffe0000 * 2^64 + 0x0) : Nat))
def v270 : W := (BitVec.ofNat 126 ((0x3fe00ffffffe0000 * 2^64 + 0x140a05028140a05) : Nat))
def v271 : W := (BitVec.ofNat 126 ((0x3fe00ffffffe0000 * 2^64 + 0x30180c06030180c) : Nat))
def v272 : W := (BitVec.ofNat 126 ((0x3fe00ffffffe0000 * 2^64 + 0x341a0d068341a0d) : Nat))
def v273 : W := (BitVec.ofNat 126 ((0x3fe00ffffffe0000 * 2^64 + 0x27d3e9f4fa7d3e9f) : Nat))
def v274 : W := (BitVec.ofNat 126 ((0x3fe00ffffffe0000 * 2^64 + 0x7379bcde6f379bcd) : Nat))
def v275 : W := (BitVec.ofNat 126 ((0x3fe00ffffffe0000 * 2^64 + 0x77fbfdfeff7fbfdf) : Nat))
def v276 : W := (BitVec.ofNat 126 ((0x3fe00ffffffe00ff * 2^64 + 0x8341a0d068341a0d) : Nat))
def v277 : W := (BitVec.ofNat 126 ((0x3fe00fffffffff00 * 2^64 + 0x341a0d068341a0d) : Nat))
def v278 : W := (BitVec.ofNat 126 ((0x3fe00fffffffff00 * 2^64 + 0x4b2592c964b2592c) : Nat))
def v279 : W := (BitVec.ofNat 126 ((0x3fe00fffffffff00 * 2^64 + 0x4b65b2d96cb65b2d) : Nat))
def v280 : W := (BitVec.ofNat 126 ((0x3fe00fffffffffff * 2^64 + 0x81c0e070381c0e07) : Nat))
def v281 : W := (BitVec.ofNat 126 ((0x3fe00fffffffffff * 2^64 + 0x8341a0d068341a0d) : Nat))
def v282 : W := (BitVec.ofNat 126 ((0x3fe00fffffffffff * 2^64 + 0x83c1e0f0783c1e0f) : Nat))
def v283 : W := (BitVec.ofNat 126 ((0x3ffff00000000000 * 2^64 + 0x70381c0e070381c0) : Nat))
def v284 : W := (BitVec.ofNat 126 ((0x3ffff0000001ff00 * 2^64 + 0x7a3d1e8f47a3d1e8) : Nat))
def v285 : W := (BitVec.ofNat 126 ((0x3ffff00003fe00ff * 2^64 + 0x9008040201008040) : Nat))
def v286 : W := (BitVec.ofNat 126 ((0x3ffff00003fe00ff * 2^64 + 0xb0180c06030180c0) : Nat))
def v287 : W := (BitVec.ofNat 126 ((0x3ffff00003fe00ff * 2^64 + 0xd028140a05028140) : Nat))
def v288 : W := (BitVec.ofNat 126 ((0x3ffff00003fe00ff * 2^64 + 0xf0381c0e070381c0) : Nat))
def v289 : W := (BitVec.ofNat 126 ((0x3ffff00003ffffff * 2^64 + 0x9008040201008040) : Nat))
def v290 : W := (BitVec.ofNat 126 ((0x3ffff00003ffffff * 2^64 + 0xb0180c06030180c0) : Nat))
def v291 : W := (BitVec.ofNat 126 ((0x3ffff00003ffffff * 2^64 + 0xda2d168b45a2d168) : Nat))
def v292 : W := (BitVec.ofNat 126 ((0x3ffff00003ffffff * 2^64 + 0xf0381c0e070381c0) : Nat))
def v293 : W := (BitVec.ofNat 126 ((0x3ffff00003ffffff * 2^64 + 0xf0f87c3e1f0f87c3) : Nat))
def v294 : W := (BitVec.ofNat 126 ((0x3ffff00003ffffff * 2^64 + 0xfa3d1e8f47a3d1e8) : Nat))
def v295 : W := (BitVec.ofNat 126 ((0x3ffff007fc000000 * 2^64 + 0x74ba5d2e974ba5d2) : Nat))
def v296 : W := (BitVec.ofNat 126 ((0x3ffff007fffe00ff * 2^64 + 0x9008040201008040) : Nat))
def v297 : W := (BitVec.ofNat 126 ((0x3ffff007fffe00ff * 2^64 + 0xb49a4d269349a4d2) : Nat))
def v298 : W := (BitVec.ofNat 126 ((0x3ffff007fffe00ff * 2^64 + 0xd028140a05028140) : Nat))
def v299 : W := (BitVec.ofNat 126 ((0x3ffff007fffe00ff * 2^64 + 0xf0381c0e070381c0) : Nat))
def v300 : W := (BitVec.ofNat 126 ((0x3ffff007fffe00ff * 2^64 + 0xf3399cce673399cc) : Nat))
def v301 : W := (BitVec.ofNat 126 ((0x3ffff007fffe00ff * 2^64 + 0xf4ba5d2e974ba5d2) : Nat))
def v302 : W := (BitVec.ofNat 126 ((0x3ffff007ffffffff * 2^64 + 0x9008040201008040) : Nat))
def v303 : W := (BitVec.ofNat 126 ((0x3ffff007ffffffff * 2^64 + 0xb49a4d269349a4d2) : Nat))
def v304 : W := (BitVec.ofNat 126 ((0x3ffff007ffffffff * 2^64 + 0xda2d168b45a2d168) : Nat))
def v305 : W := (BitVec.ofNat 126 ((0x3ffff007ffffffff * 2^64 + 0xf0381c0e070381c0) : Nat))
def v306 : W := (BitVec.ofNat 126 ((0x3ffff007ffffffff * 2^64 + 0xf4ba5d2e974ba5d2) : Nat))
def v307 : W := (BitVec.ofNat 126 ((0x3ffff007ffffffff * 2^64 + 0xf4fa7d3e9f4fa7d3) : Nat))
def v308 : W := (BitVec.ofNat 126 ((0x3ffff007ffffffff * 2^64 + 0xfa3d1e8f47a3d1e8) : Nat))
def v309 : W := (BitVec.ofNat 126 ((0x3ffff007ffffffff * 2^64 + 0xfb3d9ecf67b3d9ec) : Nat))
def v310 : W := (BitVec.ofNat 126 ((0x3ffffff800000000 * 2^64 + 0x0) : Nat))
def v311 : W := (BitVec.ofNat 126 ((0x3ffffff800000000 * 2^64 + 0x140a05028140a05) : Nat))
def v312 : W := (BitVec.ofNat 126 ((0x3ffffff800000000 * 2^64 + 0xc06030180c06030) : Nat))
def v313 : W := (BitVec.ofNat 126 ((0x3ffffff800000000 * 2^64 + 0xd46a351a8d46a35) : Nat))
def v314 : W := (BitVec.ofNat 126 ((0x3ffffff800000000 * 2^64 + 0x2c160b0582c160b0) : Nat))
def v315 : W := (BitVec.ofNat 126 ((0x3ffffff800000000 * 2^64 + 0x4c26130984c26130) : Nat))
def v316 : W := (BitVec.ofNat 126 ((0x3ffffff800000000 * 2^64 + 0x7c3e1f0f87c3e1f0) : Nat))
def v317 : W := (BitVec.ofNat 126 ((0x3ffffff8000000ff * 2^64 + 0x8c06030180c06030) : Nat))
def v318 : W := (BitVec.ofNat 126 ((0x3ffffff80001ff00 * 2^64 + 0xc06030180c06030) : Nat))
def v319 : W := (BitVec.ofNat 126 ((0x3ffffff80001ff00 * 2^64 + 0xe070381c0e07038) : Nat))
def v320 : W := (BitVec.ofNat 126 ((0x3ffffff80001ff00 * 2^64 + 0x2c160b0582c160b0) : Nat))
def v321 : W := (BitVec.ofNat 126 ((0x3ffffff80001ff00 * 2^64 + 0x4e271389c4e27138) : Nat))
def v322 : W := (BitVec.ofNat 126 ((0x3ffffff80001ff00 * 2^64 + 0x4f67b3d9ecf67b3d) : Nat))
def v323 : W := (BitVec.ofNat 126 ((0x3ffffff80001ff00 * 2^64 + 0x6e371b8dc6e371b8) : Nat))
def v324 : W := (BitVec.ofNat 126 ((0x3ffffff80001ff00 * 2^64 + 0x7c3e1f0f87c3e1f0) : Nat))
def v325 : W := (BitVec.ofNat 126 ((0x3ffffff80001ff00 * 2^64 + 0x7e3f1f8fc7e3f1f8) : Nat))
def v326 : W := (BitVec.ofNat 126 ((0x3ffffff80001ffff * 2^64 + 0x81c0e070381c0e07) : Nat))
def v327 : W := (BitVec.ofNat 126 ((0x3ffffff80001ffff * 2^64 + 0x8c06030180c06030) : Nat))
def v328 : W := (BitVec.ofNat 126 ((0x3ffffff80001ffff * 2^64 + 0x8dc6e371b8dc6e37) : Nat))
def v329 : W := (BitVec.ofNat 126 ((0x3ffffff80001ffff * 2^64 + 0xce271389c4e27138) : Nat))
def v330 : W := (BitVec.ofNat 126 ((0x3ffffff80001ffff * 2^64 + 0xcfe7f3f9fcfe7f3f) : Nat))
def v331 : W := (BitVec.ofNat 126 ((0x3ffffff803fe0000 * 2^64 + 0xc06030180c06030) : Nat))
def v332 : W := (BitVec.ofNat 126 ((0x3ffffff803fe00ff * 2^64 + 0x9008040201008040) : Nat))
def v333 : W := (BitVec.ofNat 126 ((0x3ffffff803fe00ff * 2^64 + 0x9148a45229148a45) : Nat))
def v334 : W := (BitVec.ofNat 126 ((0x3ffffff803fe00ff * 2^64 + 0xf0381c0e070381c0) : Nat))
def v335 : W := (BitVec.ofNat 126 ((0x3ffffff803fe00ff * 2^64 + 0xf178bc5e2f178bc5) : Nat))
def v336 : W := (BitVec.ofNat 126 ((0x3ffffff803fe00ff * 2^64 + 0xfc3e1f0f87c3e1f0) : Nat))
def v337 : W := (BitVec.ofNat 126 ((0x3ffffff803ffffff * 2^64 + 0x9008040201008040) : Nat))
def v338 : W := (BitVec.ofNat 126 ((0x3ffffff803ffffff * 2^64 + 0x91c8e472391c8e47) : Nat))
def v339 : W := (BitVec.ofNat 126 ((0x3ffffff803ffffff * 2^64 + 0xf0381c0e070381c0) : Nat))
def v340 : W := (BitVec.ofNat 126 ((0x3ffffff803ffffff * 2^64 + 0xf1f8fc7e3f1f8fc7) : Nat))
def v341 : W := (BitVec.ofNat 126 ((0x3ffffff803ffffff * 2^64 + 0xfe3f1f8fc7e3f1f8) : Nat))
def v342 : W := (BitVec.ofNat 126 ((0x3ffffffffc000000 * 2^64 + 0xc06030180c06030) : Nat))
def v343 : W := (BitVec.ofNat 126 ((0x3ffffffffc000000 * 2^64 + 0xc86432190c86432) : Nat))
def v344 : W := (BitVec.ofNat 126 ((0x3ffffffffc000000 * 2^64 + 0x2c964b2592c964b2) : Nat))
def v345 : W := (BitVec.ofNat 126 ((0x3ffffffffc000000 * 2^64 + 0x2dd6eb75badd6eb7) : Nat))
def v346 : W := (BitVec.ofNat 126 ((0x3ffffffffc000000 * 2^64 + 0x4c26130984c26130) : Nat))
def v347 : W := (BitVec.ofNat 126 ((0x3ffffffffc000000 * 2^64 + 0x6cb65b2d96cb65b2) : Nat))
def v348 : W := (BitVec.ofNat 126 ((0x3ffffffffc000000 * 2^64 + 0x7c3e1f0f87c3e1f0) : Nat))
def v349 : W := (BitVec.ofNat 126 ((0x3ffffffffc000000 * 2^64 + 0x7cbe5f2f97cbe5f2) : Nat))
def v350 : W := (BitVec.ofNat 126 ((0x3ffffffffc01ff00 * 2^64 + 0xc06030180c06030) : Nat))
def v351 : W := (BitVec.ofNat 126 ((0x3ffffffffc01ff00 * 2^64 + 0x2c964b2592c964b2) : Nat))
def v352 : W := (BitVec.ofNat 126 ((0x3ffffffffc01ff00 * 2^64 + 0x4e271389c4e27138) : Nat))
def v353 : W := (BitVec.ofNat 126 ((0x3ffffffffc01ff00 * 2^64 + 0x7cbe5f2f97cbe5f2) : Nat))
def v354 : W := (BitVec.ofNat 126 ((0x3ffffffffc01ff00 * 2^64 + 0x7e3f1f8fc7e3f1f8) : Nat))
def v355 : W := (BitVec.ofNat 126 ((0x3ffffffffc01ff00 * 2^64 + 0x7ebf5fafd7ebf5fa) : Nat))
def v356 : W := (BitVec.ofNat 126 ((0x3ffffffffffe0000 * 2^64 + 0x341a0d068341a0d) : Nat))
def v357 : W := (BitVec.ofNat 126 ((0x3ffffffffffe0000 * 2^64 + 0xc06030180c06030) : Nat))
def v358 : W := (BitVec.ofNat 126 ((0x3ffffffffffe0000 * 2^64 + 0xf47a3d1e8f47a3d) : Nat))
def v359 : W := (BitVec.ofNat 126 ((0x3ffffffffffe0000 * 2^64 + 0x2c964b2592c964b2) : Nat))
def v360 : W := (BitVec.ofNat 126 ((0x3ffffffffffe0000 * 2^64 + 0x2fd7ebf5fafd7ebf) : Nat))
def v361 : W := (BitVec.ofNat 126 ((0x3ffffffffffe00ff * 2^64 + 0x9008040201008040) : Nat))
def v362 : W := (BitVec.ofNat 126 ((0x3ffffffffffe00ff * 2^64 + 0x9349a4d269349a4d) : Nat))
def v363 : W := (BitVec.ofNat 126 ((0x3ffffffffffe00ff * 2^64 + 0xf0381c0e070381c0) : Nat))
def v364 : W := (BitVec.ofNat 126 ((0x3ffffffffffe00ff * 2^64 + 0xf379bcde6f379bcd) : Nat))
def v365 : W := (BitVec.ofNat 126 ((0x3ffffffffffe00ff * 2^64 + 0xfcbe5f2f97cbe5f2) : Nat))
set_option maxRecDepth 4000 in
def dic : Array W := #[v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,v25,v26,v27,v28,v29,v30,v31,v32,v33,v34,v35,v36,v37,v38,v39,v40,v41,v42,v43,v44,v45,v46,v47,v48,v49,v50,v51,v52,v53,v54,v55,v56,v57,v58,v59,v60,v61,v62,v63,v64,v65,v66,v67,v68,v69,v70,v71,v72,v73,v74,v75,v76,v77,v78,v79,v80,v81,v82,v83,v84,v85,v86,v87,v88,v89,v90,v91,v92,v93,v94,v95,v96,v97,v98,v99,v100,v101,v102,v103,v104,v105,v106,v107,v108,v109,v110,v111,v112,v113,v114,v115,v116,v117,v118,v119,v120,v121,v122,v123,v124,v125,v126,v127,v128,v129,v130,v131,v132,v133,v134,v135,v136,v137,v138,v139,v140,v141,v142,v143,v144,v145,v146,v147,v148,v149,v150,v151,v152,v153,v154,v155,v156,v157,v158,v159,v160,v161,v162,v163,v164,v165,v166,v167,v168,v169,v170,v171,v172,v173,v174,v175,v176,v177,v178,v179,v180,v181,v182,v183,v184,v185,v186,v187,v188,v189,v190,v191,v192,v193,v194,v195,v196,v197,v198,v199,v200,v201,v202,v203,v204,v205,v206,v207,v208,v209,v210,v211,v212,v213,v214,v215,v216,v217,v218,v219,v220,v221,v222,v223,v224,v225,v226,v227,v228,v229,v230,v231,v232,v233,v234,v235,v236,v237,v238,v239,v240,v241,v242,v243,v244,v245,v246,v247,v248,v249,v250,v251,v252,v253,v254,v255,v256,v257,v258,v259,v260,v261,v262,v263,v264,v265,v266,v267,v268,v269,v270,v271,v272,v273,v274,v275,v276,v277,v278,v279,v280,v281,v282,v283,v284,v285,v286,v287,v288,v289,v290,v291,v292,v293,v294,v295,v296,v297,v298,v299,v300,v301,v302,v303,v304,v305,v306,v307,v308,v309,v310,v311,v312,v313,v314,v315,v316,v317,v318,v319,v320,v321,v322,v323,v324,v325,v326,v327,v328,v329,v330,v331,v332,v333,v334,v335,v336,v337,v338,v339,v340,v341,v342,v343,v344,v345,v346,v347,v348,v349,v350,v351,v352,v353,v354,v355,v356,v357,v358,v359,v360,v361,v362,v363,v364,v365]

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
def t2g0 : BankTree := (lf 10 [0x1a180c15e4685d30,0xc8c13e4686730559,0xa1e4c131124b91a1,0x51a228c12b124a11,0x4811a244c1241248])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t2g0 : t2g0.rows.all (refuses 1 t1_0) = true := by decide +kernel
def t2_0 : BankTree := t2g0
theorem safe2 : Safe 2 t2_0 := certify 1 t1_0 t2_0 safe1 vfy_t2g0
def t3g0 : BankTree := (br [v54,v114,v252,v302] (lf 61 [0x72315591a1740d40,0x688a314ac4d28468,0xd695981704501204,0x72315a568225ac4,0x224acfc25cc52b46,0x5910174164048118,0x34a1101c8c558135,0xe3148110228c52b1,0x1f45d05d011d4408,0x5e4408902278890d,0xc5581355910180c5,0xe44072313ac9e19c,0xd2844079314c44d2,0x8c5694407d314ac4,0x214408e314911022,0x74204048110244c5,0xd2146872314f91a1,0x1012046879314904,0x2254c4d515203609,0xc52446472315454a,0x4811922491101fc,0x82e404811a1c82a4,0x9e1742f40481101c,0x481191c832403ac,0x138224d85d108334,0x1ac5d31531392253,0x3540531161c8c4eb,0xc8c541134f8fc174,0xc1e4c52413484fc1,0x9011d3f07d31480f,0xf225888f92385d0d,0xac96180c55e3f088,0x5044d3e3f067313]) (lf 61 [0x31134b8fc1c83640,0xf07d314acfc1e4c5,0x413484fc228c5283,0x9131544fc238c52,0x203f0720f501203f,0x500eb2585d0f901,0x45d1090120460721,0x405310b1c8c4eb19,0xc84740480ec1c844,0x52b3b079314c4ec1,0x3b09131490ec228c,0x891a348721750120,0x708910364891a354,0x83a488fc39889193,0x8c31e4c51642c891,0x3787d31468cb2246,0xce1fcc51838488fc,0xc8891a2a88a31464,0xa22440b7238c51a2,0x4c51a28c9131464b,0x182d49731464a325,0xc86040460a3274c5,0xe22468cb22468c31,0xc5103387f31464c,0x1a28c8a315751020,0x8c9531464a3238c5,0x74057510258c5102,0x468b222468aa1c86,0x1a28c7931460b522,0xd49731460a31f4c5,0xd31514fc260c4fc2,0x514fc278c4fc28c9,0x7d40468a31c86c40,0x8440fc314acfc260,0x901244408e201012,0x121440fc23]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t3g0 : t3g0.rows.all (refuses 2 t2_0) = true := by decide +kernel
def t3_0 : BankTree := t3g0
theorem safe3 : Safe 3 t3_0 := certify 2 t2_0 t3_0 safe2 vfy_t3g0
def t4g0 : BankTree := (br [v17,v54,v138,v266,v288] (br [v17,v23,v114,v282,v299] (lf 56 [0x51564405d05c0d50,0xac51284407232560,0x238c9204408a324,0x4811a1c820414751,0x7732481141c82441,0x3f0720d50520440,0x8c8eb2585d0d9052,0x203f08a324acfc1c,0x28c92b3b07211d05,0x8c31c85d41480ec2,0x450ce23468cb2346,0x10200c9103387732,0x38c91a28c8a32575,0x91028c9032450a32,0x1c8674157510258c,0x81102388041468a3,0x9645402405c11504,0x48051325614c0d8c,0x8e2343472174c966,0x89a234089823434,0x188d681459902234,0x64408d5843c8d664,0x456851581455c515,0x688d6714594515b1,0x819cc9645748d564,0x472324e110233ac9,0x4408d2b4388d2043,0x5a4512b144a85128,0x1284688d6b14]) (lf 57 [0xc92b4687205c1150,0x4408932590ce214,0x1201447510228c92,0x8b324811a234ac5,0x235310f238c92044,0x144a0511f1447510,0x3259120235a4514c,0x8d204388d2b3b097,0x2598a326cc920440,0x1564808d58475103,0x8204155928235945,0x203f08332481011c,0x70c9505183609105,0x5503f06632541101,0x1c8c8eb2605d0bd0,0x5204408a324ad10,0xc4e08d36174360cd,0xc66174c94c4e48d4,0x55910234e10f233a,0x235310f1c8c95814,0x51d4408e324a110,0xc1c8c9383f05d0d5,0x8234ac512014474f,0x905203f097324811,0x563f08ceb1945d0d,0xf072324e0fc19cc9,0x34ad0a234ac51283,0x11d3f08a325310b2,0x12b144805])) (br [v22,v93,v114,v272,v349] (lf 56 [0xc9204288a0d81150,0x2530fc23530fa238,0x7211505203f0973,0x41480ec25cc92b3b,0xf08a324acfc1c847,0x95d4405d17105203,0x4408e32440ce214c,0x8cfc378721750520,0x38c90f42c8d18384,0xd1828c973243cfa2,0x561102e0c8fc3848,0x1036cc956440da32,0x605156440fc32561,0x732460a31c867415,0x4f0fc260c8fc28c9,0xda324acfc2607241,0x2480fc378c928440,0xa234ac5128440fc3,0x481103f08a414ad1,0x102e08e414811a23,0x59411d440fc32475,0x42441481101c8200,0x1d44072324e11017,0x204648d241448051,0xc83241481101fcc9,0xec1c83541481101,0x233ac8e174364148,0xc92b3b07232560ec,0xd3b08e32480ec228,0xc8d1030c72175051,0x3388d1032c8d1031,0x23440dc234645110,0x4b510]) (lf 57 [0xc95d440721741650,0x28c8a32440ce1fc,0xa3234409f238c91,0x88d102e88d191444,0x4f051204408d1033,0x41440a3254c95d14,0x8c8e32440ce1c860,0x92d4407218d05102,0x1c8674148110238c,0x81101c86a41440a3,0xe324811023872414,0x4b520440c920440c,0x5d08017504b52623,0x2491101c8c8eb278,0x4360910520440793,0x234d85d108c94c50,0x5d32531392353138,0x80c93e4408ceb1ac,0x12144072324e1101,0x1162349115234905,0x480511d440793253,0x1f4c9204548d2414,0x7f3253110235310f,0x440720a90520440,0x48d24440720ad052,0x41481101e4c92045,0x408a324ad101c82c,0xceb1f45d0d505204,0x490ec1c8c9413b08,0xec1f4c9203b07932,0x34087d1743641474,0xeb23860323c88e2])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t4g0 : t4g0.rows.all (refuses 3 t3_0) = true := by decide +kernel
def t4g1 : BankTree := (br [v23,v98,v114,v206,v272] (br [v23,v93,v125,v258,v272] (lf 56 [0xc9583b0600d81750,0xb1f467325614d18c,0x5411a8c9413b08ce,0x1e4c9313b0723253,0x8d283b07d324acec,0x2490ec228c94c410,0x94c3d08d213b08e3,0x1c83d41480ec244c,0xac8e1743e41480ec,0xb3b07232560ec233,0x8e32480ec228c92,0x2043872105051d3b,0xc88ceb1905d10905,0x64408d022388d021,0xceb1c86732560515,0x535381a8c9383b08,0x4c4108d283b07232,0x8a324ac51284408d,0x147510238c920440,0x8e32575101745b4,0x5644063175052044,0x8d10348723256051,0xa48d153588d10354,0x31e4c9164108d0e3,0xcb23440c723440c,0x88d1514440ce2344,0x574512d4408d1035,0x32440ce1f0c96114,0x8cec3788d0e3387d,0x10e384]) (lf 57 [0x8d104087d1741750,0x410623440510f410,0x34b50e2344107234,0x81455910235750f2,0x25b4515d14570515,0xb2228c9103387f3,0x2c88d102a88e3244,0x23440b4234545110,0x1023440ba23438b5,0x40a3244c94414491,0x2c88d1528c92324,0x11024cc9444408d1,0x274c90e2d4973257,0xc95d4409e32438a3,0x6440b532561102bc,0x956440d432560515,0x581562356141440c,0xc723440c31c86041,0x40ce23440cb23440,0x408d103588d15144,0xe4c95d144c8512d4,0x91028c8a32440ce1,0x440a3234409f238c,0x3388d102c88d1514,0x1449051204408d10,0x1028c9232574513c,0x1])) (br [v23,v125,v142,v272,v285] (lf 56 [0xc910338721881750,0x1a86341440a3238,0x8d2d43872324e11,0x4512b144a4512844,0x238c9204408a324b,0x7219d052d1447510,0xe4c90e2d48d102c8,0xd0e28c7d32440a31,0x3b0b525cc93c4408,0xa3274c9453b09832,0x14513c3b09e323b0,0x9323b0b525c68415,0x438721a904ec2d49,0x101e4c9244408d26,0xb105204387d32481,0x721b5051028c721,0x2b440721bd052444,0x38c92d440721c105,0x1101f47241481102,0x49110238c92b144a,0x324ac5128440b532,0xa110350c924440ce,0x35cc924440d6324,0xc92d4990e324ad1,0x144b524234a52344,0x234b4512b4988d32,0x2d234d12b234c128,0x24811023879414d5,0x110338c920440923,0x1f5052d481103248,0x8110228c91033884,0x4]) (lf 57 [0xc91d4408e1f41750,0x28c9b324acec260,0xec3248110270c91,0x415352d440c92844,0x4c8a414811023888,0x920440b532481102,0x2788e4149920440c,0xc91d440af3248110,0x34751032475102d4,0x860071414d4988d2,0x1028c8e32440ce1c,0x3b0b52386807d41,0x4513e3f05d0d8205,0x49051213f0723250,0xfc1f4c9203f07932,0x2490ec1c84741474,0x87217505203b0793,0x2d48d1a2c88d1a2a,0x7d32468a31e4c901,0x23f0b520cc90128c,0x4fc260c8fc28c863,0x18105453f09e3251,0xf0981f5051a28c72,0x1201383609141203,0x1f48cf91c85d3252,0xf22088cf22008cf9,0xf62352851483c88c,0xf8fc23504fa23520,0x514114500513f144,0x1a2352451471450c,0x603251945234f9,0x1383f08ceb2])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t4g1 : t4g1.rows.all (refuses 3 t3_0) = true := by decide +kernel
def t4g2 : BankTree := (br [v51,v54,v114,v252,v289] (br [v36,v93,v252,v272,v321] (lf 56 [0x8d203e4720d82450,0x8851213f08d243ec,0x8d53145445124144,0xf078324905121468,0x14474fc1e4c9203,0xa324811a23490512,0x530fa1f4c9203f07,0x484511e14474fc23,0x5192023544514c14,0x203ec8d243b07f32,0x18b5214c9203f08d,0xd3f0c94828c87325,0xd47144f920235051,0x2005d0f9053e4848,0x7932490fc1c8c8eb,0xb1745c10905203f0,0x8fc234e0fa174c8e,0x530fa1c8c941144f,0x1d3f07d32484fc23,0xfcc9243b07211905,0x1101c84741480ec1,0x1750520440793249,0x40b71c8c9453f066,0x2458fa23464ba234,0x4a31fcc90f3e87d3,0x3f0df32440ba2346,0xe8324f8fc39cc941,0x4f9103f0c9413f0]) (lf 57 [0x541440fc1742450,0x31fcc91928c72181,0x9053c4408032440a,0xb5214c9203f07d19,0x24911020072413f0,0x4fc39cc920440b73,0x4905121440fc3248,0xfc1e505244691032,0x14811a440c920440,0xfc32474fc37c7d4,0xfc1c8360a9411d44,0x1480ec1c84741480,0x82b50468a31c85d4,0xfc1e4c9243f0720d,0x480fc1c83e41480,0x90520440720bc2c5,0x204288d2b3f0720d,0xd82e50480fc228c9,0xc7217505203b0720,0x7d174360bd411028,0xb07232504ec233ac,0xd32480ec1e4c9243,0x3b0720f9051d3b07,0x8ceb1c85d1090520,0x3474ec1c8c9383b0,0x4ec2605d41481102,0x514513c3b09e3251,0x3250480ec2607d41,0x211905203ec720d8,0x28c7217505203b07,0x51028c721810519,0x60cd41204407218d,0x1c85d323ac5d16c3,0x3e3f08cf21f48cf2,0x8ceb1c8603250451,0x25353818cc9383b0,0x14c3d08d213b0723])) (br [v53,v93,v114,v178,v252] (lf 56 [0x51213f0720d83350,0xf4c9203f07932490,0xc721743e41474fc1,0x3b072324e0ec233a,0x5a10905203f08d1d,0x327c71174c8eb174,0x233ac7d233ac722,0xc96233ac8e233ac8,0x3ac9e233ac98233a,0x3b08d39144e0eb23,0x504513b144e85138,0x3c08d393bc8d5814,0x384408d383f08d38,0xc94d4e08d3c4dc8d,0x3530eb2327c841c8,0xd3f08d4c14474ec2,0x9204688d1d4408d1,0x28c8432474ec1f4c,0xec32474ec238c939,0x3b0721190538474,0x8c93c3b06b175052,0x383b0e832458eb1c,0x40ce1c8604150451,0x218d051028c8e324,0x48110238c92d4407,0x7041440a31c86c41,0xc3a07241481101c8,0x3f0721043550474e,0x8cfc2a8721750520,0xfc2bc]) (lf 57 [0x8cfc2c8721743550,0xf0e92346050fc2d4,0xe4c94514498fc233,0xcfc27c7d323f0a31,0xb52346050fc28c8,0x480fc233f0e1233f,0x2d49732514513c14,0x60413f0a3274c8fc,0xc1c863413f0a31c8,0x3f0b51c86741480f,0x721a904fc28c7d32,0x1480fc1f4c9263f0,0xb532480fc1f4724,0x23499203f0c9203f,0xf06417436504b526,0x1144f8fc1a8c9453,0xd5233f0d21c8c94,0x3ecdc23428d7233f,0xfc32c793242cf423,0xf0cb233f0c31f4c8,0x388cfc3348d0a143,0xb3f08cfc3848cfb3,0x8fb3387f32570512,0x3f0af233f0aa228c,0x143f0b5233f0b223,0x263f08cfc35c8d0a,0xb5234c9621451451,0xdc8cfb2d48e323f0,0xec2])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t4g2 : t4g2.rows.all (refuses 3 t3_0) = true := by decide +kernel
def t4g3 : BankTree := (br [v54,v135,v142,v163,v252] (br [v54,v103,v125,v163,v252] (lf 56 [0x8cfb2e88e1743650,0xf050fa3d08cfc3c8,0x33f0f7233f0f6233,0xc23498fb23514fa2,0x5145105141144f8f,0x8fc28c9132554514,0x28c9332510fc248c,0x5c3f08cfc32c8d0a,0xf096323eca3254c9,0x7323f0b525cc9453,0x4f8fc338c9413f0c,0x324f8fc34cc94114,0x5585048d5f4f8fc,0xb3388cfc32c72181,0x80323b0ce1fcc8f,0x323f0a3228c95d3b,0xc93c3f08cfb28c8e,0xc3b096323b0a3254,0xce1fc6141574513,0x18d04ec33881323b,0xb4fb1c8c9383f06a,0x3f08a324acfc234,0x46441480fb238c92,0xaa1c86741480fc1f,0xf0b2233f0af233f0,0x5c8d0a143f0b5233,0x44d051263f08cfc3,0xd323f0a31e4c9451,0xfc27c7]) (lf 57 [0x50fc28c7d19c3650,0xf0cb233f0b523428,0xf0512b14480fc233,0x23f0b5228c945144,0x4721a504fc28c933,0x413f0a31f4c8fc2d,0x84fc23498fb1c86a,0xc926144905123144,0xd3f07d32480fc1e4,0xa31c86c41498511,0x41490fc1c86d413f,0xf07d32498fc1c86e,0x52b3f0721bd05203,0x238c92b3f07d1c90,0xfc2d4c92414484fc,0x9051213f0ce324ac,0xc358c9213f0d3324,0xcc92b3f0d732490f,0x2f484fc324b5263e,0x512d4908d2948c8d,0x512d144ad26234c8,0x3879414d12b234cc,0x9203f09232480fc2,0x480fc32480fc338c,0xc9203f08a1f5052d,0x3f09632474fc238,0xc732480fc270c92,0x32474fc338c91d3f,0x54d4b48d29474fc,0xe21105243b08e201,0xfc2d48])) (br [v71,v96,v138,v163,v236] (lf 56 [0x4fc28c8e21c3650,0x322905203f08e221,0x480fc2d4c9203f09,0xec2390526480fc32,0x535263f0c9213f0,0x4c8fc2d47219c3a5,0x7d1843c503f0a31f,0x31c85d0f540ec338,0x3b0801743e503f0a,0x5d144f0ec258c95d,0x541203b08e20105,0x85d41480ec1c8451,0xa31c86741460a31c,0x480fc1c86a413f0,0x505203b072114425,0xeb1c8c93c3b06517,0x6051383b0db3242c,0xd323f0b51c867415,0x3f0721a904fc28c7,0x6c41480fc1f4c926,0xc1c86e413f0a31c8,0x474ec36c7241480f,0x40ec28c721744450,0xd323b0e91c85d115,0x3b0b525cc8ec3847,0x7219d04ec28c9d32,0x13b0a31f4c8ec2d4,0x446503b0b51c8684,0xce1fcc8ec3707217,0x54c8ec2e88e323b0,0xce1c860413b0a32,0x18504ec28c8e323b,0xc85d11d40ec33872,0xcec32c79323b0d51,0x3f0cb1f4c9103388,0xfc2d48cec2c88a32,0x8c9132440b2238c8,0xcec32c7218104ec2,0x1103388]) (lf 57 [0xc8ec28c8a1804750,0x21c86741440a3238,0xc79323f0b5233b0b,0x413f0a31f4c8ec28,0xb049503b0a31c86c,0x86c12d40ec28c721,0x721b04c503b0a31c,0xe1f45d14140ec28c,0x2d48e1745750440c,0xf0e734c7217540fc,0x836cc910368d4323,0x440fc33879413b0e,0xcb2607d414691023,0x1cc9103f0c3323f0,0xb32440fc233f0df3,0xcce3246851103f0c,0x144b5103f0c8fc37,0x5102c88e201055d,0x146851103f0b5229,0xaf32440fc2a88e4,0x2c8c9103f08d102e,0xb5324691023440fc,0x4499103f0c9102e0,0xce2007218141451,0x4408d103f0ce3244,0x51028c8e201051a,0xc28cc91028c96239,0x863504691023440f,0xfc239052d440fc1c,0x52607219d4120440,0x851103f0b5323f0b,0x323f0a32607d4146,0x40fc28cc8fc28c9e,0x3f0721a9411a144,0x481103f07d414991,0x412d499103f07250,0x481103f08e1f5])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t4g3 : t4g3.rows.all (refuses 3 t3_0) = true := by decide +kernel
def t4_0 : BankTree := (br [v36,v54,v114,v249,v288] (br [v23,v54,v96,v236,v344] t4g0 t4g1) (br [v54,v93,v142,v186,v251] t4g2 t4g3))
theorem safe4 : Safe 4 t4_0 := certify 3 t3_0 t4_0 safe3 (mergeOK (p := [v36,v54,v114,v249,v288]) (mergeOK (p := [v23,v54,v96,v236,v344]) vfy_t4g0 vfy_t4g1) (mergeOK (p := [v54,v93,v142,v186,v251]) vfy_t4g2 vfy_t4g3))
def t5g0 : BankTree := (br [v13,v54,v93,v142,v252,v316] (br [v13,v23,v114,v142,v272,v288] (lf 41 [0x81101c8240340c60,0xe33440ce1c85d424,0x1f4610d9451028c8,0xc82005c0d603b0ce,0x1101742442481101,0x480551d44072334e,0x1e4cd20454912415,0x81101c82b4248110,0x642480ec1c835424,0x560ec243ac8e1743,0xec228cd2b3b07233,0x75091d3b08e33480,0x11031c911030c721,0x45510338911032c9,0x4b51024440d62445,0x33440ce1e4cd5d15,0x409f238cd1028c8a,0xc8911515440a3244,0x440911033891102,0x3248cd5d154f0552,0x440ce1c86042440a,0x7219d091028c8e33,0x440721a9091028c,0x12]) (lf 42 [0x81102387205c0d60,0x440cd20440ce334,0x338721741c514b52,0x2051440a3238cd10,0x211d09203f0720d8,0x28c7217509203b07,0xac8017436091451a,0x3c472334e0fc243,0x415480551d3f0912,0xec1dccd20468912,0xf109203f0793348,0xf0720f909203b072,0x9204407211d09203,0x1dccd1428c721750,0x93c4408033440a3,0x3f0cd20440801c9,0x5452046910334811,0x2b51440a31c85d0a,0x60bd45203f0720d8,0xd83351480ec1c83,0xcd383b090eb1c85d,0x2480fc24474ec1c8,0xc8e33440ce1c85d4,0xa31c85d0d5451028,0xc32c7217436513f0,0xce1dcccf133890f,0x228cd5d3b080333b,0xf128c8e333f0a3])) (br [v17,v23,v32,v114,v272,v285] (lf 42 [0xf0fc2385d0d80d60,0xc258ccec28c90334,0xc7219d095d154f0e,0x203f0721a908fc28,0x38cd203f08e1c909,0x92d480fc33480fc3,0xf145203b08e2010,0x8c8e333b0ce1c85d,0xcb1c85d11d44ec2,0x28c8a33440ce243b,0x6742440a3238ccec,0x1c85d513b0a31c8,0x440fc338cd103388,0xa323880424691024,0x3440a32588e42440,0x11a44091103f0a33,0x2044072090170398,0x38cd103387217509,0x720d82451440a32,0x720901703d81203f,0x338721750920440,0x82451440a3238cd1,0x1704181203f0720d,0x2175092044072090,0x440a3238cd103387,0x81203f0720d82451,0x9204407209016045,0x238cd10338721750,0x605d0801751440a3,0x1c8cd3844090eb2,0x4810]) (lf 42 [0x75101c82005c1160,0x811a244ac5520154,0x228cd203b083334,0x481101c821424811,0x2342481101c82242,0xd0d82442481101c8,0x1382454137244d85,0x8cd4e15531392453,0xeb1985d335411016,0x5538440913843c90,0x561552c553b154e8,0x66335913c2456055,0x3481101c4cd503b0,0x52043c9120438723,0x51e1547510245305,0x81549055201547c5,0x4538554c154ac552,0x244811524481142,0x12044073335912])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g0 : t5g0.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g1 : BankTree := (br [v17,v23,v93,v114,v200,v272] (br [v17,v23,v54,v114,v252,v299] (lf 42 [0x81101dc2405c1160,0x20ccd2044079334,0x8cd6428c85334811,0x1d4408e334811022,0xe120244e11d440cd,0x44072099094b154,0x109204407209d092,0x720a50920440720a,0x440720ad0920440,0x90eb1c85d0d5092,0x15474ec1c8cd383b,0x24480fc244ac5520,0x973348110244810e,0xb1905d0d909203b0,0xeb22891021c890e,0xc962440854eb2389,0x558ec24560eb243a,0x559102456c555815,0x534915d4dc915815,0xec243ac7219ccd58,0xc8cd4d4e06a334e0,0x12b154a0ec1]) (lf 42 [0xacfc1c83605c1160,0x453104244ad03244,0xe210cd2b154a1102,0x8cd37338853327c8,0x4ac552015474ec22,0x244810324480fc24,0xcd203b08b3348110,0x5474ec24530eb238,0x44751024530551f1,0xd203b097334dd202,0x1c839425611d3b0c,0xacec1c8474248110,0xd14509203b08a334,0x481101c8cd6628c5,0x5742481101c85242,0x1745a4227c8e174,0x8cd1033885335751,0x101905d424811023,0xa8cd5d3b066334f1,0xd1033871334e1101,0x911a15440c31c8c,0x3189110314911031,0x11031c9110])) (br [v17,v23,v93,v119,v206,v272] (lf 42 [0x40c81c85d05c1160,0x4440ca24440c9244,0x330911a15440cb2,0x50e3389110334911,0x51545055101543c5,0x124440cf24590551,0xde24440d624440d,0x491103809110153b,0x440e324440550e38,0x1543d04244410224,0x1041c91104189110,0x915d43c912d43891,0x5529154a05527440,0x5815558552d154ac,0x335b4555d1557055,0x40ce1d4cd1033873,0x11033876334]) (lf 42 [0x40ce1dc5d05c1160,0x1f4cd1033879334,0xccd5d44080335751,0x1028c8933440ce20,0x40a3244409f228cd,0x38911032c911a154,0x54f0552044091103,0xc33440a322ccd5c1,0x440a3234cd1028c8,0x10280911027c8e33,0x9110288911028491,0x55101543c550e28c,0xa424590551515450,0x40a724440a624440,0x4440b224440a9244,0x324440bf24440be2,0xcb24440c724440c,0xc91101543ceb2444,0x418911040891103b,0x110])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g1 : t5g1.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g2 : BankTree := (br [v17,v23,v114,v206,v272,v285] (br [v17,v23,v96,v114,v206,v272] (lf 42 [0xf10f2385d05c1160,0x74551b440915d154,0x5550154e0552d154,0x8f335b4555d15560,0x3440a3240cd1028c,0x510250cd1028c923,0x25ccd5d440963357,0xec384911015438a3,0x8c993357510260cc,0xf3357510268cd102,0x5591028ccd584409,0x335591030ccd5815,0xce335605538440c7,0xb0df335585538440,0x815559103b0cd583,0x5392456138440cd5,0x5592456051561457,0x90968155995d2457,0x7217d09103387217,0x440a3238cd10338]) (lf 42 [0x40ce1c86005c1160,0xe185091028c8e334,0x4407218d09204408,0x644248110238cd2d,0xe2146642481101c8,0xd09203b08e333b0c,0xe28c911027c7219,0x1032c911a1544055,0x5520440911033891,0x40a3228cd3c154ac,0x325ccd1028c8e334,0x1093c3b098333b0a,0x10238cd2d440721a,0x64ccec28c9733481,0xa31c869423b0a32,0x244810e1c86a4244,0x40ce210724247510,0x238cd204408a334,0xccd2b3b098334751,0x204409c33440a326,0xcd2b154a11028ccd,0x1ccd28154811030c,0x32ccd2015475103,0x12b154811])) (br [v17,v25,v36,v114,v272,v288] (lf 42 [0x75103387205c1160,0x4480ec378cd28154,0xd20440e033481102,0x8cd2b154a1103b0c,0x2947510334b52043,0x5d154b4552b48091,0x28144b526245b455,0x2d244b52c244ac51,0x6c155a8554f15535,0x109204408e1f509,0xc8e21109204408e2,0x204408e215091028,0xb0cd20440a322909,0xe424811023481103,0x28c9b33481102608,0xa3334751027ccd10,0x3474ec37ccd1d440,0x11d4408d1d440ec3,0x5661553455394809,0x4407209018515a85,0xcd10338721750920,0x440a3238]) (lf 42 [0x81101c8240641160,0xe33440ce1c85d424,0x1c85d069451028c8,0x451028c8e33440ce,0xf51480fc1c820075,0x9109203b0720801,0x3872175092044072,0x842440a3238cd103,0xbc20513b0a32386,0xf05d0d9092044072,0x15474fc1c8cd383,0xa334810a244ac552,0x3f07211d09203f08,0xcd0128c721750920,0xc3f098333f0a320c,0xcd203f0981c9093,0x514811a24481103f,0x8945203f0720d821,0x82351480fc1c8360,0x2f09145203f0720d,0x1743342481101c8,0x5091d44072334e11,0x5a0d909203f0720d,0x43ac5d170cd503f0,0x1383e85d33540ec2,0x53b154e855383f09,0x504553e154f45])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g2 : t5g2.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g3 : BankTree := (br [v17,v51,v54,v93,v152,v235] (br [v17,v36,v93,v252,v272,v312] (lf 42 [0x193c174360901160,0xa1c8cd203f071335,0x1203ec914c15480f,0x51f15478551d3f09,0xb154905521154805,0x404914e15530552,0xd464809120428912,0x3f07733480fc1d0c,0x7d33480fc1e4cd20,0x3480fc20ccd1d3f0,0xfc228cd4628c853,0x4809138474fc3348,0xfc1c837424f45538,0x2480fc1c83842480,0x83e42480fc1c83c4,0xfc1744242480fc1c,0x41091d3f072334e0,0x7215d0920440721,0x3c4405d17109203f,0x8c8533481101c8cd,0xd3c3f06617509102,0x440b83343cfa1c8c,0x4e0fc37ccd38]) (lf 42 [0xe1103f05d0901160,0x533480fc1c866424,0x440b81c908fc28c8,0x20440c233480551d,0xcd2015474fc37ccd,0xd440fc33480fc394,0x480fc1c836095451,0x45203f0720d82651,0x851480fc1c83609d,0xa545203f0720d82,0xd82b51480fc1c836,0x4360bd45203f0720,0x334e0ec243ac7217,0x2b15480551d3b072,0x912040c91203f091,0x28cd204409120428,0xcb1c85d42480ec2,0x28c8a33440ce2444,0x9833440a3238cd10,0x28c7219d093c3b0,0x145203b0981c9091,0x3251480ec1c8360c,0x60cd451028c72174,0x1c45d333ac5d1683,0xeb1f490eb1c8909f,0x90eb23890eb20090,0xeb258])) (br [v17,v51,v93,v138,v163,v272] (lf 42 [0xac98174360cc1160,0xb09139154e0eb243,0x4553b154e855383,0xc091393bc9158155,0x844091383f091383,0xd4d4e0913c4dc913,0x530eb2427c841c8c,0x530551f15474ec24,0x24474fc24480f124,0x77334811a2447510,0x3474ec1f4cd203b0,0x4ec238cd3928c843,0xf10938474ec3347,0xc85d10909203b072,0xc1c8cd383b090eb1,0x27c721745742474e,0x72334f0ec1985d42,0x1c911030c910f28c,0xf3ac911032c91103,0x52d440913c43c910,0x5745]) (lf 42 [0x40a32285d0cc1160,0x338911027c8e334,0xd154f05520440911,0xdf334f110260cd5,0x1028c7219d09383b,0xccd20440721a109,0x4ec37c72423b0a32,0x203f0720d8355147,0x7509203b07211509,0x4fc28c90fc27c721,0xe1243f0b5244605,0x4cd3c15480fc243f,0xfc28c97333f0a31f,0xa908fc28c7219d08,0xa31c909203f0721,0x23480fc3b0cd203f,0x390d9452d15480fc,0xc1c84542480fc1c8,0x480fc1c85242480e,0x8533574ec1745c42,0x2480ec238ccec338,0x65334f0fc1905d4,0x334e0fc1a8cd3c3b,0x54fc32c90fc30c72,0x3f0cd24428])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g3 : t5g3.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g4 : BankTree := (br [v17,v54,v142,v236,v252,v285] (br [v17,v54,v103,v114,v252,v299] (lf 41 [0xecce1c85d0d81160,0x442ceb243f0e1243,0xb1f4cd5c154acfc2,0xc90fc27c8a333f0c,0x3f0b52442854fc28,0x15480fc243f0cb24,0xfc28c8d33570553c,0xe8eb243eca3238cc,0xe890fc3bc90fc153,0x551455383f0913c3,0x7334f0fc258cd501,0x560ec2e0ccfc28c9,0xfc338cd383f0c733,0x6055383b0db334e0,0x83f0cd583f0ec335,0xc614257539245613,0xfc1c864423b0ce1d,0x43f09f1c86742480,0xc2d4910a153f0a32,0x1203f090fc32c90f]) (lf 42 [0xacfc1c8670d81160,0x33f0a31f4cd3c154,0xc721a508fc28c8a3,0x1d3f0721a908fc28,0x9203f07d3349855,0xa1c909203f0721b9,0x474fc238cd203f08,0xfc270cd203f09633,0x1ccd2b3f0a333480,0xc32ccd2015474fc3,0x4fc338cd2b15480f,0x36ccd203f0d03347,0xcd203f0dd33474ec,0x9474fc334acfc3b0,0x3154b4552b480912,0xd498916d15574553,0xd244b52c244ac512,0x8e1f5094f155352,0xfc28c8e21109203f,0x2909203f08e21508,0xfc3b0cd203f0a32,0x2608e42480fc2348,0x11d3b0b833480fc])) (br [v17,v93,v142,v163,v184,v272] (lf 42 [0x74fc3b08e0d81160,0x15345539480fc334,0x144fc28c7219c3a5,0x42513b0ce1c8610f,0x21a908fc28c7219c,0x1c85d11545203f07,0x8ec28c97333b0e1,0x21a108ec28c7219d,0x1c85d11d44ec28c7,0x8fc28c8a333f0cb,0x812144fc28c7219d,0x17450513b0a31c86,0x40a3238cd1033872,0x51028c8e17455514,0x513f0a32385d15d4,0x38cd10338721745c,0xc981c85d51440a32,0x24440c72e0ccfc32,0x9110368c333440ce,0x4440db31ccd103f0,0xb33440fc243f0df2,0x8ce3346855103f0c,0x43090fc37c911036,0xfc333b0df36ccd10,0x387d42574552d440,0xfc28c8a42440fc3,0x2e09f239091a1544,0x1103f09110]) (lf 42 [0x40b828c8e1741160,0x3f0b5334410c244,0xce333b0df2e0cd1,0x15481103f0cd103f,0x981c86751574553c,0x5440fc28cccfc28c,0x1103f0721a9451a1,0x20440fc238725148,0xf10920440fc33909,0x17049812d481103,0x7217509204407209,0x440a3238cd10338,0x481101c82405c136,0x8e33440ce1c85d42,0xc1c836091451028c,0x1c82405c1460480f,0x40ce1c85d4248110,0x6091451028c8e334,0x5c1560480fc1c83,0xc85d42481101c824,0x51028c8e33440ce1,0x60480fc1c8360914,0x2481101c82405c16,0xc8e33440ce1c85d4,0xec1c836081451028,0x1440a31c85d42480,0x90eb1c85d0d8245,0x15474ec1c8cd383b,0x24480fb244905520,0x480fc])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g4 : t5g4.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g5 : BankTree := (br [v23,v32,v66,v93,v236,v312] (br [v22,v54,v93,v142,v236,v316] (lf 42 [0x81101c8360901660,0x211909203b07f334,0x27c7217509203b07,0x24464551028c9110,0x1024440ce24440ba,0x40a31fccd3c15481,0x2181091028c8e334,0x4407218d091028c7,0xcd20440a31c90920,0x54811023481103b0,0xec1c8360c945261,0x51440a31c85d4248,0xd545203b0720d833,0x436513b0a31c85d0,0xec32c90ec31c7217,0x10153ec54ec33890,0x552d3b090ec37091,0xfcccec3387d33574,0xcec28c8a333b0ce1,0x3b0a3243b09f238c,0x3b0b52444054fb15,0x243b0ce243b0ba24,0x12615480ec]) (lf 42 [0xf0ec2385d0d81660,0x23b0a3254cd5d154,0xc8e333b0ce1c8604,0xec3387218508ec28,0x38cd2d3b07218d08,0xa31c86742480ec2,0x15480ec1c86a423b,0xcd203b08e1c90926,0xd480ec33480ec338,0x85d119452d498912,0xec28c8e333b0ce1c,0x3440ce1c86317544,0xc721a9091028c8e3,0x1028c8e1c9091028,0xb0ce33440ce28ccd,0xc28c8e4244051103,0x86a18d451014440e,0x2406c1760440a31c,0xe1c85d42481101c8,0x5451028c8e33440c,0x1e513b0b52386807,0x2175092044072090,0x440a3238cd103387,0x920440720b02051,0x13b090eb1f45d0d9,0x7933490ec1c8cd4,0x42474ec1f4cd203b,0x744242480ec1c83e,0x3ac721])) (br [v23,v36,v54,v114,v252,v292] (lf 42 [0xe0ec174420801760,0x440911d3b072334,0x491102c872175092,0x33440a31e4cd002d,0xcd3c440910028c7d,0xc28c86333b0b520c,0x9e33514ec260cce,0x1c86042514553c3b,0x81101c86342440a3,0x533481101f472424,0x49920440cd20440b,0x2451480ec2607d42,0xb0d90920440720b0,0x3c872174cceb1745,0x153ac7d243ac7924,0x413ac90eb27890f2,0x4315504553e3b091,0x3724504553e3f091,0xc860335354124515,0x818ccd383b090eb1,0x55213b072335353,0x530f424490f32449,0x484fc24]) (lf 42 [0x90fc1c8360901760,0xd3b0793349110244,0x3cc912415480551,0xd2044091203f0912,0x2107d33480ec1e8c,0x1d3b0914c3ac909f,0x1d3f0914c1547855,0x80ec1fccd3748091,0xd3b0cd372d485334,0x3ac721743e425051,0x1d3b072334e0ec24,0x203cc91241548055,0x912044091203f091,0x2480ec1e4cd20454,0x84242480ec1c83f4,0x9f1c45d333ac5d16,0x90eb1f490eb1c890,0x6090eb23890eb200,0x83ac90eb27890eb2,0xa154e0ec244e4553,0x13])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g5 : t5g5.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g6 : BankTree := (br [v23,v36,v112,v114,v272,v288] (br [v23,v36,v93,v121,v178,v272] (lf 42 [0xecec174420901760,0xe4ef245605541154,0x44e0fc244e0f0244,0x8244f137244e1102,0xc909f21072335353,0x478551d3b0914c3a,0x400911d3f0914c15,0x20468911d4409120,0xb08333474ec1f4cd,0xe334e4a3210cd203,0x4e11d3b0cd1d3b08,0x4f42480ec1c84642,0x1745b42481101c8,0x5092044072334f11,0xec198cd384406317,0xc8cd3c3b06b33514,0x515440b224440aa1,0x10e2d491102d0911,0x91163ac91102e89,0x27c7933510552444,0x454551028c9110]) (lf 42 [0x40b21e45d0901760,0x54811024440ce244,0x28c7c33510553c1,0xceb24438a31f4cd1,0xc91103bc91101543,0x5405538440913c43,0x33440a31fccd5d15,0xf110278cd102c88e,0x2d4cd38440af334,0xcd413b0df334e11,0x3b0cd41154e0ec3a,0x91414e1103350510,0x27c7218109454e4,0x224454551028c911,0x11024440ce24440b,0xc79334f055241548,0x42440a3238cd1028,0xc86342440a31c862,0x238cd2d15475101,0x480ec1f466424811,0x831a108ec2d48533,0xec2d4])) (br [v23,v43,v62,v114,v236,v288] (lf 42 [0x81101c8700901760,0xd33481101e472424,0x48110220cd1d4407,0x1028ccd204409e33,0x80551d440af33491,0x34905520440b2334,0x110300cd1d440b53,0x3a8cd1d3b0e83348,0xcd24440ec3348110,0x5491202448d1d440,0x545545154d455261,0x9891264949124145,0xe5094f15534552d4,0x1103b0cd20440a31,0x2007d42481102348,0xcd1028c843348110,0x4408e3348110214,0xec33474ec37ccd2,0x154e520440cd1d44,0x80ec1c8360a9454d,0xb51440a31c85d424,0x3cc91243b0720d82,0x480ec1e4cd20]) (lf 42 [0x80ec1c83e0ac1760,0x224454a31c85d424,0x1091028c7933440b,0x360b1451028c7218,0x348103244acec1c8,0xc7217509203b08a3,0x228cd10338911032,0x91028c8e33440a3,0x60cd451028c7219d,0x504ec243ac7d1743,0xec1e4cd243b07233,0xf9091d3b07d33480,0x85d10909203b0720,0x1c8cd383b090eb1c,0x35514811024474ec,0x210909203b072104,0x2bc7217509203b07,0xec2d490ec2c890ec,0xec3a4910e153f054,0x793351455263b090,0x43b09f1f4ccec28c,0x443854fc153b0a32,0x1243b0ce243b0b52,0x480ec243b0e])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g6 : t5g6.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g7 : BankTree := (br [v23,v54,v93,v129,v206,v236] (br [v23,v54,v93,v121,v236,v353] (lf 42 [0xb4ec1f45d0d41760,0xd48e33514553c154,0xd333b0b525cccec2,0x28c7218108ec28c9,0x55203b07218d08ec,0x33b0b51c867424b4,0x4721a108ec28c7d3,0x263b0721a908ec2d,0xf47242480ec1f4cd,0xd203b0b533480ec1,0x4b52624499203b0c,0x90eb2385d1083651,0x34acec1c8cd583b0,0x4ec238cd203b08a3,0x33574ec1745b4247,0x386317509203b08e,0xc190cd583b090eb2,0x90eb1f46a33514e,0x243b0d51c8cd413b,0xf42440cd7243ccd6,0x2c90ec31c7933410,0x53cc54ec33890ec3,0xd3b090ec35891101,0x574552]) (lf 42 [0x84ec1e45d0d81760,0xe1ecccec3387a335,0x4ccec3387c333b0c,0x243b0c3243ac8e1f,0xec320914d153b0c7,0x54ec32c90ec32890,0x90ec3309103153f0,0xb054eb33890ec334,0x5500153cc54f1153,0x90ec33c91371540c,0x8490ec35890ec344,0x43ac90ec38c90ec3,0x715410ec24574550,0x54ac55291549c550,0x74555c15560552d1,0xf8cd5d440916d155,0xec3387f333b0ce1])) (br [v23,v54,v93,v142,v236,v292] (lf 42 [0xb0ce2045d0d81760,0xf228ccec33886333,0xb5243b0b2243b0a,0xd72440c54fc153b,0x8554515498ec243b,0x230ccec2d48b3358,0xccec2d48d333b0b5,0x53b0af243b0aa238,0xc2c490ec2c0914d1,0x153cc54ec2c890e,0xec2d090ec2cc911,0x4f1153b054eb2d49,0x71540c5500153cc5,0xec2e890ec2d8913,0xc90ec30490ec2f09,0x51454f43ac90ec35,0x47054f7153d0ec24,0x12315]) (lf 42 [0x90ec2385d0d81760,0x5544155045526154,0xcd453f0915515514,0xc2d490333b0b523c,0xc92333b0a3244cce,0x2d490ec2c890f328,0xa324ccd443b090ec,0xb0ce243b0cb2440c,0x53b09633570ec243,0x499333b0b525ccd4,0x33574ec278ccec2d,0x60ec2d4cd583b0af,0xc338cd413b0c7335,0x90958504ec33504e,0x8e17d08ec3387d17,0xc31c7218108ec2d4,0x4ec33890ec32c90e,0xec3589110153cc5,0xd5d154c8552d3b09,0x3387d333b0ce1e4c,0x8e333b0a3228ccec,0xec27c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g7 : t5g7.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g8 : BankTree := (br [v23,v54,v114,v236,v299,v308] (br [v23,v54,v103,v125,v181,v236] (lf 41 [0xb0a3238600d81760,0xb0b22444054f3153,0x43b0ce243b0b5243,0x54f0552415480ec2,0x1423b0a3248cd5d1,0x1c86242498ec2386,0x8ec28c8e333b0ce,0x83b090eb1c86a18d,0x4ec24534c71c8cd3,0x510244b4552b154a,0x238cd203b08a334b,0x2d15474ec245349f,0xb07d191092044091,0xec2bc7219d09203,0x54ec2d490ec2c89,0x90ec35c9103153f,0x4cd45154d055263b,0xec27c7d333b0a31e,0x3153f054ec28c90,0x1]) (lf 42 [0xb0b51f4670d81760,0x43b0ce243b0cb243,0x54f0552b15480ec2,0xe333b0b5228cd451,0x3b0a324cccec2d48,0x69424b4ec1f46842,0xc28c7d333b0b51c8,0x914d2bc721a908e,0x91261549055233b,0x33480ec1e4cd263f,0x551d3b0914d27c7d,0xc86c42480fc24498,0xec1c86d423b0a31,0x33498ec1c86e4249,0xb0721bd09203b07d,0xd2d3b0721c1092b3,0x1f47242480ec238c,0xcd243b08e334acec,0x43b0ce334acec2d4,0xd733490ec358cd2,0x244a5233b0cd2b3b,0x2b4989132154b524,0x133154b455])) (br [v23,v62,v93,v114,v206,v236] (lf 42 [0xd12b3b0720d81760,0xd498fc334d52d244,0x879424b526440cd2,0x203b09233480ec23,0x80ec33480ec338cd,0xcec338841f5092d4,0x3b08e33480ec228c,0x2044091203f0911d,0xb09c33480ec258cd,0xe33474ec31ccd203,0x4a51d3b0cd1d3b0c,0xb523884425352d24,0x2480ec23888423b0,0xb533480ec24c8a4,0x42499203b0cd203b,0xb0af33480ec2788e,0xc33474ec2d4cd1d3,0xd454d4989123474e,0x8e333b0ce1f45d0d,0xe1f45d0e144ec2d4,0x3b07210839513b0c,0x44ec2d4721a10920,0xd333b0b51c8670e9,0x2385d0ed44ec28c7,0x387d1743c513b0b5,0xd513b0b5238ccec3,0xf944ec28c721743,0xb0cb243b0c71c85d,0x3]) (lf 42 [0xb0ce1c85d0f81760,0x91151544054f3153,0x74552d3b090ec358,0xe1f4ccec33879335,0x8ccec28c8a333b0c,0x153b0a3243b09f23,0x2c891151544054f3,0xec33890ec2d490ec,0x5d154f055203b090,0xc860423b0a3248cd,0x8ec28c8e333b0ce1,0x1a908ec28c7219d0,0xb08e1c909203b072,0xc33480ec338cd203,0x1c85d0fd452d480e,0x8c8e17440513b0ce,0x8a31c85d10544ec2,0x423b0a31c8674243,0x744251480ec1c86a,0xc721a8cd3c3b0641,0x30c72334e0ec243a,0x153b0c72444054ec,0x5345510])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g8 : t5g8.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g9 : BankTree := (br [v23,v93,v99,v142,v272,v349] (br [v23,v66,v105,v114,v163,v236] (lf 42 [0xb0c81c85d1081760,0x3891101540ccb243,0x43b091043ac91033,0xd154b510244a4550,0xc8a333b0c71f4cd5,0x3b0cb24440550328,0xec28c8c333b0ce24,0xca3244409f238cc,0x43b0cb243b0c7244,0x244b4ec24440ce2,0x733574553c154811,0x8674256055383b0c,0x153b0a3243b09f1c,0x2d491101540c54fc,0xec33890ec32c90ec,0x3c154ac55203b090,0x8c8a333b0a31f4cd,0x8423b0a3238ccec2,0x3b08e334b4ec1c86,0x120]) (lf 42 [0xb0a31c8691081760,0xc245349f1c86a423,0x1203f0912615474e,0x480ec1f4cd204409,0x6e423b0a31c86c42,0x2387242480ec1c8,0x8cd1d3b0c7334811,0x29474ec334811033,0x7446514b520440cd,0xa3238ccec338721,0xec32c7d17447513b,0xc867423b0b5228cc,0x4ec28c7d333b0b51,0x51440ce1f45d1354,0x38cd10338721744f,0xc7d1745151440a32,0xa31f45d149451028,0x28c8e1745451440,0x3b0ce1f45d15d451,0x5d16d44ec2d48e33,0x28c8e33440ce1c8,0x440ce1c860175451,0x7218d091028c8e33,0x2c911031c911030c,0x3574552d44091103,0x9f238cd1028c8a3,0x4811024440ce2444,0x13c15])) (br [v23,v93,v125,v128,v206,v272] (lf 42 [0x7510238631741760,0xe333b0ce1f466425,0x2c8721a908ec2d48,0xa31e4cd0e2d49110,0x40910e28c7d33440,0xd10338721c1093c4,0x1e47242440a3238c,0x911030c7d33440ce,0x40911032c911031c,0x3388833574552d4,0x89e33440b2238cd1,0x24440c72bccd1033,0x9110338b233440ce,0x4440c32d4cd10358,0x24440cb24440c72,0xd430ccd5d154b51,0x32cccec3a0c73344,0x9110350ce33440d7,0x14552644091103a8,0xd514912d49910335,0x8cd1028c8e1e5095,0x10338a333440a324,0x11014440ec338cd]) (lf 42 [0x40ce2007d1741760,0x3228cd1033885334,0x8911027c8e33440a,0x4f05520440911033,0x333b0cb260cd5d15,0x751028ccd1028c9c,0xf31ccd103b0c3335,0xcb33440ec243b0d,0x243b0df338cd103b,0x524440fc24440f0,0xe510244410824441,0xcd5d15534553c154,0x40cd5d154b5103b0,0xe221095d145753c4,0x28c93229091028c8,0xb533440b528ccd10,0x28c9e23909103b0,0xb524440af27ccd1,0x2c891102bca33344,0x2644091103a89110,0x90ec37caf3351455,0x1103b0])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g9 : t5g9.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g10 : BankTree := (br [v26,v54,v93,v125,v206,v236] (br [v23,v99,v114,v272,v288,v301] (lf 42 [0x40ec2c88e1741760,0x4440bb2d4cd10144,0x243b0df24440ce2,0x10524440fc24440f,0x553915481102444,0xd5d15564554d154f,0xcd4515499103b0c,0x515153c244992044,0xb5091028c721a860,0xc8e1c9091028c721,0x33440ce28ccd1028,0x8e4244051103b0ce,0x85451014440ec28c,0xc8e33440ce1c8631,0xa31c86718d451028,0x44409f1c86a42440,0x24440ce24438a32,0xe334f0552d154811,0x4408e1c9091028c8,0xce334b51028ccd20,0xcd4d154b45520440,0x4b5103b0]) (lf 42 [0xb5204407218c1760,0x440a3239092d144,0xd20440ec33534552,0x1c86f19d45204408,0x40a31f47242440a3,0x3278ccec2d498334,0x4cd102d4a3333b0a,0xa32607d42440ec2d,0x8cccec28c9e333b0,0xc721c06a51440ec2,0x204407d1c9091028,0x40b5334991028ccd,0x6440ec3353455204,0xc7d4249920440cd2,0x20440ec335351028,0x3481102387d1c945,0x520440cd20440ce3,0x33481102d48e424b,0x991028d092648110,0xd20440ce2d5092d4,0x440ce424b520440c,0xb526440ec4249920,0x6234b52648110424,0x440a32387d514b52,0x1023481103b0cd20,0xe1f45d0d81860481,0x580ec2d48e333b0c,0xec2d48e1743606])) (br [v32,v54,v114,v181,v252,v288] (lf 42 [0xb0ce1f45d0d81a60,0xfc1c8360901b603,0x203b0720d8335148,0x3b0ce1c8610d945,0x440a31c8600901c6,0xccec338721803651,0xd0801d603b0a3238,0x28c7d333f0b51c85,0x8c721742007980fc,0xfc1c83609144fc2,0xb51c85d0801f6048,0x9144ec28c7d333b0,0x86842480ec1c8420,0x7d17436513b0b51c,0x3b0b5238ccec338,0x480fc1c8360b0206,0x90fc2a8721743651,0xd490fc2c890fc2bc,0x43f0d72442854fc2,0x31e4cd4515498fc2,0xc90fc27c7d333f0a,0x3f0b52442854fc28,0x15480fc243f0cb24,0xfc2d48a33514553c,0xc860423f0a324ccc,0xfc1c863423f0a31,0x333f0b51c8674248,0xf07d1c908fc28c7d,0x1203]) (lf 42 [0x80fc2d4720d82060,0xd0e94526480fc334,0x28c7d333f0b51c85,0xf0b51c85d10944fc,0xd11d44fc28c7d333,0x3f0b5243b0b21c85,0xa31f4ccec28c7933,0x13b0a31c860423f0,0x4ccfc2d4981c85d5,0x1f5091a15440fc2d,0xf0a3278ccfc28c98,0x46855103f0a3333,0x3f0b51c85d0d8216,0x3608980fc28c7d33,0x31f4ccfc2d472174,0x1c85d0d823603f0a,0x80fc28c7d333f0b5,0x5203f0720d82c091,0x243ac72174420cd4,0x91d3b072334e0ec,0x218d091028c72181,0x1c85d0d545204407,0x44fc28c7d333f0b5,0x933490ec1c8470d9,0x28c5d13909203b07,0x4f42480fc1c8cd48,0xd1745042480fc1c8,0x514fc1745a4227c7,0xb5214cd203f07d33,0x4f0fc1745b423f0])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g10 : t5g10.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g11 : BankTree := (br [v36,v54,v93,v125,v178,v252] (br [v36,v54,v93,v114,v252,v289] (lf 42 [0x80fc1c85b0d82460,0xd33514ec1745c424,0x3b0b5214cd203b07,0x71334e0fc18c5d42,0x53f0aa1c8ccfc2d4,0xc2b090fc2ac911a1,0xfc2b890fc2b490f,0x490fc2c090fc2bc9,0x46854fc2c890fc2c,0x243f0b4243f0b324,0x153f054fb153e8b5,0x2d89146154285501,0x243f054ec2dc90fc,0xfc153ecba243f0b9,0x90fc30490fc2f090,0xd090fc3c890fc35c,0x43f0f6243f054fa3,0xb24514fa243f0f72,0x470fc24498f]) (lf 42 [0x84fc1c85d0d82460,0x5526154905523154,0x45155105541154f8,0xccfc2d4743355455,0xc2d476333f0b51d4,0xc78333f0b51dcccf,0x243f09f1e4ccfc28,0xfc2c8911a153f0a3,0x55203f090fc2d490,0xf0a31e8cd44154f0,0x31f0ccfc28c7b333,0x90fc27c7d333f0a,0x28890fc28490fc28,0x153ec54fa28c90fc,0x518550a1540454fc,0x243f0a6243f0a524,0xa9243f0a8243f0a7,0xf0af243f0aa243f0,0x3])) (br [v36,v54,v93,v236,v252,v318] (lf 42 [0xf0b21f45d0d82460,0x43f0cb243f0bf243,0xc3bc90fc153e8eb2,0xfc3d890fc3c890f,0xcfc24514553c3e89,0x53815498551d1546,0x5155405545155045,0xc7f333f0a31f8cd5,0x3b0ba243f054fb28,0xa3204cd453f08033,0xccd453f082333f0,0xcfc28c86333f0b52,0x3f08e333f0b5228c,0x94333f0a324ccd45,0x3514fc260cd453f0,0x4fc27ccd453f09e3,0x504553e3f0a33350,0xfc2bccd3e3f0aa33,0xe0fc2d4cd41154e0,0x504ec2e0cd3e154]) (lf 42 [0xf8fc3b05d0d82460,0x4505383f0cd41154,0x4504513e14515392,0xa155214524515422,0x4ccfc2d472179094,0xb51c85f423f0a31f,0x43f09f1c860423f0,0x446854fc153eca32,0xc243f0b5243f0b22,0x9334f0552415480f,0x3f0a31f4ccfc28c7,0xec200ccec28c7f33,0x3498fc1c861424f0,0xa31fccd203f07d3,0x18908ec28c81333b,0xec7218d08fc28c72,0x219d091d3f091203,0x3f0a31f4ccfc2d47,0x6a42480fc1f46842,0x3f07d33498fc1c8,0x4cd203f0791c9092,0x243b08033474fc1f,0x8c87333f0b5210cd,0xfc2])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g11 : t5g11.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g12 : BankTree := (br [v36,v66,v96,v114,v163,v252] (br [v36,v54,v125,v184,v236,v285] (lf 41 [0x80fc220720d82460,0x349055213f0a3334,0xf3348455203f0aa3,0xb233480551d3f0a,0x3f0b53349055203f,0x203b0b733484551d,0x80fc2e4cd203f091,0x349055213f0ec334,0xd1d3f0cd26480fb3,0x4552615491202448,0x1241448451551551,0x4552d49891264949,0x95415548554f1553,0x3b0cd203f0a31e50,0x7d42480fc23480fc,0xc28c8433480fc200,0xc8733480fc214ccf,0x33480fc238ccfc28,0x74fc27ccd203f098,0x11d3f0a3334]) (lf 42 [0x74ec2e07d0d82460,0xd3f08d1d3f0ec334,0xd155205539480911,0x4721743751548554,0x513f0a31f4ccfc2d,0xf4ccfc2d47217438,0x4721743b513f0a31,0x513f0a31f4ccfc2d,0xf4ccfc2d4721743c,0xa31f461423f0a31,0xfc2c8721743e513b,0xf0a31e4ccfc2d490,0xc200ccfc28c7d333,0x3f0a31c860424f0e,0x4151480ec2007242,0x10944fc28c72174,0x1745c4227c721745,0xe8a31c85d424f0ec,0x43f0af243f0aa243,0xa243e8eb243f0b22,0xd4515498fc244f0f,0x27c7d333f0a31e4c,0x203f090fc2d490fc,0xfc200cd45154f055,0x1383b0b8334f0])) (br [v36,v93,v125,v206,v252,v272] (lf 42 [0xf0a31c8601082460,0x733480fc1c861423,0x3b0b81c908ec28c7,0xb0ba1c85d119451d,0x218108ec28c7f333,0x28c7218508ec28c7,0x40b21c85d11d44ec,0x2181091028c79334,0x1c861129451028c7,0x8c7d17450513b0a3,0xb51c85d15d45102,0x16144fc28c7d333f,0x985d513f0a31f45d,0xa31f4ccfc2d4721,0x33440b220072423f,0xcd103f090fc39caa,0x43f0df24440b82bc,0x233440fc243f0e82,0x4cd1a44091103f0b,0x243f0df24440b82d,0xb83345cfc243f0e7,0x5499103f0ccec3a0,0x1103f0a31e509451,0x37c9f1f5091a4409,0xdf28ccd103f090fc,0xf0b53345cfc243f0,0x3b0df2e0cd103]) (lf 42 [0x40fc3387d1742460,0x54f05520440fc334,0x5103f0b523909451,0x33440a3200721814,0x451a44091103f0a3,0x251481103f07218d,0x2d50920440fc1f47,0x81103f10920440fc,0x4721743609581264,0x603f0a31f4ccfc2d,0x33f0b51c85d0d826,0x43609d80fc28c7d3,0xa31f4ccfc2d47217,0x51c85d0d828603f0,0x580fc28c7d333f0b,0xccfc2d472174360a,0xd0cc2a603f0a31f4,0x1743651440a31c85,0xc85d10944fc28c72,0xc7217447513f0a31,0xa31c85d12544ec28,0xc28c721744b513b0,0x3b0a31c85d13144e,0xf0b21c85d0d82b60,0xc28c79333f0b5243,0x860423f0a31f4ccf,0x721743e513f0a31c,0x31c85d10944fc28c,0x1c8360bc2c603f0a,0x40a31c85d42480ec,0x51028c7217433514,0x24428a31c85d0d94,0xfc28c8a333f0cb])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g12 : t5g12.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g13 : BankTree := (br [v51,v54,v93,v114,v252,v294] (br [v47,v66,v93,v114,v181,v236] (lf 42 [0xf0a31c8670d82c60,0xa31c85d0d82e603,0xec28c7217442513b,0x3b072108360bd80,0x890ec2bc72175092,0x3f054ec2d490ec2c,0x3b0d724428550315,0x1e4cd4515498ec24,0x90ec27c7d333b0a3,0x5503153f054ec28c,0xb0cb243b0b524428,0x5480ec243b0ce243,0xc2d48a33514553c1,0xc93333b0b5238cce,0xec28c7218108ec28,0x9d09203b07218d08,0xa31f4ccec2d4721,0x33480ec1f472423b,0x99203b0cd203b0b5,0x4ec28c721743e514,0x243b09f1c85d1094,0x1540c54fc153b0a3,0x440550a]) (lf 42 [0xb0b51c85d1082f60,0x43b0ce243b0cb243,0x31f4cd3c15480ec2,0x8ccec28c8a333b0a,0xa31c867423b0a323,0xc2d4981c85d513b0,0x7d423b0a3278cce,0xec28c9e333b0a326,0xc2d472174360c180,0x3b0a31c85d10944e,0xb0a31f45d0d83160,0xec28c7217442513,0xfb28c72174360c98,0x8d08ec28c7218108,0x85d10945203b0721,0x7217446513b0a31c,0x31c86317544ec28c,0x174420d83360440a,0x72334e0ec243ac72,0x6d09203f0911d3b0,0x863175093c3b05d1,0x1c8cd383b090eb1c,0xec2bc90fc153b0aa,0xec2c0914d153f054,0xb5243f054f32c890,0xd0ec243d0eb243cc,0x123153])) (br [v51,v54,v108,v114,v163,v236] (lf 42 [0x98fc1c85d0d83360,0x53cca31e4cd45154,0xc2d490ec2c890fc1,0xc7d333b0a31eccce,0x2bc90f328c90fc27,0xfc2d490ec2c890ec,0x55203f091263b090,0xb0af238cd45154f0,0x250455383b0af333,0xa3243b09f1c8604,0x110153f054f3153b,0x890ec2d490ec2c89,0x49055203b090ec33,0x333b0a31e4cd3c15,0xb0a3238ccec28c7d,0xd33498ec1c861423,0x28c7218909203b07,0x914d27c7218d08ec,0x80fc244b4551d3b0,0x3b08e3348110244,0x12]) (lf 42 [0xb0a31c86c0d83360,0x242480ec1c870423,0x3b0af33480fc1f47,0xec33480fc2d4cd1d,0x1499203f0cd23474,0x944ec28c721743d5,0xa3243b09f1c85d0f,0x10153f054f3153b0,0xb5243b0b22445455,0x80ec243b0ce243b0,0x33b0a31e4cd3c154,0xa3238ccec28c7d3,0x513b0a31c860423b,0x144ec28c721743f,0x441513b0a31c85d1,0x4710944ec28c7217,0x21744d42480ec1c8,0x45a424e4a32427c7,0xa31c45d424f0ec17,0xc054ec27c72333b0,0x914d1544054fc153,0x8890ec28490ec280,0x53b054eb28c90ec2,0xed1])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g13 : t5g13.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g14 : BankTree := (br [v51,v93,v99,v114,v206,v272] (br [v51,v66,v93,v119,v163,v236] (lf 42 [0xb8a31c85d1083360,0x5500153cc54f1153,0x371546855091540c,0x90ec29490ec29091,0xa490ec29c90ec298,0xc2c890ec2bc90ec2,0xec2fc90fc2d490e,0x890ec32c90ec31c9,0x36090ec354911033,0x4f054ec153ac50ec,0x474551b153bcec24,0x45538154b4552615,0xfc2457455501551,0x5520440913c1548,0x1d0ccec28c73334f,0xccec28c75333b0a3,0x3b0a31d8]) (lf 42 [0xb0a31dc5d1083360,0xf1f4ccec28c79333,0xb5243f0a3243b09,0x480ec243b0ce243b,0x3b08033514553c15,0x8a333b0a320ccd3c,0x43b09f238ccec28c,0xe243b0b524440a32,0x53c15480ec243b0c,0xccec28c91335745,0x3c3b096333b0a325,0xb09e334f0ec260cd,0x3334e0ec27ccd3c3,0x491383b08d383b0a,0xec28c72181093c4e,0x9d09203b07218508,0x721a108ec28c721,0xec28c721b109203b,0x14ccec28c841c908,0xd1d3b09f33480ec2,0x474ec23474ec28cc,0x7217446515352024,0x31c85d12944ec28c,0x28c7217459513b0a,0xec])) (br [v54,v93,v99,v114,v203,v252] (lf 42 [0x40ce1c8631743360,0x21ad091028c8e334,0x28c721c108ec28c7,0xccec3a09f1c90910,0xc37caf333b0e828c,0x86a18d44ec3a090e,0x5d0d83560440a31c,0xc28c7d333f0b51c8,0x3f0a31c85d10544f,0xccec2d4721744551,0x218c5d513b0a31f4,0x2d4721a908fc28c7,0x72423f0a31f4ccfc,0xc2d4a3333f0a31f4,0x8fc143f0ec2d4ccf,0x3f050fc3b0a31f50,0x80fc28c721a86351,0xcfc2d472174390d9,0x17445513f0a31f4c,0xb0a31f4ccec2d472,0xcec3387917447513,0x1c860423b0b2238c,0x44ec28c8e333b0ce,0xe513f0b52385d135,0x13d44fc28c8e1744,0x7450513f0a32385d,0xb5238ccec3387d1,0xfc2d47217452513b,0x7453513f0a31f4cc,0x45d17144fc28c7d1,0xec2d48e333b0ce1f]) (lf 42 [0xf0cb1c8631743660,0xc28c8a333ecce243,0xfc243eca3238ccf,0x333f0b51c864424f,0xd47219d08fc28c7d,0xa423f0a31f4ccfc2,0x3f0af243f0aa1c86,0x15498fc243f0b224,0x7d333f0a31e4cd45,0xf090fc2d490fc27c,0xb90945154f055203,0xa31f4ccfc2d4721,0x333f0cb1f472423f,0xf0aa238ccfc2d48a,0x43f0b2243f0af243,0x5258cd4515498fc2,0x8ccfc2d49c333f0b,0x333f0d3243f0ce2a,0x90fc33890fc31caf,0x43f0ce2c8ccec36c,0xfc31cb5333f0d62,0x490fc34c90fc32c9,0xfc37])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g14 : t5g14.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g15 : BankTree := (br [v54,v99,v106,v114,v163,v251] (br [v54,v93,v125,v236,v252,v301] (lf 42 [0xb4fc2d4721743660,0x33f0d732ccd5d154,0xc3351455263f0ce3,0x5095d514912d498f,0xa3248ccfc28c8e1e,0x38ccfc338a3333f0,0xa32287d423f0ec3,0x2d490fc27c8e333f,0x154f055203f090fc,0x9c333f0a3258cd45,0x43f0c727cccfc28c,0xfc31ca3333f0ce2,0x90fc37490fc32c9,0x338b533574552d3f,0xce243b0c72e0ccfc,0x2cccfc3b0c7333b0,0x2338ccfc143f0ec3,0xf5243f0f0243f0e,0x4552015440fc243f,0x54515508553c154e,0x5345]) (lf 42 [0xb4fc3b07d1743660,0x44b5203f0cd5d154,0xb223880425753c2,0x423f0b523885423b,0x4c8a423f0a323888,0xcfc2d4a3333f0a32,0x908fc143f0ec2d4c,0xfc28cccfc2d49823,0xbcccfc3b0aa33514,0x2333f0ec243b0b82,0x3b0b82d4ccfc3b0b,0x243f0f5243f0f024,0x3915440fc243f0f8,0x335345545154f055,0xfc3351455263f0ec,0xa8605151451454f0,0xc721b508fc28c721,0xec338801c908fc28,0x8c96333f0a3238cc,0xe333f0ce28cccec2,0x28c8e20108fc3b0c,0xccec28c9623908ec,0x219c63513f0ec28c,0x27c721a908fc28c7,0xfc])) (br [v54,v114,v181,v206,v252,v288] (lf 42 [0xeca31c86a18c3660,0x5480fc243f0b5243,0xc28c7d334f055261,0x908fc28c721b908f,0xfc28ccd203f08e1c,0x3455203f0ce334b4,0x3f0cd2d3f0ec335,0x534fc28c8e424b52,0x6f19d45203f0ec33,0x31f472423f0a31c8,0x4ccfc2d4a3333f0a,0x1f508fc143f0ec2d,0x68513f050fc3b0a3,0x31f4ccfc2d4721a8,0x3f07d1c86a513f0a,0xb533498fc28ccd20,0xcd4d1549855203f0,0x6480fc33498fc3b0,0xfc28c7d42498512,0x480fc3b0cd4d1548,0x8e1f47251480fc23,0x3480fc338cd203f0,0xb5239092d480fc3,0x42499203f0cd203f,0x4b5263f0a3]) (lf 42 [0x80fc338b51c83660,0xc339092d480fc334,0x498fc3b10926480f,0x8d2d499203f1092d,0xc28c8e1f5452d498,0x8d203f0ec33480f,0x801c85d0f981203f,0x23b0a3258ccec338,0x88e423b0a3238804,0x5d11441603b0a325,0x21a85d513b0a31c8,0x1744510980fc28c7,0xc85d12144ec28c72,0xc7217456513b0a31,0xa31c86517544ec28,0x33f0b51c86a423b0,0xc721b908fc28c7d3,0xec36c9f1c908fc28,0x1cb8333b0db28ccc,0x3513b0db31cccec3,0x17580fc28c721a86,0x3909103f0ce1c863,0x4721a945103f0a32,0xfc28c7d42440fc2d,0x3f0ce1f47251440,0x509103f0b5239091,0x8e1f545103f0ce2d,0xc338a342440fc28c,0x440fc3b0ce42440f,0xb528c8e51440fc23,0x3f0ec2d509103f0,0x86a18d81103f08d1,0x1103f0a31c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g15 : t5g15.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5_0 : BankTree := (br [v23,v54,v96,v142,v163,v236] (br [v17,v54,v93,v114,v206,v251] (br [v17,v23,v93,v142,v271,v316] (br [v17,v23,v36,v119,v272,v288] t5g0 t5g1) (br [v17,v36,v54,v93,v316,v326] t5g2 t5g3)) (br [v23,v36,v66,v93,v236,v315] (br [v22,v36,v54,v114,v272,v288] t5g4 t5g5) (br [v23,v53,v93,v125,v236,v301] t5g6 t5g7))) (br [v36,v54,v114,v136,v252,v288] (br [v23,v93,v142,v178,v236,v272] (br [v23,v66,v93,v114,v200,v236] t5g8 t5g9) (br [v36,v54,v91,v114,v252,v288] t5g10 t5g11)) (br [v51,v66,v93,v114,v163,v238] (br [v44,v54,v103,v114,v163,v252] t5g12 t5g13) (br [v54,v93,v114,v181,v252,v301] t5g14 t5g15))))
theorem safe5 : Safe 5 t5_0 := certify 4 t4_0 t5_0 safe4 (mergeOK (p := [v23,v54,v96,v142,v163,v236]) (mergeOK (p := [v17,v54,v93,v114,v206,v251]) (mergeOK (p := [v17,v23,v93,v142,v271,v316]) (mergeOK (p := [v17,v23,v36,v119,v272,v288]) vfy_t5g0 vfy_t5g1) (mergeOK (p := [v17,v36,v54,v93,v316,v326]) vfy_t5g2 vfy_t5g3)) (mergeOK (p := [v23,v36,v66,v93,v236,v315]) (mergeOK (p := [v22,v36,v54,v114,v272,v288]) vfy_t5g4 vfy_t5g5) (mergeOK (p := [v23,v53,v93,v125,v236,v301]) vfy_t5g6 vfy_t5g7))) (mergeOK (p := [v36,v54,v114,v136,v252,v288]) (mergeOK (p := [v23,v93,v142,v178,v236,v272]) (mergeOK (p := [v23,v66,v93,v114,v200,v236]) vfy_t5g8 vfy_t5g9) (mergeOK (p := [v36,v54,v91,v114,v252,v288]) vfy_t5g10 vfy_t5g11)) (mergeOK (p := [v51,v66,v93,v114,v163,v238]) (mergeOK (p := [v44,v54,v103,v114,v163,v252]) vfy_t5g12 vfy_t5g13) (mergeOK (p := [v54,v93,v114,v181,v252,v301]) vfy_t5g14 vfy_t5g15))))
def t6g0 : BankTree := (br [v10,v23,v54,v93,v142,v181,v236] (br [v4,v36,v54,v93,v125,v163,v252] (lf 43 [0x4072090170440070,0x110338721750d204,0xd82452440a3238d,0x743605d85203f072,0xb5238d0ec3387d1,0xb51c85d0d824613b,0xcd84fc28c7d343f0,0x5c0ec28c72174420,0x81101c82405c1100,0xe34440ce1c85d434,0x1c836091491028c8,0xf45d0d81761480fc,0x4ec2d48e343b0ce1,0xfc2d472174360918,0x833613f0a31f4d0,0x402703b0a31c85d1,0xd20440720901704,0x3238d11033872175,0x3f0720d82452440a,0x387d1743605d8520,0x4613b0b5238d0ec3,0x343f0b51c85d0d82,0x74420cd84fc28c7d,0xc1100dc0ec28c721,0x5d43481101c82405,0x28c8e34440ce1c8,0x480fc1c836091491,0xb0ce1f45d0d81761,0x609184ec2d48e343,0x1f4d0fc2d4721743,0xc85d10833613f0a3,0x1704404703b0a31,0x721750d204407209,0x2440a3238d110338,0xd85203f0720d8245,0xd0ec3387d1743605,0xd0d824613b0b5238,0x3f0b51c85]) (lf 44 [0x8c7d174360900470,0xc72174420cd84fc2,0x2405c11015c0ec28,0xe1c85d43481101c8,0x1491028c8e34440c,0x1761480fc1c83609,0xe343b0ce1f45d0d8,0x1743609184ec2d48,0xf0a31f4d0fc2d472,0xa31c85d10833613,0x720901704406703b,0x338721750d20440,0x82452440a3238d11,0x3605d85203f0720d,0x5238d0ec3387d174,0x1c85d0d824613b0b,0x84fc28c7d343f0b5,0xec28c72174420cd,0x101c82405c1101dc,0x4440ce1c85d43481,0x836091491028c8e3,0x5d0d81761480fc1c,0xc2d48e343b0ce1f4,0x2d4721743609184e,0x33613f0a31f4d0fc,0x8703b0a31c85d108,0x2044072090170440,0x38d110338721750d,0x720d82452440a32,0x7d1743605d85203f,0x13b0b5238d0ec338,0x3f0b51c85d0d8246,0x420cd84fc28c7d34,0x7025c0ec28c72174,0x703b0b52385d0d81,0x44072090170440a,0x8d110338721750d2,0x720d82452440a323,0xd1743605d85203f0,0xec3387])) (br [v13,v23,v36,v93,v114,v272,v288] (lf 43 [0xd48e1743605c0a70,0x4721743609184ec2,0x613f0a31f4d0fc2d,0x3b0a31c85d10833,0x3387d1743605c0b7,0xc8360900d031c0ec,0xa31c85d43480ec1,0xec33872174365244,0x5c11613b0a3238d0,0x85d43481101c8240,0x1028c8e34440ce1c,0x2480fc1c83609149,0x949203b0720d8335,0x17613b0ce1c8610d,0xe343b0ce1f45d0d8,0x1743609184ec2d48,0xf0a31f4d0fc2d472,0x2523b0a31f461433,0xcd84ec28c721844,0x35c0ec28c7217442,0x481101c82405c110,0x8e34440ce1c85d43,0xc1c836091491028c,0x1c8360801761480f,0x40a31c85d43480ec,0x4eb1c85d0d824524,0x474ec1c8d1383b09,0x480f325490592016,0x344811025480fc25,0xb0720f90d203b079,0x51027c721750d203,0xb225454591028c9,0x440ce2544]) (lf 44 [0x40721742405c0d70,0x28c79344f059204,0x86043440a3238d11,0x1028c7243440a31c,0x409120440ec34481,0xec1c8360ad49204,0x52440a31c85d4348,0xd549203b0720d833,0x436523b0a31c85d0,0xec32c94ec31c7217,0x10163cc58ec33894,0x592d3b094ec35895,0xf4d0ec3387934574,0xec28c8a343b0ce1,0x3b0a3253b09f238d,0x3b0b22544058f316,0x253b0ce253b0b525,0x34574593c16480ec,0x38721810cec28c92,0x7433b0a3238d0ec3,0x1c86a433b0a31c86,0x80ec2387243480ec,0x3b0d1203b0ce344,0x338721743e524b52,0x5d523b0a3238d0ec,0x11028c721a8])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g0 : t6g0.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g1 : BankTree := (br [v17,v22,v54,v93,v114,v206,v236] (br [v13,v51,v54,v93,v114,v163,v252] (lf 43 [0x8c8e1c85d05c0d70,0xe34440ce28cd1102,0xc8e4344055103b0c,0x71851015440ec28,0xd9491028c7217424,0xc8e343b0ce1c85d0,0x721743608184ec28,0x31c85d11d48fc28c,0x1c85d0cc24613b0a,0xb07211c3652440a3,0x4fc27c721750d203,0x51a163f058f128c9,0x94fc2d494fc2c89,0x28c77344f059203f,0x7d343f0a31e4d0ec,0x34f0ec200d0fc28c,0x72433f0a31c8604,0x203f0a334480ec20,0x80fc24480fc3b0d1,0x8ec28c721743c524,0x523f0a31c85d0f94,0x1d48fc28c7217442,0x85d52440a31c85d1,0xfc28cd11028c801c,0xd829614691025440,0x82b613b0a31c85d0,0x2f613f0a31c85d0d,0x3613b0a31c85d0d8,0x253b09f1c85d0d83,0xf3163b0a3]) (lf 44 [0x8c72174360cc0d70,0x53b0b22544058fc2,0xc253b0ce253b0b52,0xa31e4d13c16480e,0x238d0ec28c7d343b,0xb0a31c860433b0a3,0x8ec28c721743e523,0x613b0a31c85d1094,0x43b0ce1c85d11c36,0x86a17548ec28c8e3,0xce20072433f0a31c,0x58d0fc28c8e343b0,0xfc338a3343b0a32,0x23880433f0ec338d,0xb0a32588e433b0a3,0x7039c0fc3b0a3343,0x43480ec1c8360901,0x743652440a31c85d,0xa3238d0ec338721,0xa31c85d0d824613b,0x31c85d0d833613f0,0xd82405c0f703b0a,0x8c721750d203b072,0xce1c85d0d949102,0x9184ec28c8e343b,0xcd84fc28c7217436,0x1c0ec28c72174360,0x80ec1c8360901704,0x652440a31c85d434,0x238d0ec338721743,0xc85d0d824613b0a3,0x85d0d833613f0a31,0x2405811703b0a31c,0x21750d203b0720d8,0x11028c7])) (br [v17,v23,v36,v45,v114,v272,v288] (lf 44 [0x3872174360581170,0x7613b0a3238d0ec3,0x43481101c8240701,0x8c8e34440ce1c85d,0xec1c82007549102,0x43481101c8244348,0x8c8e34440ce1c85d,0x8ec28c8e1a10d102,0x43481101c8240814,0xe0ec253ac7217436,0x6480591d3b072344,0x40c95203f0952b1,0xec228d120440952,0x43480ec1c8474348,0xa3254409f1c85d,0x40cb254685910164,0x64811025440ce254,0xa343b0a320cd13c1,0x440a3238d11028c8,0x7219d0d3c3b09834,0x3b0981c90d1028c,0xec344811028cd12,0x854920440912044,0xc85d43480ec1c836,0x720d82252440a31,0x1028c721750d203b,0x3480ec1c83608d49,0x440a31c85d4]) (lf 44 [0x40720b42405c1170,0xd20440720cd0d204,0xd90d203b0720d50,0xac5d168d1394804d,0xf1c45d34540ec253,0x4eb1f494eb1c8949,0x94eb23894eb2009,0x4e459383ac94eb26,0x4ec593a164e0ec25,0x4e4ef25560594116,0x254e0fc254e0f025,0x38254f137254e110,0xc8d1203b07134535,0xc16480eb2527c841,0xf16478591d3b0954,0x64ac592416480591,0x5480ed25538594c1,0x325480f125480ee2,0x10025474fc25480f,0x481032548])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g1 : t6g1.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g2 : BankTree := (br [v17,v23,v36,v96,v114,v163,v272] (br [v17,v23,v36,v93,v114,v164,v272] (lf 43 [0x40720d82405c1170,0x74809520468951d4,0x7434480ec1ccd13,0x34480ec1dcd1203b,0x74ec1f4d1203b079,0x3210d1203b083344,0x8d13728c85344e4a,0x1d3b08e34480ec22,0xe120254e11d3b0d1,0x843480ec1c837434,0x1c83a43480ec1c83,0x80ec1c83c4348110,0x243480ec1c83e434,0x4e0ec253ac721744,0x20440951d3b07234,0x350d204407211d0d,0x85d15d0d20440721,0x43480ec1c8d09f1c,0x4072344f1101745a,0xd43440a3214d1204,0x28c71344f0ec1985,0xa0254409f1c8d110,0x40a225440a125440,0x40590f16438a3254,0x164164545914164]) (lf 44 [0x90721742405c1170,0x29c951029895102,0x5102c895102a4951,0xc95102fc95102f89,0x32c951031c951030,0x25440590f3ac9510,0x10254f10f25440ef,0x38164b4591d1646d,0xa31ccd15d1654059,0xd8d11028c7534440,0x11028c7734440a31,0x4407d34440a31e4d,0x83344f110200d13c,0x4440a3228d11028c,0x510338951027c8e3,0x15d164f059204409,0x4409f344f110260d,0xdf344e11028cd138,0x44e1103b0d1383b0,0xc254f139254e1102,0x440a31c85e435993,0x440a31c85f43])) (br [v17,v23,v36,v114,v272,v288,v358] (lf 44 [0x8c721802405c1170,0xd20440721850d102,0x1990d204407218d0,0xb0a3214d1203b072,0x843440a31c867433,0x28c8334481101c86,0xd20440721a90cec,0x200d1204407d1c9,0x4d11028c84344811,0x204408e344811021,0x409f3448110260d1,0xd440a334480591d4,0xbb34481102d4d11,0x34481102f8d12044,0x74ec37cd120440ce,0x448110388d120164,0x1103c0d11d440ec3,0x3f0d120440f53448,0xd120441053448110,0x5481122548111440,0xd154811a25481172,0xc164985925480951,0x64f05939164b4592,0x1501653c594d1]) (lf 44 [0x81101c82405c1170,0x95496c165a859664,0x82652480ec1c8360,0x721750d203b0720d,0xc1c83609d491028c,0x440a31c85d43480e,0xd203b0720d82852,0x60a5491028c72175,0x1c85d43480ec1c83,0xb0720d82b52440a3,0x91028c721750d203,0x34440ce1c85d0b54,0xc8360bd491028c8e,0x85d0d83352480ec1,0x1c8d1383b094eb1c,0x1025480fc25474ec,0x4440ce1c85d43481,0x8360d5491028c8e3,0x9f1c85d43480ec1c,0x58fc163b0a3253b0,0x94ec2d4951016438,0xb094ec38494ec338,0xf4d13c164b459203,0xec28c8e343b0a31,0x1c867433b0a325cd,0xb0a31c868433b0a3,0x243480ec1c86a433,0x480ec24480ec28c7])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g2 : t6g2.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g3 : BankTree := (br [v17,v23,v54,v93,v142,v163,v241] (br [v17,v23,v54,v93,v114,v236,v297] (lf 43 [0x80ec1c83505c1170,0xec1c8390d9492d4,0x4327c8e1744d4348,0x745a43480ec1c852,0xec3388534574ec1,0x1905d43480ec238d,0x94eb1c86a344f0ec,0x43b0ce1c4d1383b0,0x8ec30c94eb238723,0x910163b0c7254405,0xca253b0c8255345,0xc58fc163b0cb253b,0x494ec33095101640,0x3b058eb33894ec33,0x58f3163c458ee16,0xcf254dc59031640,0x3b0d6253b0d1253b,0x253b0e3253b0e125,0x43b0955d16410eb,0x1271641c59]) (lf 44 [0xb0721743605c1170,0x60592d164ac59293,0x956d16574595c165,0x387334574592d440,0x5343b0ce1d0d0ec3,0x3b0ce1d8d0ec3387,0xce1e4d0ec3387734,0x2c94ec31c7d343b0,0x4574592d3b094ec3,0xce20cd15d3b0803,0x28c94ec27c8a343b,0x4405903163f058ec,0x253b0cb253b0b525,0x3c16480ec253b0ce,0xd0ec28c8b3457059,0xc28c8d343b0a3230,0x910163b09f238d0e,0xa1253b0a0255345,0x3aca3253b0a2253b,0x3b858ec16])) (br [v17,v23,v54,v93,v151,v163,v236] (lf 44 [0x8c8e1743605c1170,0xc5900163cc58f12,0x9494ec2909537164,0xc29c94ec29894ec2,0x4ec2bc94ec2a494e,0xc94ec2fc94ec2c89,0x33894ec32c94ec31,0x163ac54ec3609510,0x3b0955d164f058ec,0x498591d1646c58ef,0x5945164e0592d16,0x9631657459581654,0x110254f0fc255b45,0xc8f34574593c1648,0x343b0a3240d0ec28,0xb0ce250d0ec28c92,0xc3b09634574ec253,0x574593]) (lf 44 [0x8c971743605c1170,0x934574ec260d0ec2,0x574ec268d0ec28c9,0xec28cd1583b09f34,0x6059383b0c734560,0x83b0d1383b0ce345,0x5581557539255613,0x338721790d5d5649,0xd0ec3387217d0cec,0xe1c860433b0a3238,0x50cec28c8e343b0c,0x7218d0d203b08e18,0x3480ec238d12d3b0,0x86743480ec1c8644,0x163b0a3253b09f1c,0x2d495101640c58fc,0xec33894ec32c94ec,0x3c164ac59203b094,0x8c8a343b0a31f4d1,0x8433b0a3238d0ec2,0x3b08e344b4ec1c86,0xcec28c721a50d20,0xd3b0954d27c721a9,0x25480fc25498591,0x4811])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g3 : t6g3.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g4 : BankTree := (br [v17,v23,v93,v106,v114,v163,v270] (br [v17,v23,v55,v93,v114,v206,v236] (lf 43 [0xb07d1a83605c1170,0xd203b0721b90d203,0x228d0ec338841c90,0x951d3b08e34480ec,0x58d12044095203f0,0x1203b09c34480ec2,0x3b0c7344acec28cd,0x203b0cb34480591d,0x951d3b0ce344ac59,0x74d12044095203f0,0x529474ec34480ec3,0x933164b4592b4809,0x52d498956d165745,0x52d254b52c254ac5,0x4b5203f0d14f1653,0x8e1f50d2d4811034,0x3b08e2010d203b0,0x50cec28c8e2110d2,0xa32290d203b08e21,0x390d203b091203b0,0x4ec27cd1203b0982,0x3b0911d3b0a33447,0x5345939480951d]) (lf 44 [0x38721743705c1170,0x8523b0a3238d0ec3,0xe548ec338721743,0xc86843440a31c85d,0x8721743a523b0a31,0x43440a3238d11033,0x743b523b0a31c867,0x85d0f148ec28c8e1,0xec28c8e343b0ce1c,0x43b0ce1c85d0f948,0x85d10948ec28c8e3,0x34440ce253b0c71c,0xcec338951028c8e,0x21a90cec28c7219d,0x1c85d11d49203b07,0x8a34440ce253b0cb,0x3440a3238d0ec28c,0x44d523b0a31c8674,0xa3238d1103387217,0x28c721745152440,0x45252440a3238d11,0x5d15d491028c7217,0xc28c8e343b0ce1c8,0x440ce1c85d16948e,0x61175491028c8e34,0x28c8e34440ce1c8,0x8d1103387218d0d1,0xa31c86443440a323,0x43b0ce1c86643440,0xc7219d0cec28c8e3,0x10338721a10d1028,0xc86a43440a3238d1,0x4409f1])) (br [v17,v23,v93,v114,v206,v264,v272] (lf 44 [0x8c721a85d05c1170,0x4409510338950e2,0x3238d13c164b4592,0x440ce1f47243440a,0xce214d1103388034,0x38d11028c8a34440,0x25440ce254409f2,0x834574593c164811,0xd11033894ec32c9,0x1031c9f34440a327,0x40c328cd11033895,0x5440cb25440c7254,0xe2d4d15d164b5102,0xcd110338bb34440c,0x15440ec25440ce30,0xec253b0df31cd110,0x40ec32cd11015440,0x5440d8338d110154,0x2253b0df25440dd2,0xf025440e425440e,0x440fc25440f52544,0x4410525]) (lf 44 [0x20ce1c85d05c1170,0x6448591144095104,0x80591a1645c59131,0x593c164e4592d164,0x6a16598595d16534,0xd15d164b5103b0d1,0xf0952d154b520440,0x32387d43574555d4,0x10d103b0ce34440a,0x8e2150d1028c8e20,0x3b0a32290d1028c,0xa32508e43440551,0x260d11028c963444,0xd11028c9a34440a3,0x28c9f34440a3270,0x5103b094ec37c951,0xc95102d4a3344405,0x37c951033895102e,0x103c0951038894ec,0x95103f095103d495,0x110414])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g4 : t6g4.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g5 : BankTree := (br [v17,v34,v54,v93,v114,v163,v252] (br [v17,v24,v54,v93,v114,v206,v236] (lf 43 [0x40a32385d05c1170,0x6859171644859114,0x593c164e45920164,0x6616574595916534,0xec2d4d16a165a059,0x4055103b0ce34440,0x64f05920440ec344,0x54f05520440915d1,0xa31c86a18d495d1,0xec28c981c8675244,0x491015440ec28cd0,0xa52440a31c86a1a1,0x5345920440a31c86,0x24481103b0d16a16,0x40a3238725248110,0x24481103b0d1204,0x48110338a3434811,0xec3390d2d4811034,0xb10d204409120440,0x520440cd2d481103,0xec1c83609018614b,0x440a31c85d43480]) (lf 44 [0x3872174360601170,0x9613b0a3238d0ec3,0x43480ec1c8360901,0x743652440a31c85d,0xa3238d0ec338721,0xa31c85d0901a613b,0xc338721743652440,0x1c613b0a3238d0e,0x3352480fc1c83609,0x7585203b0720d8,0x9148fc28c721742,0xa03352480fc1c836,0x42007d84ec28c721,0x3609148ec28c7217,0x31c85d43480ec1c8,0x3b0a31c86843440a,0xd0ec338721743652,0x609020613b0a3238,0xd82f52480fc1c83,0x8c721750d203b072,0xa31c85d0cd49102,0xfc27c72174365244,0xb52542858fc28c94,0x80fc253f0cb253f0,0x43f0a31f4d13c164,0xc7219d0cfc28c8a3,0x203f0a31c90cfc28,0x80fc24480fc3b0d1,0x8fc28c721743a524,0x523f0a31c85d1094,0x7548fc28c7217447,0xa3343f0a3260721,0xd8216146859103f,0x3f0a31c85d])) (br [v17,v36,v54,v93,v114,v175,v252] (lf 44 [0x8c72174360881170,0xc721743608d84fc2,0x720d82d09184fc28,0xc1c8360bd49203f0,0x440a31c85d43480e,0x94eb1c85d0d83352,0x5474ec1c8d1383b0,0x9f1c85d43480fc2,0x4811025440ce2544,0x52440a3238d13c16,0xd948fc28c7217435,0x84243480fc1c83a0,0xfc1c84743480fc1c,0x3480fc1c84d43480,0x723427c72174504,0x3c3f05d1690d203b,0x8c8534480fc1c8d1,0x13c3b05d1710cfc2,0x28c8534480ec1c8d,0xd0fc28c711750cec,0x53f0a0253f09f1c8,0x3253f0a2253f0a12,0x1163f058fb163e8a,0xc294954616428590,0x4fc29c94fc29894f,0x894fc2a494fc2a09,0xfc2a]) (lf 44 [0xbc72174360901170,0xc2fc94fc2c894fc2,0x8fa3ac94fc32c94f,0xfa253f0ef253f05,0x8591d1646cfc254f,0x1501651459381649,0x28c75343f0a31d0d,0x77343f0a31d8d0fc,0x43f0a31e4d0fc28c,0x4fc2d494fc27c7d3,0x145164f059203f09,0x28c83344f0fc200d,0x8e343f0a3228d0fc,0x44f0fc260d13c3f0,0xfc28cd1383f09f3,0x3b0d1383b0b8344e,0x39254e0fc244e0fc,0xc85e435213c254f1,0xa31c85f433f0a31,0x433f0a31c860433f,0x8c7734480fc1c861,0xd203f07218d0cec2,0x1a10cfc28c7219d0,0x1203f072])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g5 : t6g5.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g6 : BankTree := (br [v17,v47,v54,v93,v114,v236,v288] (br [v17,v36,v60,v97,v114,v163,v236] (lf 43 [0xf0721a8360901170,0x1203f07d1c90d203,0x28c8434480fc200d,0x8e34480fc214d0fc,0x4480fc260d1203f0,0x334480591d3f09f3,0x480fc2a0d11d3f0a,0xec2e0d1203f0b534,0x80fc2ecd12016474,0xc388d1203f0ce344,0xd11d3f0ec34480f,0x203f0f534480fc3c,0x80fe25480fd3f0d1,0x54810c2548105254,0xd154811a25481102,0xc164985925480951,0x64f05939164b4592,0x40594f1653459481,0x7437525505952165,0x85d0e148fc28c721,0x721743b523f0a31c,0x31c85d0f148fc28c,0x3f0a]) (lf 44 [0x8c721843c0901170,0xa31c85d0f948ec2,0xfc27c7217442523f,0x59203f094fc2d494,0x4148fc28c7d344f0,0x45752440a31c85d1,0x5d17148fc28c7217,0x21985d52440a31c8,0x2e09f1c90cfc28c7,0x103f094fc37c9510,0xf0df25440b828cd1,0x44410c2545cfc253,0xdf2e0d1103f0b53,0x3f0d1103f0ce343b,0xa31f50d3c1648110,0x3f0a32390d103f0,0x481103f0a31c9491,0xfc33481103f0ec43,0x2174360958520440,0x1743609984fc28c7,0x743609d84fc28c72,0x4360a184fc28c721,0x360a584fc28c7217,0x60ad84fc28c72174,0xb584fc28c721743,0xbd851028c7217433,0xc94ec27c72174360,0x85903163f058ec28,0xc94ec2d495101642,0xec33894ec32])) (br [v17,v51,v54,v93,v114,v181,v252] (lf 44 [0xb072174360bc1170,0xc28c7d344f059203,0xc8e343b0a3228d0e,0xec28c7219d0cec28,0xb091203b0a31c90c,0xa31c85d10949203,0xec28c981c85d523b,0xc28c72174360c184,0x28c72174360c584e,0x8c72174360c984ec,0xc72174350cd84ec2,0xec1c8470d948ec28,0x527c721744d43480,0xec1745a434e4a32,0x343b0a31c45d434f,0xfc163c058ec27c72,0xec280954d1644058,0x94ec28894ec28494,0x58ed163b058eb28c,0x163cc58f1163b8,0x254dc591a1640c59,0xa6253b0a5253b0a4,0xb0a9253b0a7253b0,0x3b0b2253b0af253]) (lf 44 [0xd472174360cc1170,0xc31c94ec2fc94fc2,0x51033894ec32c94e,0x8ec163ac54ec3609,0x91b163bcec254f05,0x8164b45926164745,0x5574595016514593,0x440953c16480fc2,0xec28c73344f0592,0x28c75343b0a31d0d,0x77343b0a31d8d0ec,0x43b0a31e4d0ec28c,0x4fc28c94ec27c7d3,0x94ec33894ec2d49,0xd145164f059203b,0xec28c83344f0ec20,0x7c8e343b0a3228d0,0xc2d4951028c94ec2,0x9203b094ec33894e,0x4f05])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g6 : t6g6.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g7 : BankTree := (br [v17,v54,v93,v114,v163,v203,v252] (br [v17,v51,v93,v114,v152,v163,v272] (lf 43 [0xb08e174360cc1170,0x6343b0a3250d15d3,0x4f0ec260d13c3b09,0xec28cd1383b09f34,0xf139254e0ec244e0,0x433b0a31c85f434,0x1c861433b0a31c86,0x80ec1c86343480ec,0x8433b0a31c867434,0x2007243480ec1c86,0xd0ec28c8434480ec,0xd3b09f34480ec214,0xfc25474ec28cd11,0x47455203f0ec3448,0x52480fc245352025,0xe948ec28c7217438,0x43b52440a31c85d0,0x5d0f148ec28c7217,0x21743e523b0a31c8,0x1c85d10948ec28c7,0x10163f0a3253b09f,0x94ec33894ec2d495,0x8c7d344f059203b0,0x7523b0a3238d0ec2,0x17548ec28c721745,0xc868433b0a31c866,0xa31c86a43440a31,0x440a3238724344]) (lf 44 [0x8c981c85d0cc1170,0x3343b0df27cd1102,0x894ec37c9510338a,0x15440ec338d11038,0x55103b0a32390d10,0x31c85d0d83561440,0x28c7217445523f0a,0xf0a31c86a17548ec,0xc153f0ec28c72433,0x28c72174390d984f,0xb0a31c85d11548fc,0x8ec28c7217448523,0x523f0a32385d1354,0x38d0ec3387217450,0xc7217452523b0a32,0xa31c85d15948fc28,0xc338721745c523b0,0x5d523b0a3238d0e,0x721950cfc28c7219,0xc28c7219d0cec28c,0x494fc27c721a90cf,0x4f059203f094fc2d,0x721b90cfc28c7d34,0xc28c8a1c90cfc28c,0xb5253f09f238d0f,0x8d13c16480fc253f,0xfc28c9c343f0a325,0xf0ce253f0c727cd0,0xc31ca3343b0db253,0xf])) (br [v17,v54,v93,v142,v236,v252,v288] (lf 44 [0x2ca31c85d0d81170,0xc37494ec36c94fc3,0x534574592d3f094f,0x3b0c72e0d0fc338b,0xec36cc7343b0ce25,0xf0ec32cd0fc3b094,0x53f0e2338d0fc153,0x5253f0f025430ec2,0x92016440fc253f0f,0xc34534593c164e45,0xfc34574592d3f0e,0x1f50d5d4f0952d48,0xf0ce28cd0fc28c8e,0xe2150cfc3b0ce343,0x3b0a32290cfc28c8,0xa32608e433f054fc,0xb094ec2e09f343f0,0xc253b0b828cd0fc3,0xf5253f0f025430e,0x593916440fc253f,0x3f0ec2d4d14d164f,0xfc3b0ce34]) (lf 44 [0xf0ec2385d0d81170,0xf0915d164f059203,0xa31c86a18d493c3,0xfc3b0a31c867523f,0x8c721a868523f054,0xfc28c721a948fc2,0x480fc3b0d14d1648,0xa32387252480fc24,0x4480fc3b0d1203f0,0xfc338a343480fc2,0x3390d2d480fc3448,0xd203f091203f0ec,0x3f0cd2d480fc3b1,0x1c86a17442614b52,0x8c721a85d613f0a3,0xa32387252440fc2,0x103f0ce28d0d103f,0xf091103f0ec3390d,0xfc3b0a323949103,0x5c1270440fc2444,0x750d203b0720d824,0x85d0d9491028c721,0xec28c8e343b0ce1c,0xc28c72174360cd84,0x1c8360901704dc0e,0x40a31c85d43480ec,0xec3387217436524,0xd824613b0a3238d,0x5c14703f0a31c85d,0x50d203b0720d8240,0x5d0d9491028c7217,0xc28c8e343b0ce1c8,0x28c721743609184e,0xfc])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g7 : t6g7.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g8 : BankTree := (br [v23,v32,v54,v93,v147,v163,v236] (br [v22,v54,v93,v114,v206,v236] (lf 43 [0x8c72174360cc1470,0x83609017055c0ec2,0xa31c85d43480ec1c,0xc338721743652440,0x824613b0a3238d0e,0x16703f0a31c85d0d,0xd203b0720d82405c,0xd9491028c721750,0x8c8e343b0ce1c85d,0xc721743608184ec2,0x721743609184ec28,0xec58ec28c94ec27c,0xb0b52544058fc163,0x53b0ce253b0ba253,0x44f0592616480ec2,0xa31fcd0ec28c7d3,0x1810cec28c8e343b,0x8c721850cec28c72,0xd203b07218d0cec2,0x3b091203b0a31c90,0x7217442524985920,0x31c85d11948ec28c,0x28c7218c5d523b0a,0x55103b0a31c90d10,0x31c85d0d83261440,0x1c85d0d833613b0a,0xc86317436613b0a3,0xcec28c8e343b0ce1,0x1c90cec28c721a90,0xb0ce28cd0ec28c8e,0x3]) (lf 44 [0xb0ce1c85d0d81660,0xa18d48ec28c8e333,0x6c17703b0a31c86,0x750d203b0720d824,0x85d0d9491028c721,0xec28c8e343b0ce1c,0xc3387d1743607184,0x1d613b0b5238d0e,0x7d343b0b51c85d08,0xc1c84209148ec28c,0x3b0b51c86843480e,0xd0ec3387d1743652,0xd0801e613b0b5238,0xd824523b0a31c85,0x8c721750d203b072,0xce1c85d0d949102,0x8184ec28c8e343b,0x750d203b0720d82c,0x8420d9491028c721,0xaf1c85d43480ec1c,0xb0b5253b0b2253b0,0xb0d72540c58fc163,0xe4d14516498ec253,0x4ec27c7d343b0a31,0x503163f058ec28c9,0x894ec32c94ec2d49,0x4f059203b094ec33,0x343b0b5228d14516,0xec2d48e])) (br [v23,v35,v66,v93,v114,v163,v236] (lf 44 [0x8c93174360801770,0xcec28c721810cec2,0x19d0d203b07218d0,0xb0a31f4d0ec2d472,0x534480ec1f472433,0x499203b0d1203b0b,0xd0ec2d4721743a52,0x21743e523b0a31f4,0x1c85d10948ec28c7,0xfc163b0a3253b09f,0xec2d495101640c58,0x94ec33894ec32c94,0x8c7d344f059203b0,0xe343b0a3228d0ec2,0x28c7219d0cec28c8,0xb0b51c85d11d48ec,0x317548ec28c7d343,0x1f47243440a31c86,0xd0ec2d49834440a3,0x2d4a3343b0a3278,0x7d43440ec2d4d11,0xec28c9e343b0a326,0xd82161440ec28cd0,0xc7d343b0b51c85d0,0xa31c85d10948ec28,0x51c85d0d822613b0,0x948ec28c7d343b0b,0x23613b0a31c85d10,0xd343b0b51c85d0d8,0xec28c7]) (lf 44 [0x8c721744208c1770,0x720d82c09184ec2,0x1028c721750d203b,0x43b0b51c85d0d549,0x83e0d948ec28c7d3,0x721744243480ec1c,0xb072344e0ec253ac,0x44095203f0951d3,0xd0c9f1f45d1350d2,0x5d1690d203b07213,0x4480ec1f4d1453b0,0x5d16d0cec2d4853,0x43480ec1c8d13c3b,0xe0ec253ac7218c5d,0xd1c8d0ec2d471344,0x4fc163b0aa253ac7,0x54d163f058ec2bc9,0x894ec2c494ec2c09,0x58fc163cc58ec2c,0x3b0b4253b0b32544,0x3b458ec163acb525,0xc5900163cc58f116,0xec2d895371640])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g8 : t6g8.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g9 : BankTree := (br [v23,v36,v54,v93,v130,v236,v325] (br [v23,v36,v54,v93,v125,v163,v235] (lf 43 [0xe872174360901770,0xc30494ec2f094ec2,0x8f43ac94ec35c94e,0x8f7163d0ec255145,0x6164905923164705,0x6514594416504592,0x451459263f095551,0xb51d0d0ec2d4733,0x1d8d0ec2d475343b,0xd0ec2d477343b0b5,0x63b0a3253b09f1e4,0xc89510163f058f31,0xc33894ec2d494ec2,0x4164f059203b094e,0xc7b343b0a31e8d14,0x343b0a31f0d0ec28,0x4d163f058ec27c7d,0x94ec28494ec28095,0xec288]) (lf 44 [0x8c7d174360901770,0xc458ed163b058eb2,0x59031640058f3163,0xb0a5253b0a4254dc,0x53b0a7253b0a6253,0x2253b0af253b0a92,0xbf253f0b5253b0b,0x3b0cb253b0c7253b,0x3b058eb153b0d825,0x3bcec25514593c16,0x4592616474591b16,0x945165045938164b,0x3165745955165405,0x5164f059203f0956,0xa31f8d13c440954,0x200d0ec28c7f343b,0xec28c8134514ec])) (br [v23,v36,v54,v99,v114,v236,v285] (lf 44 [0xb082174360901770,0x6343b0b520cd1453,0x3b0b5228d0ec28c8,0xec2c894ec2bc8e34,0x933451459263b094,0x53b0b5250d0ec28c,0x1453b09834514ec2,0xcd145164f0ec278d,0x413b0a334504ec27,0xd141164e0ec2bcd1,0x14e0ec344e0ec2d4,0x22550455454e4954,0x3b0b51c85e435154,0x7217d0cec28c7d34,0xc27c721810cec2d4,0xc163cc58ec28c94e,0x5253b0b22544058f,0xec253b0ce253b0b,0xc79344f059241648,0x343b0a31f4d0ec28,0xb0721850cec28c8e,0x243480ec1f4d1263,0x1c863433b0a31c86,0x5349f]) (lf 44 [0xb07218c360901770,0x5480fc254b4591d3,0xd203b08e34481102,0x1f4d0ec2d47219d0,0x80ec1f468433b0a3,0xd34498ec1c86a434,0x3b0721c10d203b07,0xd1203b0791c90d20,0x5480fc25474ec1f4,0xec2d48434481102,0x3b09e34480ec220d,0xaf34490ec28cd120,0xb0b234480591d3b0,0xd3b0b53449059203,0x12044095203f0951,0x474ec34480ec3a8d,0x1649859244809523,0x4905555165145935,0x164b526254992525,0x26480fc3453c594d,0x8c794349920440d1,0xd43480ec24480ec2,0x28c8434480ec2007,0xec])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g9 : t6g9.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g10 : BankTree := (br [v23,v36,v66,v93,v114,v272,v288] (br [v23,v36,v66,v93,v114,v159,v240] (lf 43 [0xb0851f4360901770,0x834480ec238d1203,0x474ec27cd1203b09,0x1d3b0911d3b0a334,0x3752534593948095,0x31f4d0ec2d472174,0x2d47217438523b0a,0x3a523b0a31f4d0ec,0xd0ed49203b072108,0x28c7d343b0b51c85,0xb0b51c85d0f148ec,0xd0f948ec28c7d343,0x3b0a3253b09f1c85,0x45910163f058f316,0x3b0b5253b0b22545,0x16480ec253b0ce25,0x7d343b0a31e4d13c,0x33b0a3238d0ec28c,0xc72433b0a31c8604,0x52480ec24480ec28,0x148ec28c721743f,0x441523b0a31c85d1,0x4710948ec28c7217,0x21744d43480ec1c8,0x45a434e4a32527c7,0xa31c45d434f0ec17,0xec27c72343b0]) (lf 44 [0x7c72174420901770,0x345910163f058f02,0x53b0a1253b0a0255,0xc163aca3253b0a22,0x63c458ee163b458e,0x6859031640058f31,0x9494ec2909537164,0xc29c94ec29894ec2,0x4ec2bc94ec2a494e,0xc94fc2d494ec2c89,0x32c94ec31c94ec2f,0xec360951033894ec,0x254f058ec163ac54,0x16474591b163bcec,0x5145938164b45926,0x480fc25574595016,0x13c16])) (br [v23,v36,v66,v114,v236,v272,v288] (lf 44 [0x4072174420901770,0xc28c73344f059204,0xc75343b0a31d0d0e,0x343b0a31d8d0ec28,0xb0a31e4d0ec28c77,0xc28c94ec27c7d343,0x4ec33894ec2d494f,0x145164f059203b09,0x28c83344f0ec200d,0x8e343b0a3228d0ec,0xd4951028c94ec27c,0x3b094ec33894ec2,0x3250d15d164f0592,0x8d13c3b098343b0a,0x383b09f344f0ec27,0xe0ec244e0ec28cd1,0x31c85e434f139254,0x3b0a31c860433b0a,0x6743480ec1c86143,0xc1c868433b0a31c8,0x480ec1c86a43480e,0x85343b0a32107243,0x4480ec260d1203b0,0x4ec28cd11d3b09f3,0x481102547]) (lf 44 [0x40ec1c8420901770,0x4535202547455204,0xc721744652481102,0xa31c85d12948ec28,0x28c7d1744d523b0,0x440a31c85d13d491,0xd0ec2d4721745752,0x217459523b0a31f4,0x1c85d16d48ec28c7,0x8c721805d52440a3,0x51027c7218d0d102,0x592044095103389,0x1990d1028c8e344f,0xb0a31f4d0ec2d472,0x433b0a31c86b433,0x1e47243440a31c87,0x951027c7d34440a3,0xf059204409510338,0x3278d11028c88344,0x495102bc9f34440a,0x28cd0ec3a095102d,0xe825440b225440af,0x991025440ea253b0,0x53b0df2bcd145164,0x234440ec253b0e82,0xcb53444055103b0b,0x1102e])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g10 : t6g10.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g11 : BankTree := (br [v23,v47,v66,v93,v114,v163,v236] (br [v23,v36,v99,v114,v236,v272,v288] (lf 43 [0x38b51c85d0901770,0x73b094ec37c95103,0x5103f095103c0951,0x4592044095104149,0xec34534593c164e,0x4811034514592644,0xa31e50d454f09526,0x7d4344055103b0,0x11028c8534440a32,0x37c9f34440a3238d,0xdf28cd1103b094ec,0x40f02545cec253b0,0x54410525440fc254,0x4534593c164e5102,0xec338d1103b0b53,0x4f05920440ec3444,0x2390d3c440914516,0x40ec2d4d1102d4a3,0x5103b0a31c860524,0x28c7218c61524405,0x40a31c86a18d4910,0xd164811028c72434,0x14]) (lf 44 [0x40ec1c8630901770,0xd1c9492044091204,0x440ec344811028c7,0xb528d0d204409120,0x349920440d120440,0x11024481103b0b54,0x3349920440ec4348,0x7436095852648110,0xa31f4d0ec2d4721,0xec28c7217442523b,0xc2d4721743609984,0x827613b0a31f4d0e,0x7d343b0b51c85d0d,0x31c85d10948ec28c,0x1c85d0d828613b0a,0x84ec28c7d343b0b5,0xec2d472174360a5,0x17442523b0a31f4d,0x74360a984ec28c72,0x85d10948ec28c721,0x5d0d82b613b0a31c,0x53b0b2253cca31c8,0xec28c79343b0b52,0x1c860433b0a31f4d,0x8c721743e523b0a3,0xa31c85d10948ec2,0xa31c85d0d82c613b,0xb0ce253b0cb2540c,0x3238d0ec28c8a343,0x3b0a31c867433b0a,0xb0ce1f45d0d82d61,0x60bd84ec2d48e343,0x1f4d0ec2d4721743,0x3b0a3])) (br [v23,v54,v57,v93,v125,v163,v236] (lf 44 [0x8c72174420bc1770,0x72108360cd84ec2,0xec2bc721750d203b,0x94fc2d494ec2c894,0x8c793451459263b0,0x3253b09f1f4d0ec2,0xce253b0b5253f0a,0x4593c16480ec253b,0x1810cec2d48e3451,0xb07218d0cec28c72,0x1203b07d1c90d203,0x480ec34480ec2d4d,0xb0a31c85d0f94926,0x4ec27c7217442523,0xb52544058fc28c9,0x480ec253b0ce253b,0x343b0a31f4d13c16,0x74360d584ec28c8e,0xa31f4d0ec2d4721,0xec28c7217441523b,0x23b0a31c85d10948,0x90cec28c7218c5d5,0xa31f4d0ec2d4721a,0x43b0a31f472433b0,0xcec2d490ec2d4a33,0x1a863523b0a31f4c,0x74390d984ec28c72,0xec2d4721]) (lf 44 [0x8c7d174390d81770,0xce1f45d0e948ec2,0xf948ec2d48e343b,0x8c8e343b0ce1c85d,0xc71c85d10948ec2,0x440ce253b0cb253b,0x1f4d15d164b4ec25,0xd0ec28c8a343b0ce,0x5440a3253b09f238,0xc253b0ce253b0b52,0x743574593c16480e,0x1c86a433b0a31c86,0x80ec2387243480ec,0x3b0d1203b0ce344,0x3387d17447524b52,0x4d523b0b5238d0ec,0x5238d0ec3387d174,0x338721744f523b0b,0x52523b0a3238d0ec,0x31f4d0ec2d472174,0x3387d1745a523b0a,0x5b523b0b5238d0ec,0x3238d0ec33872174,0x338721805d523b0a,0x61433b0a3238d0ec,0xc2d48e343b0ce1f4,0xc94ec31c7218d0ce,0x3b0951033894ec32,0x12d])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g11 : t6g11.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g12 : BankTree := (br [v23,v54,v93,v125,v148,v206,v236] (br [v23,v54,v93,v114,v138,v181,v236] (lf 43 [0xb07218c5d0d81770,0xa343b0ce1f4d15d3,0x3b09f238d0ec28c8,0x253b0b525440a325,0x2616480ec253b0ce,0x721910d5d164f059,0x33b0a31f4d0ec2d4,0xc7d343b0b51c8674,0xec3387d1a10cec28,0xc86a433b0b5238d0,0x5253b0b2253b0af1,0x14516498ec253f0b,0x27c7d343b0a31e4d,0xec2d494fc28c94ec,0x59203b094ec33894,0x8e34514593c164b4,0xc2d4721b90cec2d4,0x870433b0a31f4d0e,0xec28c8e343b0ce1c,0xf4d0ec338791c90c,0xe253b0cb253b0c71,0x15d164b4ec25440c,0x3b0ce220d]) (lf 44 [0xd48a1c85d0d81770,0x2253b0af238d0ec2,0x8ec253f0b5253b0b,0x3b0b5258d1451649,0xce278d0ec2d49c34,0x3894ec31caf343b0,0x6253b0ce2c8d0ec3,0xc94ec31cb5343b0d,0x44058fc33894ec32,0x164b4ec253b0dd25,0xce343b0d732cd15d,0x1459263b094ec3a8,0xd514952d498ec345,0x8d0ec28c8e1e50d5,0xec338a3343b0a324,0x38801f50cec33890,0x5343b0ce208d0ec3,0x3b0ce220d0ec3388,0x9f238d0ec28c8a34,0x9510163f0a3253b0,0xb094ec33894ec2d4,0x745945164f059203,0x5])) (br [v23,v54,v93,v138,v163,v181,v236] (lf 44 [0x38941f45d0d81770,0x8343b0a3258d0ec3,0x3b0a3270d0ec3389,0xc727cd0ec3389e34,0x1ca3343b0ce253b0,0xc33894ec32c94ec3,0x92d3b094ec37494f,0xcd0ec338b5345745,0x243b0c7243b0ce2e,0x94ec360ce343b0cb,0x9094ec38894ec374,0x63d458f03b094ec3,0x4059081641458fc1,0x5939164b45920164,0x4d165145942164f0,0x203b0d1631657459,0x555d4f0952d154b5,0x33b0b52388043574,0x888433b0b5238854,0xa324c8a433b0a323,0x3b0]) (lf 44 [0xd4a32285d0d81770,0x42390cec2d490ec2,0x3b0b5258d0ec2d49,0xb5268d0ec2d49834,0x78d0ec2d49c343b0,0x4ec2bc9f343b0a32,0x3b0af28cd0ec2d49,0x25440b5253b0b225,0x4516498ec253b0ea,0xd0ec2c890ec2bc91,0x53b0bd253b0bb2d4,0x2253b0d8253b0ce2,0xec253b0ea253b0e,0x8fc163e058f5163c,0x6164805910164145,0x6514593c164e4592,0x8c595d16564594d1,0x54985526480ec345,0xa1814945155153c2,0x3b0a31c86])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g12 : t6g12.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g13 : BankTree := (br [v23,v66,v93,v110,v114,v163,v236] (br [v23,v54,v106,v114,v236,v288,v294] (lf 43 [0x8c721b4600d81770,0xec28c8e1c90cec2,0x3b0ce243b0ce28cd,0x6318548ec28c8e33,0xc28c8e343b0ce1c8,0x3b0a31c86718d48e,0xa3253b09f1c86a43,0x94ec2d49510163f0,0x9859203b094ec338,0x8c7d344f0592d164,0xe433b0a3238d0ec2,0x23872433b0a31c86,0xd12d3b0a334480ec,0x34592d16480ec338,0x34b4552d480ec345,0x14d16480ec28c8e4,0x1c86f19d49203b09,0xb0a31f472433b0a3,0xc2d490ec2d4a3343,0x868523b0a31f4cce,0xa31f4d0ec2d4721a,0xc28c721c06a523b0,0xcd1203b07d1c90ce,0x203b0b534498ec28,0x14d1649859]) (lf 44 [0x80ec1c86a0d81770,0xc28c7d4349855264,0x9203b0914d16480e,0x34480ec2387d1c94,0xb5203b0d1203b0ce,0xc34480ec2d48e434,0x498ec28d0d26480e,0xd1203b0ce2d50d2d,0x3b0ce434b5203b0,0x4b526480ec434992,0xa32387d524b52624,0xe585203b091203b0,0x984ec28c72174420,0xd0ec33872174420e,0xa1743e613b0a3238,0x23872433b0a31c86,0x90ec338a3343b0a3,0x13b0a3238ccec338,0x3b0a31c86a174416,0xb0ce1c85d11c4261,0xd14948ec28c8e343,0x1905d523b0a31c85,0x8c7219d0cec28c72,0xec338721a10cec2,0x1c86a433b0a3238d,0x10163f0a3253b09f,0x94ec33894ec2d495,0xd13c164b459203b0,0xc28c8e343b0a31f4,0xe])) (br [v23,v93,v125,v142,v163,v236,v272] (lf 44 [0x8c721b85d1081770,0x51028c8e1c90cec2,0x3b0ce260d0ec3389,0xc728cd0ec31c9f34,0xb0c724440ce253b0,0x544059053b0ce343,0x4ec338a32390d101,0x59053b094ec3889,0xd48ec33891101544,0x67423b0a31c86a18,0x21a868523b0a31c8,0x1c8701a948ec28c7,0x80ec28c72433b0a3,0x7585203b0914d164,0x90d1028c721a8631,0xce28cd11028c8e1c,0x4055103b0ce34440,0x15440ec28c8e434,0x440a31f4721a9491,0xec2d4d1102d4a334,0x2440ec28c7d43440,0xcd11028c8e1f4725,0x103b0ce34440ce28,0x40b528c8e4344055,0x528d0d103b0b5344,0x3b0ce2d50d10338b,0x4405510]) (lf 44 [0xb0a32387d1741770,0xc338a34344055103,0x949103b0ce33440e,0x1015440ec2d4a323,0xa86361440ec2d4cd,0x11015440ec28c721,0xb51c85d0d824061c,0x65c0ec28c7d343b0,0x3b0b51c85d0d8240,0xc0ec28c721744252,0xa31f45d0d824069,0xec28c7217442523b,0x31c85d0d82406dc0,0x3b0a31c861433f0a,0xb0a31c85d0d83361,0x472174360901c703,0x433f0a31f4d0fc2d,0x7442523b0a31c860,0x4360cd84fc28c721,0xa31f4d0ec2d47217,0xc28c7217442523b0,0x1c85d0d824075c0e,0x84fc28c7d343f0b5,0xec28c72174420cd,0xa31c85d0d824079c,0x31c85d0d833613f0,0x174360901f703b0a,0xb0a31f4d0ec2d472,0xec28c7217442523,0xb51c85d0d824081c,0xb184fc28c7d343f0,0xd84fc28c72174360,0xd0ec2d472174360b,0x217442523b0a31f4,0x174420cd84ec28c7,0x8c5d0d984ec28c72,0xc7d1c90cfc28c721,0x343f0b528cd0fc28,0xfc3b0b5])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g13 : t6g13.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g14 : BankTree := (br [v36,v54,v93,v114,v178,v236,v252] (br [v36,v54,v90,v93,v114,v181,v252] (lf 43 [0xf0b51c85d0d82060,0xc153f0ec28c7d433,0x1c85d0d82c091c0f,0xc85d0d82d613f0a3,0x8fc28c7d343f0b51,0x613f0a31c85d1094,0x43b0b51c85d0d82f,0x85d10948ec28c7d3,0x5d0d833613b0a31c,0x43f0b5253b0af1c8,0xcec2d494fc28c7d3,0x18d0cec28c721810,0xc85d0f949203b072,0xc7217442523b0a31,0x44058fc28c94ec27,0x253b0ce253b0b525,0xa31f4d13c16480ec,0x7548ec28c8e343b0,0x83661440a31c8631,0x7d343f0b51c85d0e,0x51c85d10948fc28c,0xd48fc28c7d343f0b,0xb5253b0b21c85d11,0xf4d0ec28c79343f0,0xa31c860433f0a31,0xfc2d4721744d523b,0x744e523f0a31f4d0,0xa31f4d0fc28c721,0xfc28c721744f523f,0x43b0b51c85d14148,0xec28c7d3]) (lf 44 [0xd4721745a0d82470,0xb523f0a31f4d0fc2,0x17148fc28c721745,0x8c7d343b0b51c85d,0xa31c86017548ec2,0x343f0b51c861433f,0x7c7218d0cfc28c7d,0xc2d494fb28c94fc2,0xc1649859203f094f,0x868433f0a31f4d13,0xfc28c7d343f0b51c,0xf4d0fc2d4721a90c,0xa31e472433f0a31,0x2d494fc27c7d343f,0x164f059203f094fc,0xb5253b0b2200d145,0x20d0fc2d485343f0,0xfc2d48e343f0a32,0x2bc9f343f0b5260d,0xaa28cd0fc2d494fc,0xf0b2253f0af253f0,0xa8d14516498fc253,0xc153f0ec253f0b52,0xec253b0b82bcd0f,0xfc153f])) (br [v36,v54,v93,v125,v159,v184,v236] (lf 44 [0xb0b21c85d0d82470,0xc2e0b5343f054fc3,0x4fc2f494fc2ec94e,0x894fc36094fc3389,0x3c094fc3a894fc38,0xfc3e094fc3d494fc,0xff163f858fd3f094,0x16440590c1641458,0x4e4592616480591a,0x4594816514593c16,0x498fc3b0d1521653,0x15499203f0d14516,0x4351455454f09526,0xcfc153f0ec28c79,0x3208d0fc28c801f5,0xd0fc28c85343f0a,0xfc28c8e343f0a322,0x8c98343f0a3250d0,0xf343f0a3278d0fc2,0xfc28c9]) (lf 44 [0xe09f1f45d0d82470,0x43f054fc3b094ec2,0x4ec2e094fc2d4a33,0x894fc33894fc2ec9,0x3d494fc3c094fc38,0x163f858fd3f094fc,0x4685910164305905,0x8593c164e4592016,0x94a1652059451650,0xec2d4d152165345,0x3f0ec338d0fc153f,0x164f059203f0ec34,0x154f055203f09145,0x48fc3b0b52390d45,0x3343b0a320072181,0xc61523f054fc3b0a,0x6a18d48fc28c7218,0xc28c72433f0a31c8,0xc34548594d16480f,0x1203f0e])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g14 : t6g14.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g15 : BankTree := (br [v51,v54,v93,v125,v163,v236,v252] (br [v47,v66,v93,v114,v163,v236] (lf 43 [0x80fc1c8630d82460,0x1203f0a31f472524,0x480fc24480fc3b0d,0xfc34480fc2d4a343,0x3f0ec2d50d26480,0xfc3b10d203f0912,0x61499203f0cd2648,0x13b0a3200721743e,0x3b0a31c85d140426,0x48ec28c721745c52,0x3433f0a31c861175,0x1f472433f0a31c86,0xd0fc28c80343f0a3,0xc2d4a3343b0b827c,0xfc2ec94ec2e094f,0x50cfc153f0ec2d4d,0x613f054fc3b0a31f,0x2440fc28c7218c5d,0xd0d103f0a31f4725,0xec2d50d103f0b528,0xf549103f091103f0,0xfc24440fc3b0a31,0x72174360cc2a7044,0x31c85d10948ec28c,0x174360bc2c703b0a,0x74360cd84ec28c72,0x8330b5c0ec28c721,0x2f703b0a31c85d10,0x8ec28c72174420d8,0x433b0a31c8631754,0xd4a3343b0a31f472,0x31f4ccec2d490ec2,0x3b0a]) (lf 44 [0xb0a31c85d1082f60,0xc7218c5d0d832703,0x5d108340cdc0ec28,0xd0f836613b0a31c8,0x17442523b0a31c85,0x58fc28c94ec27c72,0xb0ce253b0b525440,0xf4d13c16480ec253,0x8ec28c8e343b0a31,0x343b0b51c85d11d4,0xc85d13d48ec28c7d,0xc721745b523b0a31,0xa31c86017548ec28,0x43b0b51c861433b0,0xc7218d0cec28c7d3,0x44058fc28c94ec27,0x253b0ce253b0b525,0x344f0592616480ec,0xb0a3238d0ec28c7d,0x2433b0a31c870433,0x3b0b5253f0a31f47,0xaf27cd0ec2d48034,0xd494ec2bca3343b0,0xc2d4d0ec2bc90fc2,0xd433f054fc163d4e,0x3b0bb253b0b528c7,0x3d4ec25])) (br [v51,v66,v93,v114,v163,v236,v268] (lf 44 [0xb0a31f45d0d83370,0x23b0b5243f054fc3,0xc61523b0a31c8604,0x6a18d48ec28c7218,0x31c86e433b0a31c8,0x480ec28c72433b0a,0xe985203b0914d16,0xf944ec28c7217442,0xc42613b0a31c85d0,0x47523b0a31c85d10,0xd12548ec28c72174,0x1744b523b0a31c85,0xc85d13148ec28c72,0xc721744d523b0a31,0xa31c85d16948ec28,0xc28c721845d523b0,0x10cec28c7218d0ce,0x721a90cec28c721a,0xc28c721b90cec28c,0x90cec28c721c10ce,0xa3200d0ec28c7d1c,0x38d0ec28c85343b0,0xec28c96343b0a32,0x28c9e343b0a3260d,0xec153b0a327cd0ec,0xb0bb253b0b528cd0,0x53b0dd253b0ce253,0xc253b0ea253b0e22,0x5163f058f5163c0e,0x10]) (lf 44 [0xb0a31c85d1083370,0x80591716440590c3,0x554d164f05939164,0x90ec2d49110153f0,0xf055203b090ec338,0x3238ccec28c7d334,0x1a86317436703b0a,0x8c8e1c90cfc28c72,0xe343f0ce28cd0fc2,0x3b0a32390cfc3b0c,0xf0a31f4721a948fc,0xc2d4d0fc2d4a3343,0xa31f50cfc153f0e,0x1f472523f054fc3b,0xf0ce28cd0fc28c8e,0x32390cfc3b0ce343,0x3f0ec2d4d0fc2d4a,0xfc338b528d0cfc15,0xf054fc3b0ce2d50c,0x4fc3b0a32387d523,0x3f0ec338a3433f05,0x523f0ec338ccfc15,0xd4ccfc3b0b528c8e,0xc721a863613f0ec2,0xfc153f0ec28])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g15 : t6g15.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6_0 : BankTree := (br [v20,v51,v54,v93,v114,v163,v236] (br [v17,v23,v54,v106,v125,v236,v288] (br [v17,v23,v36,v54,v114,v272,v285] (br [v13,v23,v93,v114,v142,v163,v272] t6g0 t6g1) (br [v17,v23,v53,v114,v236,v288,v301] t6g2 t6g3)) (br [v17,v36,v54,v106,v114,v252,v288] (br [v17,v23,v93,v142,v163,v272,v273] t6g4 t6g5) (br [v17,v51,v54,v93,v142,v236,v349] t6g6 t6g7))) (br [v23,v54,v93,v99,v114,v236,v349] (br [v23,v36,v54,v125,v133,v236,v288] (br [v23,v36,v54,v93,v114,v186,v236] t6g8 t6g9) (br [v23,v36,v93,v114,v181,v206,v272] t6g10 t6g11)) (br [v32,v54,v93,v114,v181,v252] (br [v23,v54,v96,v109,v114,v163,v236] t6g12 t6g13) (br [v36,v54,v99,v114,v252,v288] t6g14 t6g15))))
theorem safe6 : Safe 6 t6_0 := certify 5 t5_0 t6_0 safe5 (mergeOK (p := [v20,v51,v54,v93,v114,v163,v236]) (mergeOK (p := [v17,v23,v54,v106,v125,v236,v288]) (mergeOK (p := [v17,v23,v36,v54,v114,v272,v285]) (mergeOK (p := [v13,v23,v93,v114,v142,v163,v272]) vfy_t6g0 vfy_t6g1) (mergeOK (p := [v17,v23,v53,v114,v236,v288,v301]) vfy_t6g2 vfy_t6g3)) (mergeOK (p := [v17,v36,v54,v106,v114,v252,v288]) (mergeOK (p := [v17,v23,v93,v142,v163,v272,v273]) vfy_t6g4 vfy_t6g5) (mergeOK (p := [v17,v51,v54,v93,v142,v236,v349]) vfy_t6g6 vfy_t6g7))) (mergeOK (p := [v23,v54,v93,v99,v114,v236,v349]) (mergeOK (p := [v23,v36,v54,v125,v133,v236,v288]) (mergeOK (p := [v23,v36,v54,v93,v114,v186,v236]) vfy_t6g8 vfy_t6g9) (mergeOK (p := [v23,v36,v93,v114,v181,v206,v272]) vfy_t6g10 vfy_t6g11)) (mergeOK (p := [v32,v54,v93,v114,v181,v252]) (mergeOK (p := [v23,v54,v96,v109,v114,v163,v236]) vfy_t6g12 vfy_t6g13) (mergeOK (p := [v36,v54,v99,v114,v252,v288]) vfy_t6g14 vfy_t6g15))))
def t7g0 : BankTree := (br [v13,v23,v36,v54,v93,v121,v163,v236] (br [v6,v17,v51,v54,v93,v114,v163,v236] (lf 59 [0xc836090170440080,0xa31c85d44480ec1,0xec33872174365344,0xd824623b0a3238d4,0x833623f0a31c85d0,0x17713b0a31c85d0d,0x4ec2d47217436090,0x17442533b0a31f4d,0x5c1100600ec28c72,0x511203b0720d8240,0x5d0d94d1028c7217,0xc28c8e353b0ce1c8,0x28c721743609188e,0x8c72174360cd88fc,0x85d0d82405dc4ec2,0xec28c7d353b0b51c,0x3b0a31c85d1094c,0x1c83609017044028,0x40a31c85d44480ec,0x4ec3387217436534,0xd824623b0a3238d,0xd833623f0a31c85d,0x17713b0a31c85d0,0xd4ec2d4721743609,0x217442533b0a31f4,0x5c1100e00ec28c7,0x7511203b0720d824,0x85d0d94d1028c721,0xec28c8e353b0ce1c,0xc28c721743609188,0x28c72174360cd88f,0xc85d0d82405dc4ec,0xcec28c7d353b0b51,0x803b0a31c85d1094,0xc1c8360901704404,0x440a31c85d44480e,0xd4ec338721743653,0xd0d824623b0a3238,0xd833623f0a31c85,0x9017713b0a31c85d,0x4d4ec2d472174360,0x7217442533b0a31f,0x405c1101600ec28c,0x17511203b0720d82,0xc85d0d94d1028c72,0x8ec28c8e353b0ce1,0xfc28c72174360918,0xc28c72174360cd88,0x1c85d0d82405dc4e,0x4cec28c7d353b0b5,0x6803b0a31c85d109,0xec1c836090170440,0x3440a31c85d44480,0x8d4ec33872174365,0x5d0d824623b0a323,0x3f0a31c8]) (lf 59 [0xc85d0d8330440680,0x43609017713b0a31,0xa31f4d4ec2d47217,0xc28c7217442533b0,0xd82405c1101e00e,0x8c7217511203b072,0xce1c85d0d94d102,0x9188ec28c8e353b,0xcd88fc28c7217436,0xdc4ec28c72174360,0xb0b51c85d0d82405,0xd1094cec28c7d353,0x4408803b0a31c85,0x4480ec1c83609017,0x43653440a31c85d4,0xa3238d4ec3387217,0x31c85d0d824623b0,0x1c85d0d833623f0a,0x743609017713b0a3,0xa31f4d4ec2d4721,0xec28c7217442533b,0x20d82405c1102a00,0x28c7217511203b07,0xb0ce1c85d0d94d10,0x609188ec28c8e353,0xcd88fc28c721743,0x5dc4ec28c7217436,0x3b0b51c85d0d8240,0x5d1094cec28c7d35,0x40340c803b0a31c8,0x713b0a31c85d0d82,0x3b0720d82405c11,0x94d1028c72175112,0x8e353b0ce1c85d0d,0x21743609188ec28c,0x28c7218510fc28c7,0x8c72174360cd88ec,0x85d0d82405dc4ec2,0xec28c7d353b0b51c,0x3b0a31c85d1094c,0x1c836090170440d8,0x40a31c85d44480ec,0x4ec3387217436534,0xd824623b0a3238d,0xd833623f0a31c85d,0x17713b0a31c85d0,0x88ec28c721743608,0x8ec27c7217436091,0xcfc173cc5cec28c9,0xb5263b0b2264405,0x480ec263b0ce263b,0x13c17])) (br [v17,v23,v32,v93,v114,v152,v163,v236] (lf 59 [0xe45d0d82405c0d80,0x4ec28c7d353b0a31,0x1c860443b0a3238d,0x80ec28c72443b0a3,0x21743e53480ec254,0x1c85d1094cec28c7,0xb0a31c85d533b0a3,0xd0d82b6244059103,0xd833623b0a31c85,0x7436623b0a31c85d,0x872443b0a31c86a1,0xec338a3353b0a323,0xb0a3238d0ec33894,0xc72174360901c713,0x5d0d833091c4ec28,0xd11c36623b0a31c8,0x1c85d533b0a31c85,0xf0ec28cd4ec28c80,0x2174360cd84fc163,0x901703a00ec28c7,0x3e00ec28c7217436,0x28c7217436090170,0x74360901704200ec,0x1604600ec28c721,0xc4ec28c721743609,0xec1c8360901c05d,0x53440a31c85d4448,0x38d4ec3387217436,0x85d0801d623b0a32,0x720d824533b0a31c,0x28c7217511203b0,0x94cec28c721a1111,0x8e353b0ce1c85d0d,0x20d82408188ec28c,0x28c7217511203b07,0xb09f1c85d0d94d10,0xc5cfc173b0a3263,0x2c98ec2d49910174,0x3b098ec33898ec3,0x4ec28c7d354f05d2,0x28c8e353b0a3228d,0x10ec28c7219d10ec,0x3b095203b0a31c9,0x3b0a31c85d0e94d2,0x4cec28c721744253,0x3b0a31c85d11d]) (lf 60 [0x60721742005c1180,0x9103b0a3353b0a32,0x1c85d0d821624405,0xc85d0d822623b0a3,0x85d0d823623b0a31,0x360b424623b0a31c,0x31c85d44480ec1c8,0x3b0720d83353440a,0x4d1028c721751120,0x6533b0a31c85d0d5,0x10911203b0720e83,0xb07211d11203b072,0x89f1c85d13511203,0x480ec1c8d53928c9,0x72354f0ec1745a44,0x43b0a3214d5203b0,0xc72353b0a31c45d4,0x5cfc173c05cec27,0x498ec280994d1744,0x28c98ec28898ec28,0x3c45cee173b45ceb,0x85d03174005cf317,0x498ec29099371746,0x29c98ec29898ec29,0xec2bc98ec2a498ec,0x98fc2d498ec2c898,0x2c98ec31c98ec2fc,0xc360991033898ec3,0x64f05cec173ac58e,0x74745d1b173bcec2,0x138174b45d261])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g0 : t7g0.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g1 : BankTree := (br [v17,v23,v36,v93,v114,v163,v272,v273] (br [v17,v23,v36,v54,v114,v236,v240,v288] (lf 59 [0xc85d0d82405c1180,0x65745d5017514ec1,0x440993c17480fc2,0x4ec28c73354f05d2,0x28c75353b0a31d0d,0x77353b0a31d8d4ec,0x53b0a31e4d4ec28c,0x8fc28c98ec27c7d3,0x98ec33898ec2d49,0xd545174f05d203b,0xec28c83354f0ec20,0x7c8e353b0a3228d4,0xc2d4991028c98ec2,0xd203b098ec33898e,0xa3250d55d174f05,0x27cd53c3b098353b,0x95383b0a3354e0ec,0x79113c4e499383b0,0xc7217d10ec28c721,0xec28c7218110ec28,0x8d11203b07218510,0xc7219d11203b0721,0x203b0721a110ec28,0xc911203b0721a911,0xec200d5203b07d1,0x214d4ec28c843548,0xd5203b08e35480ec,0xd3b09f35480ec260,0x91d3b0a3354805d1,0x4d52044099203f09,0x203b0bb35480ec2d,0xb0e235480ec338d5,0x1203]) (lf 60 [0xb0720d82405c1180,0xc26480f526480f03,0x110264810526480f,0x85d25480991d1648,0xd39174b45d2c1749,0x1753c5d4d174f05,0xd2044095203f0955,0x533b0a31c85d0dd4,0xe94cec28c7217438,0x43b53440a31c85d0,0x5d0f14cec28c7217,0x21743e533b0a31c8,0x1c85d1094cec28c7,0x10173f0a3263b09f,0x98ec33898ec2d499,0x8c7d354f05d203b0,0x7533b0a3238d4ec2,0x1354d1028c721744,0x745753440a31c85d,0x85d1694cec28c721,0x721845d53440a31c,0x28c7218d111028c,0x110ec28c72199111,0x721a9111028c721a,0x28c7d1c9111028c,0xc8535440a3200d51,0x35440a3238d51028,0x40a327cd51028c98,0x6440ec263b0df264,0xb26440b528cd5101,0xdf26440ce26440b,0x45cec26440e2263b,0x26440f526440f026,0x4410526440fc])) (br [v17,v23,v54,v90,v93,v142,v163,v236] (lf 59 [0x8c721742405c1180,0x745c5d1217445102,0xf05d39174805d1a1,0xd56a175985d4d174,0x3b0ce35440ec2d4,0xd20440ec35440591,0x13c1648110254f05,0x23911103b0a31f51,0x725344059103b0a3,0x4409520440ec28c,0x11024481103b0d12,0xa31c85d0d8256248,0x31c85d0d826623b0,0x1c85d0d827623b0a,0xc85d0d828623b0a3,0x85d0d829623b0a31,0x5d0d82b623b0a31c,0xd0d82d623b0a31c8,0x28c8e353b0ce1c85,0x8c72174360bd88ec,0xc72174360cd88ec2,0x4405cfc28c98ec27,0x263b0ce263b0b526,0xa31f4d53c17480ec,0xc910ec28c8e353b0,0xd203b095203b0a31,0x623b0a31c85d1094,0x33b0a31c85d0d835,0x8d0ec28c721a85d5,0x5d0e436623b0a31c,0x21743a533b0a31c8,0x3b0a3238d4ec3387,0xd4ec338721744253,0x217447533b0a3238,0x3b0a3238d4ec3387,0xd4ec338721744d53,0x217452533b0a3238,0x1c85d1694cec28c7,0x3b0ce]) (lf 60 [0x385d1683605c1180,0x8721845d533b0a32,0x443b0a3238d4ec33,0x8c8e353b0ce1c863,0xec28c7219110ec2,0x1a110ec28c7219d1,0xb0a3238d4ec33872,0x3263b09f1c86a443,0x8ec2d49910173f0a,0x45d203b098ec3389,0x3b0a31f4d53c174b,0x721b910ec28c8e35,0xc3387d1c910ec28c,0x885353b0ce200d4e,0x353b0a3228d4ec33,0x5cfc28c98ec27c8e,0xb0ce263b0b526440,0x745d3c17480ec263,0xe260d4ec28c96355,0xcd4ec28c9c353b0c,0x353b0ce263b0c727,0x98ec32c98ec31ca3,0xb0dd264405cfc338,0xd4d55d174b4ec263,0x4ec338bb353b0ce2,0x8d4ec32c94ec31c9,0x263b0dd263b0d833,0xec263b0e4263b0e2,0x5173f05cf5173c0,0x174805d10174205d,0x12d])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g1 : t7g1.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g2 : BankTree := (br [v17,v36,v54,v93,v114,v163,v236,v268] (br [v17,v23,v93,v114,v142,v163,v272] (lf 59 [0x38721743605c1180,0x75345d3c174e4ec3,0xd480ec35440595d1,0xd165753c264b4592,0xcd4ec28c8e1f5115,0x443b0ce253b0ce28,0x3885443b0a323880,0xec28c8a343b0a32,0x258d4ec28c942391,0xd4ec28c98353b0a3,0xc28c9c353b0a3268,0x4ec163b0a327cd4e,0x3b0bb263b0b528cd,0x263b0e2263b0ce26,0x173f05cf5173c0ec,0x4e45d20174405d05,0x45d59175345d3c17,0x894ec2d495101657,0x4f059203b094ec33,0xa31c86a18d4d5d16,0x33b0a31c867433b0,0x94cec28c721a8685,0x4d17480ec28c721a,0x8c8e1c94d203b095,0x344480ec25480ec2,0x480ec35480ec338a,0xec34480ec338d12d,0x21a85d109892d480,0x1c86a17588ec28c7,0x725344059103b0a3,0x1103b0a3238]) (lf 59 [0x8c8e1c85d05c1170,0x9103b0ce28d11102,0x55103b0ce344405,0x15440ec28c8e4344,0xc85d0d824061c510,0x43609019713b0a31,0x24069c4ec28c7217,0xc713b0a31c85d0d8,0xfc28c72174360901,0xc28c72174360cd88,0x1c85d0d824075c4e,0xc85d0d833623f0a3,0x4360901f713b0a31,0x24081c4ec28c7217,0xf623f0a31c85d0d8,0x623b0a31c85d0d82,0x23b0a31c85d0d833,0x3f0ec28c72174366,0x5d0d82d091c4fc16,0xd0d82f623f0a31c8,0xd833623b0a31c85,0xf0a3263b09f1c85d,0x3898ec2d49910173,0x54f05d203b098ec3,0xa3238d4ec28c7d3,0xec28c7217442533b,0x6440ec28c721754c,0xc721743a0d989101,0xa31c85d1094cfc28,0xc28c7217447533f0,0x3f0a31c85d1354cf,0x4cec28c721745053,0xc533f0a31c85d169,0x1754cec28c721745,0xc863443f0a31c861,0xa31c868443f0a31,0x443f0a31c86a443f,0x8c80353f0a31f472,0xe353f0a3214d4fc2,0x3f0a3260d4fc28c8,0xec2e098fc28c9f35,0xa3353f058fc3b098,0xec98ec2e098fc2d4,0xc38898fc33898fc2,0xf])) (br [v17,v51,v54,v93,v114,v163,v226,v236] (lf 59 [0x8c72174360901180,0x5263f0f026430ec2,0xcfe173f4fc263f0f,0xa174405d0c174145,0x74f05d39174805d1,0xd4d552175345d481,0xc338d4fc163f0ec2,0x5d203f0ec353f0e,0x5113c16480fc254f,0x443f058fc3b0a31f,0x8c72533f0ec28c8e,0x1203f095203f0ec2,0x480fc24480fc3b0d,0xf0ec28c721744262,0xc28c7217588fc163,0x5c5103f095103f0e,0xb0a31c85d0d8330b,0xa31c85d0d82f613,0x72174360d033713b,0x21743a0d988ec28c,0x1c85d1094cec28c7,0x8c7217447533b0a3,0xa31c85d1254cec2,0xec28c721744d533b,0x33b0a31c85d1694c,0xd10ec28c721845d5,0x721a110ec28c7218,0xc28c721a910ec28c,0x910ec28c721b910e,0xa3200d4ec28c7d1c,0x38d4ec28c85353b0,0x4ec28c96353b0a32,0x28c9f353b0a3260d,0xec2d4a3353b058ec,0x98ec33898ec2ec98,0xec374]) (lf 60 [0x8c72174360cc1180,0x5173c0ec263b0e22,0x74305d05173f05cf,0xf05d39174805d101,0x9510163f0594d174,0xb094ec33894ec2d4,0xc28c7d344f059203,0x442523b0a3238d0e,0x5d0d9c4ec28c7217,0xc163f0ec28c721a8,0x3f0ec28c8e1c94cf,0xfc3b0ce28d10fc16,0xcfc3b0ce343f058,0x704a00fc3b0a3239,0xec28c72174360901,0x2174360901704e00,0x901705200ec28c7,0x5600ec28c7217436,0x28c7217436090170,0x74360901705a00ec,0x436091c4ec28c721,0x72343b0a31c86317,0x60901b05e00ec28c,0x71c4ec28c721743,0x53b0b51c85d0d824,0x85d1094cec28c7d3,0x360901d713b0a31c,0x31f4d4ec2d472174,0x28c7217442533b0a,0xc85d0d824079c4ec,0x43609020713b0a31,0xa31f4d4ec2d47217,0xc28c7217442533b0,0x28c72174360b188e,0x8c72174420d988ec,0xa31c8631754cec2,0x353b0a31f472443b,0xd0ec2d494ec2d4a3,0x217442523b0a31f4,0xd82c091c4ec28c7,0xd82d623b0a31c85d,0xc7d353b0b51c85d0,0xa31c85d1094cec28,0x51c85d0d833623b0,0xec28c7d353b0b])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g2 : t7g2.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g3 : BankTree := (br [v23,v36,v54,v93,v125,v236,v288] (br [v23,v36,v54,v93,v114,v163,v178,v236] (lf 59 [0xc85d108330901780,0x85d0e836623b0a31,0xec28c7d353b0b51c,0x33b0a31c85d0f94c,0xc98ec27c72174425,0x3b0b5264405cfc28,0x17480ec263b0ce26,0x8e353b0a31f4d53c,0x3b0a31c910ec28c,0x85d11d4d203b0952,0xec28c7d353b0b51c,0x53b0b51c85d1354c,0x85d13d4cec28c7d3,0x721745a533b0a31c,0x33b0a31f4d4ec2d4,0x54cec28c721745b5,0x61443b0a31c86017,0xc28c7d353b0b51c8,0xc98ec27c7218d10e,0x3b0b5264405cfc28,0x17480ec263b0ce26,0xec28c7d354f05d26,0xc868443b0a3238d4,0xec28c7d353b0b51,0x1f4d4ec2d4721a91,0xb0a31c870443b0a3,0xd353b0a31e472443,0x5cfc28c98ec27c7,0x3b0ce263b0b52644,0x5145d3c17480ec26,0xb5214d4ec2d48035,0x38d4ec28c88353b0,0x4ec2d498353b0b52,0x2bc9f353b0a3278d,0xaf28cd4ec2d498ec,0x3b0]) (lf 60 [0x8c72174360901780,0x173f0b5263b0b22,0xd263b098ec3a8991,0xb2253b0af255145,0x2f498ec2ecb5353b,0xec36098ec33898ec,0x98ec3a898ec38898,0x5cf8173d45cf03b0,0x20174405d05173f0,0x174f05d39174985d,0x3b0d4fc165345d45,0x454f099261649920,0x10ec28c793451459,0x3208d4ec28c801f5,0xd4ec28c85353b0a,0xec28c8e353b0a322,0x8c98353b0a3250d4,0xf353b0a3278d4ec2,0x4a3353b058ec28c9,0x33898ec2ec98ec2d,0xf03b098ec38898ec,0x174145cfc173d45c,0x4f05d39174805d10,0x594d175145d4217,0x3b0ce253b0b5253f])) (br [v23,v36,v66,v93,v142,v163,v236] (lf 59 [0xb07d174360901770,0x391145164f059203,0xcec2d494ec2d4a32,0x1854cec28c721810,0xa863533b0a31c863,0xa31c910ec28c721,0x480ec255345d203b,0x95203b0a31f47253,0x3b0b528d11203b0,0xb534499203b0d52,0x62499203b0d1203b,0x23b0a31c85d1083a,0x988ec28c721743e5,0x4cec28c721744310,0xb533b0a31c85d11d,0x1354cec28c721744,0x745a533b0a31c85d,0x8611754cec28c721,0xa31c863443b0a31c,0x43b0a31c868443b0,0x870443b0a31c86a4,0xa31f472443b0a31c,0x14d4ec28c80353b0,0x4ec28c8e353b0a32,0x28c9e353b0a3260d,0xec163b0a327cd4ec,0xb0bb263b0b528cd4,0x63b0e2263b0ce263,0x5173c0ec263b0ea2,0x74405d05173f05cf,0xf05d39174805d171,0x9510163f0594d174,0xb094ec33894ec2d4,0xc28c7d344f059203,0xe]) (lf 60 [0x8c8e174420901770,0xa31c86317588ec2,0x1f4725344059103b,0xa34444059103b0a3,0xd4d11016440ec2d4,0xec28c7d43440ec2,0x72174420d8337144,0x31c8631754cec28c,0x3b0a31f472443b0a,0xec2d494ec2d4a335,0x7442523b0a31f4d0,0x4420d9c4ec28c721,0x72443b0a31c86a17,0xc338a3353b0a3238,0xa3238d0ec33894e,0xa31c86a18c5d623b,0x53b0a323872443b0,0xec33894ec338a33,0x1c86a533b0a3238d,0xb0b528cd4ec28c7d,0xc28c7d343b0b5253,0x3b0a32387d1c94ce,0xec33894ec338a335,0xd494ec2d4a323910,0xec338b528d10ec2,0x2387d433b0ce2d4d,0x90ec338a3343b0a3,0xc2d4a32390cec338,0x86a18d48ec2d490e,0x6a17442613b0a31c,0x60cc24803b0a31c8,0x533b0a31c85d1083,0x948ec28c7218c5d,0x436713b0a31c85d1,0x58fc3b0a31c86317,0xc3b0a31f472533f0,0xec2d4a3443f058f,0x3f0ec2d4d0fc163f,0xfc3b0a31f50cfc15,0x74420d833703f054,0x86317548ec28c721,0x7217442513b0a31c,0xec28c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g3 : t7g3.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7_0 : BankTree := (br [v17,v23,v54,v93,v114,v206,v236,v313] (br [v17,v23,v36,v54,v93,v114,v236,v325] t7g0 t7g1) (br [v23,v36,v51,v66,v93,v114,v163,v236] t7g2 t7g3))
theorem safe7 : Safe 7 t7_0 := certify 6 t6_0 t7_0 safe6 (mergeOK (p := [v17,v23,v54,v93,v114,v206,v236,v313]) (mergeOK (p := [v17,v23,v36,v54,v93,v114,v236,v325]) vfy_t7g0 vfy_t7g1) (mergeOK (p := [v23,v36,v51,v66,v93,v114,v163,v236]) vfy_t7g2 vfy_t7g3))
def t8g0 : BankTree := (br [v17,v23,v36,v54,v93,v114,v163,v236,v240] (lf 39 [0x7436090170440090,0xc1100640ec28c721,0xb0a31c85d0d82405,0x4360901704402903,0x1100e40ec28c7217,0xa31c85d0d82405c,0x360901704404903b,0x101640ec28c72174,0xa31c85d0d82405c1,0x60901704406903b0,0x1e40ec28c721743,0x31c85d0d82405c11,0x901704408903b0a,0x2a40ec28c7217436,0x1c85d0d82405c110,0x90170440c903b0a3,0x640ec28c72174360,0xc85d0d82405c1103,0x43609017713b0a31,0x1704640ec28c7217,0xa31c85d0d824070,0x72174360901d723b,0xd0d824081c8ec28c,0x17436533b0a31c85,0xd82d091c8ec28c72,0x833633b0a31c85d0,0x36633b0a31c85d0d,0x2543b0a31c85d0e8,0x11d50ec28c721744,0x744d543b0a31c85d,0x85d16950ec28c721,0x721845d543b0a31c,0xc28c7218d14ec28c,0x914ec28c721a114e,0x7d1c914ec28c721a,0x63b0a3200d8ec28c,0xa3238d8ec28c853,0x27cd8ec28c98363b,0xb528cd8ec173b0a3,0xb0ce273b0bb273b0,0x3b0e2273]) (lf 39 [0xc85d0d82405c1190,0xc183d460f03b0a31,0x848061101841460f,0xf05d4d184f061391,0x3898ec2d49910173,0x54f05d203b098ec3,0xa3238d4ec28c7d3,0x25480ec28c72443b,0x8c721744253480ec,0xec28c721754cec2,0x174360cd89101644,0xa85d0d988ec28c72,0xc8e1c910ec28c721,0x253b0ce28cd4ec28,0xc4ec28c8e343b0ce,0xa31c85d0d833091,0xec28c7217436623b,0x74360cd84fc163f0,0x82405e00ec28c721,0x4cec28c72174420d,0x2443b0a31c863175,0x2d4a3353b0a31f47,0xa31f4d0ec2d494ec,0xc28c7217442523b0,0xe]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t8g0 : t8g0.rows.all (refuses 7 t7_0) = true := by decide +kernel
def t8_0 : BankTree := t8g0
theorem safe8 : Safe 8 t8_0 := certify 7 t7_0 t8_0 safe7 vfy_t8g0
def t9g0 : BankTree := (lf 1 [0xc85d0d82405c1180,0x3b0a31])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t9g0 : t9g0.rows.all (refuses 8 t8_0) = true := by decide +kernel
def t9_0 : BankTree := t9g0
theorem safe9 : Safe 9 t9_0 := certify 8 t8_0 t9_0 safe8 vfy_t9g0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem knownRoots : inputs.sublists.all (fun l =>
    decide (10 < l.length) || (!(cuts l == -1) || t9_0.contains (canon l))) = true := by decide +kernel
theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 9)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨S, hsub, hl⟩ := compress (get_build C hm hr)
  have hl3 : live basicOps goal 9 S := extend_live hs hl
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
  have room : ¬(10<l.length) := by omega
  have yy : t9_0.contains (canon l)=true := by simpa [room,hc] using row
  have pp : (canon l).Perm l := List.perm_insertionSort _ _
  have ez : (canon l).toFinset=l.toFinset := by
    ext v; simpa only [List.mem_toFinset] using (pp.mem_iff (a:=v))
  exact safe9 _ yy (pp.nodup_iff.mpr hnd) (ez.symm ▸ (hlS ▸ hl3))

theorem result : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 4) => (4970 : ℕ).testBit (4 * u.val + v.val)) 9) := by
  rintro ⟨C, hm, hs, hr⟩
  exact no_small C hm hs hr

end PEqualNP.Outside.L_meta_53574.Minor

theorem PEqualNP.Outside.L_meta_53574 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (849773 : ℕ).testBit (6 * u.val + v.val)) 11) := fun h => PEqualNP.Outside.L_meta_53574.Minor.result (PEqualNP.Outside.L_meta_53574.minor h)
