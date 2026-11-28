import PEqualNP.Defs

-- Wire bypass lemmas from the published L_meta_1485.
namespace PEqualNP.Outside.L_meta_53511.Pin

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

end PEqualNP.Outside.L_meta_53511.Pin


namespace PEqualNP.Outside.L_meta_53511.Shrink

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

end PEqualNP.Outside.L_meta_53511.Shrink

namespace PEqualNP.Outside.L_meta_53511.Contraction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open PEqualNP.Outside.L_meta_53511.Pin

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

end PEqualNP.Outside.L_meta_53511.Contraction

namespace PEqualNP.Outside.L_meta_53511.Contraction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open PEqualNP.Outside.L_meta_53511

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

end PEqualNP.Outside.L_meta_53511.Contraction

namespace PEqualNP.Outside.L_meta_53511.Short
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.L_meta_53511.Contraction

def embed (v : Fin 5) : Fin 6 := v.succ
def reducedPin (S t : Nat) : Nat := if t < 4 then t else if t = 4 then S else t - 1

theorem transport : ∀ (u : Fin 4) (v : Fin 5) (i : Fin 10), i.val ≠ 4 →
    (oneEach u (embed v)).getD i.val false = (oneEach u v).getD (reducedPin 0 i.val) false := by decide +kernel

theorem noPin : ∀ (u : Fin 4) (v : Fin 5), (oneEach u (embed v)).getD 4 false = false := by decide +kernel

theorem sameLabels : ∀ (u : Fin 4) (v : Fin 5), (816751 : Nat).testBit (6*u.val+(embed v).val) =
    (36247 : Nat).testBit (5*u.val+v.val) := by decide +kernel

theorem drop (k : Nat) : RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (816751 : ℕ).testBit (6*u.val+v.val)) (k+1) →
    RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (36247 : ℕ).testBit (5*u.val+v.val)) k := by
  rintro ⟨C,hm,hs,hr⟩
  let S := 9 + C.size
  have routes (i : Nat) (hi : i < 10) : reducedPin S i < 9 ∨ reducedPin S i = 9 + C.size := by
    by_cases h : i < 4
    · left; simpa [reducedPin,h] using (show i < 9 by omega)
    · by_cases j : i = 4
      · right; simp [reducedPin,h,j,S]
      · left; simp only [reducedPin,if_neg h,if_neg j]; omega
  let x := oneEach (0 : Fin 4) (0 : Fin 6)
  let y := oneEach (0 : Fin 4) (4 : Fin 6)
  let z := oneEach (0 : Fin 4) (1 : Fin 6)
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
end PEqualNP.Outside.L_meta_53511.Short

namespace PEqualNP.Outside.L_meta_53511.Quotient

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
  [(BitVec.ofNat 198 (((0x7fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat)), (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0xe01c038) * 2^64 + 0x700e01c0380700e) : Nat)), (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat)), (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat)), (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000000000) * 2^64 + 0x3ff802004008) * 2^64 + 0x100200400801002) : Nat)), (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat)), (BitVec.ofNat 198 (((0x3ff800f * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat)), (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat)), (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))]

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

def A : Fin 4 → Fin 5 → Bool := fun (u : Fin 4) (v : Fin 5) => (36247 : ℕ).testBit (5 * u.val + v.val)

def posL : List (Fin 4 × Fin 5) :=
  [(0, 0), (0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (2, 0), (2, 1), (3, 0)]

def negL : List (Fin 4 × Fin 5) :=
  [(0, 3), (1, 0), (1, 1), (1, 4), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (3, 4)]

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
def v6 : W := (BitVec.ofNat 198 ((0x20040080 * 2^64 + 0x1002004008010020) : Nat))
def v7 : W := (BitVec.ofNat 198 ((0x40080100 * 2^64 + 0x2004008010020040) : Nat))
def v8 : W := (BitVec.ofNat 198 ((0x80100200 * 2^64 + 0x4008010020040080) : Nat))
def v9 : W := (BitVec.ofNat 198 ((0x88110220 * 2^64 + 0x4408811022044088) : Nat))
def v10 : W := (BitVec.ofNat 198 ((0x100200400 * 2^64 + 0x8010020040080100) : Nat))
def v11 : W := (BitVec.ofNat 198 ((0x120240480 * 2^64 + 0x9012024048090120) : Nat))
def v12 : W := (BitVec.ofNat 198 ((0x140280500 * 2^64 + 0xa0140280500a0140) : Nat))
def v13 : W := (BitVec.ofNat 198 ((0x200400801 * 2^64 + 0x20040080100200) : Nat))
def v14 : W := (BitVec.ofNat 198 ((0x210420841 * 2^64 + 0x821042084108210) : Nat))
def v15 : W := (BitVec.ofNat 198 ((0x240480901 * 2^64 + 0x2024048090120240) : Nat))
def v16 : W := (BitVec.ofNat 198 ((0x400801002 * 2^64 + 0x40080100200400) : Nat))
def v17 : W := (BitVec.ofNat 198 ((0x404809012 * 2^64 + 0x240480901202404) : Nat))
def v18 : W := (BitVec.ofNat 198 ((0x410821042 * 2^64 + 0x841082104208410) : Nat))
def v19 : W := (BitVec.ofNat 198 ((0x420841082 * 2^64 + 0x1042084108210420) : Nat))
def v20 : W := (BitVec.ofNat 198 ((0x3ff800000000 * 2^64 + 0x0) : Nat))
def v21 : W := (BitVec.ofNat 198 ((0x1ffc00000000000 * 2^64 + 0x0) : Nat))
def v22 : W := (BitVec.ofNat 198 (((0xf * 2^64 + 0xfe00000000000000) * 2^64 + 0x0) : Nat))
def v23 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v24 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x8010020) * 2^64 + 0x400801002004008) : Nat))
def v25 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x40080100) * 2^64 + 0x2004008010020040) : Nat))
def v26 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x400801002) * 2^64 + 0x40080100200400) : Nat))
def v27 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v28 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x44a89512a) * 2^64 + 0x2544a89512a2544a) : Nat))
def v29 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x44c899132) * 2^64 + 0x2644c8991322644c) : Nat))
def v30 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x4588b1162) * 2^64 + 0x2c4588b11622c458) : Nat))
def v31 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x4688d11a2) * 2^64 + 0x344688d11a234468) : Nat))
def v32 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x4c8991322) * 2^64 + 0x644c8991322644c8) : Nat))
def v33 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x548a91522) * 2^64 + 0xa4548a91522a4548) : Nat))
def v34 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x568ad15a2) * 2^64 + 0xb4568ad15a2b4568) : Nat))
def v35 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x648c91923) * 2^64 + 0x24648c9192324648) : Nat))
def v36 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x658cb1963) * 2^64 + 0x2c658cb19632c658) : Nat))
def v37 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x3ff800000000) * 2^64 + 0x0) : Nat))
def v38 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x3ffc48891122) * 2^64 + 0x2444889112224448) : Nat))
def v39 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x1ffc00000000000) * 2^64 + 0x0) : Nat))
def v40 : W := (BitVec.ofNat 198 (((0x7ff0 * 2^64 + 0x1ffc00448891122) * 2^64 + 0x2444889112224448) : Nat))
def v41 : W := (BitVec.ofNat 198 (((0x7fff * 2^64 + 0xfe00000000000000) * 2^64 + 0x0) : Nat))
def v42 : W := (BitVec.ofNat 198 (((0x7fff * 2^64 + 0xfe00000448891122) * 2^64 + 0x2444889112224448) : Nat))
def v43 : W := (BitVec.ofNat 198 (((0x7fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v44 : W := (BitVec.ofNat 198 (((0x7fff * 2^64 + 0xfffffff821042084) * 2^64 + 0x1082104208410821) : Nat))
def v45 : W := (BitVec.ofNat 198 (((0x7fff * 2^64 + 0xfffffffa01402805) * 2^64 + 0xa0140280500a01) : Nat))
def v46 : W := (BitVec.ofNat 198 (((0x7fff * 2^64 + 0xfffffffc49893126) * 2^64 + 0x24c4989312624c49) : Nat))
def v47 : W := (BitVec.ofNat 198 (((0x3ff8000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v48 : W := (BitVec.ofNat 198 (((0x3ff800f * 2^64 + 0xfe00000000000000) * 2^64 + 0x0) : Nat))
def v49 : W := (BitVec.ofNat 198 (((0x3ff800f * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v50 : W := (BitVec.ofNat 198 (((0x3ff800f * 2^64 + 0xfe000001302604c0) * 2^64 + 0x981302604c098130) : Nat))
def v51 : W := (BitVec.ofNat 198 (((0x3ff800f * 2^64 + 0xfe000001502a0540) * 2^64 + 0xa81502a0540a8150) : Nat))
def v52 : W := (BitVec.ofNat 198 (((0x3ff800f * 2^64 + 0xfe00000190320640) * 2^64 + 0xc8190320640c8190) : Nat))
def v53 : W := (BitVec.ofNat 198 (((0x3ff800f * 2^64 + 0xfe00000310620c41) * 2^64 + 0x88310620c4188310) : Nat))
def v54 : W := (BitVec.ofNat 198 (((0x3ff800f * 2^64 + 0xfe000003506a0d41) * 2^64 + 0xa83506a0d41a8350) : Nat))
def v55 : W := (BitVec.ofNat 198 (((0x3ff800f * 2^64 + 0xfe00000510a21442) * 2^64 + 0x88510a2144288510) : Nat))
def v56 : W := (BitVec.ofNat 198 (((0x3ff800f * 2^64 + 0xfe00000530a614c2) * 2^64 + 0x98530a614c298530) : Nat))
def v57 : W := (BitVec.ofNat 198 (((0x3ff800f * 2^64 + 0xfe003ff910220440) * 2^64 + 0x8811022044088110) : Nat))
def v58 : W := (BitVec.ofNat 198 (((0x3ff800f * 2^64 + 0xffffc00110220440) * 2^64 + 0x8811022044088110) : Nat))
def v59 : W := (BitVec.ofNat 198 (((0x3fffff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v60 : W := (BitVec.ofNat 198 (((0x3ffffff * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v61 : W := (BitVec.ofNat 198 (((0x3ffffff * 2^64 + 0xfe000001502a0540) * 2^64 + 0xa81502a0540a8150) : Nat))
def v62 : W := (BitVec.ofNat 198 (((0x3ffffff * 2^64 + 0xfe00000510a21442) * 2^64 + 0x88510a2144288510) : Nat))
def v63 : W := (BitVec.ofNat 198 (((0x3ffffff * 2^64 + 0xfe00000558ab1562) * 2^64 + 0xac558ab1562ac558) : Nat))
def v64 : W := (BitVec.ofNat 198 (((0x3ffffff * 2^64 + 0xfe003ff910220440) * 2^64 + 0x8811022044088110) : Nat))
def v65 : W := (BitVec.ofNat 198 (((0x3ffffff * 2^64 + 0xffffc00110220440) * 2^64 + 0x8811022044088110) : Nat))
def v66 : W := (BitVec.ofNat 198 (((0x3ffffff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v67 : W := (BitVec.ofNat 198 (((0x3ffffff * 2^64 + 0xfffffff911222444) * 2^64 + 0x8891122244488911) : Nat))
def v68 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v69 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x1002004) * 2^64 + 0x80100200400801) : Nat))
def v70 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x20040080) * 2^64 + 0x1002004008010020) : Nat))
def v71 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x200400801) * 2^64 + 0x20040080100200) : Nat))
def v72 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v73 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x2314628c5) * 2^64 + 0x18a314628c518a31) : Nat))
def v74 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x2614c2985) * 2^64 + 0x30a614c298530a61) : Nat))
def v75 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x2a1542a85) * 2^64 + 0x50aa1542a8550aa1) : Nat))
def v76 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x321642c85) * 2^64 + 0x90b21642c8590b21) : Nat))
def v77 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x3616c2d85) * 2^64 + 0xb0b616c2d85b0b61) : Nat))
def v78 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x621c43887) * 2^64 + 0x10e21c4388710e21) : Nat))
def v79 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x631c638c7) * 2^64 + 0x18e31c638c718e31) : Nat))
def v80 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x3ff800000000) * 2^64 + 0x0) : Nat))
def v81 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x3ffa21442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v82 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x1ffc00000000000) * 2^64 + 0x0) : Nat))
def v83 : W := (BitVec.ofNat 198 (((0x1ffc000000 * 2^64 + 0x1ffc00221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v84 : W := (BitVec.ofNat 198 (((0x1ffc00000f * 2^64 + 0xfe00000221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v85 : W := (BitVec.ofNat 198 (((0x1ffc007ff0 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v86 : W := (BitVec.ofNat 198 (((0x1ffc007ff0 * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v87 : W := (BitVec.ofNat 198 (((0x1ffc007ff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v88 : W := (BitVec.ofNat 198 (((0x1ffc007ff0 * 2^64 + 0x669cd39a7) * 2^64 + 0x34e69cd39a734e69) : Nat))
def v89 : W := (BitVec.ofNat 198 (((0x1ffc007ff0 * 2^64 + 0x3ff800000000) * 2^64 + 0x0) : Nat))
def v90 : W := (BitVec.ofNat 198 (((0x1ffc007ff0 * 2^64 + 0x3ffc48891122) * 2^64 + 0x2444889112224448) : Nat))
def v91 : W := (BitVec.ofNat 198 (((0x1ffc007ff0 * 2^64 + 0x1ffc00000000000) * 2^64 + 0x0) : Nat))
def v92 : W := (BitVec.ofNat 198 (((0x1ffc007ff0 * 2^64 + 0x1ffc00448891122) * 2^64 + 0x2444889112224448) : Nat))
def v93 : W := (BitVec.ofNat 198 (((0x1ffc007fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v94 : W := (BitVec.ofNat 198 (((0x1ffc007fff * 2^64 + 0xfffffff821042084) * 2^64 + 0x1082104208410821) : Nat))
def v95 : W := (BitVec.ofNat 198 (((0x1ffc007fff * 2^64 + 0xfffffffa01402805) * 2^64 + 0xa0140280500a01) : Nat))
def v96 : W := (BitVec.ofNat 198 (((0x1ffc007fff * 2^64 + 0xfffffffa21442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v97 : W := (BitVec.ofNat 198 (((0x1ffc007fff * 2^64 + 0xfffffffe69cd39a7) * 2^64 + 0x34e69cd39a734e69) : Nat))
def v98 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v99 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0xe01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v100 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0x4e09c138) * 2^64 + 0x2704e09c1382704e) : Nat))
def v101 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0x8e11c238) * 2^64 + 0x4708e11c2384708e) : Nat))
def v102 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v103 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0x22f45e8bd) * 2^64 + 0x17a2f45e8bd17a2f) : Nat))
def v104 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0x40e81d03a) * 2^64 + 0x740e81d03a0740e) : Nat))
def v105 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0x3ff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v106 : W := (BitVec.ofNat 198 (((0x1fffff8000 * 2^64 + 0x1ffc0000e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v107 : W := (BitVec.ofNat 198 (((0x1fffff800f * 2^64 + 0xfe00000000000000) * 2^64 + 0x0) : Nat))
def v108 : W := (BitVec.ofNat 198 (((0x1fffff800f * 2^64 + 0xfe0000000e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v109 : W := (BitVec.ofNat 198 (((0x1fffff800f * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v110 : W := (BitVec.ofNat 198 (((0x1fffff800f * 2^64 + 0xfe0000011e23c478) * 2^64 + 0x8f11e23c4788f11e) : Nat))
def v111 : W := (BitVec.ofNat 198 (((0x1fffff800f * 2^64 + 0xfe000001302604c0) * 2^64 + 0x981302604c098130) : Nat))
def v112 : W := (BitVec.ofNat 198 (((0x1fffff800f * 2^64 + 0xfe00000310620c41) * 2^64 + 0x88310620c4188310) : Nat))
def v113 : W := (BitVec.ofNat 198 (((0x1fffff800f * 2^64 + 0xfe00000331662cc5) * 2^64 + 0x98b31662cc598b31) : Nat))
def v114 : W := (BitVec.ofNat 198 (((0x1fffff800f * 2^64 + 0xfe003ff910220440) * 2^64 + 0x8811022044088110) : Nat))
def v115 : W := (BitVec.ofNat 198 (((0x1fffff800f * 2^64 + 0xffffc00110220440) * 2^64 + 0x8811022044088110) : Nat))
def v116 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v117 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0xe01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v118 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x4e09c138) * 2^64 + 0x2704e09c1382704e) : Nat))
def v119 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x40e81d03a) * 2^64 + 0x740e81d03a0740e) : Nat))
def v120 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v121 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x44e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v122 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x4ce99d33a) * 2^64 + 0x674ce99d33a674ce) : Nat))
def v123 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x66fcdf9bf) * 2^64 + 0x37e6fcdf9bf37e6f) : Nat))
def v124 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x3ff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v125 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x3ffc4e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v126 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x1ffc0000e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v127 : W := (BitVec.ofNat 198 (((0x1ffffffff0 * 2^64 + 0x1ffc0044e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v128 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfe00000000000000) * 2^64 + 0x0) : Nat))
def v129 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfe0000000e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v130 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v131 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfe00000331662cc5) * 2^64 + 0x98b31662cc598b31) : Nat))
def v132 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfe0000044e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v133 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfe00000558ab1562) * 2^64 + 0xac558ab1562ac558) : Nat))
def v134 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfe0000055eabd57a) * 2^64 + 0xaf55eabd57aaf55e) : Nat))
def v135 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfe003ff910220440) * 2^64 + 0x8811022044088110) : Nat))
def v136 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xffffc00110220440) * 2^64 + 0x8811022044088110) : Nat))
def v137 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v138 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfffffff80f01e03c) * 2^64 + 0x780f01e03c0780f) : Nat))
def v139 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfffffffa21442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v140 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfffffffa2f45e8bd) * 2^64 + 0x17a2f45e8bd17a2f) : Nat))
def v141 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfffffffb31662cc5) * 2^64 + 0x98b31662cc598b31) : Nat))
def v142 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfffffffc4f89f13e) * 2^64 + 0x27c4f89f13e27c4f) : Nat))
def v143 : W := (BitVec.ofNat 198 (((0x1fffffffff * 2^64 + 0xfffffffe6fcdf9bf) * 2^64 + 0x37e6fcdf9bf37e6f) : Nat))
def v144 : W := (BitVec.ofNat 198 (((0xffe000000000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v145 : W := (BitVec.ofNat 198 (((0xffe000007ff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v146 : W := (BitVec.ofNat 198 (((0xffe000007fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v147 : W := (BitVec.ofNat 198 (((0xffe003ff8000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v148 : W := (BitVec.ofNat 198 (((0xffe003ff800f * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v149 : W := (BitVec.ofNat 198 (((0xffe003fffff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v150 : W := (BitVec.ofNat 198 (((0xffe003ffffff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v151 : W := (BitVec.ofNat 198 (((0xfffffc000000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v152 : W := (BitVec.ofNat 198 (((0xfffffc000000 * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v153 : W := (BitVec.ofNat 198 (((0xfffffc007ff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v154 : W := (BitVec.ofNat 198 (((0xfffffc007fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v155 : W := (BitVec.ofNat 198 (((0xfffffc007fff * 2^64 + 0xfffffffa21442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v156 : W := (BitVec.ofNat 198 (((0xffffffff8000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v157 : W := (BitVec.ofNat 198 (((0xffffffff8000 * 2^64 + 0xe01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v158 : W := (BitVec.ofNat 198 (((0xffffffff8000 * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v159 : W := (BitVec.ofNat 198 (((0xffffffff800f * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v160 : W := (BitVec.ofNat 198 (((0xfffffffffff0 * 2^64 + 0x44e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v161 : W := (BitVec.ofNat 198 (((0xffffffffffff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v162 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v163 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc00000000000) * 2^64 + 0x0) : Nat))
def v164 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v165 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc0008610c218) * 2^64 + 0x4308610c21843086) : Nat))
def v166 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc0008c118230) * 2^64 + 0x4608c1182304608c) : Nat))
def v167 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc00184308610) * 2^64 + 0xc2184308610c2184) : Nat))
def v168 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc00284508a11) * 2^64 + 0x42284508a1142284) : Nat))
def v169 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1ffc00484909212) * 2^64 + 0x4248490921242484) : Nat))
def v170 : W := (BitVec.ofNat 198 (((0x7ff000000000000 * 2^64 + 0x1fffff884108210) * 2^64 + 0x4208410821042084) : Nat))
def v171 : W := (BitVec.ofNat 198 (((0x7ff00000000000f * 2^64 + 0xffffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v172 : W := (BitVec.ofNat 198 (((0x7ff000000007ff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v173 : W := (BitVec.ofNat 198 (((0x7ff000000007ff0 * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v174 : W := (BitVec.ofNat 198 (((0x7ff000000007ff0 * 2^64 + 0x1ffc0008c118230) * 2^64 + 0x4608c1182304608c) : Nat))
def v175 : W := (BitVec.ofNat 198 (((0x7ff000000007ff0 * 2^64 + 0x1ffc00484909212) * 2^64 + 0x4248490921242484) : Nat))
def v176 : W := (BitVec.ofNat 198 (((0x7ff000000007ff0 * 2^64 + 0x1ffc004cc999332) * 2^64 + 0x664cc999332664cc) : Nat))
def v177 : W := (BitVec.ofNat 198 (((0x7ff000000007ff0 * 2^64 + 0x1fffff884108210) * 2^64 + 0x4208410821042084) : Nat))
def v178 : W := (BitVec.ofNat 198 (((0x7ff000000007fff * 2^64 + 0xffffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v179 : W := (BitVec.ofNat 198 (((0x7ff000000007fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v180 : W := (BitVec.ofNat 198 (((0x7ff000000007fff * 2^64 + 0xfffffff88510a214) * 2^64 + 0x4288510a21442885) : Nat))
def v181 : W := (BitVec.ofNat 198 (((0x7ff000003ff8000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v182 : W := (BitVec.ofNat 198 (((0x7ff000003ff8000 * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v183 : W := (BitVec.ofNat 198 (((0x7ff000003ff800f * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v184 : W := (BitVec.ofNat 198 (((0x7ff000003ff800f * 2^64 + 0xffffc00194328650) * 2^64 + 0xca194328650ca194) : Nat))
def v185 : W := (BitVec.ofNat 198 (((0x7ff000003fffff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v186 : W := (BitVec.ofNat 198 (((0x7ff000003ffffff * 2^64 + 0xffffc005dcbb9772) * 2^64 + 0xee5dcbb9772ee5dc) : Nat))
def v187 : W := (BitVec.ofNat 198 (((0x7ff000003ffffff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v188 : W := (BitVec.ofNat 198 (((0x7ff001ffc000000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v189 : W := (BitVec.ofNat 198 (((0x7ff001ffc000000 * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v190 : W := (BitVec.ofNat 198 (((0x7ff001ffc000000 * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v191 : W := (BitVec.ofNat 198 (((0x7ff001ffc000000 * 2^64 + 0x1ffc002a554aa95) * 2^64 + 0x52aa554aa9552aa5) : Nat))
def v192 : W := (BitVec.ofNat 198 (((0x7ff001ffc000000 * 2^64 + 0x1fffff884108210) * 2^64 + 0x4208410821042084) : Nat))
def v193 : W := (BitVec.ofNat 198 (((0x7ff001ffc007ff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v194 : W := (BitVec.ofNat 198 (((0x7ff001ffc007ff0 * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v195 : W := (BitVec.ofNat 198 (((0x7ff001ffc007ff0 * 2^64 + 0x1fffff884108210) * 2^64 + 0x4208410821042084) : Nat))
def v196 : W := (BitVec.ofNat 198 (((0x7ff001ffc007fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v197 : W := (BitVec.ofNat 198 (((0x7ff001ffc007fff * 2^64 + 0xfffffffa21442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v198 : W := (BitVec.ofNat 198 (((0x7ff001ffc007fff * 2^64 + 0xfffffffaa554aa95) * 2^64 + 0x52aa554aa9552aa5) : Nat))
def v199 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v200 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0xe01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v201 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v202 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0x1ffc00000000000) * 2^64 + 0x0) : Nat))
def v203 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0x1ffc0000e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v204 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v205 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0x1ffc0008e11c238) * 2^64 + 0x4708e11c2384708e) : Nat))
def v206 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0x1ffc002af55eabd) * 2^64 + 0x57aaf55eabd57aaf) : Nat))
def v207 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0x1ffc0048e91d23a) * 2^64 + 0x4748e91d23a4748e) : Nat))
def v208 : W := (BitVec.ofNat 198 (((0x7ff001fffff8000 * 2^64 + 0x1fffff88e11c238) * 2^64 + 0x4708e11c2384708e) : Nat))
def v209 : W := (BitVec.ofNat 198 (((0x7ff001fffff800f * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v210 : W := (BitVec.ofNat 198 (((0x7ff001fffff800f * 2^64 + 0xffffc0008e11c238) * 2^64 + 0x4708e11c2384708e) : Nat))
def v211 : W := (BitVec.ofNat 198 (((0x7ff001fffff800f * 2^64 + 0xffffc0019e33c678) * 2^64 + 0xcf19e33c678cf19e) : Nat))
def v212 : W := (BitVec.ofNat 198 (((0x7ff001ffffffff0 * 2^64 + 0x44e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v213 : W := (BitVec.ofNat 198 (((0x7ff001ffffffff0 * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v214 : W := (BitVec.ofNat 198 (((0x7ff001ffffffff0 * 2^64 + 0x1ffc0008e11c238) * 2^64 + 0x4708e11c2384708e) : Nat))
def v215 : W := (BitVec.ofNat 198 (((0x7ff001ffffffff0 * 2^64 + 0x1ffc0048e91d23a) * 2^64 + 0x4748e91d23a4748e) : Nat))
def v216 : W := (BitVec.ofNat 198 (((0x7ff001ffffffff0 * 2^64 + 0x1ffc004ce99d33a) * 2^64 + 0x674ce99d33a674ce) : Nat))
def v217 : W := (BitVec.ofNat 198 (((0x7ff001ffffffff0 * 2^64 + 0x1fffff88e11c238) * 2^64 + 0x4708e11c2384708e) : Nat))
def v218 : W := (BitVec.ofNat 198 (((0x7ff001fffffffff * 2^64 + 0xffffc0008e11c238) * 2^64 + 0x4708e11c2384708e) : Nat))
def v219 : W := (BitVec.ofNat 198 (((0x7ff001fffffffff * 2^64 + 0xffffc005debbd77a) * 2^64 + 0xef5debbd77aef5de) : Nat))
def v220 : W := (BitVec.ofNat 198 (((0x7ff001fffffffff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v221 : W := (BitVec.ofNat 198 (((0x7ff001fffffffff * 2^64 + 0xfffffff88f11e23c) * 2^64 + 0x4788f11e23c4788f) : Nat))
def v222 : W := (BitVec.ofNat 198 (((0x7ff001fffffffff * 2^64 + 0xfffffffaaf55eabd) * 2^64 + 0x57aaf55eabd57aaf) : Nat))
def v223 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v224 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v225 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x710e21c4) * 2^64 + 0x388710e21c438871) : Nat))
def v226 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x780f01e0) * 2^64 + 0x3c0780f01e03c078) : Nat))
def v227 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x1702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v228 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x2704e09c1) * 2^64 + 0x382704e09c138270) : Nat))
def v229 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x4708e11c2) * 2^64 + 0x384708e11c238470) : Nat))
def v230 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x3ff8700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v231 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x1ffc000700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v232 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v233 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x1ffc000f41e83d0) * 2^64 + 0x7a0f41e83d07a0f4) : Nat))
def v234 : W := (BitVec.ofNat 198 (((0x7ffffe000000000 * 2^64 + 0x1fffff800000000) * 2^64 + 0x0) : Nat))
def v235 : W := (BitVec.ofNat 198 (((0x7ffffe00000000f * 2^64 + 0xfe000000700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v236 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v237 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x780f01e0) * 2^64 + 0x3c0780f01e03c078) : Nat))
def v238 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v239 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x4708e11c2) * 2^64 + 0x384708e11c238470) : Nat))
def v240 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x4788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v241 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x578af15e2) * 2^64 + 0xbc578af15e2bc578) : Nat))
def v242 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x678cf19e3) * 2^64 + 0x3c678cf19e33c678) : Nat))
def v243 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x3ff8700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v244 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x3ffc788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v245 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x1ffc000700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v246 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x1ffc004788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v247 : W := (BitVec.ofNat 198 (((0x7ffffe000007ff0 * 2^64 + 0x1ffc004fc9f93f2) * 2^64 + 0x7e4fc9f93f27e4fc) : Nat))
def v248 : W := (BitVec.ofNat 198 (((0x7ffffe000007fff * 2^64 + 0xfe000000700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v249 : W := (BitVec.ofNat 198 (((0x7ffffe000007fff * 2^64 + 0xfe000004788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v250 : W := (BitVec.ofNat 198 (((0x7ffffe000007fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v251 : W := (BitVec.ofNat 198 (((0x7ffffe000007fff * 2^64 + 0xfffffff8710e21c4) * 2^64 + 0x388710e21c438871) : Nat))
def v252 : W := (BitVec.ofNat 198 (((0x7ffffe000007fff * 2^64 + 0xfffffffc798f31e6) * 2^64 + 0x3cc798f31e63cc79) : Nat))
def v253 : W := (BitVec.ofNat 198 (((0x7ffffe003ff8000 * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v254 : W := (BitVec.ofNat 198 (((0x7ffffe003ff8000 * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v255 : W := (BitVec.ofNat 198 (((0x7ffffe003ff800f * 2^64 + 0xfe000000700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v256 : W := (BitVec.ofNat 198 (((0x7ffffe003ff800f * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v257 : W := (BitVec.ofNat 198 (((0x7ffffe003ff800f * 2^64 + 0xfe000001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v258 : W := (BitVec.ofNat 198 (((0x7ffffe003ff800f * 2^64 + 0xfe000003706e0dc1) * 2^64 + 0xb83706e0dc1b8370) : Nat))
def v259 : W := (BitVec.ofNat 198 (((0x7ffffe003ff800f * 2^64 + 0xfe00000570ae15c2) * 2^64 + 0xb8570ae15c2b8570) : Nat))
def v260 : W := (BitVec.ofNat 198 (((0x7ffffe003ff800f * 2^64 + 0xfe003ff9702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v261 : W := (BitVec.ofNat 198 (((0x7ffffe003ff800f * 2^64 + 0xffffc001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v262 : W := (BitVec.ofNat 198 (((0x7ffffe003ff800f * 2^64 + 0xffffc001f43e87d0) * 2^64 + 0xfa1f43e87d0fa1f4) : Nat))
def v263 : W := (BitVec.ofNat 198 (((0x7ffffe003fffff0 * 2^64 + 0x4788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v264 : W := (BitVec.ofNat 198 (((0x7ffffe003ffffff * 2^64 + 0xfe000001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v265 : W := (BitVec.ofNat 198 (((0x7ffffe003ffffff * 2^64 + 0xfe00000570ae15c2) * 2^64 + 0xb8570ae15c2b8570) : Nat))
def v266 : W := (BitVec.ofNat 198 (((0x7ffffe003ffffff * 2^64 + 0xfe00000578af15e2) * 2^64 + 0xbc578af15e2bc578) : Nat))
def v267 : W := (BitVec.ofNat 198 (((0x7ffffe003ffffff * 2^64 + 0xfe003ff9702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v268 : W := (BitVec.ofNat 198 (((0x7ffffe003ffffff * 2^64 + 0xffffc001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v269 : W := (BitVec.ofNat 198 (((0x7ffffe003ffffff * 2^64 + 0xffffc005fcbf97f2) * 2^64 + 0xfe5fcbf97f2fe5fc) : Nat))
def v270 : W := (BitVec.ofNat 198 (((0x7ffffe003ffffff * 2^64 + 0xfffffff9712e25c4) * 2^64 + 0xb89712e25c4b8971) : Nat))
def v271 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v272 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v273 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x710e21c4) * 2^64 + 0x388710e21c438871) : Nat))
def v274 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v275 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x2704e09c1) * 2^64 + 0x382704e09c138270) : Nat))
def v276 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x2714e29c5) * 2^64 + 0x38a714e29c538a71) : Nat))
def v277 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x3716e2dc5) * 2^64 + 0xb8b716e2dc5b8b71) : Nat))
def v278 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x671ce39c7) * 2^64 + 0x38e71ce39c738e71) : Nat))
def v279 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x3ff8700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v280 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x3ffa714e29c5) * 2^64 + 0x38a714e29c538a71) : Nat))
def v281 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x1ffc000700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v282 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v283 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x1ffc002714e29c5) * 2^64 + 0x38a714e29c538a71) : Nat))
def v284 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x1ffc002f55eabd5) * 2^64 + 0x7aaf55eabd57aaf5) : Nat))
def v285 : W := (BitVec.ofNat 198 (((0x7fffffffc000000 * 2^64 + 0x1fffff800000000) * 2^64 + 0x0) : Nat))
def v286 : W := (BitVec.ofNat 198 (((0x7fffffffc00000f * 2^64 + 0xfe000002714e29c5) * 2^64 + 0x38a714e29c538a71) : Nat))
def v287 : W := (BitVec.ofNat 198 (((0x7fffffffc007ff0 * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v288 : W := (BitVec.ofNat 198 (((0x7fffffffc007ff0 * 2^64 + 0x2714e29c5) * 2^64 + 0x38a714e29c538a71) : Nat))
def v289 : W := (BitVec.ofNat 198 (((0x7fffffffc007ff0 * 2^64 + 0x4788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v290 : W := (BitVec.ofNat 198 (((0x7fffffffc007ff0 * 2^64 + 0x679cf39e7) * 2^64 + 0x3ce79cf39e73ce79) : Nat))
def v291 : W := (BitVec.ofNat 198 (((0x7fffffffc007ff0 * 2^64 + 0x3ff8700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v292 : W := (BitVec.ofNat 198 (((0x7fffffffc007ff0 * 2^64 + 0x1ffc000700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v293 : W := (BitVec.ofNat 198 (((0x7fffffffc007fff * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v294 : W := (BitVec.ofNat 198 (((0x7fffffffc007fff * 2^64 + 0xfffffff8710e21c4) * 2^64 + 0x388710e21c438871) : Nat))
def v295 : W := (BitVec.ofNat 198 (((0x7fffffffc007fff * 2^64 + 0xfffffffa21442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v296 : W := (BitVec.ofNat 198 (((0x7fffffffc007fff * 2^64 + 0xfffffffa714e29c5) * 2^64 + 0x38a714e29c538a71) : Nat))
def v297 : W := (BitVec.ofNat 198 (((0x7fffffffc007fff * 2^64 + 0xfffffffe79cf39e7) * 2^64 + 0x3ce79cf39e73ce79) : Nat))
def v298 : W := (BitVec.ofNat 198 (((0x7ffffffffff8000 * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v299 : W := (BitVec.ofNat 198 (((0x7ffffffffff8000 * 2^64 + 0x7e0fc1f8) * 2^64 + 0x3f07e0fc1f83f07e) : Nat))
def v300 : W := (BitVec.ofNat 198 (((0x7ffffffffff8000 * 2^64 + 0x2714e29c5) * 2^64 + 0x38a714e29c538a71) : Nat))
def v301 : W := (BitVec.ofNat 198 (((0x7ffffffffff8000 * 2^64 + 0x27f4fe9fd) * 2^64 + 0x3fa7f4fe9fd3fa7f) : Nat))
def v302 : W := (BitVec.ofNat 198 (((0x7ffffffffff8000 * 2^64 + 0x1ffc0008e11c238) * 2^64 + 0x4708e11c2384708e) : Nat))
def v303 : W := (BitVec.ofNat 198 (((0x7ffffffffff8000 * 2^64 + 0x1ffc000fe1fc3f8) * 2^64 + 0x7f0fe1fc3f87f0fe) : Nat))
def v304 : W := (BitVec.ofNat 198 (((0x7ffffffffff8000 * 2^64 + 0x1ffc002ff5febfd) * 2^64 + 0x7faff5febfd7faff) : Nat))
def v305 : W := (BitVec.ofNat 198 (((0x7ffffffffff800f * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v306 : W := (BitVec.ofNat 198 (((0x7ffffffffff800f * 2^64 + 0xfe000001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v307 : W := (BitVec.ofNat 198 (((0x7ffffffffff800f * 2^64 + 0xfe0000017e2fc5f8) * 2^64 + 0xbf17e2fc5f8bf17e) : Nat))
def v308 : W := (BitVec.ofNat 198 (((0x7ffffffffff800f * 2^64 + 0xfe000003706e0dc1) * 2^64 + 0xb83706e0dc1b8370) : Nat))
def v309 : W := (BitVec.ofNat 198 (((0x7ffffffffff800f * 2^64 + 0xfe000003716e2dc5) * 2^64 + 0xb8b716e2dc5b8b71) : Nat))
def v310 : W := (BitVec.ofNat 198 (((0x7ffffffffff800f * 2^64 + 0xfe003ff9702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v311 : W := (BitVec.ofNat 198 (((0x7ffffffffff800f * 2^64 + 0xffffc001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v312 : W := (BitVec.ofNat 198 (((0x7ffffffffff800f * 2^64 + 0xffffc001fe3fc7f8) * 2^64 + 0xff1fe3fc7f8ff1fe) : Nat))
def v313 : W := (BitVec.ofNat 198 (((0x7fffffffffffff0 * 2^64 + 0x4788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v314 : W := (BitVec.ofNat 198 (((0x7fffffffffffff0 * 2^64 + 0x47e8fd1fa) * 2^64 + 0x3f47e8fd1fa3f47e) : Nat))
def v315 : W := (BitVec.ofNat 198 (((0x7fffffffffffff0 * 2^64 + 0x1ffc004fe9fd3fa) * 2^64 + 0x7f4fe9fd3fa7f4fe) : Nat))
def v316 : W := (BitVec.ofNat 198 (((0x7ffffffffffffff * 2^64 + 0xfe000001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v317 : W := (BitVec.ofNat 198 (((0x7ffffffffffffff * 2^64 + 0xfe000003716e2dc5) * 2^64 + 0xb8b716e2dc5b8b71) : Nat))
def v318 : W := (BitVec.ofNat 198 (((0x7ffffffffffffff * 2^64 + 0xfe00000578af15e2) * 2^64 + 0xbc578af15e2bc578) : Nat))
def v319 : W := (BitVec.ofNat 198 (((0x7ffffffffffffff * 2^64 + 0xfe0000057eafd5fa) * 2^64 + 0xbf57eafd5fabf57e) : Nat))
def v320 : W := (BitVec.ofNat 198 (((0x7ffffffffffffff * 2^64 + 0xfe003ff9702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v321 : W := (BitVec.ofNat 198 (((0x7ffffffffffffff * 2^64 + 0xffffc001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v322 : W := (BitVec.ofNat 198 (((0x7ffffffffffffff * 2^64 + 0xffffc005febfd7fa) * 2^64 + 0xff5febfd7faff5fe) : Nat))
def v323 : W := (BitVec.ofNat 198 (((0x7ffffffffffffff * 2^64 + 0xfffffffb716e2dc5) * 2^64 + 0xb8b716e2dc5b8b71) : Nat))
def v324 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v325 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x80100200) * 2^64 + 0x4008010020040080) : Nat))
def v326 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x100200400) * 2^64 + 0x8010020040080100) : Nat))
def v327 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x200400801) * 2^64 + 0x20040080100200) : Nat))
def v328 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x400801002) * 2^64 + 0x40080100200400) : Nat))
def v329 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v330 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x781f03e07) * 2^64 + 0xc0f81f03e07c0f81) : Nat))
def v331 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v332 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x788f11e23) * 2^64 + 0xc4788f11e23c4788) : Nat))
def v333 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x790f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v334 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x7a0f41e83) * 2^64 + 0xd07a0f41e83d07a0) : Nat))
def v335 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x7c0f81f03) * 2^64 + 0xe07c0f81f03e07c0) : Nat))
def v336 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x3ff800000000) * 2^64 + 0x0) : Nat))
def v337 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x3fff80f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v338 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000000000) * 2^64 + 0x1ffc00780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v339 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf80000000000000f) * 2^64 + 0xfe00000780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v340 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v341 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v342 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x4c8991322) * 2^64 + 0x644c8991322644c8) : Nat))
def v343 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x548a91522) * 2^64 + 0xa4548a91522a4548) : Nat))
def v344 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x648c91923) * 2^64 + 0x24648c9192324648) : Nat))
def v345 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v346 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x788f11e23) * 2^64 + 0xc4788f11e23c4788) : Nat))
def v347 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x7c0f81f03) * 2^64 + 0xe07c0f81f03e07c0) : Nat))
def v348 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x7c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v349 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x7ccf99f33) * 2^64 + 0xe67ccf99f33e67cc) : Nat))
def v350 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x7d8fb1f63) * 2^64 + 0xec7d8fb1f63ec7d8) : Nat))
def v351 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x7e8fd1fa3) * 2^64 + 0xf47e8fd1fa3f47e8) : Nat))
def v352 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x3ffc00801002) * 2^64 + 0x40080100200400) : Nat))
def v353 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x3ffc48891122) * 2^64 + 0x2444889112224448) : Nat))
def v354 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x3fff80f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v355 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x3fffc8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v356 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x1ffc00780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v357 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007ff0) * 2^64 + 0x1ffc007c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v358 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xfe00000780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v359 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xfe000007c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v360 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v361 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xfffffffa01402805) * 2^64 + 0xa0140280500a01) : Nat))
def v362 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xffffffff81f03e07) * 2^64 + 0xc0f81f03e07c0f81) : Nat))
def v363 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000000007fff) * 2^64 + 0xffffffffc9f93f27) * 2^64 + 0xe4fc9f93f27e4fc9) : Nat))
def v364 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff8000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v365 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff8000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v366 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff800f) * 2^64 + 0xfe00000000000000) * 2^64 + 0x0) : Nat))
def v367 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff800f) * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v368 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff800f) * 2^64 + 0xfe00000190320640) * 2^64 + 0xc8190320640c8190) : Nat))
def v369 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff800f) * 2^64 + 0xfe00000310620c41) * 2^64 + 0x88310620c4188310) : Nat))
def v370 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff800f) * 2^64 + 0xfe00000510a21442) * 2^64 + 0x88510a2144288510) : Nat))
def v371 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff800f) * 2^64 + 0xfe00000780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v372 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff800f) * 2^64 + 0xfe00000790f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v373 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff800f) * 2^64 + 0xfe000007b0f61ec3) * 2^64 + 0xd87b0f61ec3d87b0) : Nat))
def v374 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff800f) * 2^64 + 0xfe000007d0fa1f43) * 2^64 + 0xe87d0fa1f43e87d0) : Nat))
def v375 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff800f) * 2^64 + 0xfe003ff910220440) * 2^64 + 0x8811022044088110) : Nat))
def v376 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff800f) * 2^64 + 0xfe003fff90f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v377 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ff800f) * 2^64 + 0xffffc00790f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v378 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003fffff0) * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v379 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003fffff0) * 2^64 + 0x7c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v380 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v381 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xfe00000558ab1562) * 2^64 + 0xac558ab1562ac558) : Nat))
def v382 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xfe00000790f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v383 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xfe000007d0fa1f43) * 2^64 + 0xe87d0fa1f43e87d0) : Nat))
def v384 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xfe000007d8fb1f63) * 2^64 + 0xec7d8fb1f63ec7d8) : Nat))
def v385 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xfe003ffd10a21442) * 2^64 + 0x88510a2144288510) : Nat))
def v386 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xfe003fff90f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v387 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xffffc00790f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v388 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v389 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800000003ffffff) * 2^64 + 0xffffffff91f23e47) * 2^64 + 0xc8f91f23e47c8f91) : Nat))
def v390 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v391 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x1002004) * 2^64 + 0x80100200400801) : Nat))
def v392 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x20040080) * 2^64 + 0x1002004008010020) : Nat))
def v393 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x80100200) * 2^64 + 0x4008010020040080) : Nat))
def v394 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x100200400) * 2^64 + 0x8010020040080100) : Nat))
def v395 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x120240480) * 2^64 + 0x9012024048090120) : Nat))
def v396 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v397 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x2a1542a85) * 2^64 + 0x50aa1542a8550aa1) : Nat))
def v398 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x321642c85) * 2^64 + 0x90b21642c8590b21) : Nat))
def v399 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x400801002) * 2^64 + 0x40080100200400) : Nat))
def v400 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x621c43887) * 2^64 + 0x10e21c4388710e21) : Nat))
def v401 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v402 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x781f03e07) * 2^64 + 0xc0f81f03e07c0f81) : Nat))
def v403 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x7a0f41e83) * 2^64 + 0xd07a0f41e83d07a0) : Nat))
def v404 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x7a1f43e87) * 2^64 + 0xd0fa1f43e87d0fa1) : Nat))
def v405 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x7b1f63ec7) * 2^64 + 0xd8fb1f63ec7d8fb1) : Nat))
def v406 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x7e1fc3f87) * 2^64 + 0xf0fe1fc3f87f0fe1) : Nat))
def v407 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x3ff800000000) * 2^64 + 0x0) : Nat))
def v408 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x3ffa21442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v409 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x3fff80f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v410 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x3fffa1f43e87) * 2^64 + 0xd0fa1f43e87d0fa1) : Nat))
def v411 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x1ffc00780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v412 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc000000) * 2^64 + 0x1ffc007a1f43e87) * 2^64 + 0xd0fa1f43e87d0fa1) : Nat))
def v413 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc00000f) * 2^64 + 0xfe000007a1f43e87) * 2^64 + 0xd0fa1f43e87d0fa1) : Nat))
def v414 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007ff0) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v415 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007ff0) * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v416 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007ff0) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v417 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007ff0) * 2^64 + 0x7a1f43e87) * 2^64 + 0xd0fa1f43e87d0fa1) : Nat))
def v418 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007ff0) * 2^64 + 0x7c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v419 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007ff0) * 2^64 + 0x7e9fd3fa7) * 2^64 + 0xf4fe9fd3fa7f4fe9) : Nat))
def v420 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007ff0) * 2^64 + 0x3ffc00801002) * 2^64 + 0x40080100200400) : Nat))
def v421 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007ff0) * 2^64 + 0x3fff80f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v422 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v423 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xfffffff821042084) * 2^64 + 0x1082104208410821) : Nat))
def v424 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xfffffffa21442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v425 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xffffffff81f03e07) * 2^64 + 0xc0f81f03e07c0f81) : Nat))
def v426 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xffffffffa1f43e87) * 2^64 + 0xd0fa1f43e87d0fa1) : Nat))
def v427 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffc007fff) * 2^64 + 0xffffffffe9fd3fa7) * 2^64 + 0xf4fe9fd3fa7f4fe9) : Nat))
def v428 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v429 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0xe01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v430 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v431 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v432 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0x78ef1de3b) * 2^64 + 0xc778ef1de3bc778e) : Nat))
def v433 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0x7a1f43e87) * 2^64 + 0xd0fa1f43e87d0fa1) : Nat))
def v434 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff8000) * 2^64 + 0x7aff5febf) * 2^64 + 0xd7faff5febfd7faf) : Nat))
def v435 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v436 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe000001302604c0) * 2^64 + 0x981302604c098130) : Nat))
def v437 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe00000190320640) * 2^64 + 0xc8190320640c8190) : Nat))
def v438 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe00000331662cc5) * 2^64 + 0x98b31662cc598b31) : Nat))
def v439 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe00000510a21442) * 2^64 + 0x88510a2144288510) : Nat))
def v440 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe00000790f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v441 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe0000079ef3de7b) * 2^64 + 0xcf79ef3de7bcf79e) : Nat))
def v442 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe000007b0f61ec3) * 2^64 + 0xd87b0f61ec3d87b0) : Nat))
def v443 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe000007b1f63ec7) * 2^64 + 0xd8fb1f63ec7d8fb1) : Nat))
def v444 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe003ff910220440) * 2^64 + 0x8811022044088110) : Nat))
def v445 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffff800f) * 2^64 + 0xfe003fff90f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v446 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffffffff0) * 2^64 + 0x44e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v447 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffffffff0) * 2^64 + 0x7c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v448 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001ffffffff0) * 2^64 + 0x7cef9df3b) * 2^64 + 0xe77cef9df3be77ce) : Nat))
def v449 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v450 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xfe00000558ab1562) * 2^64 + 0xac558ab1562ac558) : Nat))
def v451 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xfe00000790f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v452 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xfe000007b1f63ec7) * 2^64 + 0xd8fb1f63ec7d8fb1) : Nat))
def v453 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xfe000007d8fb1f63) * 2^64 + 0xec7d8fb1f63ec7d8) : Nat))
def v454 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xfe000007defbdf7b) * 2^64 + 0xef7defbdf7bef7de) : Nat))
def v455 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xfe003ffd10a21442) * 2^64 + 0x88510a2144288510) : Nat))
def v456 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xfe003fff90f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v457 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v458 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xfffffffa21442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v459 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800001fffffffff) * 2^64 + 0xffffffffb1f63ec7) * 2^64 + 0xd8fb1f63ec7d8fb1) : Nat))
def v460 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000000000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v461 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000000000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v462 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000000000) * 2^64 + 0x3ff800000000) * 2^64 + 0x0) : Nat))
def v463 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000000000) * 2^64 + 0x3ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v464 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000000000) * 2^64 + 0x3ff80600c018) * 2^64 + 0x300600c01803006) : Nat))
def v465 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000000000) * 2^64 + 0x3ff80a014028) * 2^64 + 0x500a0140280500a) : Nat))
def v466 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000000000) * 2^64 + 0x3fff82f05e0b) * 2^64 + 0xc1782f05e0bc1782) : Nat))
def v467 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000000000) * 2^64 + 0x1fffff802004008) * 2^64 + 0x100200400801002) : Nat))
def v468 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe00000000f) * 2^64 + 0xfe003ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v469 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007ff0) * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v470 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007ff0) * 2^64 + 0x7c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v471 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007ff0) * 2^64 + 0x3ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v472 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007ff0) * 2^64 + 0x3ff80a014028) * 2^64 + 0x500a0140280500a) : Nat))
def v473 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007ff0) * 2^64 + 0x3ffc4a89512a) * 2^64 + 0x2544a89512a2544a) : Nat))
def v474 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007ff0) * 2^64 + 0x3fffcaf95f2b) * 2^64 + 0xe57caf95f2be57ca) : Nat))
def v475 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007ff0) * 2^64 + 0x1fffff802004008) * 2^64 + 0x100200400801002) : Nat))
def v476 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007fff) * 2^64 + 0xfe003ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v477 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007fff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v478 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe000007fff) * 2^64 + 0xfffffff80300600c) * 2^64 + 0x180300600c01803) : Nat))
def v479 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff8000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v480 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff8000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v481 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff8000) * 2^64 + 0x3ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v482 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff800f) * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v483 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff800f) * 2^64 + 0xfe00000790f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v484 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff800f) * 2^64 + 0xfe003ff912224448) * 2^64 + 0x8911222444889112) : Nat))
def v485 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ff800f) * 2^64 + 0xfe003fff92f25e4b) * 2^64 + 0xc9792f25e4bc9792) : Nat))
def v486 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ffffff) * 2^64 + 0xfe003ffd5aab556a) * 2^64 + 0xad55aab556aad55a) : Nat))
def v487 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ffffff) * 2^64 + 0xfe003fffdafb5f6b) * 2^64 + 0xed7dafb5f6bed7da) : Nat))
def v488 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffe003ffffff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v489 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffc000000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v490 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffc000000) * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v491 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffc000000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v492 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffc000000) * 2^64 + 0x7a1f43e87) * 2^64 + 0xd0fa1f43e87d0fa1) : Nat))
def v493 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffc000000) * 2^64 + 0x3ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v494 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffc000000) * 2^64 + 0x3ffa2344688d) * 2^64 + 0x11a2344688d11a23) : Nat))
def v495 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffc000000) * 2^64 + 0x3fffa3f47e8f) * 2^64 + 0xd1fa3f47e8fd1fa3) : Nat))
def v496 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffc000000) * 2^64 + 0x1fffff802004008) * 2^64 + 0x100200400801002) : Nat))
def v497 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffc007ff0) * 2^64 + 0x3ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v498 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffc007ff0) * 2^64 + 0x1fffff802004008) * 2^64 + 0x100200400801002) : Nat))
def v499 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffc007fff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v500 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffc007fff) * 2^64 + 0xfffffffa21442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v501 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffc007fff) * 2^64 + 0xfffffffa2344688d) * 2^64 + 0x11a2344688d11a23) : Nat))
def v502 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v503 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v504 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v505 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x7a1f43e87) * 2^64 + 0xd0fa1f43e87d0fa1) : Nat))
def v506 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x3ff800000000) * 2^64 + 0x0) : Nat))
def v507 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x3ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v508 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x3ff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v509 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x3ffa2f45e8bd) * 2^64 + 0x17a2f45e8bd17a2f) : Nat))
def v510 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x3fff8ef1de3b) * 2^64 + 0xc778ef1de3bc778e) : Nat))
def v511 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x3fffaff5febf) * 2^64 + 0xd7faff5febfd7faf) : Nat))
def v512 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff8000) * 2^64 + 0x1fffff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v513 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff800f) * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v514 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff800f) * 2^64 + 0xfe00000790f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v515 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff800f) * 2^64 + 0xfe003ff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v516 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff800f) * 2^64 + 0xfe003ff91e23c478) * 2^64 + 0x8f11e23c4788f11e) : Nat))
def v517 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffff800f) * 2^64 + 0xfe003fff9ef3de7b) * 2^64 + 0xcf79ef3de7bcf79e) : Nat))
def v518 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffffffff0) * 2^64 + 0x3ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v519 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffffffff0) * 2^64 + 0x3ff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v520 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffffffff0) * 2^64 + 0x3ffc4e89d13a) * 2^64 + 0x2744e89d13a2744e) : Nat))
def v521 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffffffff0) * 2^64 + 0x3fffcef9df3b) * 2^64 + 0xe77cef9df3be77ce) : Nat))
def v522 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800fffffffffff0) * 2^64 + 0x1fffff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v523 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffffffff) * 2^64 + 0xfe003ff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v524 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffffffff) * 2^64 + 0xfe003ffd5eabd57a) * 2^64 + 0xaf55eabd57aaf55e) : Nat))
def v525 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffffffff) * 2^64 + 0xfe003fffdefbdf7b) * 2^64 + 0xef7defbdf7bef7de) : Nat))
def v526 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffffffff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v527 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffffffff) * 2^64 + 0xfffffff80f01e03c) * 2^64 + 0x780f01e03c0780f) : Nat))
def v528 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xf800ffffffffffff) * 2^64 + 0xfffffffa2f45e8bd) * 2^64 + 0x17a2f45e8bd17a2f) : Nat))
def v529 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v530 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v531 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffc00184308610) * 2^64 + 0xc2184308610c2184) : Nat))
def v532 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffc00284508a11) * 2^64 + 0x42284508a1142284) : Nat))
def v533 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffc00484909212) * 2^64 + 0x4248490921242484) : Nat))
def v534 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffc00780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v535 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffc00784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v536 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffc0078cf19e33) * 2^64 + 0xc678cf19e33c678c) : Nat))
def v537 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1fffff884108210) * 2^64 + 0x4208410821042084) : Nat))
def v538 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000000000) * 2^64 + 0x1ffffff84f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v539 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff00000000000f) * 2^64 + 0xffffc00784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v540 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x7c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v541 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v542 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x1ffc004cc999332) * 2^64 + 0x664cc999332664cc) : Nat))
def v543 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x1ffc00784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v544 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x1ffc0078cf19e33) * 2^64 + 0xc678cf19e33c678c) : Nat))
def v545 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x1ffc007ccf99f33) * 2^64 + 0xe67ccf99f33e67cc) : Nat))
def v546 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x1fffffc84909212) * 2^64 + 0x4248490921242484) : Nat))
def v547 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007ff0) * 2^64 + 0x1ffffff84f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v548 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007fff) * 2^64 + 0xffffc00784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v549 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000000007fff) * 2^64 + 0xffffffff85f0be17) * 2^64 + 0xc2f85f0be17c2f85) : Nat))
def v550 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000003ff8000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v551 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000003ff8000) * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v552 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000003ff8000) * 2^64 + 0x1ffc00784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v553 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000003ff800f) * 2^64 + 0xfe00000790f21e43) * 2^64 + 0xc8790f21e43c8790) : Nat))
def v554 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000003ff800f) * 2^64 + 0xffffc00794f29e53) * 2^64 + 0xca794f29e53ca794) : Nat))
def v555 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000003fffff0) * 2^64 + 0x7c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v556 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff000003ffffff) * 2^64 + 0xffffc007dcfb9f73) * 2^64 + 0xee7dcfb9f73ee7dc) : Nat))
def v557 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc000000) * 2^64 + 0x780f01e03) * 2^64 + 0xc0780f01e03c0780) : Nat))
def v558 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc000000) * 2^64 + 0x7a1f43e87) * 2^64 + 0xd0fa1f43e87d0fa1) : Nat))
def v559 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc000000) * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v560 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc000000) * 2^64 + 0x1ffc00784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v561 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc000000) * 2^64 + 0x1ffc007a5f4be97) * 2^64 + 0xd2fa5f4be97d2fa5) : Nat))
def v562 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc007ff0) * 2^64 + 0x7c8f91f23) * 2^64 + 0xe47c8f91f23e47c8) : Nat))
def v563 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffc007fff) * 2^64 + 0xffffffffa5f4be97) * 2^64 + 0xd2fa5f4be97d2fa5) : Nat))
def v564 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001fffff8000) * 2^64 + 0x1ffc0008e11c238) * 2^64 + 0x4708e11c2384708e) : Nat))
def v565 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001fffff8000) * 2^64 + 0x1ffc00784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v566 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001fffff8000) * 2^64 + 0x1ffc0078ef1de3b) * 2^64 + 0xc778ef1de3bc778e) : Nat))
def v567 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffffffff0) * 2^64 + 0x1ffc004ce99d33a) * 2^64 + 0x674ce99d33a674ce) : Nat))
def v568 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffff001ffffffff0) * 2^64 + 0x1ffc007cef9df3b) * 2^64 + 0xe77cef9df3be77ce) : Nat))
def v569 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v570 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v571 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v572 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x2704e09c1) * 2^64 + 0x382704e09c138270) : Nat))
def v573 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x4708e11c2) * 2^64 + 0x384708e11c238470) : Nat))
def v574 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x7f0fe1fc3) * 2^64 + 0xf87f0fe1fc3f87f0) : Nat))
def v575 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x3ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v576 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x3ff8700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v577 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x3ff8720e41c8) * 2^64 + 0x390720e41c839072) : Nat))
def v578 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1ffc00084108210) * 2^64 + 0x4208410821042084) : Nat))
def v579 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1ffc00784f09e13) * 2^64 + 0xc2784f09e13c2784) : Nat))
def v580 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1ffc007f4fe9fd3) * 2^64 + 0xfa7f4fe9fd3fa7f4) : Nat))
def v581 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1fffff800000000) * 2^64 + 0x0) : Nat))
def v582 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1fffff802004008) * 2^64 + 0x100200400801002) : Nat))
def v583 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1fffff88610c218) * 2^64 + 0x4308610c21843086) : Nat))
def v584 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000000000) * 2^64 + 0x1ffffff86f0de1b) * 2^64 + 0xc3786f0de1bc3786) : Nat))
def v585 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v586 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x448891122) * 2^64 + 0x2444889112224448) : Nat))
def v587 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x4788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v588 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x578af15e2) * 2^64 + 0xbc578af15e2bc578) : Nat))
def v589 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x678cf19e3) * 2^64 + 0x3c678cf19e33c678) : Nat))
def v590 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x7f0fe1fc3) * 2^64 + 0xf87f0fe1fc3f87f0) : Nat))
def v591 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x7f8ff1fe3) * 2^64 + 0xfc7f8ff1fe3fc7f8) : Nat))
def v592 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x3ffc708e11c2) * 2^64 + 0x384708e11c238470) : Nat))
def v593 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x3ffc788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v594 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x3ffc7a8f51ea) * 2^64 + 0x3d47a8f51ea3d47a) : Nat))
def v595 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x1ffc007fcff9ff3) * 2^64 + 0xfe7fcff9ff3fe7fc) : Nat))
def v596 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x1fffff88610c218) * 2^64 + 0x4308610c21843086) : Nat))
def v597 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x1fffffcce99d33a) * 2^64 + 0x674ce99d33a674ce) : Nat))
def v598 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007ff0) * 2^64 + 0x1ffffffcef9df3b) * 2^64 + 0xe77cef9df3be77ce) : Nat))
def v599 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007fff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v600 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007fff) * 2^64 + 0xfffffff8710e21c4) * 2^64 + 0x388710e21c438871) : Nat))
def v601 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007fff) * 2^64 + 0xfffffffff1fe3fc7) * 2^64 + 0xf8ff1fe3fc7f8ff1) : Nat))
def v602 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe000007fff) * 2^64 + 0xfffffffff9ff3fe7) * 2^64 + 0xfcff9ff3fe7fcff9) : Nat))
def v603 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff8000) * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v604 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff8000) * 2^64 + 0x3ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v605 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff800f) * 2^64 + 0xfe000000700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v606 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff800f) * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v607 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff800f) * 2^64 + 0xfe000001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v608 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff800f) * 2^64 + 0xfe000003706e0dc1) * 2^64 + 0xb83706e0dc1b8370) : Nat))
def v609 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff800f) * 2^64 + 0xfe00000570ae15c2) * 2^64 + 0xb8570ae15c2b8570) : Nat))
def v610 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff800f) * 2^64 + 0xfe000007f0fe1fc3) * 2^64 + 0xf87f0fe1fc3f87f0) : Nat))
def v611 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff800f) * 2^64 + 0xfe003ff9702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v612 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff800f) * 2^64 + 0xfe003ff9722e45c8) * 2^64 + 0xb91722e45c8b9172) : Nat))
def v613 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ff800f) * 2^64 + 0xffffc007f4fe9fd3) * 2^64 + 0xfa7f4fe9fd3fa7f4) : Nat))
def v614 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ffffff) * 2^64 + 0xfe000001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v615 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ffffff) * 2^64 + 0xfe00000578af15e2) * 2^64 + 0xbc578af15e2bc578) : Nat))
def v616 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ffffff) * 2^64 + 0xfe000007f0fe1fc3) * 2^64 + 0xf87f0fe1fc3f87f0) : Nat))
def v617 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ffffff) * 2^64 + 0xfe000007f8ff1fe3) * 2^64 + 0xfc7f8ff1fe3fc7f8) : Nat))
def v618 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ffffff) * 2^64 + 0xfe003ffd70ae15c2) * 2^64 + 0xb8570ae15c2b8570) : Nat))
def v619 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ffffff) * 2^64 + 0xfe003ffd7aaf55ea) * 2^64 + 0xbd57aaf55eabd57a) : Nat))
def v620 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ffffff) * 2^64 + 0xffffc007fcff9ff3) * 2^64 + 0xfe7fcff9ff3fe7fc) : Nat))
def v621 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffe003ffffff) * 2^64 + 0xfffffffff1fe3fc7) * 2^64 + 0xf8ff1fe3fc7f8ff1) : Nat))
def v622 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x0) * 2^64 + 0x0) : Nat))
def v623 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v624 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x710e21c4) * 2^64 + 0x388710e21c438871) : Nat))
def v625 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x1702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v626 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x221442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v627 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x2714e29c5) * 2^64 + 0x38a714e29c538a71) : Nat))
def v628 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x3716e2dc5) * 2^64 + 0xb8b716e2dc5b8b71) : Nat))
def v629 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x4708e11c2) * 2^64 + 0x384708e11c238470) : Nat))
def v630 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x671ce39c7) * 2^64 + 0x38e71ce39c738e71) : Nat))
def v631 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x7f0fe1fc3) * 2^64 + 0xf87f0fe1fc3f87f0) : Nat))
def v632 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x7f1fe3fc7) * 2^64 + 0xf8ff1fe3fc7f8ff1) : Nat))
def v633 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x3ff802004008) * 2^64 + 0x100200400801002) : Nat))
def v634 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x3ff8700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v635 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x3ffa714e29c5) * 2^64 + 0x38a714e29c538a71) : Nat))
def v636 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x3ffa734e69cd) * 2^64 + 0x39a734e69cd39a73) : Nat))
def v637 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc000000) * 2^64 + 0x1ffc007f5febfd7) * 2^64 + 0xfaff5febfd7faff5) : Nat))
def v638 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007ff0) * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v639 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007ff0) * 2^64 + 0x4788f11e2) * 2^64 + 0x3c4788f11e23c478) : Nat))
def v640 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007ff0) * 2^64 + 0x7f1fe3fc7) * 2^64 + 0xf8ff1fe3fc7f8ff1) : Nat))
def v641 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007ff0) * 2^64 + 0x7f8ff1fe3) * 2^64 + 0xfc7f8ff1fe3fc7f8) : Nat))
def v642 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007ff0) * 2^64 + 0x7f9ff3fe7) * 2^64 + 0xfcff9ff3fe7fcff9) : Nat))
def v643 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007ff0) * 2^64 + 0x3ffc708e11c2) * 2^64 + 0x384708e11c238470) : Nat))
def v644 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007fff) * 2^64 + 0xfffffff801002004) * 2^64 + 0x80100200400801) : Nat))
def v645 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007fff) * 2^64 + 0xfffffff8710e21c4) * 2^64 + 0x388710e21c438871) : Nat))
def v646 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007fff) * 2^64 + 0xfffffffa21442885) * 2^64 + 0x10a2144288510a21) : Nat))
def v647 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007fff) * 2^64 + 0xfffffffa714e29c5) * 2^64 + 0x38a714e29c538a71) : Nat))
def v648 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffc007fff) * 2^64 + 0xfffffffff1fe3fc7) * 2^64 + 0xf8ff1fe3fc7f8ff1) : Nat))
def v649 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff8000) * 2^64 + 0x700e01c0) * 2^64 + 0x380700e01c038070) : Nat))
def v650 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff8000) * 2^64 + 0x2714e29c5) * 2^64 + 0x38a714e29c538a71) : Nat))
def v651 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff8000) * 2^64 + 0x3ff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v652 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff8000) * 2^64 + 0x3ff87e0fc1f8) * 2^64 + 0x3f07e0fc1f83f07e) : Nat))
def v653 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff8000) * 2^64 + 0x3ffa7f4fe9fd) * 2^64 + 0x3fa7f4fe9fd3fa7f) : Nat))
def v654 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff8000) * 2^64 + 0x1fffff80e01c038) * 2^64 + 0x700e01c0380700e) : Nat))
def v655 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff8000) * 2^64 + 0x1fffff88e11c238) * 2^64 + 0x4708e11c2384708e) : Nat))
def v656 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff8000) * 2^64 + 0x1ffffff8ef1de3b) * 2^64 + 0xc778ef1de3bc778e) : Nat))
def v657 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff800f) * 2^64 + 0xfe00000110220440) * 2^64 + 0x8811022044088110) : Nat))
def v658 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff800f) * 2^64 + 0xfe000001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v659 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff800f) * 2^64 + 0xfe000003716e2dc5) * 2^64 + 0xb8b716e2dc5b8b71) : Nat))
def v660 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff800f) * 2^64 + 0xfe00000570ae15c2) * 2^64 + 0xb8570ae15c2b8570) : Nat))
def v661 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff800f) * 2^64 + 0xfe000007f0fe1fc3) * 2^64 + 0xf87f0fe1fc3f87f0) : Nat))
def v662 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff800f) * 2^64 + 0xfe000007f1fe3fc7) * 2^64 + 0xf8ff1fe3fc7f8ff1) : Nat))
def v663 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff800f) * 2^64 + 0xfe003ff9702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v664 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffff800f) * 2^64 + 0xfe003ff97e2fc5f8) * 2^64 + 0xbf17e2fc5f8bf17e) : Nat))
def v665 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffffffff0) * 2^64 + 0x3ffc7e8fd1fa) * 2^64 + 0x3f47e8fd1fa3f47e) : Nat))
def v666 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffffffff0) * 2^64 + 0x1fffff88e11c238) * 2^64 + 0x4708e11c2384708e) : Nat))
def v667 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xfffffffffffffff0) * 2^64 + 0x1fffffcce99d33a) * 2^64 + 0x674ce99d33a674ce) : Nat))
def v668 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffffffff) * 2^64 + 0xfe000001702e05c0) * 2^64 + 0xb81702e05c0b8170) : Nat))
def v669 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffffffff) * 2^64 + 0xfe00000578af15e2) * 2^64 + 0xbc578af15e2bc578) : Nat))
def v670 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffffffff) * 2^64 + 0xfe000007f1fe3fc7) * 2^64 + 0xf8ff1fe3fc7f8ff1) : Nat))
def v671 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffffffff) * 2^64 + 0xfe000007f8ff1fe3) * 2^64 + 0xfc7f8ff1fe3fc7f8) : Nat))
def v672 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffffffff) * 2^64 + 0xfe003ffd70ae15c2) * 2^64 + 0xb8570ae15c2b8570) : Nat))
def v673 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffffffff) * 2^64 + 0xfe003ffd7eafd5fa) * 2^64 + 0xbf57eafd5fabf57e) : Nat))
def v674 : W := (BitVec.ofNat 198 ((((0x3f * 2^64 + 0xffffffffffffffff) * 2^64 + 0xfffffffff1fe3fc7) * 2^64 + 0xf8ff1fe3fc7f8ff1) : Nat))
set_option maxRecDepth 4000 in
def dic : Array W := #[v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,v25,v26,v27,v28,v29,v30,v31,v32,v33,v34,v35,v36,v37,v38,v39,v40,v41,v42,v43,v44,v45,v46,v47,v48,v49,v50,v51,v52,v53,v54,v55,v56,v57,v58,v59,v60,v61,v62,v63,v64,v65,v66,v67,v68,v69,v70,v71,v72,v73,v74,v75,v76,v77,v78,v79,v80,v81,v82,v83,v84,v85,v86,v87,v88,v89,v90,v91,v92,v93,v94,v95,v96,v97,v98,v99,v100,v101,v102,v103,v104,v105,v106,v107,v108,v109,v110,v111,v112,v113,v114,v115,v116,v117,v118,v119,v120,v121,v122,v123,v124,v125,v126,v127,v128,v129,v130,v131,v132,v133,v134,v135,v136,v137,v138,v139,v140,v141,v142,v143,v144,v145,v146,v147,v148,v149,v150,v151,v152,v153,v154,v155,v156,v157,v158,v159,v160,v161,v162,v163,v164,v165,v166,v167,v168,v169,v170,v171,v172,v173,v174,v175,v176,v177,v178,v179,v180,v181,v182,v183,v184,v185,v186,v187,v188,v189,v190,v191,v192,v193,v194,v195,v196,v197,v198,v199,v200,v201,v202,v203,v204,v205,v206,v207,v208,v209,v210,v211,v212,v213,v214,v215,v216,v217,v218,v219,v220,v221,v222,v223,v224,v225,v226,v227,v228,v229,v230,v231,v232,v233,v234,v235,v236,v237,v238,v239,v240,v241,v242,v243,v244,v245,v246,v247,v248,v249,v250,v251,v252,v253,v254,v255,v256,v257,v258,v259,v260,v261,v262,v263,v264,v265,v266,v267,v268,v269,v270,v271,v272,v273,v274,v275,v276,v277,v278,v279,v280,v281,v282,v283,v284,v285,v286,v287,v288,v289,v290,v291,v292,v293,v294,v295,v296,v297,v298,v299,v300,v301,v302,v303,v304,v305,v306,v307,v308,v309,v310,v311,v312,v313,v314,v315,v316,v317,v318,v319,v320,v321,v322,v323,v324,v325,v326,v327,v328,v329,v330,v331,v332,v333,v334,v335,v336,v337,v338,v339,v340,v341,v342,v343,v344,v345,v346,v347,v348,v349,v350,v351,v352,v353,v354,v355,v356,v357,v358,v359,v360,v361,v362,v363,v364,v365,v366,v367,v368,v369,v370,v371,v372,v373,v374,v375,v376,v377,v378,v379,v380,v381,v382,v383,v384,v385,v386,v387,v388,v389,v390,v391,v392,v393,v394,v395,v396,v397,v398,v399,v400,v401,v402,v403,v404,v405,v406,v407,v408,v409,v410,v411,v412,v413,v414,v415,v416,v417,v418,v419,v420,v421,v422,v423,v424,v425,v426,v427,v428,v429,v430,v431,v432,v433,v434,v435,v436,v437,v438,v439,v440,v441,v442,v443,v444,v445,v446,v447,v448,v449,v450,v451,v452,v453,v454,v455,v456,v457,v458,v459,v460,v461,v462,v463,v464,v465,v466,v467,v468,v469,v470,v471,v472,v473,v474,v475,v476,v477,v478,v479,v480,v481,v482,v483,v484,v485,v486,v487,v488,v489,v490,v491,v492,v493,v494,v495,v496,v497,v498,v499,v500,v501,v502,v503,v504,v505,v506,v507,v508,v509,v510,v511,v512,v513,v514,v515,v516,v517,v518,v519,v520,v521,v522,v523,v524,v525,v526,v527,v528,v529,v530,v531,v532,v533,v534,v535,v536,v537,v538,v539,v540,v541,v542,v543,v544,v545,v546,v547,v548,v549,v550,v551,v552,v553,v554,v555,v556,v557,v558,v559,v560,v561,v562,v563,v564,v565,v566,v567,v568,v569,v570,v571,v572,v573,v574,v575,v576,v577,v578,v579,v580,v581,v582,v583,v584,v585,v586,v587,v588,v589,v590,v591,v592,v593,v594,v595,v596,v597,v598,v599,v600,v601,v602,v603,v604,v605,v606,v607,v608,v609,v610,v611,v612,v613,v614,v615,v616,v617,v618,v619,v620,v621,v622,v623,v624,v625,v626,v627,v628,v629,v630,v631,v632,v633,v634,v635,v636,v637,v638,v639,v640,v641,v642,v643,v644,v645,v646,v647,v648,v649,v650,v651,v652,v653,v654,v655,v656,v657,v658,v659,v660,v661,v662,v663,v664,v665,v666,v667,v668,v669,v670,v671,v672,v673,v674]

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
def t2g0 : BankTree := (lf 15 [0x21a804a9ca3c2b30,0x3130a6a9221a6e91,0x80c29ba18869ba10,0x29b6ccfa30a6e5e1,0xa6da821a6da6400c,0xa6420c29a6990130,0x9cc29b5bd2530a3d,0x29b5a13130a6d6f4])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t2g0 : t2g0.rows.all (refuses 1 t1_0) = true := by decide +kernel
def t2_0 : BankTree := t2g0
theorem safe2 : Safe 2 t2_0 := certify 1 t1_0 t2_0 safe1 vfy_t2g0
def t3g0 : BankTree := (br [v43,v655,v658,v669] (br [v43,v164,v508,v668] (lf 42 [0x131a4a8f0ac1740,0x1a3c2b06d028f699,0x1a5c4e9413a484e9,0x68fa188a8fa10313,0x9786031a3e5f174c,0x31a3db33e8c68f,0x4c68f6a08a8f699,0x322a3dc922a3da64,0xd2531a3e0e22a3df,0x31a3d6f49cc68f5b,0x3d684c8c68f5a131,0x10ad0292a3da631a,0x88a9a9bc8a9b9b83,0x9f88a9a9cc8a9b9c,0x6f0f0c68fa0c8a8f,0x243f31a3e7322a3e,0x2a3c8a8fa288a8fa,0xa9b9784831a4c4e9,0x88a8f9988a9a97c8,0x3199e47188c68f9a,0xe90a290c692a3c79,0x9adf6227]) (lf 43 [0xa013a71fc2902b40,0x49fc2b4c69281c8a,0xf31cc692a3cb031a,0xcc66973cca319b1c,0x9a6cce031a6db337,0xc68f71c8a8f7048a,0x2a3cf031a3db33b0,0xd8c22a6d86400c69,0x6308a9a6190131a6,0x8f6908a8f6788a9a,0x3d8c22a3d86420c6,0x77d88a476b10a31a,0xf31a4c4e92a3c8a4,0xa6d6f448c69b5bd0,0x8f5f08a9a5bd1431,0x6d444c4c68f6048a,0xf5f4c692a3d5c31a,0x88a8fa258031a4e8,0x31a4a8f67cc68fa2,0x4a8f764c692a3dc2,0x1a504e92a3e0831a,0xa8f9fcc693a3e673,0x29ba4a8f31a4])) (br [v96,v224,v455,v655] (lf 43 [0x9622a7692a3c2b40,0x1a6e571203140a86,0xa9b8e48a451e4603,0xa1a5518cc69a8e88,0x8691c8a456a07931,0x6da822a6da637cc6,0xa6a08a9a698e031a,0x8fa31a3da63b0c69,0x43cc69b6308a9b61,0xc69b5a11231a6d68,0xb5112531a6968450,0x3c40a6d4449cc69,0x8f698e031a3e3a18,0x3d68450c68f6a08a,0xf22a3e5b1803f40a,0x88a8f724e031a3e5,0x22a3da6404c68f72,0xc68f6111431a3da8,0xf3e84840a3d684d4,0x4c69b5a10031a6d6,0x8f5a10831a696840,0xe4c65e9546318102,0x69b5bcdf3197a471,0xa3d7c22a696f380c,0xa3d8122]) (lf 43 [0x31a3dc73806040,0xa3e5f5f4c69b511,0xddc22891cf3ec624,0x18d02475a10a3185,0x556f49cc6556a100,0x13191da840079409,0x91d6f49cc68f6990,0xa44085dcf3ec8040,0x7699013182dbb3ec,0x1a6420c60e8208a0,0x438c60e7f10a317f,0xc60b5d1283182d94,0x6404ad4082d4950c,0xa3da6404b0407f1a,0xfb2c901fc5d12531,0x17f194438c5fc6ec,0x14950cc5fc5d1283,0x319a5cf370cd407f,0x3cdc36101dc52543,0x1cf5254336902627,0x3c1028f725803810,0x990a405028f69901,0xf31a3da6570c68f6,0xa3dd9698c68f6999,0x40a6e8f22a3e0822,0x11440a3d684d50a,0xdfc5d12540a3d846,0xa3e0822a6])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t3g0 : t3g0.rows.all (refuses 2 t2_0) = true := by decide +kernel
def t3_0 : BankTree := t3g0
theorem safe3 : Safe 3 t3_0 := certify 2 t2_0 t3_0 safe2 vfy_t3g0
def t4g0 : BankTree := (br [v27,v43,v257,v430,v655] (br [v27,v43,v72,v655,v658] (lf 42 [0x8e8f9bc310ac1750,0x2a3e5f120ca8f9cc,0xdb3380ca927f0a43,0x6308e8f6190132a3,0x3141a3d6f450ca8f,0xf698e032a3e3a180,0xd68450ca8f6a08e8,0x41a3d684044841a3,0x4a441a3d6f38060,0x8310ac1b507f1a64,0x9c08e8f9bc8e8f9b,0x8f9c88e8f9c48e8f,0x8e8f9d08e8f9cc8e,0xe08e8f9d88e8f9d4,0xf9ec8e8f9e88e8e9,0xe8fa1c8e8fa148e8,0x88e8fa248e8ea208,0xa4c5292a3c8e8fa2,0x5d120ca8f97c4432,0x3e5f23a3e5e23a3e,0x3a3e6123a3e6023a,0xa3e6323a3a622]) (lf 43 [0xca92a3c480ac1b50,0xf91c6232a3e5f180,0xa8f23a4a4718cca5,0x1c4ca8f8e86d32a4,0x8dfa404a432a3e5f,0x5052927f08e647d8,0x1cca92a3c8e9714a,0xa6273cca32995cf3,0xa49fc23a49cf334c,0xb3380ca8f6ccdf32,0x3db723a3db423a3d,0x3a3e0123a3dbc23a,0xa8f6ccfb32a4a8f2,0xa3d8c23a3d86400c,0x8f61c8e8f6190132,0x8e8f6288e8f6208e,0x388e8f6308e8f62c,0xf6408e8f63c8e8f6,0xe8f65c8e8e6508e8,0x8e8f6988e8f6608,0xa3c52476b08e8f6a])) (br [v27,v43,v463,v655,v658] (lf 43 [0x8e8f6b9010ac1b50,0xa48e8f6d88e8f6cc,0x77d88e8f7a88e8f7,0xf23a3df723a3c524,0xa8f23a3e7323a3e6,0xa3d6f43cca9314a4,0x6f448ca8f5bd1032,0xbc8e8f5b91432a3d,0xf5c88e8f5c48e8f5,0xe8f5dc8e8e5d08e8,0x48e8f7888e8f6cc8,0x474ca8f97c8e8f80,0x8e8f5bd28327f174,0x2a3d444c4ca8e5d0,0xd6f4d4ca8f511323,0xa3d4932a3e5f23a3,0x8f23a3e735bcca92,0x288e8fa257432a4e,0xc32a4a8f618ca8fa,0xa4a8f650ca8f97d8,0x92a3c8e8f9bdb332,0xa3e5f6d8ca]) (lf 43 [0xca92a3dcf0ac1b50,0x3a4a4723a4a2f7f0,0xe8f9ce5f32a4a8f2,0xa4a8f9bcca93a3c8,0x41a629623a4a8f22,0xe85d32a3e5712031,0x92391463180ca8f8,0xe3b23a3e3a23a3e3,0xa3e3d23a3e3c23a3,0x23a3e4023a3a3e23,0x5b23a3a5923a3e58,0x3e6f23a3e5f23a3e,0x3a3e7a23a3e7323a,0x332a3a8823a3e872,0xcca8691c8e456a06,0x32a3da823a3da637,0x8e8f69c8e8f698e0,0x288e8f7248e8f6a0,0xf7d08e8f7cc8e8f7,0xd8c23a3d863e8ca8,0x6a08e8f698fb32a3,0x28f])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t4g0 : t4g0.rows.all (refuses 3 t3_0) = true := by decide +kernel
def t4g1 : BankTree := (br [v27,v257,v276,v360,v655] (br [v27,v93,v257,v324,v655] (lf 42 [0xca8e6a8fb0c41b50,0x2a3da823a3da6404,0xd68440ca8f5a10f3,0x450ca8f5a11232a3,0x8423a3d6923a3d68,0x3da823a3da623a3d,0x2a3df323a3ddd23a,0xd4449cca8f511253,0x5a88e8f5a12832a3,0x8e6a88e8f6a08e8e,0xcd6832a3d684d4ca,0xf698ca8fa1c8e8f9,0x9a832a3e8523a3e6,0x9cc8e8f9608e8f8e,0x1111068fa1c8e8f,0xf5bcfa121068f5a1,0x10132a3d68400ca8,0x6108e8f5a48e8f5a,0x8f7748e8f6988e8f,0x3e5f5a0ca8f7a08e,0x43297e4718c5d41a,0x97dcf334ca5f7f0a,0x28f5bce032]) (lf 43 [0x68f511011741b50,0xf37cca5e91c63181,0xc8e8f5b8e032a3d6,0x5dc8e8f5c88e8f5b,0x8f6f08e8f6cc8e8f,0x3d6f3ecca8f7888e,0xf5110032a397423a,0xd6f23a3d68404ca8,0x4a0ca8f5bd1432a3,0x8e8f8e96f32a3d6f,0x75a101189068f97c,0x4ca476a10018d064,0x49cca8f1491da640,0x6475a1323291d6f,0x11c5068f5a0e01b5,0x69901291068f5a10,0x237f1c923a3c51fc,0x2532839fc237f1f3,0x27f1684c8c9fc5d1,0xcdc33506927f1a63,0x1473da6404ca6273,0xe04173d684c8c9fc,0xf6a16f32a3da6404,0xda632a3dc95d0ca8,0x28f6c])) (br [v43,v49,v176,v623,v655] (lf 43 [0xca8f5a1144041b50,0xf6994932a3d684d4,0xda823a3d8c5a0ca8,0x650ca8f6998632a3,0x8e8f73da632a3da6,0x4e8f1491c522f7f0,0x51068f83daa32a3c,0xd845d0ca8f5bd684,0x41a3dfc5d12541a3,0x882950a3e0f5d128,0xcfb291061773cfb1,0x327f194438c9fc6e,0xf14950cc9fc5d128,0xb5073d4950ccd417,0x9cc8e8f9bc3f0c42,0x392391479120ca8f,0x3e4923a6a3a23a6e,0xb91c6232a3e5023a,0xa55239ce5418cca4,0x1e4ca7391c75329c,0x7323a3e6f239ca47,0xc527e7f0a432a3e,0xb4ca73149be0723a,0x273149bdfc2]) (lf 43 [0x8e8f9bcb00c42b50,0x34ca8b9e08e8f9cc,0xa7373cd6329cdd73,0x9e67823a3e73360c,0x9b6308e9b618df32,0x698c23a6986380ca,0x2a3da423a3d9e23a,0xa8f6308e8f618ec3,0xa3e6f2391dac3c0c,0x9b5110f32a3e7323,0x111432a6d44448ca,0xf5808e8f5508e9a5,0xd5c32a3e73554ca8,0x67cca8f9cc8e8f9b,0x8e8f9bdd932a3e6f,0x20ca8f9d88e8f9cc,0x523a3e7323a3e6f8,0xe4b32a3e7623a3e7,0x32a3e73954ca8f9c,0xca9ba3c8e8f9fe6f,0x9a3e7832a6e8f9cc,0xcca8f8e8480f1069,0x6f7f0a4329ce4718,0x2])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t4g1 : t4g1.rows.all (refuses 3 t3_0) = true := by decide +kernel
def t4g2 : BankTree := (br [v43,v99,v109,v583,v587] (br [v43,v72,v205,v463,v618] (lf 42 [0xca737f0a40f02b50,0xf618e0329cdcf334,0xd44450ca8f6308e8,0x23a3e5b1203f41a3,0xca478e86232a3e5f,0xf8e87132a4e4718c,0x28a14a25fc290ca8,0xdcf334ca9314a485,0xa3c52476b0e032a4,0x23a3db323a3dae23,0x1328d5fb23a3db6,0x50ca8f6308e8f619,0xa32a3d6f23a3d6c4,0x4ca177ec8e3573d2,0x4718c4841a3d444d,0x8e5f9508e6a1499a,0x297e471d4ca5e954,0xa8f97c8e5e91c793,0xc8e6a14999fc290c,0x3297dfc2b4ca5f81,0xca8b9888e8f97cb0,0x999cf334]) (lf 43 [0x8e6a73ccd1202b50,0x58ca699708e5f75c,0xe62970d83297dcf3,0xa6d6f37cca8f97c8,0x8f5f08e9a5bce032,0x3d6f3b0ca8f6048e,0x4400ca8f97cf032a,0x8e9a5110132a6d4,0x420ca8f5808e8f55,0xca8f97d0a32a3d44,0xf97d5c32a3e5f554,0xd8032a3e5f5f4ca8,0x23a3e5f764ca8f96,0x8e8f97e0832a3e61,0x2a3e5f92cca8f984,0xe6797cca8f97e553,0x9ae6232a6e8f23a3,0x32a845299a3c8e8f,0x3ca4189068f9a664,0xf2391d7d380ca677,0xcf03285ddc23891c,0x3285dcf3e0ca475b,0x1d44428ca4755501,0x849cf239])) (br [v43,v164,v224,v455,v508] (lf 43 [0xca4b91c6d18c2b50,0x76ccf03299e471c4,0x101329558c400ca4,0x3291d8c420ca5463,0xca9391c8e476d90a,0x45bd14329556f448,0xa476048e475f08e5,0x5f5353291d554c8c,0x475f4ca6791c8e47,0x1cca6791db632a4e,0xd41a5a6b23a4e679,0x1e4714191e3a1e46,0x1d8c404754197e47,0x41e506475bd14329,0x91db3380ca927f0a,0x3291d8c400ca8f14,0x8e8f6308e8f61901,0x291d6f448ca476d8,0xe476d8ca8f5bd143,0x4185dcf380804197,0xc0a44185dfb38085,0xa6973cc732a49fc2,0x81db82381db3380c,0x237f1c12382dbb23,0x7edc5237f1c3]) (lf 43 [0x8dfc71ce02902b50,0xb0ca088048dfc720,0x327f1b8237f1b33,0x852017f08dfb6e0f,0xcf832a5452921480,0x2381d86404c9fc6e,0x942381d912381d8c,0x9e2382c520a1481d,0x1da1237f1a0237f1,0x37f1a5237f1a4238,0xf2381dbb2381daa2,0x1f6237d9d9237edb,0x9e20723821f72382,0x237f186420ca9614,0x94237f191237f18c,0x8dfc6848e07147f1,0x108dfc6ec8dfc6a8,0x4a0052787f08dfc7,0xa7852961])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t4g2 : t4g2.rows.all (refuses 3 t3_0) = true := by decide +kernel
def t4g3 : BankTree := (br [v43,v173,v257,v417,v508] (br [v43,v164,v296,v382,v508] (lf 43 [0x8dfc651092902b50,0x37ed94428c9fc6a8,0xb237edaf2373dac2,0x1f6237d9cf237edb,0x7f1f8237f1f7237f,0x23a59fb237f1f923,0x14a54529314a49fc,0xfc6510b32a885296,0xd110327f194430c9,0xf450c9fc5f88e075,0x20a1481d742381d6,0x17e237f17c2382c5,0x8dfc5fc8e07147f,0x6088dfc6048dfb60,0x687f08dfc60c8dfc,0xca6281c8e088048e,0x75d120327f17447c,0xa687f08dfc5f88e0,0x5d12332a55fc484c,0x81d744a0c9fc]) (lf 43 [0x8dfc5f9282902b50,0x27ed804a8c9fc5fc,0xdfc5648e07525323,0x82d494d4c9fb5708,0x2381d74237f16623,0xfb237ed80237f17e,0x8a07239a1fc239a5,0x94f0c9fb5d139329,0x8dfc5f93d327f14,0x237ed494f8ca687f,0xca967f13f32a55fc,0x27f15c327f149500,0x18032a4dfc5f4ca9,0x7f19f32a2852897f,0xd932a49fc708ca92,0x4a4a087f0ca927f1,0x69ac8e9399c8e941,0xe9da488e929fc8e9,0x6cce02b506a1a588,0x86404c9fc6e08dfc,0xf191237f18c237f1,0x207147f194237])) (br [v43,v199,v205,v463,v617] (lf 43 [0x8dfc685012b42b50,0xf08dfc6ec8dfc6a8,0xc6510832a5852787,0xd14327f174440c9f,0x81c51fc5d08dfc5b,0x32989fc237f17e23,0xf1744a0c9fc5d120,0x44d4c9fc52532327,0x4ae41989fc237f17,0xfc5d114327f19440,0xa88dfc651012bd05,0x417f174450c9fc6,0x7f0bd329e1fc2dcb,0xe032989cf31cca62,0x27f194400ca8f6cc,0xe8f6308e8f619013,0xcca2e7f08e8b6508,0xfc5d112327f17443,0x2d7423a3d6f450c9,0xc52531328a5fc23a,0xc9fc651012c505f,0xbb380b2417f17445,0x50c9fc65101327f1,0x1fc52535327f1744]) (lf 43 [0xca6973ccd31c2b50,0x173d0132989cf360,0xd0a3273d5c418ca2,0x4173d49434ca1773,0x3cd8329a5cf334c9,0x9cf5710132906627,0x380cc4173d49428c,0xc9fb5d0f0327ed80,0xb5250a327ed5c404,0x1323273d804a8c9f,0x2373d804d4c9cf57,0xc9cf5d139329a5cf,0xf344cd4173d494f8,0x8dd7631013293dc,0x7648ded6888e0765,0x942373d8c420c9ea,0xf08e9373d0a327f1,0x42375d6f450ca967,0x17e2373d7c2381d7,0x73d812378580237f,0xcf6012a32789d923,0x71313273d804b0c9,0x52375d494c8c9cf5,0xd5c2373d592373d5,0x73])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t4g3 : t4g3.rows.all (refuses 3 t3_0) = true := by decide +kernel
def t4g4 : BankTree := (br [v43,v257,v390,v655,v667] (br [v43,v214,v276,v372,v508] (lf 42 [0x8ded571323342b50,0x148dcf6888dcf600,0x493c522173c8dcf7,0xd0ca9f14a0452691,0xddc525353273d5c4,0xc8dcf5988dd45708,0x5f48dd75d08dcf59,0xcf6008dcf5f88dcf,0x681499c522c73c8d,0x6275c8e6c149a452,0x253c3273d5c4dcca,0xf2373d7e4f4c9cf5,0xcca9573d3e329a1c,0xcf5254132a59cf4f,0xa5cf2373d8050cc9,0x773cca9373d7d329,0x8f9cf360d141a4e6,0xcf57135349067814,0x508dcf6310135905,0xf5bd143281c51fc6,0x1c]) (lf 43 [0x51fc5d1143582b50,0xd4c9cf525323281c,0x841989cf2373d744,0x5bd1432a3d8c404d,0xda4173d494c4ca8f,0x33c0e04173d494d4,0x4ca8f6cd5c32a3db,0x476b18032a3db65f,0x9f32a3dae23a3c52,0x3a3dc26ccca8f6cd,0xf1491e0823a3dd92,0xe086d4ca9ba3c8e8,0x6e0ca8f821b732a3,0x68f831bb32a3e08,0xf6308e8f619013c1,0x17432a3d6f450ca8,0x3291dfc6ccca476b,0x510a3f906477f1b8,0x2557f19440105fc6,0x90141a3e0823a6c5,0x32a3d8c23a3d8642,0x3d86570ca8f63155,0xf67d8632a3d8c23a,0x28f8208e8f7648e8])) (br [v43,v276,v367,v473,v655] (lf 43 [0xca9ba3d864042b50,0xf7658c32a3e08624,0xe8f9548e8f8208e8,0xa3e08634ca9ba3c8,0xd9640ca8f8218f32,0x219132a3e0823a3d,0xc23a3d9f650ca8f8,0x24781c8e9a14951f,0x823a68528f149505,0x68f23a3e0c23a3e0,0x8bdfc67ccaa114a6,0x86ecca8f821aa32,0x3c8e8f9e20832a3e,0x2477f1944210696a,0xa3d444d50a41a3c5,0x477f0ca477f1bb32,0xd10f41a5a8f23a5a,0x41a3e0823a6dfc5,0x5d11241a3e085d11,0x8f8208e9b14955fc,0x70ca8f5bd5545106,0xa8f6016c32a3d6f5,0xa3d7d5bcc]) (lf 43 [0x8e8f7656f4502b50,0x3c8e8f9548e8f820,0x232a3e085c0ca9ba,0xca8f8208e8f7657,0x23a3de623a3d7a5d,0x4781c8e9a14951fc,0x23a68528f1495052,0x8f23a3e0c23a3e08,0x3c52477f17e32a66,0x77f08e8f7918032a,0x12841a3e62820ca2,0xcf5253141a3e085d,0x6dfc23a3dd923a6d,0xf73d5c32a3e0823a,0x8e8f765494c9068,0x23a3dcf570ca8f82,0x3de6525354191dfc,0x3a3e6b23a3e0c23a,0xe8f7915c32a868f2,0xa3dd95d0ca8f9908,0x8f73d8032a3e0823,0x2477f08e])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t4g4 : t4g4.rows.all (refuses 3 t3_0) = true := by decide +kernel
def t4g5 : BankTree := (br [v49,v121,v274,v360,v583] (br [v49,v96,v214,v463,v570] (lf 43 [0xca8f9a5cf4d42b50,0x991dfc32a3e62764,0xc3150a3e62820ca6,0xa6380ca8f8e8600f,0xa11432a3da823a3d,0xa5795463121068f5,0x95e4723915681e4c,0x68380ca9b5a0df32,0xe8ca8f5a0ec32a69,0xe4718c5d41a6d443,0x18106478e8793292,0x8e548e88e558e463,0x291e3a1d4ca4a91c,0xd443a88dce28c793,0xc52478e88e478e48,0x91e3c2391e3b23a3,0x2391a3e2391e3d23,0x8814966462391e40,0x5f14960524b91c8e,0x7290ca87149cc52,0xc0ca3a7f0ad328ea,0xd32a2e3e23a3e3a2,0x23a75cc]) (lf 43 [0xca3a73cd61803150,0xf88e8f1491e3a360,0x32a6d4437cca3f8,0x8e8f5508e9a510e,0x554ca8f6908e8f58,0x8e478e9be32a3e3a,0x3a3e3a764ca4b91c,0x2478ea0832a3e3d2,0xa8f1491e3d23a3c5,0xa3e5523a6e478e8c,0x683c06241a6e8f23,0x2955a837c634191d,0xda83b8ca546a0e03,0x3e8ca47698f03291,0xca555a112329558c,0x5511273295168450,0xe01d506475548e5,0x4191d68450ca476a,0x98e03291da837c79,0x491da823a3c52476,0x83c0ca477d08e8f1,0xcca47630fa3291da,0x476a1013291da83e,0x2])) (br [v49,v196,v216,v463,v574] (lf 43 [0xca475a1121e43150,0x291da823a3d68450,0xda84a0ca47511273,0x8e9a832919aa2391,0x149cc525891c8e47,0x8e07698e02910687,0xd08e087cc8e076a0,0x327f1a63b0ca087,0x82d943ecc9fc7ccf,0x75a1143281daa23,0x2d494a0ca087cc8e,0x181daa2381d6a238,0x1a8237f1a6380ad4,0x450c9fc6a8fb327f,0x8dfc5a928327f168,0xc6a8fb2bd05fc6a8,0x1aa237f16a4a0c9f,0x329e1fc2ccb0417f,0x3da6380ca3e7f0c5,0xc650fa32a3da823a,0x52532a3d68450c9f,0x417f14949cc9fc52,0x2528327f1943ecb2,0x24f73ccd31105fc5]) (lf 43 [0x523e73cd83103150,0x18f9cf360c5419e0,0x1d92375da8380cd4,0x7648dd75a114327d,0x283273d5c494c9dd,0xa88dd75a88ddc525,0x9cf6a0e035905d76,0x5a9283273d68450c,0x2835d05cf6a88dcf,0x6105cf6a88dcf5a9,0x432a3c52476a0e03,0x73d49494ca8f5a11,0xcf4a0c9cf5252732,0x173d494a0da418cd,0x15532a3da63c0e04,0x32a3da6570ca8f6a,0x3dd9698ca8f6999f,0x3c8e8f1491e0823a,0x92391dbe6a0ca9ba,0xe8f1491e0823a3dd,0xc8e8f9548e9b91c8,0x8f5a1143c1069ba3,0x50fa4191dfc698ca,0x29b14955fc6])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t4g5 : t4g5.rows.all (refuses 3 t3_0) = true := by decide +kernel
def t4g6 : BankTree := (br [v72,v99,v256,v360,v597] (br [v61,v164,v251,v426,v508] (lf 42 [0x68f821943e83150,0x5451068f821aa3ed,0xa3d68570ca8f5a15,0x8f8208e8f7656832,0x69ba3c8e8f9548e,0xf7648e9b73d49495,0xa8f8208e9b7f08e8,0x5252741a3dcf570c,0xfc23a3dd923a6dcf,0x52478208e9b14955,0x2a3dde5712841a3c,0xa8f8208e8f7656a3,0x91e0823a3dd96a8c,0x68380480f1428f14,0x291e3a18c6041a3d,0x9cf334ca3a7f0a43,0x18d068f510e0328e,0x1d68450ca476a0e0,0x8237f1a6380a4419,0xc9fc6a8fb327f1a,0xfc5a928327f16845,0xa0e033505fc6a88d,0x83273d68450c9cf6,0x1cf6a88dcf5a92]) (lf 43 [0xc9fc6a8fb2903d50,0x17f1aa237f16a4a0,0xdaa2373d6a4a0cd4,0xfc6a8fb2903e5073,0xf1aa237f16a4a0c9,0xa2373d6a4a0cd417,0x610e01203f5073da,0x6041a3d68404ca8f,0xb7f0a43297e4718c,0xa5f73ccd3297c525,0xa3d6f23a3d6c380c,0xe0189068f5110132,0x76a10118d06475a0,0x714191d684d4ca4,0xcf3808941a3d6838,0x3d2a3285dfb238d5,0xdfc724e029106177,0x7f1a6404c9fc7288,0xfc61114327f1a823,0x4cd417f1684d4c9,0x1cf5a1353273da84,0x5073d80450cd1094,0x50ca0b650e029043,0x194380b24182d494,0x33505fc52514327f,0x251436905dc52514,0x9de2906312141cf5,0x2555bcfa329a])) (br [v93,v121,v224,v367,v583] (lf 43 [0xca555a10018c4850,0x2889de2395168404,0x1011d506475a1083,0x475bcfa1e506475a,0xa1013291d68400ca,0xa0b5d0fb291068f5,0x821e82381d68404c,0xe8428c9fc5a10832,0xb5060b5250e327f1,0xb32c105fc5a1012,0x327f1743e8ca627f,0xd0fb2c9068f5a101,0xb417f149438c9fc5,0x73cd8329a5cf334b,0x8dd75a1013350662,0x273d68420c9dd764,0x10135905dc5250e3,0x8f5a10136105cf5a,0x8105cf5250e36906,0x1013c1068f611803,0x557f1743e9068f5a,0x141a3e0823a6c52,0xf5a15532a3d68429,0x56832a3d68570ca8,0x9548e8f8208e8f76,0x63175429ba3c8e8f,0x7555013291d6f3c0,0x24]) (lf 43 [0x6475bce01e45d50,0xc5f88e075d0e0291,0xf0327f1743b0c9f,0x2381d49404ca627f,0xc9fc52508327f159,0x4380ad41989fc428,0x505fc52501327f17,0xcf5548dd75250133,0x51cf5708dcf5648d,0x3da22373d80237b4,0xa4524f14885cf237,0xf428c9cf52508329,0x905cf5713232989c,0x7438105cf5250135,0x77f1743c1068f821,0x8e8f76549405064,0x23a3dcf570ca8f82,0xbcdf18c605091dfc,0xc239516f380ca555,0xcee3291d812391d7,0x2395544400ca475b,0xca475f5013291d55,0xf380754197e475f4,0x91d6f37c794191d6,0x2475bce032])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t4g6 : t4g6.rows.all (refuses 3 t3_0) = true := by decide +kernel
def t4g7 : BankTree := (br [v96,v257,v362,v520,v655] (br [v96,v205,v257,v362,v471] (lf 43 [0x8e8f5bce01e46050,0xc0ca477888e475dc,0xa475bcfb3291d6f3,0x5bd013291d44400c,0x283291d6f450ca47,0x391e3a5bcca475bd,0xd6f380a44197e472,0x7f17c2382d742381,0x237f1c7237f18123,0x8e075d0fb32821e2,0x4c9fc5fc8dfc5f8,0x42381d6a2382d494,0x88dfc5a9083281d7,0x327f16a424c9fc5f,0xbce02b5065f7f17d,0x1327f1743ecc9fc5,0xd05fc5d08dfc5a90,0xb72c105fc5a9012b,0x2a3d6f380ca3e7f0,0xe02c905fc525003,0x417f149404c9fc5d,0x80cd418f9cf360b7,0x12373d7c2375d6f3,0x50132789d92373d8,0x1dc52]) (lf 43 [0x8dd75a9013346050,0x20c9cf5f48dd75d0,0x93273d7e2373d6a4,0x73d80438c9cf5a90,0xe0359065f73d7d32,0x373d6a404c9cf5bc,0xd6a404d74173d742,0x1491d6f380d84173,0x13273d49400ca8f,0xf52501369062a73d,0xcca8f5bd5538105c,0x2391dbe23a3d7d5b,0x8f1491e0823a3dd9,0x8e8f9548e9b91c8e,0x491e085c0ca9ba3c,0x823a3dd95c8ca8f1,0x8e8f7997432a3e0,0x8f821743ed068f83,0x648e9b73d4940106,0x3a6c52557f08e8f7,0x9405068f1491e082,0xca8f8308e8f7994,0x8f7656a32a3dde57,0x2])) (br [v137,v164,v240,v372,v507] (lf 43 [0xca8f8216a4046050,0x491e0823a3dd95d0,0x1493eca4189428f1,0x5a10a3273d662377,0x41cf524fb2c905cf,0x14191d683c06d18d,0x85ddc23891cf3ec7,0xfb29106475a10a32,0x277194438c9dc6ec,0x14950cc9dc5d1283,0x3273dbb3ecb24177,0x3d744a0c9cf6510e,0x12d105cf52543327,0x73d94430c9db6510,0x6d5091d684d50a41,0x91c542475a0e01e4,0x3ec814191d684047,0x2d493eca44185dcf,0x93ecb2417f166238,0x771493eccd417f14,0x493ecda4173d6623,0xc69901290795073d,0x142476a16f38105f,0x815073d493eca420,0x4438c9cf6ecfb290,0xcc9cf5d1283273d9,0xe0224855073d4950,0xf38089219421773c,0x600e0290895085dc,0x1cf7148dfb]) (lf 43 [0x8dfb5d0f02908950,0x37ed5c404c9cf6e0,0xdfb5250a3273dbf2,0x73d804a8c9cf6bc8,0x744e4c9cf5713232,0x3105cf5253e3273d,0xd743c0c9cf600e03,0x428c9cf571013273,0x3d80380cd4173d49,0x423541cf57101327,0x380b24182d49380a,0x7149380cd417f149,0x65073d49380da417,0x26941fc6510a2909,0x90a1507f1743c0a4,0x4b029141fc5250a2,0xc9600e0417f1a640,0x17f1a6404f0417f1,0x95c327f1a6429014,0x327f1a667cc9fc69,0xca087f08dfc765a6,0x84d50a4183e086a8,0x7f18460114417f16,0xb05083e085d12841,0x4450c9fc651012cc,0x7f1744a0b4417f17,0x41cf57101334c450,0xa3273d5c404dc335,0x5a13542905cf5250,0x3d49404dc36141cf,0x7])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t4g7 : t4g7.rows.all (refuses 3 t3_0) = true := by decide +kernel
def t4_0 : BankTree := (br [v43,v205,v306,v348,v493] (br [v43,v60,v164,v508,v627] (br [v27,v49,v251,v426,v654] t4g0 t4g1) (br [v43,v164,v265,v404,v508] t4g2 t4g3)) (br [v49,v250,v404,v520,v655] (br [v43,v309,v463,v617,v655] t4g4 t4g5) (br [v96,v121,v224,v367,v655] t4g6 t4g7)))
theorem safe4 : Safe 4 t4_0 := certify 3 t3_0 t4_0 safe3 (mergeOK (p := [v43,v205,v306,v348,v493]) (mergeOK (p := [v43,v60,v164,v508,v627]) (mergeOK (p := [v27,v49,v251,v426,v654]) vfy_t4g0 vfy_t4g1) (mergeOK (p := [v43,v164,v265,v404,v508]) vfy_t4g2 vfy_t4g3)) (mergeOK (p := [v49,v250,v404,v520,v655]) (mergeOK (p := [v43,v309,v463,v617,v655]) vfy_t4g4 vfy_t4g5) (mergeOK (p := [v96,v121,v224,v367,v655]) vfy_t4g6 vfy_t4g7)))
def t5g0 : BankTree := (br [v25,v43,v164,v276,v372,v508] (br [v23,v43,v205,v257,v404,v508] (lf 43 [0x3d5c4d4cd0ac1660,0xe3a120310ac17607,0x290ce7391c6333a3,0xcf334ce73159bdfc,0x30928f618e0339cd,0x842a3d44450ce8f6,0x7f0a43397e4718c4,0xe03397dcf334ce5f,0x2a3d44404ce8f5bc,0xd143391d8c404634,0xfc6cce02910a475b,0xf186404cdfc6e091,0x47f191247f18c247,0xc6849207157f1942,0x1fc6ec91fc6a891f,0x10833a5856787f09,0x337f174440cdfc65,0x55fc5d091fc5bd14,0x89fc247f17e2481c,0x44a0cdfc5d120339,0x4cdfc52532337f17,0x42989fc247f1744d,0xd114337f194404ad,0x1cf6310133509fc5]) (lf 44 [0xf194404cd0ac1760,0xc5d091cf5bd14337,0x1353373d494c8cdf,0x4050a6273c91cf5d,0x1442a3c56477f194,0xc5468f1591dfc5d1,0xc6042a3d68380480,0x3a7f0a43391e3a18,0x10e0338e9cf334ce,0xe476a0e018d0a8f5,0x380a44291d68450c,0xfb337f1a8247f1a6,0x37f168450cdfc6a8,0x9fc6a891fc5a9283,0x450cdcf6a0e03350,0x91cf5a9283373d68,0x84046312145cf6a8,0x7f168404a44291d6,0x5d5173d68404cd42,0x9404cdfc5d0e0290,0x73d49404cd427f14,0xa475bce018c6051,0x43eccdfc5bce0291,0x91fc5a901337f17,0xcf5bce033509fc5d,0x3d742473d6a404cd,0x194404a40ac18607,0x6581fc5d114337f,0x1fc651012902b])) (br [v27,v43,v49,v99,v583,v647] (lf 43 [0xf174450a40ac1960,0x40c545fc5d128337,0x5a928337f1aa3eca,0x2833509fc6a891fc,0x8145cf6a891cf5a9,0xc1a607f1743eca41,0xaa247f194404a40a,0xc545fc5d114337f1,0x928337f1aa3eca40,0x33509fc6a891fc5a,0x45cf6a891cf5a928,0xd427f16a404a4181,0xac1b6073d6a404c,0x8c4833a3e3a11031,0xf8e8928f8e492451,0x28f8f0928f8ec928,0x928e8f8928f8f49,0x964928f960928f90,0x8f97c928f96c928e,0xce8f9cc928f9bc92,0x78e86233a3e3a180,0x288159e24618cce4,0x673159c8566f91c9,0x9ec5676159d05]) (lf 44 [0x1e4718c310ac1b60,0xcc928f9bc929315a,0x333a3e3a1c4ce8f9,0xa433a2056787f0a,0xc5671159c0566f7f,0x676159d45674159c,0x715a14567b159e85,0x5a48568a15a24568,0xf9cc928f9bc92931,0x1cf32cce8b9e0928,0x73914334ce88159e,0x159bdcf247392824,0x9ec5676159d05673,0x9bdfc24a4c568715,0x9cc927391c927315,0x8637cce799e0928f,0x18e033a3d8c24a3d,0x28f6])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g0 : t5g0.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g1 : BankTree := (br [v27,v43,v72,v99,v583,v611] (br [v27,v43,v49,v276,v489,v655] (lf 43 [0x3d87380310ac1b60,0x4a3d8a24a3d8824a,0xf24a3d8e24a3d8c2,0x99424a3d9024a3d8,0xa3d9824a3d9724a3,0x24a3da824a3da624,0x8f6b8928f1591dac,0x928f6d8928f6cc92,0xec928f7a8928f7a4,0xf9cc928f9bc92357,0x8fb337f1943a8ce8,0x650928f630928f61,0x8c24a3d86404ce8e,0x40ce8f5110f33a3d,0xe8f5111233a3d444,0xa3d4624a3d44450c,0x24a3d4824a3d4724,0x6824a3d5024a3949,0x3d6f24a3d6c24a3d,0x4a3d8c24a3d8624a,0xa3dcc2]) (lf 44 [0x3de9450310ac1b60,0x3a3e7324a3e3a24a,0xd444a0cdfc5251d3,0x73d2a33a394924a3,0x444d4ce177ec9235,0x24ce8f9cd4433a3d,0x633a3e7324a3e6f5,0xa3e3a630ce8f9bd8,0x8f9bd9433a3e7324,0xd1cf339ce476b4ce,0xf9cc928f9bc92738,0xe17249ce127f0ce8,0x9be47249be2f249b,0x9cc928f9bc927315,0x4733a3e738e8ce8f,0xcc8e8f9bc8e8f9ce,0xc24a3e7c9e0ce8f9,0xc4442a3e8d24a3e8,0x5f7f0a43397e4718,0xbce03397dcf334ce,0x842a3d44404ce8f5,0x97a472498a4618c4,0x26115980565f15])) (br [v27,v43,v72,v257,v390,v655] (lf 44 [0x8e4718c480ac1b60,0x27f0a333a3e5f249,0x65f15975fc290ce6,0x21598c5661159805,0xe8b988928f97c929,0x404cd33989cf32cc,0x15980565f73c91ce,0x2497dfc2498c5661,0x5f2498a5c2497e47,0x80ce8f5bcdf33a3e,0x124a3d6f24a3d6e3,0x97424a3d7224a3d7,0xa3db324a3d7724a3,0x33a3e5f24a3de224,0x3d6f3eccdfc5d0ea,0xf5110033a397424a,0xd4624a3d44404ce8,0xa3d4824a3d4724a3,0x24a3d5024a394924,0x6f24a3d6c24a3d68,0xa3d]) (lf 44 [0x3d86404480ac1b60,0x4a3dcc24a3d8c24a,0xf24a3e3a24a3ddf2,0xce8f5bd1433a3e5,0x8f97d4933a3e5f51,0x3e5f24a3e3a5bcce,0x76b4ce8f96d7433a,0xc925f8d1cf3397e4,0x2497e127f0ce8f97,0x3a33a3e5f2497e47,0x3a3e5f91cce8f97e,0x28f9926233a3e5f2,0x10a98a3c928fa309,0xfc290ce5f91c6318,0x80ce5f73ccd3397d,0xa8f5110133a3d6f3,0x380ce5f73ca41890,0xd42486dcf2491d6f,0x4ce1773ceb3385d,0x342849cf2491d444,0x91c713391e3a1b46,0xfc24a49cf290ce5f,0x3c56476cce033a49,0x6404ce476310033a,0x91d8])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g1 : t5g1.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g2 : BankTree := (br [v27,v43,v164,v257,v403,v508] (br [v27,v43,v113,v205,v463,v607] (lf 43 [0x3d86404630ac1b60,0x38928f1591d8c24a,0x6650924764092476,0x2476a09247660924,0xc92477a892476d89,0x5bd1033a4c567391,0x143391d6f448ce47,0x1d7124a3c56475bd,0x4919742491d72249,0x72491de22491d772,0x92475bd283397e4,0x2491d444c8ce465d,0x92475bd3533849cf,0x59ce475bcce5f91c,0xc339ce475d0ce931,0x97e47650ce5f91d8,0x5f91cce5f91db633,0xa969909293159ce,0x41b50a1773ce01ad,0x8e9cf334ce3a7f0a,0x177ec928f510e033,0x25f7f0a41c50a]) (lf 44 [0x7dcf334710ac1b60,0x4404ce8f5bce0339,0x7f194404a342a3d4,0x744a0cdfc5d11433,0x39e1fc2dca4427f1,0x9cf31cce627f0bd3,0xa3c55fc6cce03398,0x247f1b5247f1b424,0xfc157edb8247f1b7,0x92036ec91fc6e891,0xf091fc6f491fc6f0,0x5456921580856017,0x33eccdfc6eceb33a,0xff337f1b8247f1b,0x337f194400cdfc65,0x8724a3c55fc61901,0xf189247f188247f1,0x47f18b247f18a247,0xc634928f157f18c2,0x1fc63c91fc63891f,0x891fc64491fc6409,0x1fc64])) (br [v27,v43,v164,v257,v508,v623] (lf 43 [0xf193404a40ac1b60,0x55fc157ed94247,0x928b1581c5603158,0x5c91fc65891fc654,0xc66491fc66091fc6,0x1fc67091fc66891f,0x891fc68491fc6749,0x6a491fc6a091fc69,0xcf6b091fc6a891fc,0xaf247f1ae247f055,0x91fc6c491fc157ed,0xe091fc6d891fc6cc,0x47f055fb6ec91fc6,0x9247d9cf247f1cb2,0x1eb247f1ea247f1e,0x7f1f6247f1ec247f,0x247f1f8247f1f724,0xfc24a59fb247f1f9,0x8b9]) (lf 44 [0xbdfc404a40ac1b60,0x5678159dc5673159,0x9515a4c569215a20,0x94408cea215a5856,0x10cdfc65103337f1,0xdfc65105337f1944,0x7f10a337f194420c,0x10337f17443cce96,0xe091fc5d091fc5bd,0x3a5456627f091fc6,0x174448cdfc5d1113,0x450cdfc5d113337f,0x8f157f16f247f16e,0x91fc5c491fc5c092,0xd091fc5cc91fc5c8,0xc5600157f055fb5,0xf17524a2c5607158,0x47f177247f176247,0xe247f179247f1782,0x7f17])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g2 : t5g2.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g3 : BankTree := (br [v27,v43,v182,v276,v372,v508] (br [v27,v43,v164,v309,v507,v610] (lf 43 [0xf1b3450a40ac1b60,0x47f1e2247f1b8247,0x215805fc247f1e32,0x3988565f158a4560,0x174458cdfc5d1153,0x460cdfc5d117337f,0xcdfc5d11b337f174,0xc5d120337f174478,0xd28337f174498cdf,0x7f091fc5d091fc5b,0xfc157ed744a8ce62,0x2531337f1744b0cd,0x9247f1444c8cdfc5,0x1fc5a891fc157ed4,0x91fc64491fc5d09,0x7f091fc6e091fc65,0xa54567715988563e,0x494d0ce967f13333,0x4c920352535337f1,0xb5d091fc5bc91fc5,0x7f055f]) (lf 44 [0x89fb4d4a40ac1b60,0xd8ce621597dfc249,0x1fc5d143337f1494,0xa49fc524ce627f09,0x33a4c56737f16f33,0x89159cc566f7f174,0xce927f18633a2856,0xf7f1943397dfc630,0x66f7f1b333a48565,0xcce5f7f1b633a485,0x7397dfc33a49fc73,0x6f24a5a6424a4c56,0xa98a58929214a4a,0x4450cdfc65101295,0x7f194404a6427f17,0x1429d09fc5d11433,0xc651012a109fc5d1,0xcdfc651012a509f,0x94404aa427f17445,0xad09fc5d114337f1,0x194404cdfc6ece02,0x4d4cdfc5d114337f,0xf194404ad427f149,0x12d909fc5d114337,0x1fc6510])) (br [v27,v43,v205,v257,v463,v659] (lf 44 [0xf174450b60ac1b60,0x1337f1b8380be427,0xcdfc65091fc6450,0xfc5d114337f17444,0x34c7427f1494c8cd,0xe1773d0133989cf3,0x334c94273d49418c,0x3d49404ca42989cf,0x43373d94404cb427,0x73d744a0cdcf5d11,0x1337ed74380cc42,0x373d744a8cdfb525,0xd744d4cdcf525323,0x344cd42989cf2473,0xb3380ce78158f9cf,0xcdfc6e091fc1573d,0x3091fc1573d86404,0x3c5647157f055cf6,0x473d902473d8e24a,0xd65091fc157b5912,0x1cf6a091cf66091e,0xc91cf6d891fc6a89,0x9cc55ea73c91fc6e]) (lf 44 [0x4dcf404cd0ac1b60,0x40ce96159e1fc24a,0x4337f1742473d6f4,0x647157f055cf5bd1,0xd722473d7124a3c5,0x73d7724785742473,0x7f0925f15789cf24,0x742473d6f4a0ce62,0xb0cdcf5d12a337f1,0xdcf525313373d744,0x73d492473d444c8c,0x73d5c247f055ed15,0x2473d742473d6a24,0xb82473d942473d91,0x563e1585dcf2473d,0x3333a54567715988,0x373d494d0ce9673d,0x1cf54c91d4525353,0x55cf5d091cf5bc9,0x73d80247f])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g3 : t5g3.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g4 : BankTree := (br [v27,v43,v271,v372,v508,v655] (br [v27,v43,v256,v404,v508,v655] (lf 43 [0xa9cf4d4cd0ac1b60,0x566515988565f158,0x253733989fc249a4,0xf2473d7450ccdcf5,0xc567373d6f33989c,0x6d8ce5f73d8c33a4,0x567397dcf3397dcf,0x273d494d4d242a4c,0xd8c24a3d86404e04,0x524ce8f5bd1433a3,0x928f6316f33a3db3,0x591dac5d0ce8f6d8,0x3618ce8f6b8928f1,0xcce8f6cd9433a3db,0x1585dfc24a3dcf6c,0xa3c528f1591c562f,0xfc6e0ce8f7f1b533,0x8f1591c56301585d,0x4e842a3e046ecce,0x9fc5d114337f1944,0x40109fc651013f90,0x2477f194]) (lf 44 [0x3dfc651000ac1b60,0x533a3d444510142a,0xa3d8c510ce8f5113,0x8f630928f6194933,0x3dcf24a3d94618ce,0x3c5647158bdfc24a,0x3a3dfc624ce8f14a,0x63473c92476b58c3,0x64715849fc24a3c5,0xe8f14a3e4724a3c5,0x4ce8f1591dfc634c,0x650ce8f1591dfc64,0xfc24a3dee2491dad,0xfd24a3c562f15849,0x3e0824a3e0424a3d,0x4a3e8c24a3e0f24a,0x6477f1aa33a628f2,0xc56477f1bb33a3c5,0xa58567891dfc33a3,0xa5a8f24a3e7824])) (br [v27,v43,v309,v329,v655,v664] (lf 43 [0x3dfc5d10f0ac1b60,0x71585dfc5d11042a,0xdfc5d11242a3c564,0x5d11a4510a8f1591,0x4933a3d6f510cdfc,0x3a3d745b0ce8f5bd,0x63473c92476b56f3,0x64715849fc24a3c5,0xe8f14a3e4724a3c5,0xce8f1591dfc5c0c,0x24a3de42491dad5d,0x24a3c562715849fc,0x824a3e0424a3dfd,0x3e8c24a3e0f24a3e,0x291dfc33a3e8d24a,0x1744a10a8f988926,0x5253142a3c56477f,0x3242a3dfc24a3dcf,0x591dfc24a3dcf525,0x28f791494d50a8f1,0x28f990928f8109]) (lf 44 [0x628f525350ac1b60,0x77f0928f73d7433a,0xe8f989cf33a3c564,0xa3e622498a477f0c,0x45fc5d1142902c51,0x1517f194404a40b5,0x1210a8f5a0e01103,0x156818cce8f8e860,0xf5a0df3395e47249,0xd6924a3d68380ce8,0xa3da624a3d8424a3,0x33a3ddd24a3da824,0x3d683ecce8f510fa,0xf5a10133a396a24a,0x96833a3d68450ce8,0x1750a8f960928f8e,0xe9fc290ce478e863,0x4380ce3a73ccd338,0x738a318c6042a3d4,0x2491e3924510ea24,0x478ec928f1591e3a,0x92478f492478f092,0x18924790092468f8,0x92e4724a2056599])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g4 : t5g4.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g5 : BankTree := (br [v27,v49,v99,v251,v424,v583] (br [v27,v49,v96,v224,v326,v655] (lf 43 [0x624718c600c41b60,0xce87159cc565f159,0xe7f0a33391e3a1e4,0xc290ce8815964563,0xd158f0563b158e9f,0x596c565815900563,0xe85673159bc565f1,0xf8928f8e89287159,0x9158f9cf32cce8b8,0x1ce380cd33a20565,0xc91ce4a091ce3ec9,0x4563c158ec563a73,0x65f159605640158f,0x23a7f09287159cc5,0xe3e24a3c56478e89,0x380ce8f510df338f,0xa3d44]) (lf 44 [0x3d46380600c41b60,0x4a3d4824a3d4724a,0x824a3d5024a39492,0xd6f24a3d6c24a3d6,0xa3d8c24a3d8624a3,0x24a3da824a3d9724,0xea33a3e3a24a3dcc,0x4a3d443eccdfc524,0x133859fc24a39492,0xa3d44450ce8f5110,0x444a0cdfc5251d33,0xe94433a394924a3d,0xd33a3e3a524ce8f8,0x8ea3473cce478e9a,0x3a849fc33a3e3a24,0x3a33a3c56478e892,0x63e33a3c528f91e,0x1890a8fa30928f9,0x6a0df18d0a475a0e,0x8f1591da6380ce47,0xf424a3c56476a092,0xe8ce476a0f03391d,0x91d8c3])) (br [v27,v49,v164,v251,v425,v508] (lf 44 [0x1da83ec630c41b60,0x76a10133919aa249,0x1123391d68440ce4,0x1591d68450ce475a,0x476a092475a4928f,0x1d4449cce4777492,0x65a892475a128339,0xe466a892476a0924,0x91d683391d684d4c,0x478e9a833a1c5673,0x87159cc565891c92,0xe50a8f5a0e01c50a,0xce02250a476a0e01,0x4a8ce177ec923573,0xf1aa3eca34285dcf,0xc6a891fc5a928337,0x4ce787f0b329109f,0xfc698e0338f9fc31,0xa8247f1a724a3c55,0x91fc724928f157f1,0xd091fc7cc91fc728,0xb337f1943e8cdfc7,0x1fc6a091fc698f]) (lf 44 [0xf1a93eca40c41b60,0xc69901337f1aa247,0x168440cdfc6a091f,0xa3c55fc5a114337f,0x247f184247f16924,0xdd247f1a8247f1a6,0x2525337f1f3247f1,0x9247f16a498cdfc5,0xcdfc52527337f1a,0x247f16a247f1684a,0x35337f1aa247f1a8,0x59cdfc5a0cdfc5a1,0x5159bdfc698ce871,0x658158e9fc6a0ce8,0xccd3110a87159cc5,0x334c5429e0563e73,0x3daa3eccb428f9cf,0xf6a891cf5a928337,0x55cf698e033509c,0xc55fc1573da8247f,0xccdf473c928f1591,0x73da83e])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g5 : t5g5.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g6 : BankTree := (br [v27,v49,v296,v426,v508,v655] (br [v27,v49,v224,v422,v655] (lf 43 [0xf1aa3eccd0c41b60,0x8440cdcf6a101337,0x55cf5a1143373d6,0xd6924a3c5647157f,0x775cf2473da82473,0x6a498cdcf5252533,0x25273373da92473d,0xa2473d684a0cdcf5,0x1cf6a091fc1573d6,0x5cf247f055cf6a89,0x73d684d4ce331589,0x33a1c567373d6833,0x7315960563a73da8,0x3d68450e042a1c56,0x6524ce8f6a14433a,0x16833a3da824a3da,0x618ce8f6a0928f63,0xce8f6a18c33a3da6,0xf73da633a3da6650,0x7158bc56177f0928,0xa3c564]) (lf 44 [0xce8f698e00c41b50,0x58d1cf2491dad6a0,0x591c56127f0928f1,0x3a3c528f91c928f1,0x28f83c928f7d5aa3,0x7f1943e90a8f8409,0xf650fb42a3c5647,0x1c56177f1aa33a3e,0xf5a1444510a8f159,0x56833a3d68524ce8,0xa3c563473c92476b,0xa3c564715849fc24,0x5a8ce8f14a3e4724,0x2542a3e0f24a3dde,0x2a3dfc24a3dcf525,0xdfc24a3dcf525274,0x779494a10a8f1591,0x8f83c928f7d4928f,0x3dcf5a8ce8f84092,0xa8ce8f1591dfc24a,0x91dfc24a3dcf6])) (br [v27,v72,v224,v372,v388,v655] (lf 44 [0x3dfc6a9280c41b60,0xdfc651012904251a,0x450cd427f174450c,0x50e0290435173d74,0xb4280d49450ce036,0x52514337f194380a,0x9d45251433509fc,0x311145cf52514349,0x404a44291d684046,0x3d68404cd427f168,0xa8f5bce018048517,0x3a8ce63778a418d0,0xce475bcfa3377974,0x75a1013391d68400,0xd2491d6924a3c564,0xd6833865de2491dd,0x627f0b32910a5f91,0xa101337f1743e8ce,0x47f16924a3c55fc5,0xd247f1a6247f1842,0x168337f1e8247f1d,0x6273ccd2ed0a5f7f,0xf055cf5a1013350a,0x3d6924a3c5647157,0xf73d6833775cf247,0xce8f5a1013810a5,0xa3d6f5a]) (lf 44 [0x3d845d0e01201b60,0xf1591dfc5d0fa42a,0x50a8f83d743ed0a8,0x68524ce8f5a14440,0x3c92476b56833a3d,0x5849fc24a3c56347,0x4a3e4724a3c56471,0xf24a3dde5a8ce8f1,0x73ca418c5d51a3e0,0x13391d6f380ce5f,0x910a1273c9247511,0x1fc5d091fc5bce02,0xcce627f091fc6e09,0xfc51101337f1743e,0x91fc5a891fc52491,0x5091fc64491fc5d0,0xe7f091fc6a491fc6,0xdfc5d11033988563,0x5d126337f174450c,0xbe427f1494c8cdfc,0xc52501337f174380,0x91cf5bce033509f,0x2473d44404cdfc5d,0x73d49])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g6 : t5g6.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g7 : BankTree := (br [v27,v96,v205,v257,v463,v554] (br [v27,v96,v164,v224,v368,v508] (lf 43 [0xb549404cd1741b60,0xa891cf57091fc157,0xf64491cf5d091cf5,0x1cf6a491cf65091c,0xe62158f8561773c9,0x5d0e04273d494c8c,0x42a3c56471585dfc,0x1dfc24a3dcf52501,0x4380a4179468f159,0x525012905f517f17,0x45cf5250133509fc,0x3391d6f37c63181,0xd7224a3c56475bce,0x91de22491d772491,0x6f3ecce475bcf033,0x110033919742491d,0xf2491d68404ce475,0xce475bd143391d6,0x478e96f3391d6f4a,0xbce01e50a5f91c92,0x9fc5d0fb28d0a475,0x380ce3e7f0b72910,0x8f157f16f247f16e,0x2]) (lf 44 [0xf170380a41801b60,0x480d74247f172247,0xc247f1b3247f1772,0xeb337f1e2247f1b,0x337f16f3eccdfc5d,0xd49404cdfc52500,0x47f168247f153248,0xe337f185247f16f2,0x7f16f450cdfc5d10,0xfc5bccdfc5bd2833,0xd0e02ad0a5f158e9,0x7427f149404cdfc5,0x3eccb428f9cf334b,0x3d6f380cd4273d74,0x928f1591c55fc157,0x3c91cf5dc91cf5c8,0x42473d6f3eccde27,0x4cdcf52500337f17,0x2473d53247514940,0x6b247f16a2473d68,0xf1742473d6f2473d,0x473d852473d80247,0x895cf2])) (br [v27,v99,v180,v257,v404,v467] (lf 44 [0xa9cf404cd1801b60,0xf450cdcf5d10e338,0xccdcf5bd283373d6,0x3490a5f158e9cf5b,0xbd4438109cf52501,0xf33a3d6f524ce8f5,0xc563473c92476b56,0xc564715849fc24a3,0xce8f14a3e4724a3,0x5d0ce8f1591dfc5c,0xf24a3e0424a3de4,0x585dfc5d0fb42a3e,0xf5250042a3c56471,0xa8f1591dfc24a3dc,0x790928f779494050,0x8f83c928f810928f,0x1dfc24a3dcf5a8ce,0x4a3dcf5d0ce8f159,0x4189468f1591dfc2,0x1b4635173d68404a,0xa1011c50a475a0e0,0x5cf699012910a475,0x1cf5a132337f05]) (lf 44 [0x4d94404b418c1b60,0xf38109cf65105337,0x5a1144050a476a16,0x683391d684d4ce47,0xa092476509247631,0x44291dde6a8ce476,0x91d742491d6f5a11,0x6d5191dde5d12842,0xb2290a1773ce0224,0x5a0e02910a1773cf,0xcd427f16a3eccdfc,0xf5a8fb3373d68380,0x85dcf380891b945c,0x9fc5a1012907151,0x422545cf5a101335,0x91fc157ed74380a,0x157ed49404cdcf6e,0x744a8cdcf6bc91fc,0x3109cf525323373d,0xd49404cdcf5d0e03,0x3373d74380cd4273,0xeca422945cf52501,0xdfc6a9013373db83,0x5a932337f1744a0c,0xcdcf6a90133509cf,0x2908d5173d744a0,0x524e02ad0a03524e,0x9d4524e033509fc,0x424945cf524e0349,0x7f194404a])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g7 : t5g7.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g8 : BankTree := (br [v41,v99,v113,v251,v463,v535] (br [v28,v43,v164,v276,v372,v508] (lf 43 [0xf174450a42481b60,0x5fc6510129096517,0x337f174380a42694,0xf174450cdfc52501,0x5fc52501290a1517,0x337f194404b32914,0xd1282d109fc5d114,0xdfc6990138109fc5,0x69974337f1a85bcc,0xb3698cdfc72491fc,0x27f1aa5d0fb427f1,0x928337f168451014,0x337f1684d4cdfc5a,0xf18c5a0cdfc69949,0x37f1a8247f194247,0x1a6650cdfc699863,0x7f051fc73da6337f,0xf7f091fc779aa33,0xd091fc5bd684510a,0x8427f1845d0cdfc5,0x83dfc247f1de5d12,0x45cf52501334c451,0x4273d49404dc335,0x451014273da85bce,0xcdcf5a9283373d68,0xf631683373d684d4,0xd6845109cf6a091c,0x12902b07181cf5b,0x1fc651]) (lf 44 [0xf174450a40ac1c60,0x194404a40ac1d607,0x7981fc5d114337f,0x50cdfc651012902b,0x4a40ac1f607f1744,0xfc5d114337f19440,0xc651012902b08181,0xc21607f174450cdf,0x14337f194404a40a,0x12902b08981fc5d1,0x2902b08d81fc6510,0xf174450cdfc65101,0x174450a40ac24607,0x94404a40ac25607f,0x9981fc5d114337f1,0xcdfc651012902b0,0xa40ac27607f17445,0xc5d114337f194404,0x73d94404b418d45f,0xf194404a40ac2860,0x418d45fc5d114337,0xac296073d94404b,0x80a44285dcf38062,0xdfc65101337f1bb3,0x52535337f174450c,0x45cf5253533509fc,0x8337f1943eca40c5,0x5252833509fc5252,0xf194380a410d45cf,0x433509fc52514337,0x3eca412145cf5251,0x9fc5250e337f174,0x418145cf5250e335,0x52501337f174380a,0x45cf5250133509fc,0x73d493eca4189])) (br [v43,v49,v72,v99,v583,v588] (lf 43 [0x5dcf3ec7118c2960,0xe3373dbb3eca4428,0x73d744a0cdcf6510,0xa41c545cf5254333,0x93eccd427f1493ec,0x524e02908d5173d4,0x81cf524e033509fc,0xa1773ce01882b0a9,0x404cdfc6ece02910,0xcdfc5d114337f194,0x94d4cd427f1494d4,0x650e0290435173d4,0xcd427f149450cdfc,0x290605173d49450,0x7f149404cdfc5d0e,0x8d5173d49404cd42,0x33509fc524e0290,0x3342f0ad81cf524e,0x50cd0c145cf60114,0x8480fc315173d5c4,0x339ce4718cce8f8e,0xcd339cc566f7f0a4,0x4a3d86380ce7373c,0xa8f5111433a3d8c2,0x1e4ce4b91c631110,0x563918c484291e3a,0x494e3f249523a249,0x72493e462494a422,0x92c564a159264]) (lf 44 [0x324718c480c42b60,0x565115940564d159,0xe4ce478e8753399c,0x924510ea24738a31,0x6481591e3a2491e3,0xe3c2491e3b24a3c5,0x91a3e2491e3d2491,0x2491e40249123f24,0x5991892431590a41,0x5f15960564b91c92,0x56497f0a4339cc56,0xf0ad338ea0724940,0xe24a3e3a2c0ce3a7,0x564973ccd33a2e3,0x93e3f248e9d72494,0x3a73cd63392e4724,0x928f1591e3a360ce,0x3a6d4437cce3f8f8,0x28f550929a510e03,0x28f5809])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g8 : t5g8.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g9 : BankTree := (br [v43,v49,v113,v121,v570,v583] (br [v43,v49,v99,v240,v398,v583] (lf 43 [0x3d443b0480c42b60,0xa554ce8f8e8f033a,0x4ce8f8e95c33a3e3,0x478e9be3392e476b,0x3e3a764ce4b91c92,0xb91dfc33a3e3d24a,0x28f1591e3a820ce4,0xe3a33a3c56478f49,0x954928f92c929b91,0x528f8ce9ba3c928f,0x3e4133a668f24a3e,0x42a3e4b91cce8f9,0x8e8793392e4718c6,0xce4b73ca41890a47,0x487dcf2491d55380,0xe1773cec3385dd72,0x849cf2491d443c0c,0x793392e471c46342,0x39cdd7290ce7391c,0x23f2c0ce7373cad3,0x630df339ce47249e,0xec339518c380ce55,0x391d8c3b8ce47630,0x2476309247618f03]) (lf 44 [0x1d8e3c0630c42b60,0x4919942491d90249,0x62491da82491d982,0xe472491dea2491db,0x428ce3f650f7339c,0x9247555103391d8c,0x48ce1775c921f73c,0x43391d5524955444,0x4924755092545111,0x560924755c924755,0x4758092465709247,0x92475f4924758492,0x1dd524888561d73c,0x4909d924849d7249,0xf3392e47248fe212,0x91d554a0ce1773d1,0x4755535339195c24,0x1d5c339ce47554ce,0x43392e47630ce739,0x9ce47764ce4b91d9,0x249ce4b91cce7615,0x9ce55249e252])) (br [v43,v49,v164,v224,v417,v519] (lf 44 [0x1e3a1e4710c42b60,0x54285dcf38074429,0x630e0339cdcf2907,0x143385dcf440ce47,0xe10a1273c9247511,0xa41e50a177ece01,0x73ccd339cc566f7f,0xe03391d8c37cce73,0x1d8c24a3c5647618,0x609247638928f159,0x76d892476a092476,0xe307b492477a8924,0x630fb3391d8c3c0c,0x103391d8c404ce47,0x48ce177b4923073d,0x28f511143391d444,0x91e3a630ce476309,0xfc2c0a2429ce4724,0x39e1fc2b0a4429e1,0x339cc566f7f0b03,0x492076309207618e,0x8285607650920764,0x68091fc678920b15,0x1fc]) (lf 44 [0x1da1380a40c42b60,0x47f1a5247f1a4248,0xf2481dbb2481daa2,0x1ea24821e9247edb,0x618ec339e2072482,0xfc64491fc63091fc,0xa12481c55fc65091,0xf1bb247f1aa247f1,0xbcce80159e1fc247,0x337f1aa247f1943,0xc91cf6b091fb650f,0x7a491fb6ec91fb6b,0xfc7ac91fc7a891fc,0x566f7f091fc7b091,0x88159e05677159cc,0xcdfc650f333a5856,0xc650f8337f1943d4,0x1013381d943eccdf,0x337f194420ce0765,0x1033a5856787f10a,0x207525])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g9 : t5g9.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g10 : BankTree := (br [v43,v49,v176,v224,v390,v655] (br [v43,v49,v164,v473,v508,v630] (lf 43 [0xf159440a40c42b60,0x7524920751114337,0xc550920b15828560,0xb2481c55fc56491f,0x160247ed5c247f15,0x7f164247f162247f,0x2481d6a247f16624,0x94247f17e2481d74,0x39fc24821e92481d,0x7cce78158fa07249,0x20752520337f1494,0x4ce4e7f091fc5649,0xfc52523339ddfc48,0xf1592481d494a0cd,0xb5712a337f15b247,0x1592481d494d4cdf,0x52539337ed5c247f,0x55339e1fc4e8cdfb,0x59bdfc570ce737f1,0x9339bdfc67cce731,0x9cc566f7f1d]) (lf 44 [0xd9fc764a40c42b60,0x59cc566f821fc339,0x49ce4b249d856751,0x8249fe6f249e2522,0x7f186380ad42a667,0x247f191247f18c24,0xfc6849207157f194,0x91fc6ec91fc6a891,0x37f1943b0ce787f0,0x194404cdfc650fb3,0x450cdfc52510337f,0x7157f149247f144,0x91fc5a891fc56492,0xf091fc65091fc5d0,0xc52520339e0563e7,0x535337f1494a0cdf,0xfc650e02b909fc52,0x80af427f149450cd,0x4337f1aa247f1943,0x109fc5a891fc5251,0xcf320ce3e7f0bd2c,0x7cce7373ccd339e1,0x7f1943])) (br [v43,v49,v205,v272,v384,v463] (lf 44 [0x3d86380b00c42b60,0x4a2d9424a3d8c24a,0xdfc5250f338b9fc2,0x51114337f149448c,0x117f0928b524928f,0x50cdfc650e02c50a,0x194380b2427f1494,0x2f109fc52514337f,0xf9cf360ce4f73ccd,0xf73ccd2f50a78158,0x4c1428f9cf360ce4,0xcf450c8429e1cf33,0x373d5c450cb42885,0xe033109cf571283,0x337ed493c0cdfb57,0x3d5c4a8cdcf57114,0x94e4cdcf57135337,0x9cdcf360cd4273d4,0x765091d7630e033,0xcdea76491ed68892,0x37f1942473d8c3b0,0x27373c9247630f03,0x73d5c43cce787f09,0xcf55491d75251033,0x55cf57091cf56491,0x7b4]) (lf 44 [0x3d80440cd0c42b60,0x5885cf2473da2247,0xf5711133a04564f1,0x1133373d5c448cdc,0x2475d44450cdcf57,0x1576c55d81575d49,0x2473d542481c55dc,0xcf55892471573d55,0x91cf56091cf55c91,0x91fc1575c55cf564,0x7091cf56c91cf568,0x5055d31574055cf5,0x55ed1578455d7157,0x91cf5749279158fc,0x8091cf57c91cf578,0xf58891cf58491cf5,0x1cf59091cf58c91c,0x1cf59891cf5949])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g10 : t5g10.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g11 : BankTree := (br [v43,v49,v214,v288,v329,v463] (br [v43,v49,v205,v296,v347,v463] (lf 43 [0x3d67450cd0c42b60,0x475d742475d6a247,0xe2473d7d2473d7b2,0xd942473d802473d7,0x765cc2473da22475,0x87055d615755cf24,0x56211587c561e15,0x64e1592c5632158b,0x7249a456531593c5,0x5339e0563e1585dd,0x73d5c458cdcf5711,0x5c464cdcf5711833,0x78cdcf5711b3373d,0xdcf5251f3373d5c4,0x73d592475d49480c,0x33939cf2473d5c24,0x3d49490ce7773d21,0x94a0cdcf57126337,0xd592473d552475d4,0x73]) (lf 44 [0x3d5b4a0cd0c42b60,0x473d802473d5c247,0xc4a8ce4f15885cf2,0x8cdcf5712c3373d5,0xd7525353373d5c4c,0x91cf56491cf55491,0x3c91cf60091cf570,0xe8ce691593c56217,0xdcf57143339e1cf4,0x73d5c339cdcf554c,0x76159cdd973cce73,0x711433d0a7392c92,0x9cf5711434109cf5,0x35909cf571143490,0x55fc65091cf630e0,0x50cdcf525103381c,0x71573d492473d444,0xf5649207157f055d,0x1cf5a891cf57091c,0xc91cf65091cf5d09,0x563e1587c561773,0x9e])) (br [v43,v49,v224,v404,v508,v596] (lf 44 [0x3d49480d60c42b60,0x94d4cdcf52528337,0x73d49450d74273d4,0x8c380d84273d6a24,0x3d4943cce8f1591d,0x4450cdcf52512337,0x5cf249e54924a3d4,0x525143650a31158b,0x9cf5251436909cf,0x4a6c56557f19437d,0xd863c0e042a3e082,0x6315533a3d8c24a3,0x8c24a3d86570ce8f,0x64928f67d8633a3d,0x4a3c5647820928f7,0xe8f8218933a6e8f2,0xa3dd92491dbe630c,0x91c928f1591e0824,0x9ba3c928f954929b,0xce8f1591e08634ce,0xf7659033a3e0863c,0xe08644ce8f820928,0x7f0928f67d9433a3,0x21f]) (lf 44 [0x51fc650e00c42b60,0x1c561781c929a159,0x929a15a3c5654159,0x3c928f830928f820,0x1338bdfc67cce99a,0x8c1fc688ce1f7f1a,0x86ecce8f821aa33,0xa10a8f9e20833a3e,0x1943b109fc650f03,0x90a8f1591c56177f,0x143c10a477f1943b,0x391dfc618ce8f511,0x2477f092476b58c3,0x91dfc634ce8f91c9,0xad650ce477f19133,0xecce477f1aa3391d,0x27891dfc3391dfc6,0x821943ed0a8f9e09,0xa8f821944050a8f,0x943d0a477f194429,0x928f764929b73d4,0x570ce8f820929b7f,0x3dd95251042a3dcf,0xf73d5c33a3e0824a,0x28])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g11 : t5g11.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g12 : BankTree := (br [v43,v50,v205,v276,v348,v463] (br [v43,v49,v276,v341,v583,v655] (lf 43 [0x5dfc571100c42b60,0x285dfc764ce47158,0xdd924a6dcf525124,0x929b15955fc24a3,0x73d5c33a3c564782,0x2e4510a477f0928f,0x4a3d55510cdcf571,0x824a3dd924a3d5c2,0xe8f24a3e5524a3e0,0x820928f7654533a6,0x824a3dd9520ce8f,0x3c928f5554933a3e,0x4a68568f75c929a7,0xc24a3de624a3dd92,0x64781c929a15951f,0x824a68568f159505,0xe5224a3e0c24a3e0,0x6b55533a668f24a3,0x24a3c563473c9247,0x24715849fc]) (lf 44 [0x3e47555140c42b60,0x77f0928f73d5633a,0xdfc24a3dcf564ce4,0x91dad570ce8f1591,0x778928f158d1cf24,0x8f7b8928f790928f,0x928f90492127f092,0x4a3dd95a8ce8f9f0,0x28f7657433a3e082,0xa3dcf600ce8f8209,0x8f765943391dfc24,0xcf33a3c564782092,0x3c928f8849234879,0x515849fc764ce8f9,0x28f8f8928f85c921,0x94a177f0ce8f9e09,0x8f8fa083393e4724,0x65494a10a8f9e092,0xf570ce8f820928f7,0x5354291dfc24a3dc,0x33a3e0824a3dd952,0x2477f0928f73d5c])) (br [v43,v60,v164,v276,v508,v574] (lf 43 [0x3d5c450cd0c82b60,0x5cf5711433433517,0x5173d5c450cd0d54,0xdd45cf5711433436,0x4395173d5c450cd0,0xcd0e945cf5711433,0x12903b5173d5c450,0x7f174450cdfc6510,0x3c5173d74450cd42,0xc290ce478e863120,0xce3a73ccd338e9f,0xcf3806242a3d4438,0x39cdcf290634285d,0xdcf440ce47630e03,0x73c9247511143385,0x91fc618e02910a12,0x5091fc64491fc630,0x47f1a12481c55fc6,0x4247f1bb247f1aa2,0xec339e1fc247f1c,0x337f1943eccdfc65,0xf194420cdfc65101,0x4450cdfc52510337,0x207157f149247f14,0x91fc5a891fc5649,0x65091fc5f891fc5d,0x1fc]) (lf 44 [0xf9fc450a40f02b60,0x37f149480ce78158,0x1494d4cdfc525283,0x2b509fc5253d337f,0xf149450cdfc650e0,0x42473d8c380cd427,0xcdcf52510337f19,0x1573d492473d4445,0x2473d59247f055d7,0x742473d6a2473d5c,0x3d942473d7e2473d,0xe0563e1585dcf247,0x94a0cdcf52520339,0x4cdcf525353373d4,0x49450d64273d494f,0x585dfc650e04273d,0xf5251442a3c56471,0x68f1591dfc24a3dc,0x337f194380a40f54,0xf149450cdfc650fb,0x433509fc52528337,0x73d494a0cdcf5251,0x91fc650e02903e51,0x7f149450cdfc6a8])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g12 : t5g12.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g13 : BankTree := (br [v43,v63,v204,v298,v329,v463] (br [v43,v63,v164,v224,v443,v508] (lf 43 [0xf16a450a40f82b60,0xa2473d49450cd427,0x784e01103f5173d6,0xce5f91c631210a17,0x34ce5f1596dfc290,0x28f5b0e03397dcf3,0x4ce177ec928f5bc9,0xcf2906242a3d4440,0x3c9247510e0338e9,0xec92351585c56127,0xa3385dcf3ecce177,0x8e87118d0a1773d2,0xe033a4dcf290ce47,0x391d8c404ce476d8,0xdcf4a8ce475bd143,0x73c9247511353385,0xce3a7f0a41c50a12,0xf510e0338e9cf334,0xe02910a177ec928,0x7f055cf6b091fb65,0x157edaf247f1ae24,0xfc6cc91fc6c491fc,0x91fc6e091fc6d891,0x1fb6ec]) (lf 44 [0xf1bb380a40fc2b60,0x3a59fc247f1cb247,0x1943f4cdfc6ecfb3,0x63091fc61901337f,0xfc6a891fc64491fc,0x56787f091fc6ec91,0x40cdfc6510e33a58,0x1fb52514337f1744,0xc91fc5b491fc5b09,0x6ec91fc61491fc5b,0x33a5856627f091fc,0xed494a8cdfc5d128,0xb0cdcf6bc91fc157,0xdfc52532337f1494,0x7ed49247f1444d4c,0x5d091fc5a891fc15,0xfc6ec91fc65091fc,0x7815988563e7f091,0x9fc5254333a5856,0x9450cdfc650e02d9,0x7ed49380cc427f14,0x1cf5251433])) (br [v43,v63,v309,v329,v463,v655] (lf 44 [0x3d494a8cc0fc2b60,0x33509cf52535337,0x4cdfc6ec91cf6d8e,0x337f1942473d8c40,0x8549450cdcf5d110,0x473d6f2473d6d247,0xb2473d85247f1742,0x662158a9cf2473db,0x8cdcf5d12833a585,0xcf5252c3373d494a,0x11353373d494c8cd,0x47f055cf52491cf5,0x42473d6a2473d5c2,0xd942473d802473d7,0x85dcf2473dbb2473,0x8567815988563e15,0x38109cf5254333a5,0x8f1591c56177f1bb,0x3c56477f1944050a,0x433a3de45251442a,0xc56477f0928f73d7,0xa3]) (lf 44 [0x3dcf525350fc2b60,0x1468f1591dfc24a,0x514337f194380a41,0xcf5251433509fc52,0x37f194380a410545,0x51433509fc525143,0x80450cd10d45cf52,0x75bcf018c445173d,0x794291d55404ce4,0x74380a44291d6f38,0x8580247f17e2481d,0x43c0cdfc5d0ec337,0x50133989fc247857,0x57091fc564920752,0xa337f149420cde1,0xb50a627f091e1525,0x149404cdfc5d0e02,0x3373d5c404b6427f,0x250133509cf5250a,0xf56491cf55491d75,0x247b455cf57091c,0x5cf2473da22473d8,0x508339a4564f1588,0x33989cf428cdcf52,0x250135909cf57132,0x28f8217438109cf5])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g13 : t5g13.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g14 : BankTree := (br [v43,v72,v164,v172,v508,v610] (br [v43,v72,v99,v257,v471,v530] (lf 43 [0x1dfc5d0f01102b60,0x824a3dd952501429,0x928f73d5c33a3e0,0x5c404cd11546477f,0xf57101334465173d,0x73d5c404cd11d45c,0xce5f91c7918c4851,0x5c926a15999cf290,0x3397dcf2b4ce5f7,0xcce5f91c92628fcb,0x545bce0339556f37,0xce4760492475f092,0x75bcee3391d6f3b0,0xd712491d6f3c0ce4,0x919742491d722491,0x2491de22491d7724,0xce3f5d0f73397e47,0x391d552495544400,0x2475509254511013,0x924755c92475549,0x5809246570924756,0x475f492475849247,0xd524888561d73c92,0x91d]) (lf 44 [0x49d7404631202b60,0x48fe2124909d9248,0x4420ce671592e472,0xd0a33849cf2491d4,0x554ce5f91c92475b,0xce5f91d5c3397e47,0xd0ce671592e475bc,0xe5f91d7d3392e475,0xcce611597e47764c,0x2498a522497e4b91,0x622499e5f2497e55,0x9075429a664249ae,0xe475bce03397dcf2,0x849cf2491d44404c,0xcd3397dfc2907942,0x391d6f37cce5f73c,0x124a3c56475bce03,0xde22491d772491d7,0x3ecce475bcf03391,0xce47511003391d6f,0x391d6f24a3d44404,0xe3a5bcce475bd143,0x2c0a24297e472491,0x989fc])) (br [v43,v72,v164,v257,v352,v508] (lf 44 [0x89fc2b0a41202b60,0xf380ce5f7f0b0339,0x60a1581d742481d6,0x17e247f17c2482c5,0x91fc5fc9207157f,0x60891fc60491fb60,0x878891fc60c91fc,0xce6281c92687f092,0x57f174247f16f3b0,0x27f091fc5f892071,0xdfc5d0ef339a0566,0x7f1e2247ed743c0c,0x1597dfc247f1e324,0xf5337f1743ccce62,0x37f1743e0cdfc5d0,0x1fc5f892075d0fb3,0x81d44404cdfc5fc9,0x82c560a1581d4924,0x157f159247f15424,0xfb57091fc56c9207,0x1]) (lf 44 [0xf160404a41202b60,0x47f164247f162247,0x42481d6a247f1662,0xd94247f17e2481d7,0x939fc24821df2481,0x988563e81c926815,0xfc52491fc5110833,0x6a247f1592481c55,0xf17e247f174247f1,0x58f9fc247f194247,0x24ce6815988564e1,0xa337f16a247f1494,0x91fc77c91fb5250,0x988565f7f091fc78,0x5250b33a58566d15,0x14337f149430cdfc,0xe8cdfc5f892075d1,0xe627f13f33989fc4,0x7f15c3397dfc554c,0x803397dfc5f4ce5f,0x25b7f1])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g14 : t5g14.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g15 : BankTree := (br [v43,v72,v205,v257,v345,v471] (br [v43,v72,v176,v257,v329,v651] (lf 43 [0x7dfc764a41202b60,0x597e087f0ce61159,0x2948925f92c92611,0x66b988926797c926,0xa6999092a115a645,0x5d091fc5bce02b50,0x247f17e2481c55fc,0xcdfc5d0ec33989fc,0xc51101337f1743ec,0x92481c55fc52491f,0x174247f16a247f15,0x8f9fc247f194247f,0x337f149420ce6215,0xd0e02b909fc5d114,0xf427f149404cdfc5,0x52501337f174380a,0xb72c109fc5a891fc,0x3989cf320ce3e7f0,0x17437cce5f73ccd3,0x5d0928f5bce0337f,0x49400ce297f0928b,0x28f51101337f1]) (lf 44 [0x2d49404b01202b60,0x4380b142845fc24a,0x909fc52501337f17,0x49404cdfc5d0e02c,0x39a5cf334b5427f1,0xccd2dd0a6273cd83,0x428f9cf360ce4f73,0x4c842989cf334b9,0xd5c404cb42885cf4,0x3373d5c404cc4273,0x3cd833509cf5250a,0x42475d6f380ce5f7,0x17e2473d7c2481d7,0x73d812478580247f,0xcf5bcec33789d924,0x1d6f3c0cdfc5d091,0x3989fc2497dcf249,0xd5c3fccdcf600fd3,0x404cdcf571003373,0xd81575d492475d44,0x2481c55dc1576c55,0x471573d552473d54,0x91cf55c91cf55892,0x1cf56491cf560])) (br [v43,v72,v205,v257,v463,v595] (lf 44 [0x5d59404cd1202b60,0x6c91cf56891fc157,0x574055cf57091cf5,0x8455d71575055d31,0x925c158fc55ed157,0x7c91cf57891cf574,0xf58491cf58091cf5,0x1cf58c91cf58891c,0x891cf59491cf5909,0x5a891cf59c91cf59,0xcf5ec91d75d091d7,0x91cf5f891cf5f491,0x8891d765091cf600,0x573c91d973091cf6,0x5878561c1575855d,0xb0562b15884561f1,0x24f15938564b158]) (lf 44 [0x4dcf404cd1202b60,0x5669159a05667159,0x563e1585dd7249b0,0xccdcf5710233988,0xdcf571043373d5c4,0x511083373d5c414c,0x1575c55cf52491cf,0xcf57091cf56491fc,0x91cf5d091cf5a891,0x3c91cf65091cf5f8,0x88564e158f856177,0x473d49424ce68159,0x25c5250a3373d6a2,0x65f158a8562673c9,0x6159b45665159885,0xd4942cce627f0929,0x438cdcf5250c3373,0x32339a5cf2473d80,0x73d804d4cdcf571])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g15 : t5g15.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g16 : BankTree := (br [v43,v72,v238,v372,v508,v583] (br [v43,v72,v218,v257,v329,v463] (lf 43 [0xa5cf4d4cd1202b60,0xf4fcce6273d3a339,0xce5f73d5533989c,0x5f73d7d3397dcf57,0x92611597dd973cce,0x88926797c925f92c,0x133d0a69990926b9,0x5710134109cf5710,0x9cf5710134909cf,0xc5d091cf5bce0359,0x1cf511013381c55f,0x5fc1575c55cf5249,0xd5c2473d592481c5,0x73d742473d6a2473,0x1585dcf2473d9424,0x420ce62158f8561f,0x3d49404d74273d49,0xf380d84273d6a247,0xd49400ce8f1591d6,0x524928f511013373,0x428a8562673c925c,0x73d49404d9]) (lf 44 [0x3d49404da1202b60,0xb15955fc5d0df427,0xcf03810a8f820929,0x33a3d6f554ce8f5b,0x3d805b0ce8f5bd5c,0x76f8928f5f56f33a,0x647820928f764924,0xe5524a6e4724a3c5,0x8217033a6e8f24a3,0x8f7657233a3c5647,0x3d7a5d0ce8f82092,0x587dfc24a3de624a,0x585e0724a6856541,0x68568f1595056471,0x4a3e0c24a3e0824a,0x6177f17e33a668f2,0x33a3c56471587c5,0xce277f0928f7918,0x743c0e842a3e6282,0x585dfc5d0ec427f1,0xa3c56471])) (br [v43,v72,v257,v329,v520,v655] (lf 43 [0x1dfc5d0ee1202b60,0xf33a3d44404f0429,0xc92477f092476b56,0x3391dfc5c0ce8f91,0x8a477f0ce476b574,0x85d0fb42a3e62249,0x7f149428fe42a3e0,0xd924a6dcf5250042,0x929b15955fc24a3d,0x3d5c33a3c5647820,0xa4050a477f0928f7,0x73d5c4b8ce8f5110,0x8f570928f5554433,0x928f820928f76492,0x14ce9ba3c928f954,0x833a3e0824a3dd95,0x4ce8f820928f7654,0x24a69cf24a3d5552,0x8f764929a15a3dd7,0x56547f0928f79892,0x56541591e0724a68,0x29a15a3c]) (lf 44 [0x3e08525011202b60,0x4a3e5224a3e0c24a,0x115a668f24a3e6b2,0x1cf2491dad554cea,0xc56127f0928f158d,0x73d5633a3e472491,0xcf564ce477f0928f,0xce8f1591dfc24a3d,0x58d1cf2491dad570,0xf790928f778928f1,0x2127f0928f7b8928,0x8ce8f990928f9049,0x33a3e0824a3dd95a,0x5647820928f76574,0xf0928f73d8033a3c,0x824a3dd9650ce477,0x49234879cf33a3e0,0x9a4928f93c928f88,0x1515849fc764ce8f,0x928f8f8928f85c92,0x28f988])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g16 : t5g16.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g17 : BankTree := (br [v43,v98,v164,v224,v348,v468] (br [v43,v87,v164,v276,v372,v508] (lf 43 [0x4a177f1011202b60,0x20ce691593e47249,0x842a3e6224a3e3e8,0x91dfc24a3dcf5250,0x8f991494290a8f15,0x89cf3391dfc5d0ce,0x22498a477f0ce8f9,0xa3e085d11442a3e6,0x45cf571013344951,0xc5173d5c404cd129,0x13545cf571013344,0x344e5173d5c404cd,0x4cd14545cf571013,0x1334525173d5c40,0xc404cd14d45cf571,0x57101334545173d5,0xf174380a415545cf,0x133509fc52501337,0x380a415945cf5250,0xec337f17e2481d74,0x481d49404cdfc5d0,0x9fc52508337f1592,0x404cdfc5d0e02b50,0x5d49404cd427f149,0x373d5c2473d59247,0x50135909cf525083,0xb8380a415d45cf52,0x5091fc64501337f1,0x7f174440cdfc6]) (lf 44 [0xf174450a415c2b60,0x2f909fc52532337,0x7f149404cdfc5d0e,0x91247b549404cd42,0x25323373d942473d,0x174380a416545cf5,0x16d45fc52501337f,0x345d5173d49404cd,0x6318145cf571013,0x47555013391d6f3c,0x910a475bce01e50a,0xdfc5f892075d0e02,0x7f0f0337f1743b0c,0x592481d49404ce62,0x28cdfc52508337f1,0x174380ad42989fc4,0x33509fc52501337f,0x91cf55491d752501,0x3c91cf60091cf564,0x20ce691593c56217,0xa6273d0a3373d494,0x38109cf525013590,0xf1743c10a8f82174,0x28f765494050a477,0xa3dcf570ce8f8209,0xe0214625191dfc24,0x773ce02190a1773c,0x1dc524e02910a1])) (br [v43,v98,v164,v266,v404,v463] (lf 44 [0x515c380a41882b60,0x473d672473d66247,0xe2473d7d2475d742,0x1fb1573d802473d7,0x4562c73c91cf7149,0x3b0cdcf570eb339a,0x91d4524f03373d74,0xd091cf5bc91cf54c,0x473d80247ec55cf5,0x2158a9cf2473db82,0xdcf524f8339a4566,0x600fb3373d493e4c,0x552475d49404cdcf,0x3d5c2473d592473d,0xfc91cf60091fb157,0x593c562173c91cf6,0xa3373d49420ce691,0xc55cf52491cf5110,0x73d6a2473d5c247e,0x73d802473d7424]) (lf 44 [0x3d94428a41882b60,0x473dbb2473daf247,0x593c563e1585dcf2,0x50ce96159a456621,0xdcf6012a3373d804,0x601353373d5c4c8c,0x744e4ce6973c91cf,0xad09cf5253e3373d,0xd493c0cdcf570e02,0x3373d74380ad4273,0x3ce02c109cf52501,0x24285dcf404ce2a7,0x380b84273d49380b,0xa1773cf033885cf,0x3310a1773ce02e9,0x73d743c0cdcf600e,0x49428cdcf5710133,0x373d80380cd4273d,0xd0a38109cf571013,0x3391de6524ce1773,0x1dd95d0ce477915c,0x391c561773d80339,0x22c85c9217799cf3,0x85de4764ce2a8849,0x493385dcf404f042,0x247791])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g17 : t5g17.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g18 : BankTree := (br [v43,v99,v164,v276,v380,v463] (br [v43,v99,v164,v257,v417,v471] (lf 43 [0x1dcf5d0f01882b60,0xc3391dd952501429,0x73d494290a4773d5,0x2dcf2906d18d4647,0xf73c9247554e0339,0xdcf3b0ce1775c921,0x73c9247510f03385,0xce6773ca41c50a12,0x4891cf2491d7d380,0xe475bcf03385ddc2,0x555013385dcf3e0c,0xcf2491d44428ce47,0x391d8c4047942849,0xce02090a475bd143,0xd76e0e02910a1773,0xcdcf70c91dc6ec91,0xf6ccf03373db83b0,0xa247b455cf6e091c,0x5cf24751bb2473db,0x3e4cdcf6ecf833a5,0x91d7631013373dbb,0x6055d765091d7644,0x92071577055db157,0x1cf680]) (lf 44 [0x5da1404a418c2b60,0x475daa247b5a2247,0x6159e1d72475dbb2,0xd8c420cdea764929,0x73d942473d912473,0x73da1247f055d715,0x2473dbb2473daa24,0x80159e1cf2473dc4,0x94424ce9e15a5856,0x510a3373daa2473d,0xf6c491cf6bc91e16,0x1cf6e091cf6d891c,0xc91cf72c91cf6ec9,0x8569615a54569373,0x6510b33a59fc24a8,0x103373d94430cdcf,0x50cdcf5f891d75d1,0x81575d742475d6f4,0x81c55dc1576c55d])) (br [v43,v99,v164,v309,v382,v463] (lf 44 [0x3d7c450a418c2b60,0xf055d71573d7e247,0x4785802473d7f247,0x32473d822473d812,0x9d7249a1cf2473d8,0x5d11f33789d92498,0x7e2475d74480cdcf,0xd121339a1cf2473d,0x573c91cf6e091ed5,0xd7e2475d744a0ce9,0x6012a3373d7f2473,0x323373d804b0cdcf,0x6491cf55491d7525,0x47b455cf57091cf5,0x52473da22473d802,0x64f15885cf2473dc,0x433a7c5681159a45,0x771494d4cdcf5713,0x2473d66247515c24,0x7d2475d742473d67,0x73d]) (lf 44 [0x3d7e4d4a418c2b60,0x58b1cf2473d80247,0xb05669159a056671,0xf5253c33989d7249,0x1cf2473d7e4f4cdc,0x73c91cf6e13e339a,0x4333a59cf4fcce95,0xf4ce6973c91cf601,0xe6773db633a4dcf5,0xa5a6b24a4e6773cc,0x353373dbb3c0ab42,0xf6e0e02b509cf571,0xd912473d8c404cdc,0x55d71573d942473,0x73daa2473da1247f,0x159e1cf2473dbb24,0x103373d94420ce96,0x473d6f450cdcf5d1,0x47f055d71573d742,0x33989cf2473d7e2,0x73d744a0cdcf5d12,0x1cf5253233])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g18 : t5g18.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g19 : BankTree := (br [v43,v99,v264,v404,v463,v583] (br [v43,v99,v214,v257,v404,v463] (lf 43 [0x3d744d4ad18c2b60,0x4404ae42989cf247,0xd09cf5d1143373d9,0xcf6a891cf651012b,0xdcb04273d74450cd,0xe6273cbd339e1cf2,0x631013373d94400c,0x2e73c923f6509247,0xbd143373d74448ce,0x973c923f5d092475,0xd353385dcf4c8ce2,0xcf651012c50a2a73,0x80b24273d74450cd,0xdcf651013373dbb3,0x525353373d74450c,0xcdcf6510a2d909cf,0xf450b74273d80450,0x885cf404bd42885c,0xb8247b5743c0be42,0x8891ed571013373d,0x23373d74484cdcf6,0x6510133509cf5713,0xa3373d94420cdd7,0x475d74450ce9673d,0xdcf571323373d7e2,0x9a5cf2473d804d4c]) (lf 44 [0x3d94404d618c2b60,0xd38109cf5d114337,0x91dd96e0ce476d97,0x13c10a47799bb33,0x391d6f450ce47631,0xd8c5bcce1773d323,0x91db62491d942491,0xcf6e0ce476317433,0x10a47791bb3391d,0xa47764925573d944,0x450ce476310a4050,0xd72487dcf2491d55,0x54ce47555353385d,0xc3391d942491d8c5,0x91dd9630ce476315,0x477658d339564724,0x65913391dd9640ce,0x724951cf650ce477,0x28f76492541591dd,0xc564782092477989,0x8ce6b1594a4724a3,0x47765bb3391dd96a,0xa96159e247764ce,0xf480ce1773d14421,0x85dc])) (br [v43,v107,v164,v224,v348,v463] (lf 44 [0x1dcf6510818c2b60,0xf2491d444d50a429,0xc92477919433849c,0x3391dcf6ecce6491,0x65744410a9691dcf,0x25573d744490a477,0x5bd554510a477649,0x6f570ce475d09247,0x6492475f56f3391d,0x95c0ce5591c92477,0xce47765723391dd,0x1591dd724951cf5d,0x47798928f7649254,0x4724a3c564782092,0xce4773d7e3394a,0xa6291dd93391de46,0x4a10a1773d324850,0x65494c90a4776574,0x54291dcf570ce477,0x9ae472491de65253,0x6491c92477915c33,0x3d803391dd95d0ce,0x9339a64773cce477,0x38086199466291dd,0x3d80380cd4285dcf,0x1cf57101337]) (lf 44 [0x3d5c380a41ac2b60,0x41b145cf524f0337,0x571353373dbb3c0a,0x5dcf380751b545cf,0x94285dcf38078428,0x510e0338e9cf2907,0x1585c561273c9247,0xcf3ecce177b49230,0x910a1773d103385d,0x1fc5649207524e02,0x7f1493b0cdfb5709,0x3e7f091fb524f033,0x3109fc524e02b50a,0xd493c0cdcf570e03,0x2475d49380cd4273,0x5c2473d592473d55,0x91cf60091ed1573d,0x3c91cf71491cf688,0xf524ec3393c56217,0xe3e1585dcf3c0cdc,0x571013373d5c3ecc,0x143373d5c440cdcf,0x273d5c4c8cdcf571,0xd84273d49380d64,0xd9524e04285dcf38,0xa3d])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g19 : t5g19.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g20 : BankTree := (br [v43,v113,v224,v384,v508,v535] (br [v43,v113,v204,v257,v348,v463] (lf 43 [0x1e08524e01b42b60,0x4a3dcf570ce8f159,0x873cce471585dfc2,0x10a177f1d93385e0,0xcd1b946477f1493c,0x1e46f5173d5c4d4,0x570e03350a1773ce,0x5dcf380791c145cf,0x15173d5c380cd428,0x380ce5f73ca41e47,0xd42486dcf2491d6f,0x4ce1773ceb3385d,0x142849cf2491d444,0x380844285dcf3808,0x2d49380a44285dcf,0x481d74247f166248,0xc337ed80247f17e2,0x7ed743c0cdfc5d0e,0xfc524f833989fc24,0xf1592481d49404cd,0xc52508337ed5c247,0x9fc247ed49428cdf,0x5d0e02b50a62158f,0xb2427f149404cdfc,0x380cc427f149380,0x1cf5d0f03373d8]) (lf 44 [0x3d5c404cc1c42b60,0x33509cf5250a337,0x891d457091dc524e,0x5d091cf59c91cf59,0xcf5f891cf5f491d7,0x562c73c91cf60091,0xb0cdcf570eb339a4,0x62a73cf03373d743,0xccdcf524f8339885,0xd7525013373d803e,0x91cf56491cf55491,0x3c562173c91cf600,0x373d49420ce69159,0x2158f8561773d0a3,0x1353373d80450ce6,0xcf570e034909cf60,0x4cdcf5d0e035909,0x9cf380d84273d494,0x3690a1773d01338a,0x994938109cf524e0,0x4570ce8f830928f7,0x928f7657433a3de,0x73d8033a3c564782,0x28f])) (br [v43,v117,v205,v276,v372,v463] (lf 43 [0x5dfc600e01c42b60,0x385e08790ce47158,0x1743c10a177f1e63,0x8f765494050a477f,0x5c33a3c564782092,0x290a477f0928f73d,0xcd1cd46477f1494,0xe0290745173d5c38,0x173d49404cdcf5d0,0x4cdcf6e0e0290755,0x2473d912473d8c40,0x157f055d71573d94,0xcf6a891cf6849207,0x567873c91cf6ec91,0x40cdcf6510833a58,0x1cf5bd143373d744,0x5fc1575c55cf5d09,0x9cf2473d7e2481c5,0x4a0cdcf5d1203398,0xcdcf525323373d74,0x2989cf2473d744d4,0x1143373d94404ad4,0xcf6510133509cf5d,0x1]) (lf 44 [0x3d74450cd1d42b60,0x43373d94404d6427,0x73d1440509cf5d11,0x144291dcf650ce17,0x290785191dcf5d1,0x7ed49404cdfb5d0e,0x13373d74380cc42,0xf380821e545cf525,0x73db3380a44285dc,0x404cdfc6e091fc15,0x91247f18c247f186,0x3db6247f1aa247f1,0x59e1fc247f1bb247,0x4337f174440ce961,0xce627f091fc5bd1,0xfc52532337f1744a,0xf1744d4cdcf6e091,0xf73db633989fc247,0x4cdcf6e0e03350a5,0x2473d912473d8c40,0xbb2473daa247f194,0xce96159e1cf2473d,0xf5bd143373d74440,0xe6273c91fc5d091c,0x73d744a0c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g20 : t5g20.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g21 : BankTree := (br [v43,v164,v199,v257,v348,v463] (br [v43,v138,v164,v306,v348,v463] (lf 43 [0x3d494c8cd1e42b60,0x273c91cf5d135337,0x892476316f3810a6,0x8f73d944050a476d,0x1442a3c56477f092,0x591dfc24a3dcf5d1,0xd94404a41f1468f1,0x1f945cf5d1143373,0xd1143373d94404a4,0xd49380a420145cf5,0xcf6ece0290815173,0xd1143373d94404cd,0x25173d494d4cdcf5,0x33509fc524e02908,0x80a420d45cf524e0,0x9fc52508337f17e3,0x420cdcf5f8e03350,0x24e0290855173d49,0x94c8cdfc6e091fb5,0x73d49380cc427f14,0x323373db8380cd42,0xb380a421945cf525,0xcdfc65101337f1b,0xfc52535337f17445,0x4cdcf6ece033509,0xdcf5d1143373d944,0x290875173d494d4c,0x80cd22145fc524e0,0xf02908a5173d493,0x1cf6e]) (lf 44 [0x3d5c4c8a42282b60,0xdcf600e03348d517,0x290915173d5c404c,0xf174450cdfc65101,0x5fc6510a29093517,0x427f1943c0a42514,0x90955173d5c450cd,0xa425d45fc651012,0xf029098517f1743c,0xf5710133509fc5d0,0x7f174450a426545c,0xcdcf571012909c51,0x7945fc1573d49428,0x9f517f149428a42,0xb028945fc524f029,0xc5d114337f194404,0x7f194404ac29145f,0x12b509fc5d11433,0x27f174450cdfc651,0x1b8247f1b3380b04,0x63091fc61901337f,0xfc6a891fc64491fc,0x56787f091fc6ec91,0x50cdfc5d11033a58,0x833989fc247f16f4,0x7f1494c8cdfc5d12,0x627f091fc5d13533,0x4cdfc6ece02e90a,0xdfc5d114337f1944,0x7f1494d4c])) (br [v43,v164,v224,v443,v487,v508] (lf 44 [0x3d5c404c72902b60,0x233509cf5250a337,0x73d804d4cdcf5713,0x94404d8429a5cf24,0x8109fc5d114337f1,0xdfc6e091fc6ccf03,0x651083381d94404c,0xfc247f1bb428cdfc,0xf892075d11433a59,0x8247f1b3570cdfc5,0xc920765174337f1b,0x337f1b65f4ce076e,0x91fc68491fc6517e,0xcdfc71091fc6ec,0xc6b891fc1573dac6,0x5fb6ec91fc6e091f,0x9fc247f1cb247f05,0x688cdfc6cd9f33a5,0x91fc709b3337f1b8,0xf091fc764920873c,0x833821fc6dcce087,0x91fc76491fc715b,0x247f1c66ecce087f,0x7f1e6]) (lf 44 [0xf1e76ece02902b60,0xb0560d15831fc247,0xf0ce088109269158,0x194404ec42a5a697,0x450cdfc65108337f,0xcdfc5d120337f174,0x27f1bb247f1945d0,0x18c247f186404f04,0x7f1aa247f191247f,0x159e1fc247f1bb24,0x14337f174440ce96,0xa0ce627f091fc5bd,0xdfc52532337f1744,0x989fc247f1744d4c,0xfb6ec91cf6b17433,0x9433a5856787f091,0x37f1cf6ccce627f1,0x1e46eccdfc73db83,0x989fc247f1e5247f,0x42a585678989fc33,0xd114337f194404f7,0x9fc6ed803ed09fc5,0x428cdfc651084050,0x7f186])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g21 : t5g21.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g22 : BankTree := (br [v43,v164,v266,v309,v324,v508] (br [v43,v164,v257,v404,v471,v508] (lf 43 [0xf18c429012902b60,0x47f194247f191247,0xc247f1bb247f1aa2,0x194434ce96159e1f,0x564920752514337f,0x592481d494d4cdfc,0x513a337ed5c247f1,0x9337f1944fccdfc6,0x7f18c554ce076514,0xfc65159337f19424,0xf186570cdfc68491,0x47f191247f18c247,0xc247f1bb247f1aa2,0x194600ce96159e1f,0x67d86337f1bb247f,0x87f091fc76491fc,0x21fc247f1d9630ce,0x9640ce087f18f338,0x99133821fc247f1d,0x7f091fc76491fc68,0xc0247f19f650ce08,0x81dcf247f1]) (lf 44 [0xf1d7651012902b60,0x9891fc7689207157,0x582056077f091fc7,0x3c56211583056091,0x5669159545652159,0xa115a6c5699159ac,0x520881092087f492,0xce8f1583e082481c,0x3821fc247f1d96a8,0xe087f091fc765bb3,0xce96159e1fc764c,0x93c9296159e2087f,0xa4190a969a49278,0xc5251442109fc651,0x535337f149480cdf,0x337f1494f4cdfc52,0xf1cf650cdfc65149,0xc6510e42909fc147,0x9fc247f174450cdf,0x1fc525323398])) (br [v43,v164,v276,v372,v454,v508] (lf 44 [0xf1444d50a2902b60,0xa891fc157ed49247,0xc65091fc5d091fc5,0x615988563e7f091f,0x149337f14950cce9,0x247f1e4650ce967f,0x33a58566415989fc,0x59fc73ccdfc73dbb,0x2a585296989fc33a,0x510427f1494d50d4,0xfc5d15c337f17448,0xf1d9247f1805d0cd,0x44e91442821fc247,0x892075d149337f17,0x247f16f554cdfc5f,0x91fc5d159337f174,0x47f16f570cdfc5f8,0xdfc6016c33989fc2,0x7f1d9247f17d5bcc,0xfc7657233821fc24,0xf17a5d0ce087f091,0x47f180247f17e247,0x7f1c02]) (lf 44 [0xf1c65d1142902b60,0x57f1d72481dcf247,0xc79891fc76892071,0x6077f091fc79c91f,0xd158305609158205,0x593c562c15884560,0x6456691595456521,0x1092087f4929b15a,0x583e082481c52088,0xc147f1cf5f8ce8f1,0x1bb247f185600cdf,0x7f1e5247f1e4247f,0xa585662158a9fc24,0x87f0ce627f1d933,0xa6622498a4f2498a,0x8427f1494c921429,0x60174337f1745712,0x87f091fc76491fc,0x1fc5253e4c90a])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g22 : t5g22.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g23 : BankTree := (br [v43,v205,v216,v276,v372,v508] (br [v43,v176,v184,v309,v329,v508] (lf 43 [0xf15c525322902b60,0x3821fc247f1d9247,0x53f4d509fc73d5c3,0x247f180524cdfc52,0x6915831fc247f1e6,0x881092a1159ac56,0xf1e4247f174570ce,0xd0ce6415989fc247,0xc247f1d9247f1805,0xccdfc73d8033821f,0x627f1d9339a5fc73,0xa6622498a087f0ce,0xdfc65101380ad519,0x65174337f174450c,0x1440509fc6ec91fc,0x37f1494d4cdfc525,0x1cf650cdfc651493,0x5d14945109fc147f,0xfc147f1cf5d0cdfc,0x37f194404b42c145,0xe02dd09fc5d1143,0x427f149450cdfc65,0x5101337f1bb380b8,0x7f174450cdfc6]) (lf 44 [0xf1494d4b82c02b60,0x1337f174380bd427,0x651012fd09fc5250,0xc7427f174450cdfc,0x4404c84273d49404,0x509cf5d1143373d9,0xfc65091cf6310133,0xf1742473d6f450cd,0x44d4cdcf52532337,0xce042989cf2473d7,0xfc65101428a9fc6e,0x8f1591c56311585d,0xa856177f1744510a,0x34b751a3c5647158,0x4cd2e145cf571143,0x35334ba5173d5c4d,0xc404cd2f145cf525,0x57101334bd5173d5,0x3d5c404cd31d45cf,0x136109cf5250a337,0x404cd32545cf5250,0x9cf5250a3373d5c,0x133145cf52501361,0x4d50a4273d5c4d50,0x70e0344cd5173d49,0x43373d493c0cdcf5,0x5713534d09cf5711,0x91cf6310136109cf,0x73d6f450cdfc650])) (br [v43,v205,v257,v400,v463,v473] (lf 44 [0xf174450d83342b60,0x44d4cdcf52532337,0x4db42989cf2473d7,0x5c4c8e04273d494d,0x3c91cf601353373d,0x3373db65f4ce697,0x631013c109fc6ed8,0x6f450cdfc65091cf,0x2532337f1742473d,0xf2473d744d4cdcf5,0x73d8c4290142989c,0xcf57110337f19424,0x3d552475d49450cd,0x473d802473d59247,0x39a4564f15885cf2,0xd5c4c8cdcf571283,0x55491d7525353373,0xcf57091cf56491cf,0x562173c91cf60091,0x3d944e8ce691593c,0xc50ccdcf6513f337,0xcdcf631553373d5,0x337f1942473d8c57,0x1d973d8c]) (lf 44 [0x65cf641013342b60,0xe764920873d94337,0x642821fc247f055e,0x451084273d5c4d50,0xcdcf525203373d49,0xf5253d3373d494d4,0xc91cf5d11442909c,0x3373d494c8ce6273,0x55cf52491cf51135,0x3d6a2473d5c247f0,0x473d942473d74247,0x5988563e1585dcf2,0xf5254333a5856691,0x109cf5253543509c,0x3545109cf5713244,0x373d744e8cdcf601,0xd6f570cdcf5bd553,0x5f56f337f1742473,0xcf5c8cdd973c91cf,0x3c91fc6017433765,0x5791d92482055e67,0xf600ce087f091fc1,0x73d494c92142791c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g23 : t5g23.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g24 : BankTree := (br [v49,v63,v96,v99,v570,v583] (br [v43,v240,v372,v404,v508,v583] (lf 43 [0x3d494f9323342b60,0x973c91cf57149337,0x1354cd09cf5708dd,0xcf571384d509cf57,0x25423373d494fccd,0xf2473d80524cdcf5,0x9249ac566915799c,0x91cf5d15c33791d,0x98855e473c91cf60,0x60174339a4566415,0xcf6008dd973c91cf,0xa66224989d973ccd,0x9380d83454669149,0xd45cf525143373d4,0xd65173d494d4d834,0x94d4cdcf52514404,0x82194404e05173d4,0xa8f821744510a8f,0x86ecce8f821945d1,0x85dfc6ed8042a3e0,0x404f051a3c564715,0x8f1591c56177f194,0x1c56177f1744510a,0x28f159]) (lf 44 [0x1dfc651743c02b60,0xa40546477f1bb339,0x10a8f1591dfc6510,0x8f820928f7654945,0x5dfc24a3dcf570ce,0x285dfc764ce47158,0xe0824a3dd9525354,0x7f0928f73d5c33a3,0xa8f821945250a47,0x2a3c56477f194571,0x1d933a3e0873d944,0x821fc33a3c56477f,0x249564724a3c5647,0xa51a3e0823a6e8f,0x77f0928f73d494d5,0x1745251451a3c564,0x477f1745710a8f82,0x1dfc6017442a3c56,0x3a3e0873cce8f159,0xc33a3c56477f1d93,0x64724a3c5647821f,0xa3e0823a6e8f2495,0x3d5c450cd0c42c60,0xd5c404cd1802e607,0x68380480fc316073,0xa3d])) (br [v49,v72,v117,v224,v360,v583] (lf 43 [0x1e3a18c600fc3160,0xf334ce3a7f0a4339,0xd0a8f510e0338e9c,0x68450ce476a0e018,0x47f1a6380a44291d,0xdfc6a8fb337f1a82,0x5a928337f168450c,0xe033509fc6a891fc,0x373d68450cdcf6a0,0x5cf6a891cf5a9283,0x5173d5c450cd1094,0xe50a475a0f018c44,0x46012146475a0e01,0xdd290634291e3a1e,0xce5115941de24949,0x55a0df3394dcf2cc,0x9de2495168380ce5,0x7795c3a8ce231588,0x683b8ce475a0ec33,0xa492475a0f03391d,0x9778924777492475,0xfa3385dde3ccce1,0x73c9247554925551,0xdc24891cf3ecce21,0xa0ce475a10a3385d,0x92e475]) (lf 44 [0x1d68380751203160,0x4339061724879429,0x911cf2ccce41774a,0x68380ce475a0df33,0x6924a3c56481591d,0x1ddd2491da82491d,0x43e8ce475a0f0339,0xfb3385dcf2491d4,0x404ce465a892475a,0xce475a1143391d68,0x2962472491e3a5a0,0xa44285dcf3ec814,0x33821dd2481d6838,0xf1dd3c0cdfc5a0ec,0xc598920b524fb337,0xe02b50a075a891f,0x427f16a3eccdfc5a,0xccb0427f16a3ecaf,0xe8f5a0e0338f9fc2,0x3ecb2427f1493e8c,0x3dcf334b3427f149,0x3350a3e73cd8339,0xcddd76491d75a0e,0x475a0f03373d683b,0x24fb3373d5c3e8ce,0x1cf59891dc5])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g24 : t5g24.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g25 : BankTree := (br [v49,v96,v99,v121,v570,v583] (br [v49,v93,v121,v164,v463,v570] (lf 43 [0x5d6a3eccd1203160,0xb3373d68380d6427,0x5a8fb35d09cf5a8f,0x56475a0e036109cf,0xeccdcf524fa33a3c,0xd493ecda42895cf3,0x33a3d683c0e04273,0x3d68570ce8f5a155,0xf76492476f96833a,0x724a3c5647820928,0xe8f24a3e5524a6e4,0x2491dad5a0f042a6,0xfa42a3e472491dfc,0x4a3dd924a6dcf524,0x7820929b15955fc2,0x28f73d5c33a3c564,0x7795c3ed0a477f09,0x824a3dd95a8ce8f,0x5e08778ce8f1591e,0xe4b73ca418c5d518,0x87dcf2491d55380c,0x1773cec3385dd724,0x49cf2491d443c0ce,0x85dcf38075428]) (lf 44 [0xe9cf290791743160,0x273c9247510e0338,0x77b492301585c561,0xd103385dcf3ecce1,0x4285dcf498ce1773,0xf1592481d49380a4,0xc3c0cdfc524ec337,0x7f149380ad428f9f,0x552475d49380cd42,0x3d5c2473d592473d,0x8891cf60091ed157,0x393c562173c91cf6,0xdcf3c0cdcf524ec3,0x73d5c3ecce3e1585,0x5c440cdcf5710133,0x98cdcf571143373d,0xd49380d64273d5c4,0x4285dcf380d84273,0x1e0824a3dd9524e0,0x4a3dcf570ce8f159,0x873cce471585dfc2,0x10a177f1d93385e0,0x7917946477f1493c,0xc380cd4285dcf380,0x73d5])) (br [v49,v96,v121,v164,v251,v462] (lf 44 [0x1e3a1e4631803160,0xf2b4ce3a75ca4339,0x892478e8b0338e9c,0x249554437cce3f8f,0x9254510e03391d55,0x5c92475549247550,0x7584924758092475,0x61d73c92475f4924,0x9d72491dd5248885,0x85ddb24909d92484,0x553c0ce47510ee33,0x54fb3391d682491d,0xf73c924657092475,0xd55404ce1775c921,0x4a0ce47555143391,0x92478e9553391d55,0x491e3a764ce4b91c,0xa5591e3a3391e3d2,0x380ce3a73ca41d50,0xfb33849cf2491d44,0x773cfb1d90a1773c,0x4563e73ca31e50a1,0x738e0290ce881596]) (lf 44 [0x38fb290791803160,0x58e9cf2473928247,0x563d158f0563b1,0x565f15960564b159,0x923a7f09287159cc,0x34ce3f8f892478e8,0xe47510df338e9cf3,0x8928f1591d44380c,0x520924751c924751,0x4754092465249247,0x92475a0924755492,0xa0924763092475bc,0x273c924773092476,0x586456151584c561,0x78e8921774c92421,0x4ea3385dcf39cce4,0x2491d443c0cdcf52,0x9247510fb33849cf,0x21273c9246524])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g25 : t5g25.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g26 : BankTree := (br [v49,v96,v205,v224,v324,v471] (br [v49,v96,v164,v251,v347,v508] (lf 43 [0x59cf3ec791803160,0x273c924751101338,0x9cf2491d44450ce1,0x5249247511283384,0x3a510ce1273c9246,0x3cce478e9493391e,0xa2391e3a248ea127,0x90a479063e3391e3,0xe01fd0a1773ce01f,0xe7f0b02890a1773c,0xa4428f9cf360ce3,0x3a7f0b0338f9fc2b,0x3cd8338f9cf350ce,0x92481d44380ce3a7,0xb158285607158194,0x20756491fc550920,0x92075a891fc5809,0x690920765092075d,0x873092076a891fc,0x1d493b0ce3e81c92,0x37f16a247f159248,0xd493eccdfc5a8ef3,0x7f1592481]) (lf 44 [0xf15b3eca41803160,0x9450ce0752501337,0x4ce07525283381d4,0x3a73dbe338e9fc55,0x563a821cf3392c56,0xf4563a7f1d9338f4,0x28f4563a821fc338,0xad428f9cf334ac4,0x157f149247f14438,0xfc5a891fc5649207,0x91fc65091fc5d091,0xb0ce3e7f091fc6a8,0xdfc524fb337f1493,0x52514337f149404c,0xae427f1494a0cdfc,0x9380af427f149380,0x1aa247f16a247f14,0x338f9cf320b0427f,0xf14937cce3a73ccd,0xb524928f510e0337,0x4e02c50a117f0928,0xfc524e02c909fc52,0xd09fc524e030909,0xfb32d09fc524e03,0x3a73cd833509cf57,0x2])) (br [v49,v96,v205,v296,v329,v471] (lf 44 [0x5d44380cd1803160,0x6c55d81575d49247,0x55f2157c455dc157,0x3d552473d542481c,0x5c91cf5589247157,0x757091d756491cf5,0x1cf58491cf58091d,0x491d75d091d75a89,0x6a891d765091cf5f,0xd573c91d973091d7,0x3e1585dd72487855,0x3d592475d493b0ce,0x373d6a2473d5c247,0x5cf3c0cdcf5a8ef3,0x55491d7524fb3389,0xcf56c91cf56491cf,0xce2173c91cf60091,0x373d552475d49404,0xd49450cdcf5710e3,0x73d552475]) (lf 44 [0x5d494a0cd1803160,0xa73d553373d55247,0xa3d158e9d973cce3,0x35909cf524e03550,0x55cf52491cf510e0,0x592481c55fc1575c,0x3d6a2473d5c2473d,0x473d942473d74247,0xf1585dcf2473daa2,0xdcf524ec338f8561,0x525013373d493ecc,0x283373d49450cdcf,0xf524e035d09cf525,0x9cf6a891cf5a891c,0x380cdcf524df3610,0x3f524928f1591d44,0x1715848561173c92,0x158c4562a1589456,0x13385dcf3ecce33,0x385dcf450ce1773d,0x4e03650a1773d283,0x1cf52])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g26 : t5g26.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g27 : BankTree := (br [v49,v96,v257,v329,v520,v655] (br [v49,v96,v224,v341,v583,v655] (lf 43 [0x3d49380da1803160,0x924a6dcf524df427,0x29b15955fc24a3dd,0xe042a3c56478209,0x2491dbe24a3d5551,0x8f1591e0824a3dd9,0x928f954929b91c92,0x4a3dd9514ce9ba3c,0x9520ce8f1591e082,0xe8f1591e0824a3dd,0x91dbe24a3d55524c,0x15a3dd724a69cf24,0x8f798928f764929a,0x724a6856547f092,0x9a15a3c56541591e,0xc24a3c564782092,0xf892476b55533a3e,0x4a3c563473c92476,0x24715849fc2]) (lf 44 [0x3e47554e01803160,0x77f0928f73d5633a,0xe0824a3dde570ce4,0x820928f7656a3391,0x8f7657433a3c5647,0x9433a3c564782092,0x3c5647820928f765,0x7820928f765aa33a,0xe1273dbe33a3c564,0x892151584a0873cc,0x878929b85c923784,0x1515849fc764ce34,0xce8f8f8928f85c92,0x78fa083385e08778,0xdfc524ee42a3c564,0x3391e08524f04291,0x1dfc5a8ce477f15c,0x824a3dd9524fb429,0xdcf570ce8f1591e0,0xcce471585dfc24a3,0x177f1d93385e0873,0x20928f765494050a,0x2478])) (br [v49,v99,v180,v246,v404,v463] (lf 44 [0x3e08525011803160,0x824a3dd95251442a,0x5494a10a8f1591e0,0xa3c5647820928f76,0x45cf5a0f02906251,0x94291d683c07118d,0x5a1143391da83807,0x91d76a0e02910a47,0x373da63c0cdf4764,0xdd76a891dc650fb3,0x775d92475d68450c,0xd75a891dc5252833,0xa0e02b509d76a891,0x43373daa3eccdcf6,0x73d6a4a0cdcf5a11,0xaa3ecaf4273daa24,0xa891cf5a9283373d,0xe7873cb32c109cf6,0x6a0e0338f9cf314c,0x143373d943e8ce47,0x373d4949cce475a1,0x2428cc562573d283,0x525283373d943ecb,0xcdcf650f72cd09cf,0x4380b442885cf450,0x4cdd3650f03376d9,0x73d943d]) (lf 44 [0x3d943d8b418c3160,0x53810a2173d28337,0x91dd96a0ce476a15,0x68450f0429564724,0x509247631683391d,0xe6a8ce476a092476,0x955cf650fa4291dd,0xd96a8fb4291dd924,0x391d68555144291d,0xdd95a0ce475a15c3,0x5252742956472491,0x284291dd924955cf,0x77656a3391dde571,0x4715191dd96a8ce4,0xa41d546475a0e01e,0xf6a8fb3373da8380,0x9283373d68450cdc,0x1d945cf6a891cf5a,0xa9283373daa3eca4,0xd6a4a0a41dd45cf6,0x224785173daa2473,0x80891e5461773ce0,0xdaa4a0a34285dcf3,0x338f9cf314a44273,0xa8247f055cf698e0,0xcf2491c55fc1573d,0xeccdcf6a0f0337d1,0x73da83])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g27 : t5g27.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g28 : BankTree := (br [v49,v164,v296,v362,v508,v520] (br [v49,v138,v205,v296,v348,v463] (lf 43 [0xf1aa3eca41e43160,0x8450cdcf6a101337,0x5263373da8247f16,0x3373d4949ccdcf6a,0x91cf6a091fc5a928,0xcdcf247f055cf6a8,0x5960563a73da8338,0x8380cd42a1c56731,0xcdcf6a8fb3373da,0xcf5a9283373d6845,0xa14438109cf6a891,0x83391da8524ce476,0xce476a092476316,0x1273da83391da863,0xf56a8ce471491c56,0x291dcf525274291d,0xdaa3391df5525284,0x943eca4205464773,0x2545cf525283373d,0xdbf247ed5c380a42,0x6bc91fb524f03373,0x393373d5c4a8cdcf,0xf570e033109cf525,0xcd4273d493c0cdc,0x73d5c38]) (lf 44 [0x3d5c4a0cd2283160,0x9fc650f029092517,0x26945cf571143350,0xc0a4517f1493c0a4,0xdfc6a091fc698e02,0x5a114337f1aa3ecc,0xaa247f16a4a0cdfc,0x373da8380d8427f1,0x8f038109cf6a9283,0x337f1a8554cdfc69,0xf1a667ccdfc6995c,0xc764920873da6337,0xdbe6a0ce087f091f,0x7f1d924821cf2473,0x87d5aa33821fc24,0xf042840560f82092,0xc5a928337f168450,0x9aa337f1cf698cdf,0xfc6a95c3ed09fc77,0x65aa3383e08650cd,0x54510a087f091fc7,0x7f168570cdfc5a15,0x87f091fc7656833,0x25284283e085a8ce,0x1583e0824821f55,0x56a337f1de570ce1,0x1fc76])) (br [v49,v216,v222,v296,v329,v463] (lf 43 [0x21fc5a9282903160,0xc764920873daa338,0xb32c146087f091f,0xfc52514337f19438,0xa0cdfc650fb2d109,0x149380c5427f1494,0x427f1494a0c6427f,0xa1143373da8380cd,0xa2473d6a4a0cdcf5,0x57114334b35173da,0x3d5c4a0cd2d145cf,0xdcf570e0334c4517,0x571143373d493c0c,0xcdcf524e036109cf,0x360c55173d49450,0x4a0d831945cf524e,0xa0e0360cd5173d49,0x83373d68450cdcf6,0x509cf6a891cf5a92,0x5538109cf5712837,0x3765cf6a0cdcf6a1,0x1143c109f5765aa3,0x4273d6a4a0cdcf5a,0xa15c3373d6855514,0xa33765cf5a0cdcf5,0x765494a109de7656,0xde73d5c337d455de,0x3daa33765cf5a8cd,0xd494a0dd36145d97,0x73]) (lf 44 [0x3d494a0de3603160,0xdcf380791803a607,0xcf650f02d0635185,0x75a0e018c480f181,0xccdfc5a0e02910a4,0x68380cd427f16a3e,0x7545cf5a8fb3373d,0xa44285dcf380631,0x49380cd427f14938,0xa73ca418c605173d,0x9cf2491d44380ce3,0x2910a1773cfb3384,0x55fc52491fc510e0,0xf16a247f1592481c,0x47f17e247f174247,0xc247f1aa247f1942,0xccdfc524ec338f9f,0xfc52501337f1493e,0x2514337f149420cd,0xd427f1494a0cdfc5,0x380cd427f149380a,0xd71573d492473d44,0x5c2473d59247f055,0x3d742473d6a2473d,0x473d942473d7e247,0x85dcf2473daa2])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g28 : t5g28.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g29 : BankTree := (br [v63,v96,v205,v224,v463,v610] (br [v63,v72,v99,v257,v360,v583] (lf 43 [0xf9cf380cd1803c60,0x93eccdcf524ec338,0xcdcf525013373d4,0xcf525143373d4942,0x80d64273d494a0cd,0xdcf524e04273d493,0xd468f1591dfc24a3,0xfb3373da8380a418,0x373d68450cdcf6a8,0x1cf6a891cf5a9283,0xfc5a8fb290480f58,0x8145cf5a8fb33509,0xa44285dcf3ec631,0xfc524fb337f14938,0x80cd427f1494a0cd,0xdcf524fb3373d493,0x290635173d494a0c,0x3d6a4a0cdcf6a8fb,0x41203e6073daa247,0x3eccd427f16a3eca,0x24e0290605173d6a,0xc6a891fc5a891fc5,0x891cf524e033509f,0x18d45cf6a891cf5a,0xa9283373daa3eca4,0x20fd81cf6a891cf5,0x2910a1773ce01104,0xf149450cdfc650e0,0x73d49450cd427]) (lf 44 [0x1d68404631203f60,0x1337f184380a4429,0x5a10133509fc5a10,0xf174380a417545cf,0x33509fc52501337,0x73d49404cdcf5d0e,0xce5f73ca418c6051,0x7511013391d6f380,0x4e02910a1273c924,0x5b491fc5b091fb52,0xfc61491fc5bc91fc,0x91fc72c91fc6ec91,0x37f1743ecce627f0,0x144404cdfc524fd3,0x7f174247f16a247f,0x247f1aa247f19424,0x49438ce62158f9fc,0xa0cdfc5d114337f1,0xdfc52535337f1744,0x380b6427f14950cc,0x3d49380cc427f149,0xd2478549380cd427,0x1742473d6f2473d6,0x73dbb2473d85247f,0x8a9cf2473dcb24])) (br [v63,v139,v205,v224,v329,v463] (lf 44 [0x89cf380cd1803f60,0x93f4cdcf5d0fb339,0x491cf511013373d4,0x5a891cf57091fc52,0xcf60091cf5d091cf,0x91cf6a891cf65091,0xce62158f8561773c,0xf5d1143373d49438,0x5353373d744a0cdc,0x4273d4950ccdcf52,0x3d7433a3de4524e0,0x2a3c56477f0928f7,0xdfc24a3dcf525014,0x38089189468f1591,0x3d68380a44285dcf,0x118d45cf5a8fb337,0x380894291d683807,0x3da8404a44285dcf,0x41c545cf5a135337,0x5a8fb337f168380a,0xcdcf5a0e033509fc,0x290895173d6a3ec,0xdaf247f055fb524e,0x33109cf5252a3373,0x24e033509cf524e0,0x149380a422d45cf5,0x7f]) (lf 44 [0x3d49380cd22c3f60,0xdde3806312040607,0xfc524e0290605185,0x581cf524e033509,0x10a1773ce018c601,0xe033509fc524e029,0x4380b418d45cf524,0x380a4110426073d9,0xcdcf5d0f03373d80,0xf5250a3373d5c404,0x85dcf3808612145c,0x13373d80380cd42,0x4428a418d45cf571,0xd81cf601143373d9,0xa0b524e02904810,0x33509fc524e02c9,0x524e036909dc524e,0x3d80380cd18145cf,0x418d45cf57101337,0x525143377194380a,0xcdcf650e02c909dc,0x290815173d49450,0x73d49450cdcf650e,0x3d5c404cd1744460,0xd5c404cd17448607,0x475bce01e4605173,0x291d684047918d46,0x9822477981380a44,0x5e091de5dcf03377,0xf433779743cccdde,0x3771743eccdde5d0,0x1de58491de581013,0x1de58c91de5889])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g29 : t5g29.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g30 : BankTree := (br [v93,v99,v164,v266,v463,v610] (br [v72,v164,v257,v266,v360,v508] (lf 43 [0x5d68404a418c4860,0xe5710433775d9247,0x50b3373d68420cdd,0x4277149438cdde52,0x710133779743c0aa,0x9cf5a1012b509de5,0x3e8ce6273cb32c10,0xa475a1013373d74,0x9404cdde5d0e02c5,0x73d743ecb2427794,0xf72cd09cf5250e33,0x2885cf404cdcf5d0,0x50c3376d49404b44,0x475a1013c109cf52,0x1d742491d6f5a0ce,0x924955cf5d0fa429,0x91d68429014291dd,0x68570ce475a15533,0x1c9247765683391d,0xd68404a41d546559,0xfc5a101290795173,0x8109cf5a10133509,0xca420546475bd683,0xcf5250e3373d743e,0x27f1743c0a424945,0x965173d5c404cd4,0xb029145fc5250a29,0x4600e0427f168404,0x7f168404f0427f18,0x83e085d0fb42]) (lf 44 [0xf168429012904860,0x8570cdfc5a155337,0x91fc76568337f16,0x5183e085a8ce087f,0x4cdfc5d0e02ccb0,0x1743ecb4427f1494,0x5173d68404cd427f,0xed45cf57101334b3,0x50a3373d5c404cd2,0xcf5250136109cf52,0x273d68404d833545,0x9014273d68404f04,0xcf5a1553373d6842,0x3d683373d68570cd,0x760779d95a8cdd97,0x337f174380a41745,0x250133509fc52501,0xe02906317581cf5,0x3b0cdcf5f891d75d,0x91cf5bcf03373d74,0x3db8247b455cf5d0,0x75250133989cf247,0x1cf56491cf55491d,0xd80247b455cf5709,0x885cf2473da22473,0x52508339a4564f15,0x73d74428cdcf])) (br [v93,v205,v257,v329,v348,v463] (lf 44 [0x89cf428a418c5d60,0xc4c8cdcf5d121339,0x73d74380ad4273d5,0x12c109cf5250133,0xf5d0f02f90a1773d,0x4cd4273d5c404cdc,0xd95d0e04273d5c40,0x385dcf404f04291d,0x5494050a4773d743,0x5191dcf570ce4776,0x350a1773ce01e46d,0xa41d545cf570e03,0xcf525013373d7438,0x473d6f380a41e545,0x1fc52501337f1742,0x5d0e033509cf5d09,0xa45173d49404cdcf,0x9404cdfc5d0e02c0,0x73d5c404cd427f14,0x5c337f1743c0e042,0x47f1805d0cdfc5d1,0x42821fc247f1d92,0x73d74337f149404f,0xcdfc5250a40509fc,0x47f1d9247f15c524,0x5fc73d5c33821fc2,0x5173d49404cd2c14,0x8109cf52501360cd,0x5013c109cf571013,0xcf5250a40509cf52,0x1]) (lf 44 [0x3d5c525013345d60,0x73d5c23765cf247,0x91d6f3807918c606,0x742475d6f380a442,0x3d812473d7c24771,0x75d0fb33789d9247,0xdcf5fc91cf5f891d,0x75d6a2477149404c,0x3373d7d2475d7424,0xcdcf5f891cf5a908,0xf6150a3373d6a424,0xd7d3373d80438cdc,0xcf5bce02b50a5f73,0xa9013373d743eccd,0x12bd09cf5d091cf5,0x73cb72c109cf5a90,0x3391d6f380ce3e,0x5895cf404cdcf525,0xdcf5d0e02c90a2a1,0x404b44273d49404c,0x1d6f554e042885cf,0x776492475f56f339,0xdd95c0ce5591c924,0x5d0ce47765723391,0x1dde5d0f04291de6,0x91dd95d0fb429])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g30 : t5g30.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5g31 : BankTree := (br [v96,v164,v257,v329,v486,v508] (br [v96,v121,v224,v372,v484,v583] (lf 43 [0x55cf5250018c6060,0x6525014291dd9249,0x8ce477795c3391de,0x47765743391dd95a,0x373d6f380a41d546,0xd6a404cdcf5d0fb3,0x290765173d742473,0x4a41dd45cf5d0fb,0xcb7290795173d6a4,0x1573d6f380ce3e73,0x2473d702491c55fc,0xf033789cf2473d77,0x473d6f3eccdcf5bc,0xdcf52500337f1742,0x73d6f247f16a404c,0x2473d85247f17424,0xcdcf5d10e338a9cf,0xf5bd283373d6f450,0xa5f158e9cf5bccdc,0x3eccdcf5bce03350,0x91cf5a9013373d74,0x75bd4438109cf5d0,0xd6f3391d6f524ce4,0xce471491c561273,0x91dcf5c]) (lf 44 [0x1de45d0e01e46060,0x14291dcf52500429,0x73d743391de45250,0x3d74380a42054647,0x420945cf52501337,0x380cd427f149380a,0xd0e0290865173d49,0xd427f149404cdfc5,0x525013373d74380c,0xf149380a421d45cf,0x5cf524e033488517,0x5173d5c404cd2294,0xeccdfc5bce02c0a4,0x1fc5a901337f1743,0x5d0e02e909fc5d09,0xd8427f149404cdfc,0xf5d1013373d6f380,0xccdfc5bd5538109c,0x2473dbe247f17d5b,0xfc247f1d924821cf,0xf091fc7657233821,0x624821e45d0ce087,0x20424831fc247f1e,0x404f04283e082482,0x9fc77974337f16a,0x5d0cdfc5d15c3ed,0x1fc247f1d9247f18,0x337f16a429014282,0x20879149])) (br [v98,v137,v164,v240,v372,v463] (lf 44 [0xf1e6525012906060,0x48220424831fc247,0xdfc7795c3383e082,0x821fc247f1d95a8c,0xfc764920873d7433,0x80b42c146087f091,0x9fc52501337f1743,0x2e109fc524e02dd0,0xf149404cdfc5d0e0,0x13373d6f380cd427,0x145cf5d091cf5a90,0xb75173d5c404cd2d,0x82e145cf524e0360,0x334ba5173d49404d,0x80d833545cf52501,0x1cf5a9013373d6f3,0x5250136d09cf5d09,0x9cf5710137509cf,0xd5bccdcf5bd55381,0xd7233765cf2473d7,0x24799cf5d0cdd973,0x3d6a404f042791d9,0x93373d6a42901427,0x55de76491e673d4,0x5a8cdde73d5c3379,0x45d973d7433765cf,0x85173d49404d834d,0x18981cf52501374d,0x1cf600e029089]) (lf 44 [0x3d743c0a42246260,0x9428cdcf57101337,0x3c0a41b4636073d4,0x24fb290715173d68,0x8428cdcf59891dc5,0x73d493ecb24273d6,0xcdcf600e02908951,0xf571013373d743c0,0x8d5173d49428cdc,0xe02c909dc524e029,0x96a90129145cf524,0x73d684d50a42779d,0xb051779d95d12842,0x4450cdcf651012cc,0x73d744a0b44273d7,0x3d68380a41e46d60,0x422545cf5a8fb337,0x524f03373d5c380a,0x3d6a3c0a422945cf,0x91b981cf570fb337,0x3c0cdcf570e02908,0x4a41e4716073d49,0x4fb290815173d684,0xe0290891e181cf52,0x73d49404cdcf5d0,0x73d74380a4224796,0xa422945cf5250133,0xf5d1283373daa404,0x75149380a423545c,0xa45173d49380ab42,0xd20581cf6a16f380,0x21181cf524e02908,0x1581cf524e02908d,0x981cf524e0290892,0x45cf524e02908921,0x73d49380a422d])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t5g31 : t5g31.rows.all (refuses 4 t4_0) = true := by decide +kernel
def t5_0 : BankTree := (br [v43,v72,v205,v309,v463,v617] (br [v27,v146,v164,v276,v372,v508] (br [v27,v43,v205,v309,v463,v554] (br [v27,v43,v99,v257,v390,v655] (br [v27,v43,v49,v224,v391,v655] t5g0 t5g1) (br [v27,v43,v164,v276,v435,v508] t5g2 t5g3)) (br [v27,v49,v205,v251,v426,v508] (br [v27,v49,v96,v99,v583,v600] t5g4 t5g5) (br [v27,v93,v205,v257,v329,v493] t5g6 t5g7))) (br [v43,v49,v272,v348,v508,v535] (br [v43,v49,v164,v272,v345,v508] (br [v43,v49,v72,v236,v324,v655] t5g8 t5g9) (br [v43,v49,v205,v276,v359,v463] t5g10 t5g11)) (br [v43,v68,v240,v372,v508,v583] (br [v43,v62,v164,v276,v362,v508] t5g12 t5g13) (br [v43,v72,v164,v473,v508,v607] t5g14 t5g15)))) (br [v43,v205,v306,v318,v329,v463] (br [v43,v109,v224,v329,v520,v583] (br [v43,v98,v240,v372,v463,v583] (br [v43,v72,v257,v508,v535,v594] t5g16 t5g17) (br [v43,v99,v173,v309,v372,v463] t5g18 t5g19)) (br [v43,v164,v257,v266,v396,v508] (br [v43,v121,v205,v306,v329,v463] t5g20 t5g21) (br [v43,v164,v306,v329,v348,v508] t5g22 t5g23))) (br [v49,v121,v164,v251,v426,v508] (br [v49,v96,v121,v251,v463,v534] (br [v49,v72,v205,v251,v362,v471] t5g24 t5g25) (br [v49,v96,v218,v224,v329,v463] t5g26 t5g27)) (br [v72,v99,v164,v257,v360,v471] (br [v60,v96,v205,v224,v463,v574] t5g28 t5g29) (br [v96,v99,v256,v329,v463,v597] t5g30 t5g31)))))
theorem safe5 : Safe 5 t5_0 := certify 4 t4_0 t5_0 safe4 (mergeOK (p := [v43,v72,v205,v309,v463,v617]) (mergeOK (p := [v27,v146,v164,v276,v372,v508]) (mergeOK (p := [v27,v43,v205,v309,v463,v554]) (mergeOK (p := [v27,v43,v99,v257,v390,v655]) (mergeOK (p := [v27,v43,v49,v224,v391,v655]) vfy_t5g0 vfy_t5g1) (mergeOK (p := [v27,v43,v164,v276,v435,v508]) vfy_t5g2 vfy_t5g3)) (mergeOK (p := [v27,v49,v205,v251,v426,v508]) (mergeOK (p := [v27,v49,v96,v99,v583,v600]) vfy_t5g4 vfy_t5g5) (mergeOK (p := [v27,v93,v205,v257,v329,v493]) vfy_t5g6 vfy_t5g7))) (mergeOK (p := [v43,v49,v272,v348,v508,v535]) (mergeOK (p := [v43,v49,v164,v272,v345,v508]) (mergeOK (p := [v43,v49,v72,v236,v324,v655]) vfy_t5g8 vfy_t5g9) (mergeOK (p := [v43,v49,v205,v276,v359,v463]) vfy_t5g10 vfy_t5g11)) (mergeOK (p := [v43,v68,v240,v372,v508,v583]) (mergeOK (p := [v43,v62,v164,v276,v362,v508]) vfy_t5g12 vfy_t5g13) (mergeOK (p := [v43,v72,v164,v473,v508,v607]) vfy_t5g14 vfy_t5g15)))) (mergeOK (p := [v43,v205,v306,v318,v329,v463]) (mergeOK (p := [v43,v109,v224,v329,v520,v583]) (mergeOK (p := [v43,v98,v240,v372,v463,v583]) (mergeOK (p := [v43,v72,v257,v508,v535,v594]) vfy_t5g16 vfy_t5g17) (mergeOK (p := [v43,v99,v173,v309,v372,v463]) vfy_t5g18 vfy_t5g19)) (mergeOK (p := [v43,v164,v257,v266,v396,v508]) (mergeOK (p := [v43,v121,v205,v306,v329,v463]) vfy_t5g20 vfy_t5g21) (mergeOK (p := [v43,v164,v306,v329,v348,v508]) vfy_t5g22 vfy_t5g23))) (mergeOK (p := [v49,v121,v164,v251,v426,v508]) (mergeOK (p := [v49,v96,v121,v251,v463,v534]) (mergeOK (p := [v49,v72,v205,v251,v362,v471]) vfy_t5g24 vfy_t5g25) (mergeOK (p := [v49,v96,v218,v224,v329,v463]) vfy_t5g26 vfy_t5g27)) (mergeOK (p := [v72,v99,v164,v257,v360,v471]) (mergeOK (p := [v60,v96,v205,v224,v463,v574]) vfy_t5g28 vfy_t5g29) (mergeOK (p := [v96,v99,v256,v329,v463,v597]) vfy_t5g30 vfy_t5g31)))))
def t6g0 : BankTree := (br [v22,v27,v96,v164,v257,v329,v508] (br [v10,v27,v43,v164,v257,v404,v508] (lf 38 [0x51012902b06c0070,0xb617f174450d1fc6,0x5273d5c450cd0c42,0x5c1cf5710133448,0x7f194404a40ac1b0,0x310ad85fc5d11434,0xd12149cf57114334,0x6c027073d5c404c,0x50d1fc651012902b,0xcd0c42b617f1744,0x1334485273d5c45,0x40ac1b00dc1cf571,0x5d114347f194404a,0x7114334310ad85fc,0xd5c404cd12149cf5,0x12902b06c047073,0x17f174450d1fc651,0x73d5c450cd0c42b6,0xc1cf571013344852,0x194404a40ac1b015,0xad85fc5d114347f,0x2149cf5711433431,0xc067073d5c404cd1,0xd1fc651012902b06,0xd0c42b617f174450,0x334485273d5c450c,0xac1b01dc1cf57101,0x114347f194404a40,0x14334310ad85fc5d,0xc404cd12149cf571,0x2902b06c087073d5,0xf174450d1fc65101,0xd5c450cd0c42b617,0xcf57101334485273,0xc450cd0c42b025c1,0x57101334485273d5,0x1cf]) (lf 39 [0x51012902b06c0a70,0xb617f174450d1fc6,0x5273d5c450cd0c42,0x2dc1cf5710133448,0x7f194404a40ac1b0,0x7101334480ac0c70,0x4a40ac1b035c1cf5,0xfc5d114347f19440,0xf57114334310ad85,0x73d5c404cd12149c,0xd1142902b06c0e70,0xcd0c42b03dc1fc5,0x2b06c107073d5c45,0x4450d1fc65101290,0x450cd0c42b617f17,0x7101334485273d5c,0x4a40ac1b051c1cf5,0xfc5d114347f19440,0xf57114334310ad85,0x73d5c404cd12149c,0x79743c0a418c4861,0xb055c1de57101347,0x347f194404a40ac1,0x4b418d49fc5d114,0xcd0c42b6173d944,0x1334485273d5c45,0x1e4600c585cf571,0x3c0b418d4a1773ce,0x882b06c167073d94,0xce02910e1773ce01,0x347f194404d1fc6e,0xf1494d4d1fc5d114,0x35273d494d4cd437,0x450d1fc650e02904,0x3d49450cd437f149,0x1fc5d0e029060527])) (br [v23,v43,v49,v164,v276,v324,v508] (lf 38 [0x25012906006c1670,0x9cf525013350dfc5,0x437f149380a42354,0xc42b6173d49380cd,0x4485273d5c450cd0,0xa418949cf5710133,0xf524f03473d5c380,0x73dbb3c0a418d49c,0x791c549cf5713534,0xc380cd4385dcf380,0x380a4234796173d5,0x902b06c177073d49,0x174450d1fc651012,0x3a18c480c42b617f,0x34d23a7f0a43491e,0xe8f510e0348e9cf3,0x18d0e1773ce01890,0x1d8c380d27373ca4,0x4450d21773d10349,0xa443849cf2591d4,0x257f18c257f18638,0x7167f194257f191,0x95fc6a895fc68496,0xb0d2787f095fc6ec,0x1fc650fb347f1943,0x52510347f194404d,0x1fc]) (lf 39 [0x1114290310ac1770,0x581c59fc52495fc5,0x4257f16a257f1592,0x9fc257f194257f17,0x7f149480d278168f,0x494d4d1fc5252834,0x47f194380ad437f1,0xe03350dfc525143,0x440d1fc65095cf63,0x95cf511143473d49,0x95fc1675c59cf524,0xa895cf57095cf564,0xf65095cf5d095cf5,0x8168f85a1773c95c,0x5283473d49480d27,0x4373d494d4d1cf52,0x50e04373d49450d6,0x3a3c5a471685dfc6,0xdfc25a3dcf525144,0x28f1691])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g0 : t6g0.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g1 : BankTree := (br [v23,v43,v99,v164,v276,v372,v508] (br [v23,v43,v72,v205,v257,v362,v463] (lf 38 [0x50e02903c0ac1770,0xd437f149450d1fc6,0x290445273d49450c,0xf149404d1fc5d0e0,0x85273d49404cd437,0x380d25f73ca418c4,0x9647511013491d6f,0xc5bce02910e1273c,0xe2581c59fc5d095f,0xec34989fc257f17,0x347f1743ecd1fc5d,0x59fc52495fc51101,0xf16a257f1592581c,0x57f194257f174257,0x9420d262168f9fc2,0x50dfc5d114347f14,0x49404d1fc5d0e02b,0x573d6f380cd437f1,0x5cf51101347f1742,0x5fc1675c59cf5249,0x1cf57095cf5649]) (lf 39 [0xa901334480ac1770,0xf65095cf5d095cf5,0x2168f85a1773c95c,0x4d64373d49420d26,0xfc5d0e04373d4940,0x143a3c5a471685d,0x691dfc25a3dcf525,0x174380a41594a8f1,0x3350dfc52501347f,0x80a418149cf52501,0xdfc52501347f1743,0x18949cf525013350,0x25013473d74380a4,0xdcf3806d18d49cf5,0x3473db8380a44385,0x95cf64495cf63101,0x95fc1675c59cf650,0xec95cf6a895cf684,0x4a585a7873c95cf6,0xd74440d1cf651083,0x5d095cf5bd143473,0x75c59cf])) (br [v23,v49,v72,v164,v224,v360,v508] (lf 38 [0xd114290630ac1770,0x273c95cf5f895fc5,0x1283473d74480d26,0x3473d494c8d1cf5d,0xe6273c95cf5d135,0x4450d1cf651012b5,0x73d94404cd4373d7,0x144050dcf5d11434,0x391dcf650d21773d,0x6d5291dcf5d1144,0xe03350dfc524e029,0x4380a41c549cf524,0x50dfc52501347f17,0x49404d1cf5d0e033,0xf65101290755273d,0xa45273d74450d1c,0x74450d1fc6510138,0xec95fc65174347f1,0x1fc525144050dfc6,0x65149347f1494d4d,0xfc157f1cf650d1fc,0xd0d1fc5d1494510d,0x133549fc157f1cf5,0x525353473d494510,0xa0e018c480c585cf,0x2475]) (lf 39 [0xa0e0290480c41770,0xd437f16a3ecd1fc5,0x5a8fb3473d68380c,0x5dcf3806317549cf,0xd437f149380a4438,0x18c605273d49380c,0x1d44380d23a73ca4,0x773cfb34849cf259,0x495fc510e02910e1,0x7f1592581c59fc52,0x257f174257f16a25,0xfc257f1aa257f194,0xecd1fc524ec348f9,0x1fc52501347f1493,0x52528347f149450d,0xdfc524e02b50dfc,0xf52495cf510e0335,0xf56495fc1675c59c,0x5cf5a895cf57095c,0x895cf65095cf5d09,0x8f85a1773c95cf6a,0x1cf524ec34])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g1 : t6g1.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g2 : BankTree := (br [v26,v49,v96,v205,v224,v329,v463] (br [v25,v43,v72,v164,v224,v372,v508] (lf 38 [0x24fb334600c41770,0x43473d49404d1cf5,0x73d494a0d1cf5251,0xe04373d49380d643,0x691dfc25a3dcf524,0xda8380a418d4a8f1,0x450d1cf6a8fb3473,0x95cf5a9283473d68,0x290600f185cf6a8,0x524e03350dfc524e,0xa1012906312185cf,0xe02906317585cf5,0x6173d49404d1cf5d,0x473d6f380a418c60,0xd6a404d1cf5d0fb3,0xac187073d742573,0x50d1fc650e029031,0xd49450cd437f1494,0xfc5d0e0290485273,0x4cd437f149404d1,0x101290635273d494,0x6173d74450d1cf65,0x37f149380a418031,0xc197073d49380cd4,0xd1fc650e0290310a,0xc52514347f1943ec,0xcd437f1494a0d1f,0xcf525283473d4945,0x1]) (lf 39 [0xd0e0290480ac1970,0x1347f1743ecd1fc5,0x525013350dfc5250,0x3d94404a418d49cf,0x44a0d1cf5d114347,0x3eca4120316173d7,0x3d6a3eccd437f16a,0xe1773cfb18c60527,0x3ecd1fc524e02910,0xdfc52528347f149,0x93ecd1cf524e0335,0xd49cf525283473d4,0x283473daa3eca418,0x8185cf6a895cf5a9,0x9c1cf5d0fb290631,0xf194380a40c42b06,0xc52514347f1aa257,0x5143350dfc5a895f,0x12149cf5a895cf52,0x2501347f174380a4,0x13350dfc5a895fc5,0xd49cf5a895cf5250,0xaa2573d94404a418,0xc585cf5d1143473d,0x50dfc5a8fb290480,0xa418149cf5a8fb33,0x57f16a257f149380,0x7f1aa2])) (br [v27,v43,v49,v72,v99,v583,v607] (lf 38 [0x24e0334600c41a70,0xf6a895cf5a895cf5,0x73daa3eca418d49c,0xcf6a895cf5a92834,0xf5a9012906318185,0x404a40b82b06dc1c,0x49fc5d114347f194,0x4347f194404a40bd,0x5d1143350dfc5d11,0x5dcf380440c149cf,0x4347f194380a4438,0x525143350dfc5251,0x1e3a18c440c549cf,0xf334d23a7f0a4349,0x4968f510e0348e9c,0xce28c631210e1778,0x96478e495443a895,0x968f169205a478e8,0xf496478f096478ec,0x48fc96468f896478,0xa429049647900964,0xe4725966462590c5,0x2581692]) (lf 39 [0x1c63120310ac1b70,0x78e879349cc5a5f9,0x259168f9fc28cd24,0x5a3b168e9fc290d,0xa58169005a3d168f,0x3169bc5a5f1696c5,0x28b8f8968f8e8967,0x4d259168f9cf32cd,0x25738fb25738e033,0x168f05a3b168e9cf,0x97c5a58169005a3d,0x7f0963a748967316,0x25a3c5a478e8963a,0xd28f510df348fe3e,0x5a3d4625a3d44380,0xa3d4825a3d472])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g2 : t6g2.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g3 : BankTree := (br [v27,v43,v49,v99,v251,v404,v582] (br [v27,v43,v49,v98,v224,v463,v565] (lf 38 [0x24e0120310ac1b70,0xf5a0968f540968e5,0x68f5bc968f5b0968,0x968f630968f6189,0x7f096177ec968f73,0x493a8d28f8e89616,0x24968f510fb347f1,0x4404d2167f0968e5,0xd28f5111434a3d4,0x8f8e94934a3e3a51,0xd1cf3491e3a6b4d2,0x27f0d28f8e8963a8,0xe3a258ea17258ea1,0xa3e478e8d28f1691,0x25a3e418f8d28f15,0x1e3a18c6043a3e8c,0xf334d23a7f0a4349,0x90e8f510e0348e9c,0x44380d23a73ca418,0x21716849cf2591d]) (lf 39 [0x3ce0188310ac1b70,0xf3ecd2177ec96357,0xd0e1773d2a3485dc,0xcf28cd2478e87118,0x3914290d288169e1,0x69bdcf2573928257,0xec5a76169d05a731,0xbdfc25a4c5a87169,0x1c96788fc9673169,0xf349cdcf334d2739,0x91d86380d247630d,0xa3c5a47630968f16,0x2591d902591d8e25,0xa82591d982591994,0x1dea2591db62591d,0x49ce47258c1ed259,0xd943a8d23f650e93,0x3ecd247630f03473,0x91d8c])) (br [v27,v43,v49,v99,v396,v570,v583] (lf 38 [0x50fb18c310ac1b70,0x3491d8c404d2466,0xc5a1273c96475111,0x4d2177b496301685,0x47511123485dcf44,0x968f1691d44450d2,0x20964751c9647518,0x7540964652496475,0x6475a09647554964,0x964763096475bc9,0x84c5a1273c964773,0xc9642168645a1516,0x91c96478e8963f85,0x283485dcf498d273,0x3c96465249647511,0x53485dcf4a8d2127,0xd21273c96475113,0x7391d49349ce4751,0x2]) (lf 39 [0xe98c18c310ac1b70,0xa650d27391c96478,0xc9673849cf3491e3,0x349ce478e8d27391,0x967391c927891e41,0xa7f0a41c50e7c9e0,0xe0348e9cf334d23,0x1e50e177ec968f51,0x3d102290e47630e0,0xe787f0a42890e177,0x3ecd1fc650e028d0,0xd1fc52514347f194,0xc2f4a4437f1494a0,0x4d27873cc8348f9f,0xfc650df349cdcf33,0x968f167f186380d1,0x2495fc62095fc61c,0xc63095fc62895fc6,0xe257f18d25a3c59f,0x190257f18f257f18,0x7f192257f191257f,0x7f19325])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g3 : t6g3.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g4 : BankTree := (br [v27,v43,v49,v164,v274,v329,v508] (br [v27,v43,v49,v164,v224,v508,v631] (lf 38 [0x50e0290310ac1b70,0xc5a00167f059fb6,0xf19525a2c5a07168,0x57f197257f196257,0xa257f199257f1982,0x19d257f19c257f19,0x7f1a6257f1a1257f,0x257f1a9257f1a825,0xfc1673dac257f1aa,0x59fb6bc95fc6b895,0xf1b3257f1b1257f0,0x57f1b8257f1b6257,0xc72c95fc167edbb2,0x5fc7a895fc7a495f,0x95fc7b095fc7ac9,0x273169bc5a2e7f]) (lf 39 [0xf0e0290310ac1b70,0x585a88169e05a777,0x438cd1fc650e134a,0x4d1fc650e4347f19,0xfc650e6347f19439,0x50eb347f19439cd1,0x347f1943b0d1fc6,0x7f1863ecd2787f0f,0x257f191257f18c25,0xfc257f1bb257f1aa,0xf1943f4d288169e1,0xc63095fc61901347,0x5fc6a895fc64495f,0x85a787f095fc6ec9,0x43cd1fc6510e34a5,0x95fc51110347f149,0xd095fc5a895fc524,0xc65095fc64495fc5,0x1349dc5a3e7f095f,0x1fc5251])) (br [v27,v43,v49,v164,v276,v508,v570] (lf 38 [0x2512290310ac1b70,0x4347f14944cd1fc5,0x14525a3c59fc5111,0x7f147257f146257f,0x167ed49257f14825,0x81c5a031680059fc,0x53495fc528968b16,0xfc53c95fc53895fc,0x95fc54495fc54095,0x6495fc54c95fc548,0xc5b095fc5a095fc5,0x5fc5bc95fc5b495f,0x95fc61895fc6149,0x6a895fc64495fc63,0xfc73095fc6ec95fc,0x95fc7a495fc73495,0x2117f095fc7ac]) (lf 39 [0xf114290310ac1b70,0xcc5a62169645a3a7,0xd29616a205a78169,0xc52516347f149454,0x518347f14945cd1f,0x347f14946cd1fc52,0xf149480d1fc5251e,0x9498d2787f122347,0x495fc51128347f14,0x5d095fc5a895fc52,0xfc6a895fc65095fc,0x78169645a3e7f095,0x59fb5252a34a205a,0xf12b3473daf257f0,0xd347f1494b0d2787,0x7f1494c8d2787f12,0xfb52495fc5113534,0x74257f16a257f059,0x7f194257f1])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g4 : t6g4.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g5 : BankTree := (br [v27,v43,v49,v205,v251,v404,v508] (br [v27,v43,v49,v173,v276,v329,v508] (lf 38 [0xed35290310ac1b70,0x69885a3e7f095fc6,0xc5254334a585a781,0x149349cdfc510d1f,0x7f186349cc5a6f7f,0x73168e9fc630d26f,0xd26f168e9fc650d2,0xf7f1cf349cdcf6b4,0x6738e9fc349cc5a6,0x673159bc56789049,0xe8d16a305a7c9e09,0x450d1fc650e02950,0xf194380a6437f149,0x29d0dfc52514347,0x7f149450d1fc650e,0xa9437f194380a843,0xc52514347f194380,0xd1fc650e02a90df,0x94380ab437f14945,0xb50dfc52514347f1,0x1fc650e02]) (lf 39 [0x25142b4310ac1b70,0x1fc650e02d90dfc5,0x334bc437f149450d,0xcd2f50e78168f9cf,0xc644e02f90e3e73c,0x149440d1fc65095f,0x3210dfc52514347f,0x50e032d0e1773d14,0x43473d943ecd1cf6,0x73d494a0d1cf5251,0x14347ed49380cc43,0x473d494a8d1cf525,0x8e03350dcf525353,0x73d8c257f059cf61,0x8968f1691c59fc16,0x64495cf64095cf63,0x257b594257f059ed,0xaa2573da82573d98,0xf1bb2573db6257f1,0xf09673167a9cf257,0x73d8c3ecd2787])) (br [v27,v43,v49,v205,v276,v331,v463] (lf 38 [0x50fb334310ac1b70,0x42573d8c404d1fc6,0xd1cf5250f347f19,0x1673d492573d4444,0x2573d5c257f059ed,0x912573d742573d6a,0x5dcf2573d942573d,0x2511349dc5a3e168,0x33473d49448d1cf5,0x73d44450d1cf5251,0x4968f1691c59fc16,0x51c95cf51895cf51,0xcf52495cf52095cf,0x1674c59d11674059,0x7b459e11675c59d4,0x73d4a259e45a3f16]) (lf 39 [0x2d14334310ac1b70,0xf53495cf53095cf5,0x5cf53c95cf53895c,0x895cf54495cf5409,0x55495cf54c95cf54,0xcf5a095cf56495cf,0x95cf5ac95fc5a895,0xd095cf5bc95cf5b4,0xf61495cf60095fc5,0x5cf64495cf63095c,0x895cf68c95fc6509,0x73095cf6ec95cf6a,0x1173c95cf73495cf,0x168945a21168485a,0x8e85a31168b45a2a,0x85a591693c5a4416,0x98])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g5 : t6g5.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g6 : BankTree := (br [v27,v43,v49,v224,v396,v463,v655] (br [v27,v43,v49,v205,v309,v348,v463] (lf 38 [0x3d14334310ac1b70,0x85a7d169e05a737,0xf9fc25a585a8816a,0x473d49454d278168,0xd49460d1cf525163,0x46cd1cf525193473,0xd1cf5251e3473d49,0x873d223473d49480,0x1283473d49498d27,0x7f059cf52495cf51,0x2573d6a2573d5c25,0xaa2573d942573d74,0x5a3e1685dcf2573d,0x2a34a205a7816964,0x49e1cf4acd1cf525,0x1cf4b4d1cf5252c3,0x4d4d1cf52532349e,0xfc1673d492573d44,0x1]) (lf 39 [0x7135334310ac1b70,0xf5d095cf5a895cf5,0x5cf6ec95cf65095c,0xa62168f85a1773c9,0xd4950cd296169e05,0x524d27373d443473,0x5a3a73d8c349cdcf,0xcc56738e9cf349cc,0x9450cf439f278259,0x73d49450d04373d4,0xd64373d49450d243,0xc650df4373d49450,0xe83810e8f1691df,0x34a3d44450d1fc65,0x3d86524d28f63144,0xf6518634a3d8c25a,0xa177f0968f73c968,0xf15a3c5a47168bc5,0x58c34a3dfc624d28,0x23473c96476b])) (br [v27,v43,v49,v251,v404,v508,v583] (lf 38 [0x3d8c380310ac1b70,0x685c5a127f0968f7,0x5a3e4725a3c5a471,0xf1691dfc634d28f1,0xa301685dfc644d28,0xdad650d28f1691c5,0x849fc25a3dee2591,0xc5a48168d85a2f16,0x968f7f4969016a3,0x83c968f820968f81,0xfc6a8d28fa30968f,0xbb34a3c5a471685d,0xd28f1691c5a177f1,0x59e247259e2177f0,0x149450e843a3e782,0x4391dfc650f0437f,0x85dfc650fb]) (lf 39 [0xf1943ec310ac1b70,0xc6510143a3c5a477,0xd4943d0e8f1691df,0x4410e8f7f0968f73,0x5a177f0968f73d49,0x5dfc73cd28f1691c,0xc25a3dcf52512438,0x51a4510e8f1691df,0x3473d494b8d1fc52,0x96476b4968f52544,0x49fc25a3c5a3473c,0x3e4725a3c5a47168,0x5a3dcf514d28f15a,0xd524d28f1691dfc2,0x68f168d1cf2591da,0x968f778968f7649,0x7f0968f7b8968f79,0x25a3dfd25a3c5a12,0xa3e04])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g6 : t6g6.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g7 : BankTree := (br [v27,v43,v68,v164,v257,v324,v508] (br [v27,v43,v51,v164,v276,v329,v508] (lf 38 [0x2149450310ac1b70,0xf904968f83c968f8,0x68fa30968f9f0968,0xa3dcf570d28fa349,0x8f73d6a3491dfc25,0x7434a3c5a477f096,0x3c5a477f0968f73d,0x77f0968f73d9434a,0x21273dad34a3c5a4,0x8d21225849fc73cd,0x25a3e3e25a3e1725,0x964185dfc34a3e78,0xe24725a3c5a478f8,0xf5252843a3e78259,0xe8f1691dfc25a3dc,0x7f0968f73d494d50,0xe02903252a3c5a47,0x37f149450d1fc650,0x335273d49450cd4,0x1fc650e029]) (lf 39 [0x2514290330ac1b70,0x9cf525143350dfc5,0x347f194380a40d14,0x80a40d549fc52514,0xdfc52514347f1943,0xdd49cf525143350,0x2514347f194380a4,0x9cf525143350dfc5,0x347f194380a40e54,0x25143350dfc52514,0x194380a40e949cf5,0x3350dfc52514347f,0x80a40f149cf52514,0xdfc52514347f1943,0xfd49cf525143350,0x80a44385dcf38062,0x1fc65101347f1bb3,0x52535347f174450d,0xd1cf5d1143350dfc,0x1290435273d494d4,0x7f174450d1fc6510,0x445273d74450cd43,0xf380d25f73ca418c,0xc9647511013491d6,0xfc5bce02910e1273,0xb8257f059e15d095,0xd0fb34989fc257f1,0x1fc5])) (br [v27,v43,v69,v205,v257,v329,v463] (lf 38 [0x1101290440ac1b70,0x57f059e152495fc5,0x1257f174257f16a2,0x9fc257f194257f19,0x7f174440d262168f,0x494c8d1fc5d11434,0x373d49404b6437f1,0x501347f174380be4,0xcf5bce03350dfc52,0x3d44404d1fc5d095,0xf059ed1673d49257,0x573d6a2573d5c257,0x42573d912573d742,0xa3e1685dcf2573d9,0x10dcf52532349885,0x1691c5a177f17438,0x968f73d494050e8f,0x904552a3c5a477f0,0x149404d1fc5d0e02,0x7f]) (lf 39 [0x2501334450ac1b70,0x174380a411949cf5,0x3350dfc52501347f,0x80a411d49cf52501,0xdfc52501347f1743,0x12149cf525013350,0x4a434989cf28c63,0x69805a5f73c95ce4,0x597dfc2598c5a611,0xd3497e472598a3f2,0x91d6f37cd25f73cc,0x25a3c5a475bce034,0x742591d722591d71,0x1de22591d7725919,0xf5d0e93497e47259,0xcf03473d743a8d23,0x2591d6f3ecd2475b,0xd21773cff3491974,0x7511013491d44400,0x72591d4625a3c5a4,0x9492591d482591d4,0x91])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g7 : t6g7.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g8 : BankTree := (br [v27,v43,v72,v164,v257,v325,v508] (br [v27,v43,v72,v164,v224,v368,v508] (lf 38 [0x410118c480ac1b70,0x75a0964755496475,0x64763096475bc964,0x5a1273c96477309,0x642168645a151685,0xc96478e8963f85c9,0x3491d6f450d25f91,0x7e47524d25f91d44,0xf91c96478e96f349,0x9cf3491e3a5d0d25,0x8e8d25f91c965f84,0x926291e413497e47,0xe50e64988965f91c,0xa42890e475bce01,0xfc5d0e028d0e627f,0x2501347f1743ecd1,0x23e7f0b72910dfc5,0x73ccd34989cf320d,0xe0347f17437cd25f,0x3c59fc5bc95fc5b8,0xa]) (lf 39 [0xc0e0290480ac1b70,0xc5c895fc5c495fc5,0x9fb5d095fc5cc95f,0x71680c5a00167f05,0x6257f17525a2c5a0,0x178257f177257f17,0x7f17e257f179257f,0x257f1b8257f1b325,0xfc257f1e3257f1e2,0xe1349885a5f168a5,0x47f17438cd1fc5d0,0x174394d1fc5d0e43,0x39cd1fc5d0e6347f,0xd1fc5d0eb347f174,0x27f0f0347f1743b0,0x9fc257f16f3ecd26,0x3fcd1fc5d0fd3498,0xd1fc52500347f149,0x28f167f144404])) (br [v27,v43,v72,v164,v257,v508,v621] (lf 38 [0x1501290480ac1b70,0xc51c95fc51895fc5,0x9fb52495fc52095f,0x71680c5a00167f05,0xd257f14a25a2c5a0,0x14f257f14e257f14,0x7f151257f150257f,0x257f153257f15225,0x6c257f168257f159,0xf16f257f16d257f1,0x57f186257f185257,0xa257f191257f18c2,0x1cc257f1bb257f1a,0x7f1df257f1cd257f,0x16845fc257f1e025,0x9885a5f169645a3a]) (lf 39 [0xf101290480ac1b70,0x8d296169e05a6d7,0x1fc52503347f1494,0x52505347f149410d,0xa347f149420d1fc,0x57f174438d2627f1,0x1fc5d11034989fc2,0x989fc257f16f450d,0xfc4acd1fc5d12834,0xccd1fc5253234989,0x5fc5d13534989fc4,0x97dfc510d2627f09,0xfc5bcd25f7f14934,0xe9fc5d0d25f168e9,0x497dcf6b4d25b168,0xe3a7f0d25f7f1cf3,0x8965f1598a412597,0x50e9816a305a6498,0x49404d1fc5d0e029,0x47f174380a6437f1,0xe029d0dfc525013,0x1fc5d])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g8 : t6g8.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g9 : BankTree := (br [v27,v43,v72,v205,v257,v404,v508] (br [v27,v43,v72,v205,v257,v324,v508] (lf 38 [0xd0e02a0480ac1b70,0x9437f149404d1fc5,0x52501347f174380a,0xd1fc5d0e02a90dfc,0x4380ab437f149404,0x50dfc52501347f17,0x49404d1fc5d0e02b,0x3989cf334b5437f1,0x501347f174380b64,0x3e73ccd2dd0dfc52,0x4d1fc5d0e02f90e,0xdcf404c8437f1494,0x3473d74380cb4385,0x3d49404d1cf5d0fb,0xd4373d49404cc437,0xc59fc1673d6f380c,0x895cf5c4968f1691,0x5dc95e15d095cf5c,0x2597c59e273c95cf,0x95cf5bcfb34989fc,0x473d743f4d1fc5d0,0xd49400d1cf524ff3,0x1cf511013473]) (lf 39 [0x1101334480ac1b70,0x14968f1691c59fc5,0xf51c95cf51895cf5,0x9cf52495cf52095c,0x41674c59d1167405,0x67b459e11675c59d,0x573d4a259705a3f1,0xd2573d4c2573d4b2,0xd4f2573d4e2573d4,0x73d512573d502573,0x2573d532573d5225,0x682573d592573d55,0x3d6b257f16a2573d,0x573d6f2573d6d257,0x52573d80257f1742,0xd912573d8c2573d8,0x73])) (br [v27,v43,v72,v205,v307,v463,v610] (lf 38 [0x5101334480ac1b70,0xf6a895cf68c95fc6,0x5cf73095cf6ec95c,0x85a1173c95cf7349,0xa26168945a211684,0x4168e85a31168a85,0x697c5a591693c5a4,0xb45a69169945a621,0xf9fc25a585a78169,0x473d49408d262168,0xd49410d1cf525033,0x420d1cf525053473,0xd26273d0a3473d49,0x4989cf2573d74438,0x1fc5d095cf5bd143,0x5253234989cf4acd,0x1cf]) (lf 39 [0x3d33334480ac1b70,0xf2573d744d4d2627,0x4d25f73d4434989c,0x3a73d6f3497dcf52,0x565f8e9cf3497c5a,0x4cf43992622597c,0xd49404d04373d494,0x4373d49404d24373,0xd0df4373d49404d6,0x83810e8f1691dfc5,0xa3d44404d1fc5d0e,0x6f524d28f5bd4434,0xbcd28f5d16c34a3d,0xf168d1cf2591dad5,0x71685c5a127f0968,0xf15a3e4725a3c5a4,0x28f1691dfc5c0d28,0xa3de42591dad5d0d,0x8d85a2716849fc25,0xa3c5a4816])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g9 : t6g9.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g10 : BankTree := (br [v27,v43,v74,v205,v257,v329,v463] (br [v27,v43,v72,v257,v329,v508,v530] (lf 38 [0xf174380480ac1b70,0xf810968f7f496907,0x68f83c968f820968,0x98a177f0d28fa309,0x43a3e622598a4725,0xd0f0437f149404e8,0xdfc5d0fb4391dfc5,0x4fe43a3c5a471685,0xcf52500437f14940,0xe8f1691dfc25a3d,0x9510d1cf5252e405,0x1cf2591dad25a3d4,0xc5a127f0968f168d,0xc568f91c968f1691,0x7f0968f73d4534a3,0x476b54934a3c5a47,0xd925a3c5a3473c96,0x3de425a3dde25a3d,0xa3dee25a]) (lf 39 [0xf149404480ac1b70,0x5a3dfd25a3c5a127,0xf25a3e0825a3e042,0xe6425a3e4125a3e0,0xa628f25a3e8c25a3,0x477f0968f73d5c34,0x1dfc25a3dcf5a8d2,0x5a3dcf5d0d28f169,0xf650d28f1691dfc2,0x28f1691dfc25a3dc,0x7f1cf34849cf6b4d,0x8f85c96348489612,0xd28f988968f8f896,0x691e3e25906177f0,0xf988966291c968f1,0xc5a477f1744510e8,0xfc5d0e02904952a3,0x4cd437f149404d1,0xe02904a5273d494,0x7f149404d1fc5d])) (br [v27,v43,v96,v164,v257,v362,v508] (lf 38 [0x25013344a0ac1b70,0x174380a412d49cf5,0x13149fc52501347f,0x2501347f174380a4,0x9cf525013350dfc5,0x347f174380a41394,0x25013350dfc52501,0x174380a414149cf5,0x14549fc52501347f,0x2501347f174380a4,0x9cf525013350dfc5,0x5273d49404cd1494,0x4d1fc5d0e029053,0xd49404cd437f1494,0xfc5d0e0290545273,0x4cd437f149404d1,0xe0290565273d494,0x437f149404d1fc5d,0x90585273d49404cd,0x174450d1fc651012,0x5273d94404cd437f,0x4d1fc5d0e02905d,0xd49404cd437f1494,0x5f73ca418c605273,0x11013491d6f380d2,0x2910e1273c96475,0xcd2627f095fc5bce,0xfc51101347f1743e,0x1]) (lf 39 [0xa901290600ac1b70,0xc65095fc5d095fc5,0xa3e7f095fc6a895f,0xd1fc5d114349885,0x6f380cd437f1744a,0x1101347f1742573d,0xf57095fc52495cf5,0x5cf5d095cf5a895c,0xc95cf6a895cf6509,0x10e62168f85a1773,0x1691c5a177f17438,0x968f73d494050e8f,0xb46252a3c5a477f0,0xce01b90e1773ce01,0xd4524e02910e1773,0x95cf5bc95cf54c95,0x95fc167ec59cf5d0,0x3c95cf6e095cf600,0xf524eb349885a2a7,0x1c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g10 : t6g10.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g11 : BankTree := (br [v27,v43,v99,v164,v257,v400,v463] (br [v27,v43,v99,v109,v224,v463,v535] (lf 38 [0xd0f0290620ac1b70,0x13473d743ecd1cf5,0xc59cf52495cf5110,0x895cf57095fc167e,0x65095cf5d095cf5a,0xcf6ec95cf6bc95cf,0x62168f85a1773c95,0xd1cf5250a34a585a,0xf5d12a3473d74450,0x1353473d494c8d1c,0x2ad0e6273c95cf5d,0x3ce02e10dcf524e0,0x1cf5d0e03310e177,0x380cd4373d49404d,0xdcf525013473d74,0x4524d21773d01381,0xc5a1773d743491de,0x85c9617791cf3491,0x4a4773d494050e2a,0x348e9cf2906d18d,0x21273c9647510e]) (lf 39 [0x3ce01b4630ac1b70,0x485ded258c05a177,0xdcf440d21773cfb3,0x4385dcf3806f4385,0x90714385dcf38070,0x6475bce03497dcf2,0xcd217750961b73c9,0x47511013485dcf3a,0x510128d0e1273c96,0x83473d74450d1cf6,0x73cb72910dcf5d12,0xe034989cf2f4d278,0x3db8257f059cf6cc,0x3dba257f059ed167,0x4a55cf25751bb257,0xdb83c0d1cf6eceb3,0x3fcd1cf6e0fb3473,0xd1cf651003473d94,0x3095fc1673d86404,0x349647167f059cf6,0x1cf63895cf6])) (br [v27,v43,v99,v164,v257,v463,v632] (lf 38 [0x4101290630ac1b70,0x67b459cf64495cf6,0xf64c95cf64895fc1,0x11674059cf65095c,0x675c59d41674c59d,0x54963f167b459e11,0xf66095cf65895cf6,0x5cf67095cf66895c,0x95cf68495cf6749,0x6a895cf6a495cf6a,0x2573daf257f059cf,0xb82573db62573db1,0x95fc1673dbb2573d,0xb059ea73c95cf72c,0x277169cc5a2e167]) (lf 39 [0x3d01290630ac1b70,0x545a9316a205a787,0xe1fc25a885a9616a,0x473d94408d296169,0xd94410d1cf651033,0x420d1cf651053473,0x95cf6ed0a3473d94,0x573d6f440d29673c,0x57f059ed1673d742,0x516989cf2573db82,0x1123473d74444d29,0x3473d7444cd1cf5d,0x47167f059cf5bd14,0x95cf5c495cf5c096,0xd095cf5cc95cf5c8,0x4c59d11674059cf5,0x1e11675c59d4167])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g11 : t6g11.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g12 : BankTree := (br [v27,v43,v99,v170,v276,v372,v463] (br [v27,v43,v99,v164,v306,v463,v535] (lf 38 [0xd114290630ac1b70,0x573d75258fc59ed5,0x82573d772573d762,0xd7e2573d792573d7,0x789cf2573db82573,0x85a5f168a459e316,0x5d11534989fc2598,0x183473d74458d1cf,0x473d7446cd1cf5d1,0xd74480d1cf5d11e3,0x4a0d1cf5d1263473,0xfc1673d742573d6f,0x3d744a8d26273c95,0x44c8d1cf5d12c347,0x9ed1673d492573d4,0xd6a2573d5c257f05,0x73d912573d742573,0x73db82573d9425]) (lf 39 [0x3d32290630ac1b70,0xdc5a62168f85a177,0x4a59cf4ccd295169,0x1494d4d1cf525343,0x73d6f2573d532575,0x60095fc1673d7425,0x1697c5a2a73c95cf,0x7f09669169945a62,0xcf2573d7450cd262,0x4c5a7373d6f34989,0xf630d27373d7434a,0x8d25f73d943497dc,0x7397dcf3497dcf6d,0xa543a5a6425a4c5a,0xf5d1143473d94404,0xd1cf651012990dc,0x74450a74373d7445,0x373d94404a84373d,0x1143473d94404a94,0xcf651012a90dcf5d,0x1])) (br [v27,v43,v99,v224,v367,v396,v583] (lf 38 [0xd1142a8630ac1b70,0x1cf6ece02ad0dcf5,0x5d1143473d94404d,0xad4373d494d4d1cf,0xf5d1143473d94404,0xd1cf651012d90dc,0xcf450b74373d7445,0x385dcf404bd4385d,0xdb8257b574380be4,0x64495ed525013473,0x74440d1cf65095cf,0xc8d1cf5d1143473d,0xdb8380cd4373d494,0x64495cf631013473,0xcf6a895fc65095cf,0x5a7873c95cf6ec95,0x50d1cf5d11034a58,0xf257f1742573d6f4,0x8d1cf5d12834989c,0xcf5d1353473d494c,0x31013810e6273c95,0x23491d6f450d2476,0x21773d3]) (lf 39 [0x316f380630ac1b70,0x76d8964765096476,0xdb83491d8c5d0d24,0xcd247168c05a1773,0x94404e84391de46e,0x10dcf5d1143473d,0xd104050e4773d944,0x2591d44450d21773,0xd21773d2834849cf,0x4849cf2591d444d4,0x2476509647631443,0x73d8c3491d8c524d,0x634d2471591c5a12,0xd24773d913491dcf,0x64968f16849cf650,0x7790964777896477,0xa477f096477b8964,0x2472591e4125a3c5,0x6ecd24773daa3499,0x5a7891dcf3491dcf,0xa58])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g12 : t6g12.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g13 : BankTree := (br [v27,v43,v109,v205,v224,v463,v574] (br [v27,v43,v105,v164,v257,v404,v463] (lf 38 [0x3d32440630ac1b70,0x71685dcf5d0d2177,0x10e4773d744490e4,0x475d096475bd4445,0x3d6f3491d6f524d2,0xc0d2471591c5a127,0xa1273d743491dcf5,0xdde2591dd925a3c5,0x91dee2591de42591,0x904968f1691dfc25,0x4773cd27c91c9647,0x391dcf5d1284398a,0x5354391dcf525324,0x34992472591de452,0x8a4773cd24773d74,0xe1773ce01b866529,0x404d1fc5d0e02910,0x3d74380cd437f149,0xd19d49cf52501347,0x404a44385dcf3806,0xdfc5d114347f194,0x4450d1cf65101335,0x73d7]) (lf 39 [0x5101290690ac1b70,0xa5273d74450d1cf6,0x450d1cf651012906,0x24e02906b5273d74,0xdcf380711b149cf5,0x3473dbb380a44385,0x3d74450d1cf65101,0x91b549cf52535347,0x3808a4385dcf3807,0xf144380a44385dcf,0xa895fc167ed49257,0xc64495fc5d095fc5,0x5fc6e095fc65095f,0x7f1493ecd23e7f09,0x49440d1fc5250134,0xc8d1fc52514347f1,0x149380be437f1494,0x4373d49380cc437f,0x3d492573d44380cd,0x3d5c257f059ed167,0x573d742573d6a257,0x82573d942573d912,0x85dcf2573db])) (br [v27,v43,v113,v164,v276,v372,v508] (lf 38 [0x3ce03346d0ac1b70,0x13473d493ecd23e7,0x73d49440d1cf5250,0x494c8d1cf5251434,0x5a3dcf524e04373d,0x4a3c5a471685dfc2,0xa41b94a177f1cf3,0xfc65101347f1bb38,0x2535347f174450d1,0x1cf6ece03350dfc5,0x5d1143473d94404d,0x6f5273d494d4d1cf,0x3350dfc524e0290,0x380a41c149cf524e,0x3d49380cd437f149,0x603524e029071527,0x95fc5bc95fc54c9,0x3acd2627f095fb5d,0xd1fc5d0fb347f149,0x57ed49257f144404,0x4257f174257f16a2,0x9fc257f1bb257f19,0x262168f]) (lf 39 [0xd114290710ac1b70,0xb437f1744d4d1fc5,0x380cc437f149380a,0xdcf525013473d74,0xf54c95d4524e0335,0x5fc5d095cf5bc95c,0x85a2a73c95cf6009,0x3ecd1cf524eb3498,0x95cf511013473d74,0xa895cf57095fc524,0xf65095cf5d095cf5,0xa1773c95cf6ec95c,0xd74450d262168f85,0x3490dcf5d1353473,0x91493810dcf524e0,0xf5d0d28f810968f7,0xa471685dfc25a3dc,0x50e177f1e434a3c5,0x477f0968f73d4940,0x24e02907252a3c5a,0xd49380cd1cd49fc5,0x73])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g13 : t6g13.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g14 : BankTree := (br [v27,v43,v164,v224,v329,v435,v508] (br [v27,v43,v162,v164,v276,v372,v508] (lf 38 [0x5101290750ac1b70,0x95273d74450d1cf6,0x450d1fc651012907,0x3d94404cd437f174,0x422949cf5d114347,0x645013473db8380a,0x74440d1fc65095cf,0xc8d1fc5d1143473d,0xd94404cd4373d494,0x23549cf5d1143473,0x2501347f174380a4,0x1cf5d0e03350dfc5,0x290905273d49404d,0xf174450d1fc65101,0x9fc6510129093527,0x347f194380a42514,0x25143350dfc52514,0x174380a425d49cf5,0x450d1fc52501347f,0xd0e029098527f174,0xd437f149404d1fc5,0x2909c5273d49404c,0x9d527f059cf52501,0x4450d1cf65101290,0x525012909e5273d7,0xf149380a427d49fc,0x428949fc52514347,0x7f194404a]) (lf 39 [0xd114290a20ac1b70,0x194404b029149fc5,0x2d10dfc5d114347f,0xf174450d1fc65101,0x4347f194380b7437,0x6ece02e10dfc5251,0x14347f194404d1fc,0x37f1494d4d1fc5d1,0x501347f174380bd4,0xfc651012fd0dfc52,0x4c7437f174450d1,0xd94404c84373d494,0x3350dcf5d1143473,0xd1fc65095cf63101,0x47f1742573d6f450,0xd744d4d1cf525323,0x404e043989cf2573,0x91257f18c257f186,0xf1bb257f1aa257f1,0x40d296169e1fc257,0x5fc5bd14347f1744,0x7f1744a0d2627f09,0x744d4d1fc5253234,0x989fc257f1])) (br [v27,v43,v164,v240,v257,v404,v508] (lf 38 [0xcd49380a40ac1b70,0xc5bcd1fc6e095fc6,0x1b6257f194257f18,0x63095fc61974347f,0xfc6a895fc64495fc,0xae257f059cf6b095,0xedbb257f1b8257f1,0xf095fc72c95fc167,0xc6ed8034a585a787,0x191347f1b3618d1f,0x257f1b3650d1fc6e,0x55fc73db334989fc,0xf055fc73db8347f0,0x46ecd1fc6edb9347,0x1fc257f1e5257f1e,0x262168a85a051681,0x50e96169e2627f0d,0x74450d1fc651013a,0x7f1]) (lf 39 [0x51013c0a40ac1b70,0xb437f174450d1fc6,0x5d114347f194404f,0x74347f1744a0d1fc,0x50dfc6ec95fc651,0x194428d1fc651064,0x440d1fc6510e347f,0x95fc51114347f149,0x5095fc5d095fc5a8,0x69885a3e7f095fc6,0xb347f1494a0d2781,0x7f1494c8d1fc6512,0x444d4d1fc6513334,0x95fc167ed49257f1,0x5095fc5d095fc5a8,0x69885a3e7f095fc6,0x4347f14950cd2961,0x4d1fc65095fc6314,0x257f18c257f18652,0xbb257f1aa257f191,0x7f1])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g14 : t6g14.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g15 : BankTree := (br [v27,v43,v164,v276,v372,v384,v508] (br [v27,v43,v164,v257,v404,v508,v610] (lf 38 [0xf149404a40ac1b70,0xc6515c34a585a787,0x1aa257f1945a8d1f,0x6ec95fc65174347f,0xcf257f194618d1fc,0x3dad630d1fc157f1,0x44d1fc157f1cf257,0x3650d1fc157f1cf6,0xdad257f1aa257f1a,0x7f1b2257f1b02573,0x257f1d2257f1bb25,0xe4257f1de257f1d9,0xf1ef257f1ee257f1,0xfc59fe167f5fc257,0x5a0f168205a04167,0x41168f85a311685c,0x91c5a]) (lf 39 [0xf194404a40ac1b70,0x305a78169905a627,0xd29816a585a8f16a,0xecd1fc157f1cf6a8,0xc73cd1fc157f1cf6,0x23e7f0d296169e1f,0x8567815a5a62259e,0x437f1494d50643a5,0xc910437f1494d50a,0x1fc5d149347f1494,0x10dfc157f1cf5d0d,0x74488d1fc5d11c45,0xacd1fc5d128347f1,0x1fc5d12d347f1744,0x5bd44347f1744d4d,0x6f524d1fc5d095fc,0xd15c34989fc257f1,0xc347f1745a8d1fc5,0x73dad5bcd1fc5d16,0x1fc157f1cf25])) (br [v27,v43,v164,v306,v329,v508] (lf 38 [0x174450a40ac1b70,0xc65095fc61495fc6,0x5fc6c095cf6b495f,0x895fc6ec95fc6e49,0x77895fc76495fc74,0xfc79495fc79095fc,0x59fd7f095fc7b895,0x8168145a04167f8,0x168a85a171683c5a,0x9885a47169045a3e,0x45a8c169f05a7816,0x1cf34a585a8f16a3,0x1598a3e7f0d2627f,0xd1fc5d1494a10e62,0xc90dfc157f1cf5d0,0x1fc73d494]) (lf 39 [0xf1494c8a40ac1b60,0x5437f1494d533437,0x7f1e4257f1745253,0x9905a6216811fc25,0x157f1cf5d0d29816,0xfc24989fc73cd1fc,0xf52514334b752989,0x73d494d4cd2e149c,0x49cf52501334bc52,0x75273d49404cd2f5,0x32549cf52501334c,0x4cc5273d49404cd,0xd133549cf525354,0xcf525143473d4938,0x810dcf5253534d0d,0x1fc65095cf631013,0x7f1742573d6f450d,0x744d4d1cf5253234,0x316f34989cf2573d,0x45d0d1cf6d895cf6,0x101437f1bb257f19,0xcf511143473d4944,0x95cf57095fc52495,0x1cf5d095cf5a8])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g15 : t6g15.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g16 : BankTree := (br [v27,v43,v276,v329,v372,v508,v655] (br [v27,v43,v205,v276,v372,v463,v484] (lf 38 [0x5114404cd0ac1b70,0x68f85a1773c95cf6,0xf52528349e05a621,0x5323473d944acd1c,0x3473d944ccd1cf52,0x59cf52495cf51135,0x3d6a2573d5c257f0,0x573d942573d74257,0x69885a3e1685dcf2,0x43473d4950cd2961,0x73d8c524d1cf6314,0x3473d8c247f19425,0xfc157f059ee73d94,0x290dcf525354190d,0x5324410dcf525354,0xcf5d12b4510dcf52,0xd1353473d744b4d1,0x93473d6f510d1cf5,0xc91fc5d095cf5bd4,0x1cf5b]) (lf 39 [0x3d74450cd0ac1b70,0xc8cdfc157f059e47,0xd494d5334373d494,0x3473d494e1354373,0x59e473c95cf5d149,0x91cf5d0926416988,0xc651013814a6273c,0x443a3c5a471685df,0xc5a471685dfc5d11,0x1685dfc6517443a3,0x177f1bb34a3c5a47,0x144054a8f1691c5a,0x685dfc25a3dcf525,0x77f1cf34a3c5a471,0x968f73d494d50e1,0x6514943a3c5a477f,0xcf6510e8f1691dfc,0x1dfc24a3c5a477f1,0xc5d1494514a8f159,0x91df])) (br [v27,v49,v72,v99,v179,v463,v580] (lf 38 [0xf174525140ac1b70,0xa477f1cf5d10e8f7,0x68f1591dfc24a3c5,0xfc650e0290310b18,0x50cd437f149450d1,0xe0290485273d494,0x74450a418d49fc5d,0x4380a40c42d6173d,0x50dfc52514347f19,0xa412149cf5251433,0x9404cd437f149404,0x65101290635273d4,0xd0e0290600b985cf,0xd437f149404d1fc5,0x180306173d49404c,0x80cd437f149380a4,0x44108316173d493,0x94380a44385dcf38,0x350dfc52514347f1,0x6311149cf525143,0xcf3ec8a4391d6838,0x47f168380a44385d,0xe03350dfc5a8fb3,0x5273d6a3ecd1cf5a,0x90d2478e86318048,0x23a73ccd348e9fc2,0x2486343a3d44380d,0x9641774a43490617,0x240778]) (lf 39 [0x3cb318c480c41b70,0x3491d6837cd2447,0x68f169205a475a0e,0x496476a096475a49,0x8685a19778964777,0x493a8d217778e634,0xe8d2475a0f034779,0xb3485dcf2591d443,0x4d2465a896475a0f,0x475a1143491d6840,0x62472591e3a5a0d2,0x34391d6838079439,0x2cca4437f16a3eca,0x59fc5a0e0348f9fc,0xf184257f16925a3c,0x57f1a8257f1a6257,0x1fc524fa347f1dd2,0x7f1aa257f1683ecd,0x68450d1fc5a10134,0xa895fc5a928347f1,0x8e9fc5a0d1fc6])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g16 : t6g16.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g17 : BankTree := (br [v27,v49,v93,v205,v224,v404,v463] (br [v27,v49,v72,v251,v329,v478,v655] (lf 38 [0xf168290480c41b70,0xe3e73ccd2cd0e587,0x3350dcf5a8fb32d0,0xfc1674859cf5a0e0,0xcf5a4968f1691c59,0xd1dd73c95cf6a095,0xf5a0fb3473d493e8,0x5cf6a895fc5a895c,0x73d68404d22573c9,0x6a4a0d1cf5a11434,0x3d683473daa2573d,0x8510e0439605a3a7,0xd28f5a14934a3d6,0x168d1cf2591dad5a,0x1685c5a127f0968f,0x15a3e4725a3c5a47,0xf25a3dde5a8d28f,0x5a3dcf524fa43a3e,0x28f1691dfc2]) (lf 39 [0x79493ec480c41b70,0xf5a8d28f83c968f7,0xa471685dfc25a3dc,0x54a177f1de34a3c5,0xe0348e9cf2906317,0x5c5a1273c9647510,0xecd2177b49630168,0x21773d103485dcf3,0x380794385dcf498d,0xf144380a44385dcf,0x57f16a257f149257,0x4257f191257f1742,0x9fc257f1a9257f19,0x404d1fc524fb348f,0xd1fc52510347f149,0xc52526347f149450,0x50dfc524e02f90df,0xcf52495cf510e033,0xcf57095fc167b459,0x95cf5d095cf5a895,0x1cf644])) (br [v27,v49,v96,v99,v205,v463,v570] (lf 38 [0x50e03345d0c41b70,0x773c95cf6a495cf6,0x1cf524fb348f85a1,0x525103473d49404d,0x263473d49450d1cf,0xf73d493810dcf525,0xf1691c5a177f0968,0xc5e5285dfc73cd28,0xe02910e1773ce018,0xf524e03350dfc524,0x7f149380a417d49c,0x605273d49380cd43,0x69645a3e73ca318c,0xb25738e0290d2881,0x9cf257392825738f,0xa3d168f05a3b168e,0xf169605a4b169005,0xa7f09687169cc5a5,0x23f8f896478e8963]) (lf 39 [0x3ccd18c600c41b70,0x3491d4437cd23a7,0xd4625a3c5a47510e,0x91d482591d472591,0x2591d50259194925,0x6f2591d682591d55,0x1da82591d8c2591d,0x6849cf2591dcc259,0x85a19168545a131,0x491e3a2585dd3259,0xd493a8d21773ce73,0x73c9647510f03473,0x492591d443ecd212,0xd21616849cf25919,0x4849cf2591d44404,0x21273c9647511143,0x919492591d444a0d,0x478e94434849cf25,0x91e3a524d2])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g17 : t6g17.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g18 : BankTree := (br [v27,v49,v96,v164,v257,v324,v508] (br [v27,v49,v96,v164,v224,v360,v508] (lf 38 [0x49cf18c600c41b70,0x78e892478e8963a8,0x6a4391e418f8d24,0xcf290794385dcf38,0x3c9647510e0348e9,0x24385dcf3ecd2127,0x73ccd348f9fc290a,0xd1fc524e028d0e3e,0xc52528347f1493ec,0x4d23e73cc82910df,0xfc524df348e9cf33,0x968f167f144380d1,0x1c95fc51895fc514,0xb52495fc52095fc5,0x680c5a00167f059f,0x57f14a25a2c5a071,0xf257f14e257f14d2,0x151257f150257f14,0x7f153257f152257f,0x7f15925]) (lf 39 [0xa0e0290600c41b70,0xc5b495fc5b095fc5,0x5fc61495fc5bc95f,0x495fc63095fc6189,0x66495fc65c95fc64,0xfc6a895fc6a095fc,0x95fc72c95fc6ec95,0xf095fc73495fc730,0x885a59168e85a117,0x24e134a205a78169,0x4347f14938cd1fc5,0x7f149394d1fc524e,0x4939cd1fc524e634,0xb0d1fc524eb347f1,0x23e7f0f0347f1493,0x7f16a257f1443ecd,0x257f194257f17425,0x59168f9fc257f1aa,0x7f1493f4d2])) (br [v27,v49,v96,v169,v224,v329,v508] (lf 38 [0x1101290600c41b70,0xc5d095fc5a895fc5,0x5fc6a895fc65095f,0x50e349885a3e7f09,0x347f149440d1fc52,0x95fc5a895fc51114,0xa895fc65095fc5d0,0x49e05a3e7f095fc6,0x1444a0d1fc525173,0x7f16a257f149257f,0x257f194257f17425,0x88168f9fc257f1aa,0x2535348f9fc4acd2,0x4347f14950cd1fc5,0x8e9fc524d23a7f14,0xfc73cd23a73dad34,0x63e258e9fc248e9,0xc524e02950e8c169,0xd0dfc524e02990df,0x1fc524e029]) (lf 39 [0x24e02a4600c41b70,0xdfc524e02a90dfc5,0x2b50dfc524e02ad0,0x24e02d90dfc524e0,0xdfc524e02f90dfc5,0x32d0dfc524e03010,0x3d493ecd1cf524e0,0x3310dcf52528347,0x524df3350dcf524e,0xfc1673d44380d1cf,0xcf514968f1691c59,0x95cf51c95cf51895,0x4059cf52495cf520,0x59d41674c59d1167,0xf0167b459e11675c,0x4b2573d4a258fc59,0x3d4d2573d4c2573d,0x573d4f2573d4e257,0x22573d512573d502,0x73d5])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g18 : t6g18.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g19 : BankTree := (br [v27,v49,v96,v205,v276,v404,v463] (br [v27,v49,v96,v205,v224,v508,v574] (lf 38 [0x4ce0334600c41b70,0xf56495cf55495cf5,0x5fc5a895cf5a095c,0xc95cf5b495cf5ac9,0x60095fc5d095cf5b,0xcf63095cf61495cf,0x95fc65095cf64495,0xa095cf68c95cf66c,0x57f059cf6a895cf6,0xb2573dbb2573dab2,0xdcd2573dcc2573dc,0x45a1216845cf2573,0xa31168a85a251688,0xf169105a3a168cc5,0x69e05a62169645a4,0x2881]) (lf 39 [0xf0e0334600c41b70,0x33473d49384d23e7,0x73d49390d1cf524e,0x49398d1cf524e534,0xacd1cf524e73473d,0x1cf524ec3473d493,0xcd23e1685dcf3c0d,0x257f1492573d443e,0x742573d6a2573d5c,0x3daa2573d942573d,0x645a3e1685dcf257,0x4404d1cf524fd349,0xd5c257f1492573d4,0x73d742573d6a2573,0x2573daa2573d9425,0x349885a3e1685dcf,0x3d49440d1cf5250e,0xc52495cf51114347,0x5cf5a895cf57095f,0x1cf5d09])) (br [v27,v49,v96,v224,v324,v508,v530] (lf 38 [0x5114334600c41b70,0x773c95cf6a895cf6,0x9464d278168f85a1,0x495cf511283473d4,0x73d5c257f059cf52,0x2573d742573d6a25,0xcf2573daa2573d94,0x2b34a205a3e1685d,0x473d494d4d23e73d,0x9cf510d1cf525433,0x73c923a73d49348e,0xe033d0e418f8963a,0xf524e03410dcf524,0x90dcf524e03490dc,0xe03610dcf524e035,0xf73d4937d0e1773c,0x43a3c5a477f0968,0x5252e347f1493a0e,0xad25a3d49510d1cf,0x28f168d1cf2591d]) (lf 39 [0xf144380600c41b70,0x1c968f1691c5a127,0xf73d4534a3c568f9,0x934a3c5a477f0968,0xc5a3473c96476b54,0xa3dde25a3dd925a3,0x25a3dee25a3de425,0x8f16849fc25a3df5,0x968f810968f7f496,0x3e0f25a3c5a47820,0x5a3e4125a3e1025a,0x68f73d5c34a3e8c2,0xa3dcf5a8d2477f09,0x5d0d28f1691dfc25,0x8f1691dfc25a3dcf,0x1dfc25a3dcf650d2,0x5a3dcf6a8d28f169,0x91dfc2])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g19 : t6g19.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g20 : BankTree := (br [v27,v49,v99,v205,v224,v424,v463] (br [v27,v49,v99,v164,v224,v424,v583] (lf 38 [0xf1aa380600c41b70,0xf34849cf6b4d28f7,0xc963484896127f1c,0x778d28f8f8968f85,0x5a478f9fc3485dfc,0x391dfc524f043a3c,0xdfc25a3dcf524fb4,0x1cf34a3c5a471685,0x8f73d494050e177f,0x1443a3c5a477f096,0x691dfc25a3dcf525,0x68f73d494a10e8f1,0x46252a3c5a477f09,0xe02910e1773ce022,0x273d6a3ecd1cf5a0,0x50e475a0e01c4635,0xfb28d0e1773ce022,0x573d6a4a0d1cf6a8,0x1cf2cca44373daa2,0x380d23e73cc5349e,0xcf6a095fc1673da6,0x7f059]) (lf 39 [0xa0e0290630c41b70,0x83c0d1f473c96476,0xcd1cf650fa3473da,0x2573da92573da83e,0xa8404d1fc1673daa,0x50d1cf5a1103473d,0x591c59fc1673d684,0xf2573da82573d692,0x495cf5a92634775c,0x3473d4949cd1cf6a,0x59cf5a895cf5a128,0x3daa2573da8257f0,0xcc5a2573c95fc167,0xf5a0d1cf5a135348,0x9cf6a0d287169cdc,0xe87169cc5a58168e,0x450d1cf650e92cd0,0x4d94380b44385dcf,0xf4a0d1cf650e7347,0x85dc])) (br [v27,v49,v137,v164,v224,v329,v507] (lf 38 [0xa0e0334630c41b70,0x43473daa3ecd1cf6,0x73d6a4a0d1cf5a11,0x68450e04373daa25,0x24d2476a1443491d,0x647631683491da85,0xd2476a096476509,0x1273da83491da863,0xde6a8d2471591c5a,0x50fa4391df52591d,0xdde650fb4391dcf6,0x91c5a1773daa3491,0x493491d685111443,0x6849cf5a0d2475a1,0x77796a3491c56471,0x10e4773d4949d0e4,0x477d49647779494a,0x3daa3491dcf5a8d2,0x168380a41c54a477,0x3350dfc5a8fb347f,0x3d6a3ecd1cf5a0e0,0x1cf6a0e029079527,0x73daa4a0d]) (lf 39 [0x24e0290890c41b70,0x473daf257f059fb5,0x4e03310dcf5252a3,0xcf524e03350dcf52,0x47f1aa380a422949,0x1fc65095cf644fb3,0x5a9143473d6a440d,0xcd437f1494a0d1fc,0xf650fb3473daa380,0x5283473d6a450d1c,0x49380a422d49cf52,0x273d49380cd437f1,0xd1fc6a8e02908c5,0xaa380cd437f1494a,0x4949cf525283473d,0x514347f194380a42,0xcf525143350dfc52,0x47f149380a426949,0xa426d49fc525143,0x49380cd437f14938,0xc650e02cca45273d,0xcb4437f149450d1f,0xfc52528347f1943e,0x190dfc524e03150d,0xe03350dfc525283,0x3473d68450d1cf6a,0x1cf6a895cf5a928])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g20 : t6g20.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g21 : BankTree := (br [v27,v49,v205,v296,v329,v463,v478] (br [v27,v49,v164,v276,v362,v478,v508] (lf 38 [0xa8fb380a40c41b70,0x8347f168450d1fc6,0xd1fc6a895fc5a92,0xfc69949347f1a851,0xf18c5a0d1fc6a095,0x47f1a8257f194257,0x1a8630d1fc699863,0x698d1fc69994347f,0xad6a0d1fc157f1cf,0xd1fc157f1cf2573d,0x57f1f5257f1de6a8,0x43ed0e101683dfc2,0x7f16a4a0d1fc5a91,0x945a8d1fc6a94934,0xa994347f1aa257f1,0xf7f095fc77895fc6,0xdfc157f1cf6a8d20,0x510d1fc5a9284510,0xd1fc5a149347f168,0x57f1cf2573dad5a0,0x1fc1]) (lf 39 [0x796a450a40c41b70,0x94a10e0f7f095fc7,0x895fc6a895fc5a94,0x7f095fc7d495fc77,0xfc73d6a348405a0f,0x55fc73daa347f055,0xf52514334b3527f0,0x73d494a0cd2d149c,0xd1cf524e0334c452,0x334c55273d49450,0x4a0cd31949cf524e,0x2528374cd5273d49,0xdcf525283790dcf5,0x4a0d1cf5a1143810,0x443473daa2573d6a,0x473da8524d1cf6a1,0x1cf6a095cf631683,0x73da82473da8630d,0x143ed0df573daa34,0x373d6a4a0d1cf5a9,0x1443473d6a4a1144,0x2473d68524d1cf5a,0xdde73d6a3473d68,0xf6a895cf5a9494a1,0x1c])) (br [v27,v67,v96,v205,v257,v329,v463] (lf 38 [0x3d494a0cd0c41b70,0x473d6a247d459de7,0xa4180336173daa2,0x49380cd437f14938,0x9380a4180346173d,0x380a418037617f14,0x3d49380cd437f149,0xdde3806312039617,0xfc524e0290605285,0xe985cf524e03350d,0x10e1773ce018c600,0xe03350dfc524e029,0x4380b418d49cf524,0x380a41803c6173d9,0x3d49380cd437f149,0x174380a41803f617,0x3350dfc52501347f,0x3d49404d1cf5d0e0,0xd74380a411042617,0x12149cf525013473,0x80a44385dcf3806e,0xdfc52501347f1743,0x404d1cf5d0e03350,0x5101290635273d49,0x36173d74450d1cf6,0x4380d49380a41204,0x80cd437f149380ab,0xd49380d243751493,0xfc5d0e0290605273,0x80cd437f149404d1,0x73d743]) (lf 39 [0x25013346010c1b70,0x194380a418d49cf5,0x2ad0dd4525143475,0x3d49450d1cf650e0,0x1cf650e02906c527,0x174446173d49450d,0x2501347f174380a4,0x9cf525013350dfc5,0x5273d68404a418d4,0x4d1cf5d0fb2908a,0xa4174486173d6a4,0xfc52501347f17438,0x8149cf525013350d,0xa44391d6f380631,0xfc5d0fb347f16f38,0xf174257f16a404d1,0x13473d6f380cd437,0xd49cf5d095cf5a90,0xe034989cf2cca418,0x98d1de5e095de5dc,0x1cf5d0fa34779743,0x779512577950404d,0x91c59fc1673d6825,0x34775cf2573d6925,0x7dcf5a0d1de52504,0x77974380aa439])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g21 : t6g21.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g22 : BankTree := (br [v27,v93,v99,v164,v294,v372,v463] (br [v27,v72,v164,v257,v329,v360,v508] (lf 38 [0x25012a8631201b70,0x1cf5d0e92cd0dde5,0x404b44385dcf404d,0xdcf525053474d49,0x13810dcf5a101335,0x91d6f5a0d2475a10,0xcf5d0fa4391d7425,0x391dde5d0fb4391d,0x1493491d68511014,0x16849cf5a0d2475a,0x477796a3491c5647,0x47f1743eca42294a,0xfb3350dfc5a9013,0x5273d6a404d1cf5d,0x4d1fc5d0e029092,0xd49404cd437f1494,0xfc52501290965273,0x47f174380b329149,0xfb2d10dfc525013,0xcf5a1013350dfc5d,0xa0d1fc5a1013810d,0x4347f174257f16f5,0x5a9013ed0dfc6117,0x74347f1745a8d1fc,0x50e0f7f095fc779,0x1fc5a1444]) (lf 39 [0xa149404a41201b70,0xf2573dad5a0d1fc5,0x1de5a8d1fc157f1c,0x334b35283dfc257f,0x4cd2ed49cf52501,0x101380cd5273d494,0x4373d6f5a0d1cf5a,0x11014373d6a404fb,0x1cf5a1493473d685,0x779cf5a8d1cf5a09,0x5dcf3806d18c5d61,0x42573d6f380a4438,0x8257f059ed1673d7,0xf034989cf2573db,0x3473d743ecd1cf5d,0x59cf52495cf51101,0x95cf57095fc167b4,0x4495cf5d095cf5a8,0xf6a495cf65095cf6,0x2168f85a1773c95c,0x1143473d74440d26,0x1cf5d])) (br [v27,v96,v99,v164,v256,v329,v463] (lf 38 [0xd126290631741b70,0xe4373d494c8d1cf5,0x525013473d74380b,0xd1cf5d0e03350dcf,0xf404e04373d49404,0xc5a1773d743485dc,0x5291dcf525014391,0x350dfc524e02906d,0x4cd29149cf524e03,0x49404e04373d4940,0xd0d1fc5d149347f1,0x94050dfc157f1cf5,0xcd527f055fc73d4,0x49404cdcf5250138,0x4380a418c5e6173d,0x404a418c5f6173d7,0xeca318c606173d49,0x9cf2dca44373d743,0x7f059cf5bce0348f,0x5c895cf5c0964716,0xcf5dc95d45d095cf,0x3d743acd1e273c95,0xf3ecd1cf5bcf0347,0xfc347f1742573d6,0x1cf5d]) (lf 39 [0x2500290631801b70,0x32575149404d1cf5,0x16a2573d682573d5,0x73d6f2573d6b257f,0x2573d80257f17425,0x2a16895cf2573d85,0xd10e3473d74428d2,0x83473d6f450d1cf5,0x8e9cf5bcd1cf5bd2,0xcf5d0e02ad0e5f16,0x4b44373d49404d1,0xd6f380cd4385dcf4,0x404d1cf5d0fb3473,0xe04373d742573d6a,0x75bd493491d6f510,0x64716849cf5bcd24,0xd24773d703491c5,0x4391de42591dde5d,0xe471685dcf5d0fb,0x94050e4773d49401,0x8d24779096477794,0x91dcf5a])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g22 : t6g22.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g23 : BankTree := (br [v27,v99,v138,v164,v296,v372,v463] (br [v27,v96,v164,v224,v372,v508,v527] (lf 38 [0x3d74404631801b70,0xd74380a41b14a477,0x1b549cf525013473,0x80cd437f149380a4,0xe02906e5273d493,0x437f149404d1fc5d,0x25013473d74380cd,0x149380a41c949cf5,0xcf524e033473527f,0x473d6f380a41e549,0xa422949cf5d1013,0xfc52501347f17438,0x4d1cf5d0e03350d,0x4e0290945273d494,0xcf524e03350dfc52,0x47f174380b429149,0x4e02dd0dfc525013,0xfc5d0e02e10dfc52,0x80cd437f149404d1,0x5cf5a9013473d6f3,0x5d0fb3810dcf5d09,0x74257f16a404d1fc,0x24d1fc5bd44347f1,0x5cf6b56f347f16f5,0x974347f055fc73c9,0x7f095fc79095fc77,0x204]) (lf 39 [0xf174380a41801b70,0x1fc5d1493ed0e0f7,0x50dfc157f1cf5d0d,0xfc5d095fc5a94940,0x95fc79095fc77895,0x3d6a3483c5a047f0,0xc73d74347f055fc7,0x501334b4527f055f,0x49380cd2dd49cf52,0xf52501334b85273d,0x73d49404d333549c,0xe04373d49404dd43,0x473d742573d6a404,0xd6f524d1cf5bd443,0x73d743473d6f2473,0x95cf5a9494050de4,0x9059de73c95cf5d0,0x173d742473d6a247,0x73d74380a4224626,0x6d18d85cf5250134,0xa3ecd1cf5a0e0290,0x5a101290715273d6,0x3d74380a422549cf,0x422949cf52501347,0x73daa404a])) (br [v29,v43,v49,v205,v276,v329,v463] (lf 38 [0xd1282908a18c1b70,0x149380a423549cf5,0x5273d49380ab4375,0x50d1cf6510129092,0x1012cca45273d744,0x4373d74450d1cf65,0xbce04373d744a0b4,0xdaa5d0fb4373da85,0x3473d68451014373,0x3d684d4d1cf5a928,0xf65095cf63168347,0x9cf6a8d1cf6a095c,0x2573d6f5a1144377,0x79cf5d1284373d74,0xd49380a42346c617,0x49380a42246d6173,0xf5a8e02908a5273d,0x46e6173d493ecd1c,0x8b5273d49380a422,0xb071c1cf524e0290,0x347f194380a40c42,0x25143350dfc52514,0x174380a412149cf5,0x3350dfc52501347f,0x4a418d49cf52501,0x5cf5d1143473d944,0xfc524e0290600c58,0x75c1cf524e03350d,0x7f194380a40c42b0,0x1fc5251434]) (lf 39 [0x2514334310ac1d70,0x174380a412149cf5,0x3350dfc52501347f,0x4a418d49cf52501,0x5cf5d1143473d944,0xfc524e0290600c58,0x79c1cf524e03350d,0x7f194380a40c42b0,0x143350dfc5251434,0x4380a412149cf525,0x50dfc52501347f17,0xa418d49cf5250133,0xf5d1143473d94404,0x524e0290600c585c,0xc1cf524e03350dfc,0x194380a40c42b07d,0x3350dfc52514347f,0x80a412149cf52514,0xdfc52501347f1743,0x18d49cf525013350,0xd1143473d94404a4,0xa40c42b081c1cf5,0xfc52514347f19438,0x2149cf525143350d,0x501347f174380a41,0xcf525013350dfc52,0x473d94404a418d49,0x600c585cf5d1143,0xe03350dfc524e029,0x40c42b085c1cf524,0x52514347f194380a,0x1cf525143350dfc])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g23 : t6g23.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g24 : BankTree := (br [v41,v43,v99,v164,v224,v443,v463] (br [v38,v49,v72,v99,v224,v478,v535] (lf 38 [0xd0e0290480ac2170,0xd437f149404d1fc5,0x290635273d49404c,0x3d74450d1cf65101,0x149380a418031617,0x7073d49380cd437f,0xf65101290630ac22,0x380a40c42b08dc1c,0xdfc52514347f194,0x412149cf52514335,0x52501347f174380a,0x49cf525013350dfc,0x43473d94404a418d,0x18c2b091c1cf5d11,0xac257073d74450a4,0xd1fc650e0290310,0x49450cd437f14945,0xc5d0e0290485273d,0x4cd437f149404d1f,0x1290635273d4940,0x173d74450d1cf651,0x85dde38063120316,0xdfc524e02906052,0x312185cf524e0335,0x404d1de5d0e02906,0x90310ac267077949,0x149450d1fc650e02,0x5273d49450cd437f,0x4d1fc5d0e029048,0xd49404cd437f1494,0xcf65101290635273,0x73d74450d1]) (lf 39 [0x78e018c480c42670,0x149380a41814a177,0x6173d49380cd437f,0x477974380a418c48,0x42b09dc1de525013,0x14347f194380a40c,0xf525143350dfc525,0x7f174380a412149c,0x13350dfc5250134,0x4404a418d49cf525,0x585cf5d1143473d9,0xe1773ce018c600c,0x3350dfc524e0291,0x380b418d49cf524e,0x4b418c486173d94,0x310ac287073d494,0x49450d1fc650e029,0x273d49450cd437f1,0x4d1fc5d0e0290485,0x49404cd437f14940,0xf65101290635273d,0x316173d74450d1c,0xa44385dcf3806318,0x9380cd437f149380,0x650e02d0635273d4,0x25012d06312185cf,0xa40c42b0a5c1cf5,0xfc52514347f19438,0x2149cf525143350d,0x501347f174380a41,0xcf525013350dfc52,0x273d49380a418949,0x21773ce01c4635])) (br [v42,v49,v96,v205,v224,v329,v463] (lf 38 [0xece0290630ac2970,0x43473d94404d1cf6,0x73d494d4d1cf5d11,0xdfc524e02907152,0x80c585cf524e0335,0x2910e1773cfb18c4,0x24fb3350dfc524fb,0x149380a418149cf5,0x5273d49380cd437f,0xa0d1cf650fb29063,0xa4120436173d494,0x49380cd437f14938,0xf650e0290635273d,0xc486173d49450d1c,0xe3473d743eca418,0x2906318185cf525,0x73d49404d1cf5d0e,0x3d493eca41c46361,0x1cf524e02908d527,0x94380a40c42b0a9c,0x350dfc52514347f1,0xa412149cf525143,0xfc52501347f17438,0x8949cf525013350d,0x4635273d49380a41,0xe02910e1773ce01c,0x473d94404d1cf6ec,0xd494d4d1cf5d1143,0xfc524e0290715273,0xc585cf524e03350d,0x1fc524e0290600]) (lf 39 [0x24e0334600c42a70,0x4e02904810d85cf5,0xcf524e03350dfc52,0x473d94380a418d49,0x6318185cf525143,0x49404d1cf5d0e029,0x9380a4234636173d,0x334310b82b7073d4,0x4cd12149cf57114,0xcd0c42f6173d5c4,0xe01103f5273d5c45,0xc650e02910e1773c,0xcd437f149450d1f,0xe0290445273d4945,0x473d743c0d1cf600,0xd49428d1cf571013,0x1773ce0218485273,0x4d1cf600e03350e,0x10a290635273d5c4,0x6173d80450d1cf65,0x473d5c380a411030,0x7912149cf524f03,0x5c380cd4385dcf38,0xf650f0290635273d,0xc316173d5c450d1c,0xa44385dcf380440e,0xc52514347f194380,0x149cf525143350df,0x14347f194380a40f,0xf525143350dfc525,0x91e3a18c480fd49c,0x23a7f0a434])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g24 : t6g24.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g25 : BankTree := (br [v43,v49,v68,v205,v224,v384,v463] (br [v43,v49,v63,v205,v296,v329,v463] (lf 38 [0x3ccd1203f0c42b70,0x243a3d44380d23a7,0x290634385dcf3806,0xd247630e0349cdcf,0x7511143485dcf440,0x8e02910e1273c964,0x64495fc63095fc61,0xfc6ec95fc6a895fc,0xf1943ecd2787f095,0x9440d1fc65101347,0x895fc51114347f14,0x65095fc5d095fc5a,0x349e05a3e7f095fc,0xf1494d4d1fc52528,0x42573d8c380cd437,0xd1cf52510347f19,0x257f1492573d4445,0x742573d6a2573d5c,0x3d942573d802573d,0xe05a3e1685dcf257,0x9]) (lf 39 [0x25283343f0c42b70,0x4373d494d4d1cf5,0xc5a471685dfc650e,0x25a3dcf5251443a3,0xcd10d4a8f1691dfc,0x418c445273d5c450,0x91d55380d24b73ca,0x3485dd72587dcf25,0x1d443c0d21773cec,0xf3807543849cf259,0x8e9cf290794385dc,0x1273c9647510e034,0x177b496301685c5a,0x3d103485dcf3ecd2,0x607524e02910e177,0xd1e157095fc5649,0xe1524f0347f1493b,0x24e02b50e3e7f095,0x1cf570e02d90dfc5,0x380cd4373d493c0d,0x592573d552575d49,0x1ed1673d5c2573d])) (br [v43,v49,v72,v99,v164,v463,v593] (lf 38 [0xe0334440c42b70,0x173c95cf68895cf6,0x1cf524ec3493c5a2,0xcd23e1685dcf3c0d,0xcf571013473d5c3e,0x71143473d5c440d1,0xdcf524e03590dcf5,0x3810e1773ce03610,0x5a47820968f76549,0xf0968f73d5c34a3c,0x7821cf3491c5a177,0x4f04385dfc764d21,0xe01e4455291dfc52,0xf570e03350e1773c,0x85dcf3807911949c,0x475273d5c380cd43,0x3350e1773ce01e4,0x1e46312149cf570e,0xd25373ca23491e3a,0xe3c0a43493dcf28c,0xa4973c965273095c,0x169345a4c1692c5,0x25]) (lf 39 [0x3ca418c480c42b70,0x58e9d72599c5a517,0xd3492e472593e3f2,0x91e3a2c0d23a73ca,0x55510df348fe3e25,0xd22173c964755496,0x591d542595144380,0x82591d572591d552,0xd60259195c2591d5,0x91d7d2591d612591,0x8805a1f16875cf25,0x496241688c5a2216,0x85c5a1275c964775,0x7649617760961f16,0x17770961776c9642,0xd24b91c963f88496,0xf570ea348fd5c3a4,0x91d443b0d1c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g25 : t6g25.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g26 : BankTree := (br [v43,v49,v72,v121,v164,v463,v587] (br [v43,v49,v72,v99,v329,v583,v587] (lf 38 [0x3cec18c480c42b70,0x5c961f1685c5a127,0xe3485dcf3b4d2177,0x91d443c0d247510e,0x2591d472591d4625,0x5025919492591d48,0x1d682591d552591d,0x591d8c2591d6f259,0x316849cf2591dcc2,0x59085a19168505a1,0x72591e3a258fe172,0x4d21773cf33492e4,0x3f524f73485dcf3d,0x54fb3485dcf3e0d2,0xf73c964657096475,0xd55404d21775c961,0x73c96475110a3491,0x443491d55450d212,0x24b91d]) (lf 39 [0x1d4918c480c42b70,0x72591e3a554d24b9,0xcd2478e95c3492e4,0x3492e472592e1273,0xd2478f496478e9d9,0xf8d2551692e478e8,0x24f91e413494a478,0x50e5293c964b91c9,0x44380d23a73ca41d,0x5a1716849cf2591d,0x3cec3485dd72587c,0x64385dcf3ecd2177,0x73cfb3485dcf3807,0xe1773ce01dd0e17,0x1e50e1773ce01e1,0x911cf288d24185c9,0x349645a3e73ca334,0x95ce3ec95ce380a4,0x3c96417349641730,0xf45a3c168ec5a3a7,0x240168])) (br [v43,v49,v72,v121,v224,v463,v579] (lf 38 [0x3ca41e4480c42b70,0xcc5a5f169605a4b7,0x58e9fc258e9d2259,0xd348fe3e2591e3a2,0x91d4437cd23a73cc,0x47510e03485dcf25,0x47518968f169205a,0x9647520964751c96,0x5496475409646524,0x75bc96475a096475,0x6477309647630964,0xa141684c5a1273c9,0x81685c5a16168545,0x686c5a1a168645a1,0x85a30168a05a1f1,0x9]) (lf 39 [0x3ce01e4480c42b70,0x774c961774496437,0x61775c9617750961,0xc96177b496177849,0x384d2478e8963f85,0xd21773ce23485dcf,0x773ce73485dcf398,0x4e934905493a0d21,0x3473d493a8d23f52,0x5dcf3b0d21773ceb,0x273c9647510f0348,0x9492591d443ecd21,0x4d21616849cf2591,0x47511013485dcf3f,0x5dcf440d21273c96,0x273c964751114348,0x9493491e3a510d21,0x258ea1273cd2478e,0x3a2491e3a258ea17,0xe90e479063e3491e,0xce01f10e1773ce01,0x21773])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g26 : t6g26.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g27 : BankTree := (br [v43,v49,v72,v164,v508,v520,v570] (br [v43,v49,v72,v164,v236,v345,v508] (lf 38 [0x3ce01f4480c42b70,0xe1773ce01f90e177,0x2050e1773ce01fd0,0x3ce02110e1773ce0,0xe1773ce02810e177,0x334d23e7f0b02890,0xe3e73cd83493dcf,0xc2c0d23e7f0ac291,0x4d24f73cc8348e9f,0x3e73cd43492dcf33,0x10e0348e9cf360d2,0x68285a0752496075,0xc56495fc550960b1,0xc257f15b2581c59f,0x162257f160257ed5,0x7f166257f164257f,0x2581d742581d6a25,0xcc2581d94257f17e,0xfa0725939fc25821,0xc52495fc510ec348,0x81c59f]) (lf 39 [0x64ec290480c42b70,0xc5d095fc5a895fc5,0xa3e7f095fc65095f,0x895fc524ef349385,0x257ed493c0d1fc5a,0xfc257f1cd257f1cc,0x78169885a59168e9,0x24f5347f1493ccd2,0xb347f1493e0d1fc5,0xc95fc5649607524f,0x2581d49404d1fc56,0xd1fc52508347f159,0x50d262168f9fc428,0xa347f1592581d494,0x8e9fc554d23e7f13,0xcf6b4d23a7f15c34,0x2c5a3a73dbe3492d,0xa820964b7f1cf349,0xa3a7f1d9348f45a3,0x8f45])) (br [v43,v49,v72,v205,v224,v324,v471] (lf 38 [0x21fc290480c42b70,0x592e3a258f45a3a8,0xf90496991694a3e2,0x50e3e73ccd2b10e4,0xfc52495fc510e02b,0x6a257f1592581c59,0xf194257f174257f1,0xc524ec348f9fc257,0x501347f1493ecd1f,0x437f149450d1fc52,0x80af437f149380ae,0x437f16a257f1493,0x73ccd348f9cf320b,0xe0347f14937cd23a,0xf0968b524968f510,0xdfc524e02c50e117,0x3210dfc524e02c90,0x5dcf3c0d22173ce0,0xb3473d5c380cb438,0x570e03310dcf570f,0xcd4373d493c0d1cf,0xf570df348e9cf360,0x1c]) (lf 39 [0x10e0334480c42b70,0x676059d752495d75,0x5096071677059db1,0x591c59cf55495cf5,0x82573d572573d562,0x9d71673d592573d5,0xd5b2573d5a257f05,0xc59d01673d5c2573,0x9e11675c59d41674,0x5cf574963f167b45,0x95cf57c95cf5789,0x58895cf58495cf58,0xcf59095cf58c95cf,0x95cf59895cf59495,0xd095d75a895cf59c,0x1cf5ec95d75])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g27 : t6g27.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g28 : BankTree := (br [v43,v49,v72,v205,v272,v348,v463] (br [v43,v49,v72,v205,v236,v463,v590] (lf 38 [0xf4e0334480c42b70,0xf60095cf5f895cf5,0x5cf68895d765095c,0x859d573c95d97309,0xa1f168785a1c1675,0xe1692c5a2c168845,0x59a45a531693c5a4,0xc384d23e1685dd72,0xd1cf570e33473d5,0xcf570e53473d5c39,0x70e73473d5c398d1,0xc3473d5c3acd1cf5,0xc59cf52495cf510e,0x95cf56495fc1675,0x5d095cf5a895cf57,0x1773c95cf65095cf,0x8f85a]) (lf 39 [0x3cec334480c42b70,0xa2573d493bcd24e7,0x49647510f03473d6,0x8485a1173c963f52,0x85a31168a85a2516,0xa62169645a44168e,0x4f3348f9fc259e05,0x3473d493d4d1cf52,0x5d493ecd1cf524f8,0x573d592573d55257,0xf2573d802573d5b2,0xd5c3f4d24f16885c,0x55495d7525013473,0xcf60095cf56495cf,0x691693c5a2173c95,0x3d0a3473d49420d2,0x38d262168f85a177,0x73d5c4])) (br [v43,v49,v72,v215,v224,v329,v463] (lf 38 [0x7110334480c42b70,0x52575d49450d1cf5,0xd802573d592573d5,0xd24f16885cf2573,0xcf571353473d5c4a,0x3d55348f9cf4e8d1,0xf348e9cf570d23a7,0xe3a258f45a3a765c,0x93e412594a3e2592,0xd04373d5c380cf43,0xc380d24373d5c380,0x85dcf380d44373d5,0x492573d44380d643,0x7167f059d71673d,0x95cf57095cf56496,0x5095cf5d095cf5a8,0x687c5a1773c95cf6,0xb3473d493b0d23e1,0x73d49404d1cf524f,0x1cf5251434]) (lf 39 [0x24e035c480c42b70,0xf3610dcf5a895cf5,0x91d44380d1cf524d,0x73c963f524968f16,0x8945a17168485a11,0x73cfb348c45a2a16,0x143485dcf404d217,0xf524e03650e1773d,0xd0dcf524e03690dc,0x8f764969b73d4937,0x825a6c5a557f096,0x3dcf570d28f1691e,0x43c0e04391dfc25a,0xd1cf5712e34a3d4,0x25a3d5c25a3d5551,0x825a3dd92591dbe,0x969b91c968f1691e,0x14d29ba3c968f954,0xf1691e0825a3dd95,0x28])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g28 : t6g28.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g29 : BankTree := (br [v43,v49,v72,v224,v473,v574,v655] (br [v43,v49,v72,v224,v348,v429,v583] (lf 38 [0x6548380480c42b70,0x4a3c5a47820968f7,0x6476f8968f555493,0x85a8f75c969a73c9,0xa3de625a3dd925a6,0xa685a541687dfc25,0x9505a471685e0725,0x91e0825a685a8f16,0x948968f830968f16,0xad554d299a3c968f,0xd1cf2591dbe2591d,0x5c5a127f0968f168,0x58d28f91c9647168,0x93491dfc25a3dcf5,0xc5a177f0968f73d5,0xa3c5a471687]) (lf 39 [0xb55c380480c42b70,0x5a3c5a3473c96476,0xe25a3de425a3dde2,0x64816849fc25a3de,0x8d28f90496478209,0x1691e0825a3dd95a,0x825a3dd95d0d28f,0x3dcf600d28f1691e,0x50d2471685dfc25a,0xf1691e0825a3dd96,0x21716849cf6f8d28,0x85e072587dfc73cd,0x85c5a151684a0825,0x25a6e17258de1225,0x4f25a3e21258d21e,0x1c96177f1d734a3e,0x516849fc764d2178,0x28f85c961])) (br [v43,v49,v72,v251,v329,v473,v655] (lf 38 [0xf9d9380480c42b70,0xe3485dfc768d28f8,0x85e08790d217821d,0x87b8d2177f1e634,0x485a4f85dfc3485e,0x78fa083493e47259,0x1493c0e843a3c5a4,0x25a3dcf524ec437f,0x34a3c5a471685dfc,0xf1493b90e177f1cf,0x6476b5443c10e477,0x4d28f91c96477f09,0x476b5493491dfc51,0xd28f904964782096,0x77f16a3491dfc570,0x1943491dfc5d0d24,0x34849cf6b4d2477f,0x963484896127f1cf,0xf0d28f8f8968f85c,0xf1691e3e25906177,0x24f91c968]) (lf 39 [0x65493ec480c42b70,0x4a3c5a47820968f7,0xa177f0968f73d5c3,0x4d217821cf3491c5,0xd9525014385dfc76,0xd28f1691e0825a3d,0x391dfc25a3dcf570,0x5144391dfc5250a4,0x1691e0825a3dd952,0xfc25a3dcf570d28f,0x773ce01e4495291d,0x949cf570e03350e1,0x4b5273d5c380cd12,0x91314a1773ce01e4,0x380cd4385dcf3807,0x70e03344e5273d5c,0xdcf3807914549cf5,0x5273d5c380cd4385,0x4d49cf570e033452,0xcd4385dcf380791,0xe01e4545273d5c38,0xf570e03350e1773c,0x85dcf3806315549c,0xa44385dcf3807943,0x9380cd437f149380,0x73ce018c565273d4,0x21775c961f])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g29 : t6g29.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g30 : BankTree := (br [v43,v49,v98,v164,v224,v348,v507] (br [v43,v49,v96,v121,v164,v463,v570] (lf 38 [0x3cec18c560c42b70,0xe1773ce01d50e177,0x2910e1773ce01e50,0xd1fc5649607524e0,0x9380ad437f1493b0,0x75d49380cd437f14,0x3473d5c2573d5925,0x24e03590dcf524ec,0x1cf3806315d49cf5,0x73d103485ded258c,0x95fc644e02910e17,0x47f149440d1fc650,0x4e02f90dfc525143,0xed524e03350dfc52,0xd1cf65095cf64495,0xf525143473d49440,0x73d5c450cd16149c,0x49fc524e02905952,0xd5273d49380cd16d,0x3350e1773ce01e45,0x906318149cf570e0,0x647554e03492dcf2,0xd21775c961f73c9,0x47510f03485dcf3b,0x3ce01d50e1273c96,0x2177]) (lf 39 [0x3ca41e4600c42b70,0xf2591d44380d23a7,0x10e1773cfb34849c,0xfc5649607524e029,0xf0f0347f1493b0d1,0xdfc524e02b50e3e7,0x55495d7524e03350,0xcf60095cf56495cf,0xec3493c5a2173c95,0x685dcf3c0d1cf524,0x13473d5c3ecd23e1,0x73d5c450d1cf5710,0xe03590dcf5712834,0x773ce03610dcf524,0x968f765493810e1,0x73d5c34a3c5a4782,0x3491c5a177f0968f,0x5dfc764d217821cf,0x25291dfc524f0438,0x1e50e1773ce01e06,0x24e02910e1773ce0,0xf56495cf55495d75,0x1cf57095c])) (br [v43,v49,v99,v113,v224,v341,v583] (lf 38 [0x70e0290620c42b70,0xf6fc95cf60095fb5,0xc3493c5a2173c95c,0x73d443c0d1cf524e,0x57095fb1673d4925,0xcf5d095cf5a895cf,0x95cf6bc95cf65095,0xf85a1773c95cf6ec,0x473d5c3ecd24f168,0xd49428d1cf571013,0x4a8d1cf571143473,0xd1cf571353473d5c,0x9380ad4373d494e4,0x85dcf380b04373d4,0xf03473d5c380cc43,0xf570e03350dcf524,0x4d21773cf03810dc,0x1773d5c3491dd952,0x9617765cf3491c5a,0x773d493c10e2185c,0x92dcf2907118d4a4]) (lf 39 [0x54e01c4630c42b70,0x775c961f73c96475,0xf03485dcf3b0d21,0x1e50e1273c964751,0x1d8c380d27373ca4,0x4450d21773d10349,0xa243849cf2591d4,0xcf650f7349e1cf2c,0xc0a343885cf450d1,0x1cf571143473d943,0x2b0a44373d5c4a0d,0xd27373cb0349e1cf,0x7630e03493dcf2f4,0x9d765095d764495d,0x71677059db167605,0x5d768495cf680960,0xc95d76a895ed6889,0x764967875c95d76e,0x912573d8c3b0d1ea,0x59d71673d942573d,0x7f0])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g30 : t6g30.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g31 : BankTree := (br [v43,v49,v99,v164,v272,v418,v463] (br [v43,v49,v99,v164,v240,v433,v463] (lf 38 [0x84ec290630c42b70,0xf6ec95cf6a895cf6,0xd34a005a7873c95c,0x73d943b8d1cf650e,0xcf6a895cf650ef34,0x3d8c2573d863c0d1,0x3895cf6349647167,0xf64495cf64095cf6,0x32573d92257b459c,0x9d01673d942573d9,0x11675c59d41674c5,0xf654963f167b459e,0x5cf66095cf65895c,0x495cf67095cf6689,0x6a095cf68495cf67,0xcf6a895cf6a495cf,0x1cf6bc95]) (lf 39 [0xc4f0290630c42b70,0xf6e095cf6d895cf6,0x5cf72c95cf6ec95c,0xa2e167b059ea73c9,0x8169e05a77169cc5,0x1349e1fc25a585a8,0x73d943c8d1cf650f,0x943d0d1cf650f334,0xd8d1cf650f53473d,0x1cf650f83473d943,0x650fb3473d943e4d,0x73475d94404d1d7,0x473d94420d1cf651,0x5cf64495cf6310a3,0xc95cf6a895cf6509,0xa585a7873c95cf6e,0xcf55495d75251034,0x59cf57095cf56495,0x73d80257b4])) (br [v43,v49,v99,v164,v276,v356,v463] (lf 39 [0x8910290630c42b70,0x693c5a2173c95cf6,0x23473d5c444d2811,0x73d5c44cd1cf5711,0xd752495d75111434,0x1677059db1676059,0xcf55495cf5509607,0x572573d562591c59,0x3d592573d582573d,0x3d5a257f059d7167,0x673d5c2573d5b257,0x5c59d41674c59d01,0x963f167b459e1167,0x7c95cf57895cf574,0xf58495cf58095cf5,0x1cf58c95cf58895c]) (lf 39 [0x9114290630c42b70,0xf59895cf59495cf5,0x5d75a895cf59c95c,0x495cf5ec95d75d09,0x60095cf5f895cf5f,0xcf68895d765095cf,0x59d573c95d973095,0x1f168785a1c16758,0x1692c5a2c168845a,0x9a45a531693c5a4e,0x9e05a3e1685dd725,0x5c458d1cf5711534,0x6cd1cf571183473d,0x1cf5711e3473d5c4,0x525203473d4947cd,0xcf57095cf56495d7,0xb549484d24e73c95,0x7])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g31 : t6g31.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g32 : BankTree := (br [v43,v49,v99,v175,v224,v404,v463] (br [v43,v49,v99,v168,v240,v404,v463] (lf 38 [0x4521290630c42b70,0x773c95cf65095cf6,0x5283473d5c498d27,0x56495cf55495d752,0xcf57095cf56c95cf,0x5a2173c95cf60095,0xb0d1cf5712a3493c,0x1cf571323473d5c4,0x73d552575d494d4d,0x2573d5c2573d5925,0x4f16885cf2573d80,0xd27873d3a349a45a,0x373d553473d5c50c,0xd8c349cdcf570d27,0x3492dcf650d24b73,0x4b259d85a73765cf,0xc0a5439e252259ce,0xdcf571143473d943,0x29d0dcf571142990,0x3d5c450d1cf650f0,0x7]) (lf 39 [0x50f02a0630c42b70,0xdcf571142a50dcf6,0x450d1cf650f02a90,0x3d943c0ab4373d5c,0x42b10dcf57114347,0x630e02b50e1773d1,0xcf65095cf64495cf,0xcf68495fc1675c59,0x95cf6ec95cf6a895,0x473d943b0d27873c,0xd943ecd1cf650f03,0x440d1cf651013473,0x95cf511143473d49,0x95fc1675c59cf524,0xa895cf57095cf564,0xf65095cf5d095cf5,0xe1687c5a1773c95c,0x1cf52520349e05a3,0x525353473d494a0d,0xd1cf650e02b90dcf,0x73d49450])) (br [v43,v49,v99,v190,v289,v329,v463] (lf 38 [0x50e02bc630c42b70,0x9450d1cf6a895cf6,0x4b04373d6a2573d4,0xcf650df348f9cf2f,0xfd942591d8c380d1,0x773d10348b9cf258,0x1143473d49448d21,0x73c963f524964751,0x8a85a25168485a11,0x3485dcf4a0d23116,0x50e02c50e1773d35,0x24373d49450d1cf6,0x525143473d94380b,0xe2173d142d10dcf,0xc450d1cf650f02d9,0x885cf450b84373d5,0xbd4385dcf450ba43,0x773cf034885cf380,0x895ed570e02f90e1,0x257b5493c0d1cf68,0x103473d942573d91,0x73d5c450d1cf571]) (lf 39 [0x25212f8630c42b70,0x1d7650e03350dcf5,0x73cf03473d943b0d,0x143473d5c440d278,0x6495cf55495d7525,0x173c95cf60095cf5,0x1cf571283493c5a2,0x380d64373d5c4d4d,0xdcf525143473d94,0x437d0e1773d14361,0x10e47764965573d9,0x55450d247630f038,0x5dd72587dcf2591d,0x7650964763155348,0x58c3491d8c570d24,0x634d25591c964776,0xd247765903491dd9,0xf73d943491dd9644,0x71685dd7259505a1,0x625a3dd9259505a4,0x28f1691e082591de])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g32 : t6g32.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g33 : BankTree := (br [v43,v49,v99,v276,v348,v494,v583] (br [v43,v49,v99,v251,v404,v473,v583] (lf 38 [0x1d94380630c42b70,0x23487dcf684d2529,0x91dd96a8d23073da,0x47764d247765bb34,0x473d943c0e8439e2,0xd143b10dcf571143,0x3485dcf480d21773,0xee4391c5a1773d94,0xf440f04391dcf650,0xc9647511143485dc,0x3485dcf4a0d21273,0x1d8c510d21773d35,0x7631493491d94259,0x64716849cf630d24,0x4d24773d8d3491c5,0x1273d943491dcf64,0x9647778964776496,0xf096477b89647790,0x291c964790496477,0xdbb3491dcf6a8d25,0x439e24773cd24773,0x85dcf450f7]) (lf 39 [0x65943ec630c42b70,0xe47765944050e477,0x650d21773d144290,0x5dcf485104391dcf,0xf570d24776549348,0xdd973cd2471685dc,0x5251243886172585,0x5c3491dd925955cf,0x773d3a4510e4773d,0xd5c2591d55510d21,0x956472591dd92591,0xd9520d2477654534,0x3c9647555493491d,0x59505a4775c96547,0x82591de625a3dd92,0x25291c968f1691e0,0xc564716849cf554d,0x564d24773d563491,0x5a1273d5c3491dcf,0x1dde2591dd925a3c,0x91de4259])) (br [v43,v49,v113,v120,v224,v463,v535] (lf 38 [0xb95c450630c42b70,0x790496477f096477,0xdd95a8d27c91c964,0x600d247765743491,0xd247765943491dcf,0x48961516849d973c,0x59545a5285c961e8,0x93493e472591e212,0xc96478f8964785dd,0x47765494a10e7891,0x25354391dcf570d2,0xa4773d5c3491dd95,0x5273d943c0a41914,0x9949cf5711429065,0xcd4385dcf380791,0x14334675273d5c38,0xc450a41a149cf571,0x650f0290695273d5,0x6a5273d5c450d1cf,0xc450d1cf650f0290,0x650f02906c5273d5,0x6d5273d5c450d1cf,0x3350e1773ce01e4,0x450cd1b949cf570e,0x3ce01d4715273d5c,0x2177]) (lf 39 [0x3ce01e0710c42b70,0x23a73ca41e50e177,0x849cf2591d44380d,0xe02910e1773cfb34,0x7095fc5649607524,0x347f1493b0d1fb5,0x50e3e7f095fb524f,0xe03310dfc524e02b,0x373d493c0d1cf570,0xd552575d49380cd4,0x73d802573d592573,0x3b0d24f16885cf25,0x5a1773cf03473d49,0x4d1cf570fb348f8,0x1cf571143473d5c4,0x380d64373d5c4d4d,0x5dcf380d84373d49,0x825a3dd9524e0438,0xdcf570d28f1691e0,0xcd2471685dfc25a3,0x177f1d93485e0873,0xd14a477f1493c10e,0x73d49380a41])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g33 : t6g33.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g34 : BankTree := (br [v43,v49,v121,v164,v276,v324,v508] (br [v43,v49,v117,v224,v404,v463,v535] (lf 38 [0x30e0290750c42b70,0xf65095cf64495cf6,0x581c59fc1675c59c,0xb2573daa2573da12,0xec349e1cf2573db,0x3473d943c0d1cf65,0x3d94404d1cf650fb,0x4450d1cf52510347,0x9d71673d492573d4,0x5cf5649607167f05,0x95cf5a895cf5709,0x73c95cf65095cf5d,0x480d278168f85a17,0xd1cf525283473d49,0x4380ad4373d494d4,0x50dcf525143473d9,0x49450d1cf650e033,0x473d94380d64373d,0xd143810dcf525143,0x21773]) (lf 39 [0x3d94380750c42b70,0xf525144391c5a177,0x650e0290765291dc,0x775273d943ecd1cf,0xf5a895cf52514290,0x7ed49380a41e149c,0x795273d49380cc43,0x2610e1773ce0234,0x73cbd2910e1773ce,0xfc1673d86380d23e,0x47167f059cf63095,0x95cf63895cf63496,0xb594257f059ed644,0x573da82573d98257,0xb2573db6257f1aa2,0x1fc257a9cf257f1b,0x3ecd1cf630f0349e,0x1347f1942573d8c,0x40d1fc65095cf631,0xf64495fc167b5494,0xd49448d1cf65095c,0x73])) (br [v43,v49,v121,v205,v276,v362,v463] (lf 38 [0x1114290790c42b70,0xc5a895ed52495fc5,0x5cf63095fc5d095f,0x895fc65095cf6449,0x73c95cf6ec95cf6a,0x349e05a3e7f09631,0x95cf65095fc52528,0x57f1494d4d1cf6a8,0xc3473dbb2573d942,0xbd439cc5a3a73d8,0x49380be4385dcf38,0x3d942573d91257b5,0x9450d1cf52510347,0x73d8c380cd4373d4,0x257f1942573d9125,0xcf2573dbb2573daa,0x4d1cf650fb349e1,0x1cf525103473d944,0x7f1492573d44450d,0x73d5c25]) (lf 39 [0xa914334790c42b70,0xf65095cf5d095cf5,0x8168f85a1773c95c,0x5353473d494a0d27,0x47631443810dcf52,0x3d8c3491d8c524d2,0x1c56471685c5a127,0xf650d24773d8d349,0xdfc2591dee25a3dc,0x51243a3c5a471685,0xcf525144391dcf52,0x1dfc2591dee25a3d,0x291dcf650d28f169,0xd1cf650e02907c5,0xe02907e5273d4945,0x273d49450d1cf650,0xd1cf650e0290815,0xe0290865273d4945,0x37f149450d1fc650,0x5143473d94380cd4,0x913c0a422949cf52,0x350dcf571103473d,0x1cf571143])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g34 : t6g34.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g35 : BankTree := (br [v43,v49,v164,v224,v348,v508,v632] (br [v43,v49,v164,v200,v240,v404,v463] (lf 38 [0x70e03348d0c42b70,0x1943c0a424149cf5,0x5273d5c450cd437f,0x50d1fc650e029091,0xd49450cd437f1494,0xfc524f0290975273,0x37f1493c0a426149,0x995273d5c380cd4,0xa427549fc5251429,0xf571143473d943c0,0x7f194380b028949c,0x143350dfc5251434,0x4380ac29149cf571,0x50dfc52514347f19,0x49450d1fc650e02b,0x57f186380b0437f1,0xa257f191257f18c2,0x1fc257f1bb257f1a,0x404d1fc650fb349e,0xd1fc52510347f194,0x57f16a257f144450,0xc257f194257f1742,0x1494a0d278168f9f,0x2e90dfc52535347f,0xf149450d1fc650e0,0x7]) (lf 39 [0x50f0320a40c42b70,0xd4373d5c450d1cf6,0x571103473d8c3c0c,0x552575d49450d1cf,0x3d802573d592573d,0xa0d24f16885cf257,0xdcf571353473d5c4,0x3610dcf525143590,0xd1fc65095cf630e0,0x373d94257f149450,0x8f0347f1943b0e04,0x64495fc63095fc61,0xfc6ec95fc6a895fc,0xf1943dcd2787f095,0x9450d1fc6510a347,0x13a347f1592581d4,0x3481d94524d1fc65,0xd1fc65095fc63155,0x47f1a1257f194564,0x5fc63095fc6195c3,0xc95fc6a895fc6449,0x1fc6e])) (br [v43,v49,v164,v224,v404,v520,v527] (lf 38 [0xf15c380a40c42b70,0xb257f194600d2787,0xc95fc67d86347f1b,0x7f095fc764960873,0xcf2573dbe630d208,0x21fc257f1d925821,0x9640d2087f18f348,0x99134821fc257f1d,0x7f095fc76495fc68,0xc0257f19f650d208,0xf1d72581dcf257f1,0x9895fc7689607167,0x77f096087b895fc7,0x68305a09168205a0,0x545a521693c5a211,0x21fd25a6c5a99169,0x2071582204258]) (lf 39 [0x2194380a40c42b70,0xc765aa34a3c5a0f8,0x1d96ecd2087f095f,0x7f1d934821fc257f,0x4f259e2087f0d278,0x37f1943c0e9439e2,0x520347f149450ec4,0x347f194524d1fc52,0xf0437f055fc73d94,0xc65101347f1943ec,0x114347f149440d1f,0x5d095fc5a895fc51,0x3e7f095fc65095fc,0xd1fc52528349e05a,0x87f149347f1494d4,0x58c347f1cf618d27,0x644d1fc73c95cf6b,0x95cf6b594347f1cf,0x9095fc77895fc748,0xc7bc95fc7b895fc7,0x9045a3e7f095f])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g35 : t6g35.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g36 : BankTree := (br [v43,v49,v164,v276,v372,v384,v508] (br [v43,v49,v164,v276,v329,v474,v508] (lf 38 [0xf1943c0a40c42b70,0xc73daa349e05a477,0x1cf347f1cf6ecd1f,0x159e23e7f0d2787f,0xdfc525143dd0e78,0x9650d1fc6515c3ed,0x90143821fc257f1d,0xfc6515c347f19442,0x21fc257f1d9650d1,0x5347f1494510a438,0x7f1cf650d1fc5253,0x49347f1494851043,0xf095fc76495fc571,0x4437f1cf570d2087,0x55544347f1494e91,0xfc76495fc57095fc,0xf1d9520d2087f095,0xc5554934821fc257,0x5fc60095fc56495f,0xc960773c95fc7009,0xa3dd92581c59fc75]) (lf 39 [0x6949450a40c42b70,0x87b895fc79895fc7,0x9168205a077f0960,0x693c5a21168305a0,0x6c5a99169545a521,0x58220425821fd25a,0x4a3c5a0f82096071,0x1fc73c95cf6b5553,0xd1fc157f1cf564d,0x257f174257f16a57,0xcf2573dad257f194,0xf1de257f1d225a3d,0x57f1ee257f1e4257,0x69045a3e1685dfc2,0xa8d27c169e05a471,0x821fc257f1d95])) (br [v43,v49,v176,v191,v276,v329,v508] (lf 38 [0x174450a40c42b70,0x87f095fc76495fc6,0xd94347f1cf600d20,0x7f095fc764960873,0x4f16885fc73cd208,0x5a3e1685dfc764d2,0xe05a3e821fc349e0,0xc525284393e3e259,0x1fc257f1d9257f15,0x4d50dfc73d5c3482,0x95fc76495fc57149,0x27f1cf570d2087f0,0x549cf52514334ac5,0xd64373d49450cd2b,0x9450e04373d49450,0xd1fc65149347f14,0x4510dfc157f1cf65,0xb0527f055fc73d49,0x9450d1fc650e02d0,0x7f194380b8437f14,0xe02f50dfc5251434,0xc650e02fd0dfc524,0x1f]) (lf 39 [0x25142fcb00c42b70,0x1cf650e03210dfc5,0x380cd4373d49450d,0x10347f1942573d8c,0x573d44450d1cf525,0xa2573d5c257f1492,0xd942573d742573d6,0x85a211685dcf2573,0x73d494a0d278168f,0x943810dcf5253534,0x5a47168c45a177f1,0x5a3dcf5251443a3c,0x4a3c5a471685dfc2,0xcd2d14a177f1cf3,0x14334b85273d5c45,0x9450cd2e949cf571,0x570e0334bc5273d4,0x143473d493c0d1cf,0xf524e03610dcf571,0x4bd5273d49450d1c,0x493c0d1cf570e033,0x273d49380d84373d,0x1cf57114334bf5])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g36 : t6g36.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g37 : BankTree := (br [v43,v49,v205,v276,v309,v348,v463] (br [v43,v49,v205,v224,v400,v463,v473] (lf 38 [0x2514360bf0c42b70,0xd49450cd30549cf5,0xcf57114338cd5273,0x590dcf5711434d0d,0xe03610dcf525143,0x440d1fc65095cf63,0x95cf511143473d49,0x3d5c257f059cf524,0x573d742573d6a257,0xe1685dcf2573d942,0x1cf52528349e05a3,0x450db4373d494d4d,0x3d5c450dd4373d49,0x42573d8c3c0e0437,0xd1cf57110347f19,0x2573d552575d4945,0xcf2573d802573d59,0x3d5c4a0d24f16885,0x44e8d1cf57135347,0xd1cf631553473d9,0x347f1942573d8c57,0x1d973d8c]) (lf 39 [0x3d90380cd0c42b70,0x925821cf650d1d97,0xe087f095fc167b9d,0x3b10dcf571143a50,0x3d49480d1cf52514,0x43473d49440f0437,0x95fc52495cf5111,0x5d095cf5a895cf57,0x1773c95cf65095cf,0x349e05a4f168f85a,0x3d494d4d1cf52528,0xb4373d49450f7437,0x571283473d5c450f,0xd1cf571144050dcf,0x94510a4373d5c4d4,0x10dcf525353473d4,0x5c524d1cf5252144,0x3d5c24765cf2573d,0x23473d5c47114437,0x73d5c4a0d1cf5712,0x5c4b4d1cf5712b34,0xc0d1cf5712f3473d,0x73d5c4])) (br [v43,v49,v205,v276,v348,v432,v463] (lf 38 [0x7135450cd0c42b70,0xb3473d494e8d1cf5,0x73d55510d1cf5253,0x34765cf2573d5c25,0x3d55524d1d973d48,0x57f15c2573d59257,0xf2573dc02573d802,0x81679859da1675dc,0x693c5a38168845a0,0x5c569b169545a521,0xb859e416779d9257,0x968f1691c59fc167,0x6491cf55492087f0,0xb2573d6a570d1cf5,0xd802573d742573d6,0x73da32573d942573]) (lf 39 [0xc15c450cd0c42b70,0x273c95cf70095cf6,0x677859da1676459d,0x5c59fc167b859e41,0x5a38168d85a21168,0x4f1691c5a41168f8,0x16a085a7c169e05a,0x7434765cf5a8d28f,0x91d973c95cf601,0xf34765cf650d1cf6,0x678168f85a17765c,0xe3e25884562185c9,0x571494a10e4f1593,0xcf57091d973c95cf,0x3c95cf571494d50d,0x1cf57091d97])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g37 : t6g37.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g38 : BankTree := (br [v43,v55,v99,v164,v276,v348,v463] (br [v43,v49,v240,v404,v508,v583] (lf 38 [0x2514360ce0c42b70,0xd49450d834d49cf5,0xcf52514380d65273,0x74d85273d49450cd,0xd494510dcf525143,0x3c0e052a3c5a3673,0x8f1691c5a177f194,0x20968f765494510e,0xc25a3dcf570d28f8,0xdfc764d2471685df,0x43a3e08651494385,0x5a471685dfc6515c,0x4a3e0873d9443a3c,0xf1691c5a177f1d93,0xa471685e087f0d28,0x647258861725a3c5,0xa3e0824a6e8f2595,0x968f73d49450f052,0xd28f1691c5a177f0,0xc651494385dfc73c,0x91dfc73d944391df]) (lf 39 [0x1dfc650f00c42b60,0x68f73d5c52514529,0x5cf34a3c5a477f09,0x954968f820968f76,0xfc764d29ba3c968f,0x568f91c968f1691d,0x3c5a47821fc34a3c,0x4a6e8f259564725a,0xdfc73d5c43a3e082,0xc568f91c968f1691,0x120326191dfc24a3,0x80cd4385dcf38079,0xf0290635273d5c3,0x6173d5c450d1cf65,0x273d5c380cd12033,0xd1cf650f0290635,0x79120346173d5c45,0x290635285dcf380,0x73d5c450d1cf650f,0x5dcf380791203561,0x35273d5c380cd438,0x450d1cf650f02906,0x50a418c366173d5c,0xcd120376173d5c4,0xf0290635273d5c38,0x1cf650])) (br [v43,v60,v72,v164,v236,v329,v508] (lf 38 [0x7114290630dc2b70,0xf0290630e185cf5,0xe01e4480e585cf65,0xf570e03350e1773c,0x73d943c0a418d49c,0x480e985cf5711434,0x3350e1773ce01e4,0x3c0a418d49cf570e,0x85cf571143473d94,0x1fc5d0e0290480ed,0x380cd437f149404d,0x49cf525013473d74,0x43473d94404a418d,0x18c440f185cf5d11,0x24e02910e1773ce0,0x9cf524e03350dfc5,0x348e9cf290631214,0x5a1273c9647510e0,0xd21775c961f1685c,0x773cfb3485dcf3b0,0x50e1773ce01d50e1,0xe02910e1773ce01e,0x1c59fc52495fc510,0x57f16a257f159258,0x4257f17e257f1742,0x8f9fc257f19]) (lf 39 [0x24ec290480f02b70,0x1347f1493ecd1fc5,0x7f149420d1fc5250,0xe02b50dfc5251434,0xf510e03350dfc524,0xc1675c59cf52495c,0x5cf57095cf56495f,0x895cf5d095cf5a89,0x73c95cf65095cf5f,0xcf524ec348f85a17,0x25013473d493ecd1,0x43473d49420d1cf5,0x524e03590dcf5251,0x968f73d493810dcf,0xd28f1691c5a177f0,0x18c565285dfc73c,0x524e02910e1773ce,0x49cf524e03350dfc,0x44385dcf38063181,0x380cd437f149380a,0x24e0290625273d49,0xdcf3807118d49cf5,0x4385dcf380834385,0x73d8c380a4])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g38 : t6g38.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g39 : BankTree := (br [v43,v63,v68,v164,v224,v329,v481] (br [v43,v60,v99,v224,v404,v463,v583] (lf 38 [0x44e0290630f02b70,0x675c59cf65095cf6,0xf6a895cf68495fc1,0x5cf71095cf6ec95c,0x73d943b0d27873c9,0x943ecd1cf650f034,0x20d1cf651013473d,0x1cf525103473d944,0x73d492573d44450d,0x73d59257f059d716,0x2573d6a2573d5c25,0x942573d7e2573d74,0x5a3e1685dcf2573d,0xa0d1cf52520349e0,0x1cf525353473d494,0x380ad4373d494f4d,0xdcf525143473d94,0x9450d1cf650e0335,0x85dcf450e04373d4,0x21773d9434]) (lf 39 [0x3d94380630f02b70,0xa4773d494510e477,0x437f149380a41c54,0x90755273d49380cd,0xd49450d1cf650e02,0xfc524e0290835273,0x9149cf524e03350d,0xe04373d49450cd2,0xfc65149347f14945,0xdfc157f1cf650d1,0x27f055fc73d49451,0xcdcf52514380cd5,0x631203d6173d4945,0x773cfb3485dcf380,0xcd1fc524e02910e1,0x49380cd437f1493e,0x8d49cf524fb3473d,0xfb3473d94380a41,0x3473d49450d1cf65,0x8c480f985cf52528,0x4e02910e1773ce01,0x3350dfc5a895fc52,0x49cf5a895cf524e0,0xa2573d94380a418d,0x895cf525143473da,0xe0290430fd85cf5a,0x37f149450d1fc650,0x73d49450cd4])) (br [v43,v63,v72,v205,v224,v389,v463] (lf 38 [0x24e0290440fc2b70,0x9404d1fc5d095e15,0x73d49380b6437f14,0x13473d74380cd43,0xf3806212149cf525,0x97dcf290634385dc,0x2873c96475bce034,0x5dcf3f4d21778496,0x273c964751101348,0x95fb524e02910e1,0x5bc95fc5b495fc5b,0xfc6ec95fc61495fc,0xf1743ecd2627f095,0x4404d1fc524fd347,0x174257f16a257f14,0x8f9fc257f194257f,0x347f149438d26216,0xf1494d4d1fc5d114,0xc437f149380b6437,0x380cd4373d49380c,0x6f2573d6d2578549,0x7f1742573d]) (lf 39 [0x14e0334480fc2b70,0xa73c95cf6ec95cf6,0x1cf5d0fb349885a2,0x511013473d493f4d,0xcf57095fc52495cf,0x95cf5d095cf5a895,0x3c95cf65095cf600,0x38d262168f85a177,0x1cf5d1143473d494,0x524e04373d494d4d,0x968f73d7434a3de4,0xd28f1691c5a177f0,0xf525014385dfc790,0xa8f1691dfc25a3dc,0x347f174380a41814,0xd0e03350dfc52501,0x25273d49404d1cf5,0x1c50e1773ce018c6,0x10e02910e1773ce0,0x67ec59cf52495cf5,0x1cf57095fc1])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g39 : t6g39.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g40 : BankTree := (br [v43,v63,v99,v182,v224,v404,v463] (br [v43,v63,v99,v164,v253,v404,v463] (lf 38 [0xa8e0290620fc2b70,0xf60095cf5d095cf5,0x5cf6bc95cf65095c,0x85a1773c95cf6ec9,0x3ecd1cf524f0348f,0xd1cf525013473d49,0xf525143473d49428,0x5353473d494a8d1c,0xcf524e03310dcf52,0x810dcf524e03350d,0xf2491c5a1773d493,0x73ce0198635285dc,0xe1773ce01b50e17,0x4380d23a73ca41c5,0xcfb34849cf2591d4,0x1773ce02350e1773,0xbc95e1650e02910e,0xf6d895cf6c495cf6,0x9cf6ec95cf6e095c,0x9cf2573dcb257f05,0x3ecd1cf6ecf034a5,0x73dbb]) (lf 39 [0x50fd290630fc2b70,0x12573d8c404d1cf6,0xdaa257f1942573d9,0x9e1cf2573dbb2573,0x3473dbb428d29616,0x3d74440d1cf6510e,0xf5b495e152514347,0x5fc5d095cf5bc95c,0xc95cf6ec95cf6149,0xd296169885a2a73,0xcf5252a3473d744a,0x25323473d494b0d1,0x92573d444d4d1cf5,0x5cf57095fc1673d4,0x95cf5d095cf5a89,0x6ec95cf65095cf60,0x168f85a1773c95cf,0x50cd296169e05a62,0x73d49])) (br [v43,v63,v113,v205,v224,v384,v463] (lf 38 [0x50e02d8630fc2b70,0x84373d49450d1cf6,0x380cd4385dcf450b,0xd1cf651013473dbb,0xf525353473d74450,0xd21773d353810dc,0x1773dbb3491de465,0x5dcf451014391c5a,0x94510e4773d94348,0x91dcf5d0d2477914,0x665291dcf5253543,0x3350dfc524e0290,0x380a41b549cf524e,0x3d49380cd437f149,0xe1773ce01e471527,0x52495fc510e02910,0xfc5d095fc5a895fb,0x95fc6ec95fc65095,0x47f1493ecd23e7f0,0x149450d1fc525013,0x3310dfc52535347f,0x10e03350dcf524e0,0xf57095fc52495cf5,0x1cf5d095cf5a895c]) (lf 39 [0xe0334710fc2b70,0xf6ec95cf65095cf6,0xb348f85a1773c95c,0x73d49404d1cf524f,0x494d4d1cf5251434,0x5a3dcf524e04373d,0x4a3c5a471685dfc2,0xa42354a177f1cf3,0x49380cd437f14938,0xc650e02e0a45273d,0xcd437f149450d1f,0xcf525353473d7445,0x50d1fc651013810d,0x1fc52535347f1744,0x65174347f1bb524d,0xbb650d1fc6ec95fc,0x3dbb347f1e4257f1,0x945101437f055fc7,0x4d1fc52535347f14,0xfc73d94347f19452,0xf1494d514437f055,0xc79095fc5d149347,0x7f1cf5d0d1f])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g40 : t6g40.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g41 : BankTree := (br [v43,v68,v164,v176,v224,v372,v508] (br [v43,v68,v99,v164,v240,v463,v610] (lf 38 [0xf174450a40fc2b60,0xc157f1cf52535437,0x73d49450cd2e149f,0xd1cf5d114380cd52,0x9451014373d494d4,0x10dcf525353473d4,0x74524d1cf5253545,0x3d7424791cf2573d,0x810185cf52535337,0x2910e1773ce018c4,0x24e03350dfc524e0,0xd94380a418d49cf5,0x10585cf525143473,0x910e1773ce018c48,0x4e03350dfc524e02,0x94380a418d49cf52,0xd85cf525143473d,0x4d1cf600e0334481,0xa290635273d5c40,0x173d80450d1cf651,0x73d5c404cd120446,0xd1fc5d0e02905752,0x9404cd437f149404,0x5d0e0290635273d4,0x743b0d1cf5f895d7,0xd095cf5bcf03473d,0x73db8257b459cf5]) (lf 39 [0x3cf0290631102b70,0x52575d49404d2627,0xd5c2573d592573d5,0x895cf60095ed1673,0x93c5a2173c95cf68,0x3473d49420d26916,0xd26273c95cf5d10a,0xf571323473d74484,0x4d1cf5d0e02b50dc,0xcf404b04373d4940,0x473d743c0be4385d,0x1013350dcf571013,0x47765743810dcf57,0xd0d21773d013c10e,0xdd9525014391dcf5,0x1b54a4773d5c3491,0x80cd4385dcf38079,0xe0290755273d5c3,0x5273d49404d1cf5d,0xd095cf5bce029079,0x4257f149404d1fc5,0x73d74380cd4373d7,0xa422949cf5250134,0xf571013473d743c0,0x1c])) (br [v43,v72,v99,v121,v164,v463,v607] (lf 38 [0xd0e02c0a41102b70,0xd437f149404d1fc5,0x3c0e04373d5c404c,0xd1fc5d15c347f174,0x57f1d9257f1805d0,0x149404f043821fc2,0x4050dfc73d74347f,0xf15c524d1fc5250a,0x4821fc257f1d9257,0x4cd2c149fc73d5c3,0x1360cd5273d4940,0xf571013810dcf525,0x50dcf525013c10dc,0x5c524d1cf5250a40,0x3d5c24765cf2573d,0xd743c0a418c45617,0x11985cf571013473,0x4d1cf5d0f029063,0xa418c476173d5c4,0xcf571013473d743c,0xc5d0e02905712185,0x4cd437f149404d1f,0x1334585273d4940,0xc404cd18149cf571,0x600e0290625273d5,0x13473d743c0d1cf,0x73d49428d1cf571]) (lf 39 [0x3ca41e4631202b70,0x13491d6f380d25f7,0x90e1273c96475110,0x743dcd26273cb028,0x8d0e2173d013473d,0xd5c404d1cf5d0f02,0x34989cf2b0a44373,0x3dcf2dcd25f73cb0,0x75d095d75bce0349,0x677059db1676059d,0xf5f895cf5f096071,0xf5fc95fc1675c59c,0x5cf60495e160095c,0xc95cf60c95cf6089,0x764966275c966873,0x742573d6f3b0d1e2,0x7e257f059d71673d,0xd26816989cf2573d,0xf5d0ee3473d743b4,0x1c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g41 : t6g41.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g42 : BankTree := (br [v43,v72,v99,v164,v257,v359,v463] (br [v43,v72,v99,v164,v251,v383,v463] (lf 38 [0xd0ef290631202b70,0x71673d6f3c0d1cf5,0x5cf5c495cf5c0964,0x95cf5cc95cf5c89,0x59d31674059cf5d,0x9ed1678459d71675,0xd762573d75258fc5,0x73d782573d772573,0x2573d7e2573d7925,0xe316789cf2573db8,0x259885a5f168a459,0xd1cf5d0f134989fc,0xf5d0f33473d743c8,0xf53473d743d0d1c,0x3473d743d8d1cf5d,0x3d743e4d1cf5d0f8,0xf5f895d75d0fb347,0x1c]) (lf 39 [0xfcfb290631202b70,0xf3473d803f4d1cf5,0x73d5c400d1cf570f,0xd752495d75110134,0x1677059db1676059,0xcf55495cf5509607,0x572573d562591c59,0x3d592573d582573d,0x3d5a257f059d7167,0x673d5c2573d5b257,0x5c59d41674c59d01,0x963f167b459e1167,0x7c95cf57895cf574,0xf58495cf58095cf5,0x5cf58c95cf58895c,0x895cf59495cf5909,0x1cf59])) (br [v43,v72,v99,v164,v264,v348,v463] (lf 38 [0x9d01290631202b70,0x75d095d75a895cf5,0x5cf5f495cf5ec95d,0x95cf60095cf5f89,0x73095cf68895d765,0x1675859d573c95d9,0x8845a1f168785a1c,0xc5a4e1692c5a2c16,0xa681699c5a531693,0xa1775c966c169a45,0xd5c408d262168f85,0x410d1cf571033473,0xd1cf571053473d5c,0xf511083473d7441c,0xc1675c59cf52495c,0x1cf56495f]) (lf 39 [0x7108290631202b70,0xf5d095cf5a895cf5,0x5cf65095cf5f895c,0xa4e168f85a1773c9,0xd49424d268169885,0x5250a3473d6a2573,0xcf5bc95cf5b495e1,0x95cf61495cf5d095,0x7c5a2a73c95cf6ec,0x5a6d169945a62169,0x250b34989fc25a58,0xe3473d49430d1cf5,0xd26973c95cf6010,0x3473d7e2575d7445,0x3d5c4c8d1cf5d121,0x973c95cf60135347,0xd3f34989cf4e8d26,0x3497dcf554d26273,0x25f73d5c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g42 : t6g42.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g43 : BankTree := (br [v43,v72,v99,v190,v257,v348,v463] (br [v43,v72,v99,v173,v257,v362,v463] (lf 38 [0x3d6f290631202b70,0xb73d743499c5a4b7,0x5cf3497dcf5f4d24,0x97e4b259845a5f76,0x2599e5f2598a5225,0xa5439a664259ae62,0xf571013473d743c0,0xd0dcf571012990dc,0xf02a10dcf5d0f029,0x373d5c404d1cf5d0,0xaa4373d5c404a94,0xcf571013473d743c,0x4d1cf5d0f02ad0d,0xdcf404ac4373d5c4,0x2573d6f380ad4385,0x257f059d71673d74,0xec34989cf2573d7e,0x473d743c0d1cf5d0,0xd44404d1cf5d0fb3,0x59d71673d492573,0x73d5c2573d59257f]) (lf 39 [0xa9012b4631202b70,0xf65095cf5d095cf5,0xe1687c5a1773c95c,0x1cf52508349885a3,0x380ae4373d74450d,0xdcf525013473d74,0x9404d1cf5d0e02bd,0xcb04373d6a2573d4,0xcf5d0df348f9cf2d,0xfd742591d6f380d1,0xf52500348a5cf258,0xd492591d44404d1c,0x45a1216845cf258f,0xb1438c45a2a1689,0xcf525013473d7438,0x4d1cf5d0e02c90d,0x5cf404b44373d494,0x3473d80380b64388,0x3d5c404d1cf5d0f0,0x2dd0dcf5250a347,0x85dcf3c0d22173ce,0x73d743c0be43])) (br [v43,v72,v99,v224,v372,v473,v655] (lf 38 [0x71012f8631202b70,0xe2173d012fd0dcf5,0x5f895d75d0e03350,0xf03473d743b0d1cf,0x575d49404d26273c,0x2573d592573d552,0xa4f16885cf2573d8,0x8d1cf52508349a45,0x74380d643989cf42,0x610dcf525013473d,0xd7437d0e1773d013,0x3810e47764965573,0x1d55404d2475bcf0,0x485dd72587dcf259,0xd6f554d21773d083,0x5bd5c3491d742591,0xd92591d7d5bcd247,0x657034956472591d,0x43491dd95c8d2477,0xdd7259505a1f73d7,0x9505a471685]) (lf 39 [0x6574380631202b70,0x78209647798968f7,0xe3494a4725a3c5a4,0x2471687c5a1773d7,0x91dd93491de4600d,0xd1cf5d0f03a10e62,0xf404ec4373d5c404,0xd21773d083485dc,0x3b90e471685dcf5d,0x11013c10e4773d74,0xf510d21273c96475,0xd493491d742591d6,0x16849cf5bcd2475b,0x4773d703491c5647,0x1dd925849cf5d0d2,0x591de42591dde259,0x12591dfc2591dee2,0xdcf3494a472591e4,0x1773d013dd0e6291,0x10e47765743ed0e,0x247764965573d494])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g43 : t6g43.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g44 : BankTree := (br [v43,v72,v117,v164,v236,v372,v463] (br [v43,v72,v99,v257,v463,v473,v530] (lf 38 [0x3d5c400631202b70,0x6475110a4050e477,0x85dcf4e8d21273c9,0x4757096475554434,0xd25591c964776496,0x7765483491dd9514,0x1cf2591d55524d24,0x496541691dd72595,0x8209647798968f76,0x1694a4725a3c5a47,0x4716849cf554d26b,0xd24773d563491c56,0x273d5c3491dcf564,0xe2591dd925a3c5a1,0xdee2591de42591dd,0x91e412591dfc2591,0x477656a349924725,0x3d803491dd95d0d2,0x91dd9650d2477]) (lf 39 [0x65cf404631202b70,0x587a12258545a127,0x788496551694a172,0x9349a45a4f91c964,0xc96478f8964785dd,0x4773d494210e6291,0x1c9647791494290e,0xf3491dcf5d0d2649,0x765744510e6291dc,0x3d743c0a41914a47,0x9cf5710129065527,0x5273d5c404cd19d4,0xa549cf5710129068,0x1013473d743c0a41,0x743c0a41a949cf57,0xb149cf571013473d,0x1013473d743c0a41,0xcf380791b549cf57,0x273d5c380cd4385d,0x549cf571013346e5,0x13473d80380cd1c,0xf380a41d549cf571,0x9d71673d742573d6,0x5cf5f89607167f05,0x26273c9])) (br [v43,v72,v121,v164,v224,v369,v463] (lf 38 [0xd0ec290751202b70,0xb3473d743c0d1cf5,0x73d44404d1cf5d0f,0x7f059d71673d4925,0x57095cf564960716,0xcf5d095cf5a895cf,0x5a1773c95cf65095,0x3d49420d262168f8,0x2b50dcf5d114347,0x73d49404d1cf5d0e,0x13473d74380cd43,0xf5d0e03590dcf525,0x4e04373d49404d1c,0x1773d743485dcf40,0x1dcf525014391c5a,0x1cf5d0e029076529,0x290775273d743ecd,0x49cf5a895cf52501,0x44385dcf380941e5,0x5bce0348f9cf2dca,0x5c09647167f059cf,0x1cf]) (lf 39 [0xc4e0290791202b70,0xf5dc95e15d095cf5,0x2627f095e273c95c,0x5bcfb3473d6f3c0d,0x743f4d1fc5d095cf,0x4d1cf525003473d,0xa2578549257f1444,0xd6f2573d6d257f16,0x73d85257f1742573,0x2573dbb257f19425,0x62168f9fc258a9cf,0xbd143473d74438d2,0x44d4d1fc5d095cf5,0xc5a3a73d6f3473d7,0x3473d74380b64397,0x3ce02dd0dcf52501,0x5cf5bce03350e177,0xcd26273c95fc5d09,0xcf511013473d743e,0x95cf57095fc52495,0x1cf5a8])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g44 : t6g44.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g45 : BankTree := (br [v43,v72,v164,v205,v266,v463,v610] (br [v43,v72,v145,v164,v257,v329,v508] (lf 38 [0xd101334791202b70,0x773c95cf65095cf5,0x4450d262168f85a1,0x91d6f510e04373d7,0xcf5bcd2475bd4934,0x471591c5a1716849,0x3d743491dcf5c0d2,0x77f09647790968f7,0x94010e8f1691c5a1,0x73d494050e4773d4,0x477f09647790968f,0x4a4773d7434a3c5a,0x13473d74380a41f1,0x380a41f949cf5250,0x49cf525013473d74,0x13473d74380a4205,0x380a421949cf5250,0xdfc52501347f174,0x9404d1cf5d0e0335,0x571013348a5273d4,0xf1743c0a424149cf,0x15273d5c404cd437,0x1fc5d0e02909]) (lf 39 [0x2501290911202b70,0x9cf525013350dfc5,0x527f149428a424d4,0x350dfc524f029094,0x4a425549cf570e03,0xf02909d527f14940,0x273d5c404d1cf5d0,0x4d1fc5d0e02c0a25,0x5c404cd437f14940,0xc5d0e02b0a45273d,0xad437f149404d1f,0xfc52501347f17438,0xf095fc5bce02c10d,0x1347f1743ecd2627,0x95fc5a895fc5110,0x7f095fc65095fc5d,0xfc5d114349885a3e,0x4d1fc5d0e02e90d,0xd743c0c8437f1494,0x3350dcf571013473,0x5d49404d1cf5bcf0,0x573d592573d55257,0xf16885cf2573d802,0x1cf52508349a45a4,0x73d74428d])) (br [v43,v72,v164,v224,v372,v471,v508] (lf 38 [0x3d0a334a41202b70,0xdcf525013590e627,0x5d095cf5bce03610,0x74257f149404d1fc,0x47f1743b0e04373d,0x2627f095fc5bcf03,0x52501347f1743dcd,0x49420d1fc5649607,0xf095fc5d10a347f1,0x9347f1744e8d2627,0x4d1fc5f896075d14,0x347f174257f16f55,0xd1fc5f895fc5d159,0x4989fc257f16f570,0x17d5bcd1fc6016c3,0x821cf2573dbe257f,0x34821fc257f1d925,0xd2087f095fc76572,0x57f17e257f17a5d0,0x6257f1c0257f1802,0x81dcf257f1c]) (lf 39 [0x5d74380a41202b70,0x57f1da2581c59fc7,0x7257f1e625821e42,0xa081681dfc257f1e,0x1168345a0c168245,0x69485a4f168b05a2,0x6c5a99169a45a551,0x58220425821fd25a,0x4a3c5a0f82096071,0x347f055fc73d7e3,0x95fc6ec95fc6158,0x7f095fc79495fc79,0x627f1d9349885a2a,0x8a4f2598a087f0d2,0x43c0e9439a662259,0x7f149404ec437f17,0x1fc5250834])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g45 : t6g45.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g46 : BankTree := (br [v43,v72,v164,v257,v329,v520,v655] (br [v43,v72,v164,v257,v266,v508,v574] (lf 38 [0xd1493b0a41202b70,0xc157f1cf5d0d1fc5,0x4d1fc5d0fb3c10df,0x257f16a257f14440,0xfc257f194257f174,0xf174450d262168f9,0xd5bcd2627f149347,0x574347f1cf2573da,0x77895fc74895cf6b,0xfc79495fc79095fc,0x5a3e7f095fc7b895,0xcf349885a4716904,0x598a3e7f0d2627f1,0xdfc525013dd0e621,0x5d0d1fc5d15c3ed0,0xfc257f1d9257f180,0x47f1494210143821,0x5fc52495fc5110a3,0x95fc5d095fc5a89,0x1fc65]) (lf 39 [0xf10a404a41202b70,0xc5250d349885a3e7,0x53f347f1494e8d1f,0x257f155510d1fc52,0xfc257f1d9257f15c,0xf095fc7654834821,0x9257f155524d2087,0x1c0257f180257f15,0x7f1d72581dcf257f,0x768968f764960716,0xfc798960879095fc,0x9168205a077f095,0x1693c5a21168305a,0x9ac5a69169545a52,0x496a116a6c5a9916,0x81c560881096087f,0x83e0825])) (br [v43,v72,v164,v257,v508,v610,v617] (lf 38 [0x2149404a41202b70,0xf2573dad554d28f8,0x55fc73d59347f1c,0x5d095fc5a95c347f,0xcf6b495fc65095fc,0x95fc748968f73c95,0xb895fc79095fc778,0x68f85a177f095fc7,0x905a621691c5a411,0x87f095fc7656a349,0x1cf257f1805d0d20,0x821fc257f1d92582,0xd9650d1fc73d8034,0xf1cf34821fc257f1,0x64d2691693c5a217,0x49885a3e1685dfc7,0xe259885a3e821fc3,0x93e3]) (lf 39 [0x89fc404a41202b70,0xdfc5250a4190e699,0x7f055fc73d494210,0x35347f1494390a43,0x57f1e4524d1fc525,0xf5d0d26416989fc2,0x92627f1cf347f1c,0xfc5d15c4510e627f,0xf1d9257f1805d0d1,0x1334ac52821fc257,0x404cd2b549cf5250,0x3d49404d64373d49,0x9347f149404e0437,0x7f1cf5d0d1fc5d14,0xfc73d494050dfc15,0xd0e02d0b0527f055,0x7437f149404d1fc5,0x380b8437f149380b,0xdfc52501347f174,0x9404d1fc5d0e02fd,0x73d74380c8437f14,0xe03350dcf5250134,0x4d1fc5d095cf5bc,0xc257f1492573d444,0x73d5])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g46 : t6g46.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g47 : BankTree := (br [v43,v72,v205,v240,v257,v348,v463] (br [v43,v72,v205,v216,v257,v362,v463] (lf 38 [0xa901334b01202b70,0xf65095cf5d095cf5,0xe168845a1773c95c,0xdfc5d0e0439885a3,0xe8f1691c5a2a1685,0x7f0968f73d494050,0x73cd28f1691c5a17,0x7101334b45285dfc,0xd5c404cd2d549cf5,0x3610dcf5250a3473,0x80cd2dd49cf52501,0xdcf524f03473d5c3,0x2e149cf524e03610,0x250a3473d5c404cd,0x9cf525013610dcf5,0x5273d49404cd2e54,0xfd49cf52501334ba,0x8cd5273d5c404cd2,0x134d0dcf5710133,0xf525013590dcf571,0x95cf5bce03610dc,0x2573d44404d1fc5d,0xcf57095fc1673d49,0x1]) (lf 39 [0xa901360cd1202b70,0xf65095cf5d095cf5,0x2168f85a1773c95c,0x50dcf5250136d0e6,0xf03810dcf5710137,0x4d1fc5d095cf5bc,0x92573d552575d494,0x5cf2573d802573d5,0x508349a45a4f1688,0x2573d74428d1cf52,0xd1cf5d13a34989cf,0xf5bd5c3473d6f554,0xd7d5bcd1fc5d095c,0x73d7234765cf2573,0xcf257f1805d0d1d9,0x59e4764960816799,0x3d8034821fc257f0,0xdcf571013a50de47,0x420d1cf525013b10,0x3d44404f04373d49,0x7f149257])) (br [v43,v72,v205,v257,v329,v341,v463] (lf 39 [0x71013c0cd1202b70,0xf5d095cf5a895cf5,0xa1773c95cf65095c,0x7439885a4f168f85,0x404fb4373d49404f,0x3d5c419014373d5c,0x4428d1cf52508347,0x5fc1673d492573d4,0x95cf5a895cf5709,0x73c95cf65095cf5d,0x9a45a62168f85a17,0x5c438d1cf5250d34,0xacd1cf571143473d,0x1cf5712f3473d5c4,0x571353473d5c4ccd,0x3a3473d5c4e0d1cf,0x473d494ecd1cf525,0xd49508d1cf5253f3,0x57095cf555443473,0xcf520d1d973c95cf,0x765]) (lf 39 [0x5549404cd1202b70,0xc57095cf56495cf5,0x5cf70095cf60095f,0x9e61676859d773c9,0xf168e05a21168205,0x69a45a55169485a4,0x6495d715a6c5a6b1,0xf059ee1679059de7,0x21fc25a3c5a47167,0x473d592473d55248,0x5cf5ac95cf5a95c3,0x95cf60095cf5d09,0x6c095cf68c95cf65,0xd273c95cf70095cf,0x77859da1676459])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g47 : t6g47.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g48 : BankTree := (br [v43,v72,v240,v372,v508,v583] (br [v43,v72,v214,v224,v257,v329,v463] (lf 38 [0x3d5c404cd1202b70,0x5c59fc167b859e47,0x5a38168d85a21168,0x4f1691c5a41168f8,0x169a45a64169885a,0x7434765cf5a8d28f,0x91d973c95cf601,0xf34765cf650d1cf6,0x662168f85a17765c,0xe3e25884562185c9,0x45669988964f1593,0x3373d4942906439a,0x250e4290dcf52508,0x93473d494d4d1cf5,0x9cf249905a6273d4,0xcf52501360ce5298,0x73d49404d834d49]) (lf 39 [0x2501380d61202b70,0x85273d49404cdcf5,0x4050dcf52501374d,0xe052a3c5a3673d49,0x691c5a177f1743c0,0x68f765494050e8f1,0xa3dcf570d28f8209,0x764d2471685dfc25,0x3e085d1494385dfc,0x71685dfc5d15c43a,0xdfc6017443a3c5a4,0x1cf34a3c5a471685,0x1685dfc764d28f82,0x17821fc34a3c5a47,0x2185c968f1691c5a,0x929ba3c965591c96,0xf525013c14a8f820,0xa471685dfc25a3dc,0x50e177f1cf34a3c5,0xcf5d10e477f17452,0x2477f1])) (br [v43,v81,v99,v164,v257,v348,v463] (lf 38 [0x1dfc5d0f01202b60,0x68f73d4942901529,0x14943a3c5a477f09,0x1691dfc25a3dcf57,0x825a3dd973cd28f,0x6e8f25a3e5525a3e,0x5a3c5a477f1d934a,0x87f0d28f15a3e472,0x65591c968f1691e0,0x10e8f820929ba3c9,0x25a3c5a477f1cf57,0x477f0928f15a3e47,0xf5d0f02906312586,0xc4a6173d5c404d1c,0x13473d743c0a418,0x2906312d85cf571,0x73d5c404d1cf5d0f,0x3d743c0a418c4c61,0x313585cf57101347,0x13985cf571012906,0x4d1cf5d0f029063,0xa418c4f6173d5c4,0xa418c516173d743c,0x73d743c0]) (lf 39 [0x7101290631442b70,0xf02906314d85cf5,0x6173d5c404d1cf5d,0x473d743c0a418c54,0x6315585cf571013,0x49404d1cf5d0e029,0x4380a418c566173d,0xec3473d7e2575d7,0x3473d743c0d1cf5d,0x95cf56495d752501,0x373d49420d1cf570,0x5013473d74380ad4,0x74380a41d549cf52,0x5d85cf525013473d,0x10e1773ce01b4631,0xcf6e095ed5d0e029,0x3d91257b549404d1,0xf5d1103473d94257,0x5323473d74450d1c,0xcf5d0e02f90dcf52,0x906d5273d49404d1,0x4e03350dfc524e02,0xf02906317585cf52,0x173d5c404d1cf5d0,0x75d74380a418c606,0xcf5d0ec3473d7e25,0x89cf2573d6f3c0d1,0x9])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g48 : t6g48.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g49 : BankTree := (br [v43,v98,v164,v224,v329,v463,v486] (br [v43,v96,v164,v257,v329,v348,v508] (lf 38 [0x2501290631802b70,0xf56495cf55495d75,0xa2173c95cf60095c,0xd49420d2691693c5,0x73c95cf5d10a3473,0xd1cf5d0e02b50e62,0xf404b04373d49404,0x73d5c404cd4385dc,0xf04391dd95d0e043,0x773d743485dcf404,0xd247765494050e4,0xe0290755291dcf57,0x273d49404d1cf5d0,0x95cf5bce0290795,0x257f149404d1fc5d,0x3d74380cd4373d74,0x29149cf52501347,0x52501347f174380b,0xdcf571013350dfc,0x4570d1fc5d0f0381,0x495fc60174347f17,0x3c10e087f095fc76,0xf1cf5d0d1fc52501,0x7f14942901437]) (lf 39 [0x7149404a41802b70,0x87f095fc76495fc5,0x4b0527f1cf570d20,0xd833549cf5250133,0xc404e04373d49404,0x73d49404f04373d5,0x493473d494290143,0x7091d973c95cf571,0xe02906318985cf5,0x3473d743c0d1cf60,0x3d49428d1cf57101,0x1cf570e02906d527,0x2906e5273d493c0d,0x3d493c0d1cf570e0,0x1cf600e029071527,0x571013473d743c0d,0x785273d49428d1cf,0x9404d1cf5d0e0290,0x5d0e0290795273d4,0x855273d49404d1cf,0x421949cf524e0290,0x2c0a45273d49380a,0x3d49404d1cf5d0e0,0x3473d5c380b8437,0x524e02e90dcf524f,0xd1cf5d0f03810dcf,0xf5250a3473d5c404,0x73d80524d1c])) (br [v43,v99,v109,v164,v224,v463,v591] (lf 38 [0x3d49380a41882b70,0x4570d1e476495e67,0x1cf2573d802573d7,0x73c95cf601743479,0xcf1573dbb600d1d9,0x28d1cf525013c10d,0x5cf5d1493473d494,0x73dbb5d0d1e473c9,0xcf5250a4050dcf15,0x71493473d5c4d4d1,0xf57091d973c95cf5,0x491cf525354290dc,0x49380b82c149cf52,0x380a4198636173d,0x4d1cf5d0f03473d8,0xcf5250a3473d5c40,0x385dcf380791b549,0xa44385dcf380854,0x2573d552575d4938,0xed1673d5c2573d59,0x95cf68895cf60095,0x22173c95cf714]) (lf 39 [0x3ce02906d18c2b70,0x3473d493b0d24f7,0x459cf52495cf510f,0x73d6a2573d5c257b,0x2573d912573d7425,0xcf2573db82573d94,0xfb3493c5a3e1685d,0x473d5c404d1cf570,0xd5c440d1cf5250a3,0x484d1cf571143473,0xd1cf571323473d49,0x9380ad4373d494f8,0x85dcf380b04373d4,0xf03473d5c380be43,0xf570e03350dcf524,0x4d21773cf03810dc,0x1773d5c3491dd952,0x9617765cf3491c5a,0x773d493c10e2185c,0x73dbb3c0a41b94a4,0xa41bd49cf5713534,0xf524f03473d5c380,0x73d5c380a41c149c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g49 : t6g49.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g50 : BankTree := (br [v43,v99,v121,v164,v224,v440,v463] (br [v43,v99,v113,v164,v266,v404,v463] (lf 38 [0x24f02907018c2b70,0xdcf380861c549cf5,0x2577149380a44385,0x672573d66257515c,0x3d7d2575d742573d,0x573d802573d7e257,0xc3acd269168b1cf2,0xd1cf5d0ec3473d5,0x2573d5325751493c,0xcf2573d802573d6f,0xf8349a45a62168a9,0x473d493e4d1cf524,0xd49404d1cf600fb3,0x73d592573d552575,0x16885cf2573d8025,0xcf52508349a45a4f,0x3d492573d44428d1,0x573d6a2573d5c257,0x73d802573d742]) (lf 39 [0x510a2907118c2b70,0x773c95cf6ec95cf6,0x69885a4f168f85a1,0x53473d80450d2691,0x570e02ad0dcf6013,0xad4373d493c0d1cf,0xf525013473d74380,0x4d22a73ce02c10dc,0x49380b24385dcf40,0x4885cf380b84373d,0xce02e90e1773cf03,0xcf600e03350e1773,0x28e04373d5c404d1,0x247799493485dcf4,0x765743491de4570d,0x471685dcf600d247,0xb2172585de673cd2,0x7791d9348aa21258,0x4d21773d013c10e1,0x4773d743491de452,0x70d247765494050e,0xdcf5250a4391dcf5,0xcf65101290755291,0x73d74450d1])) (br [v43,v99,v152,v164,v240,v372,v463] (lf 38 [0xe0e02907918c2b70,0x12573d8c404d1cf6,0xdaa257f1942573d9,0x9e1cf2573dbb2573,0x3473d74440d29616,0x95fc5d095cf5bd14,0x473d744a0d26273c,0xd744d4d1cf525323,0x404cd43989cf2573,0xdcf5d1143473d94,0xf650d21773d14405,0x91dcf5d1144391dc,0x49cf524e02908252,0x83473d7e380a420d,0x380a421549cf5250,0x49cf525323473db8,0x13473dbb380a4219,0x73d74450d1cf6510,0xa423549cf5253534,0xf5d0f03473d80380,0x50a3473d5c404d1c,0x94404a424549cf52,0x5149cf5d1143473d,0x1143473d943c0a42,0x1cf57]) (lf 39 [0xd0f02909818c2b70,0x25273d5c404d1cf5,0x450d1cf651012c0a,0x51012b0a45273d74,0xd4373d74450d1cf6,0x5d1143473d94404a,0xd1cf6e0e02c10dcf,0x573d912573d8c404,0xb2573daa257f1942,0x296169e1cf2573db,0x5bd143473d74440d,0x6273c95fc5d095cf,0x25323473d744a0d2,0xf2573d744d4d1cf5,0x73d943c0b743989c,0xf02e10dcf5711434,0x473d94428d1cf6ec,0xd5c4d4d1cf601143,0x3473dbb380ba4373,0x3d74450d1cf65101,0x2f50dcf52535347,0x73d5c404d1cf5d0f,0x143473d94404d843,0xf6e0f03810dcf5d1,0x1c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g50 : t6g50.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g51 : BankTree := (br [v43,v99,v164,v240,v463,v610,v662] (br [v43,v99,v164,v240,v257,v396,v463] (lf 38 [0x5101380a418c2b70,0xa3473d94420d1d76,0xd29673c95cf6ed0,0x3473d7e2575d7445,0x3d804d4d1cf57132,0xf6e15c349a5cf257,0xdbb2575d945d0d1c,0x5f8d1cf6d97d3475,0xbb2573da12573d94,0xe1803473dc42573d,0x57f059cf6ec95cf6,0x234a59cf2573dcb2,0x73dc56e0d1cf6e1a,0xcf719bb34765cf25,0x2c1679c59e673c95,0xcf34791d9259a45a,0xf651013b10e969a5,0x1143473d94420d1c,0x3473d74480d1cf5d,0x1cf6ec95cf65174]) (lf 39 [0x31013c0a418c2b70,0xc65095cf64495cf6,0x5cf6ec95cf6a895f,0xd0a34a585a7873c9,0x3473d74440d1cf6e,0x95fc5d095cf5bd14,0x473d744a0d26273c,0xd744d4d1cf525323,0x6e14934989cf2573,0x942573d8c5bcd1cf,0x31743473db62573d,0xf6a895cf64495cf6,0x5cf6ec95cf6e095c,0x85a7873c95cf72c9,0x644d1cf6ed8034a5,0x926273d943473db8,0x473dbb6e4d1cf6e0,0xa1679459e473dbb3,0x273cd269169885a2,0x9e26])) (br [v43,v99,v164,v257,v345,v404,v463] (lf 38 [0x89cf3c0a418c2b70,0x1cf651013dd0e969,0x600fb4373d74450d,0x3d94421014373dbb,0xf64495cf6310a347,0xa257f059cf65095c,0x1cf2573dbb2573da,0x73d94434d296169e,0x49450d1cf5711034,0x3d592573d552575d,0x6885cf2573d80257,0xf57128349a45a4f1,0x5353473d5c4c8d1c,0x56495cf55495d752,0xcf60095cf57095cf,0x691693c5a2173c95,0x513f3473d944e8d2,0x93473d5c50cd1cf6,0x73d8c554d1d76514,0x73d9425]) (lf 39 [0x5159404a418c2b70,0xc570d1cf68495cf6,0x1942573d912573d8,0x73dbb2573daa257f,0x600d296169e1cf25,0x8c3473dbb2573d94,0x4765cf640d1d973d,0x1d973c95cf689913,0x75dcf2573dc0650d,0x45a081679859da16,0xa55169485a4f1688,0x92575c566b169a45,0xc167b859e416779d,0xa34821fc2591c59f,0x765cf6ecd1d973da,0x25a585a78765cf34,0xa5a69259e24f])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g51 : t6g51.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g52 : BankTree := (br [v43,v99,v164,v276,v372,v473,v508] (br [v43,v99,v164,v272,v289,v372,v463] (lf 38 [0x510a418a418c2b70,0x84373d5c4d4d1cf6,0x525203473d494510,0x3d3473d494d4d1cf,0x473d94524d1cf525,0xd944390a4373d942,0x73c95cf5d1143473,0x353473d494c8d262,0xf059cf52495cf511,0x573d6a2573d5c257,0xf2573d942573d742,0x9169885a3e1685dc,0x1cf5254334a585a6,0xa59cf2573dbb524d,0xcf6ec95cf6517434,0x91cf2573dbb650d1,0x9296169905a62167,0x5a5a6273cd1cf6ec,0x1cf525354350e961]) (lf 39 [0xd121440a418c2b70,0xc3473d5c4c8d1cf5,0x73d805d0d1cf5d15,0x804d51443765cf25,0x24d1cf5d13a3473d,0x53473d7e2575d745,0x4d1cf5d095cf5bd5,0x3473d7e2573d7456,0x95fc5d095cf5bd5c,0x573d7d5bcd26273c,0x1d973d7234765cf2,0x73d802573d7e5d0d,0x71895cf70095fc16,0x1676859d773c95cf,0x8845a081679c59e6,0x45a521693c5a2c16,0x9d92575c56691695,0x7b859e41677])) (br [v43,v99,v164,v309,v463,v473,v610] (lf 38 [0x6574450a418c2b70,0x4821fc2591c59fc7,0x5cf615803473d7e2,0x459e473c95cf6ec9,0x296169885a2a1679,0x98a4f25989d973cd,0x494c921439a66225,0x473d74571284373d,0xdd973c95cf601743,0x524d1cf5253e4c90,0x5c24765cf2573d5c,0x373d5c4d5334373d,0x1493473d494fd354,0x9a459e673c95cf60,0x570d1e4764966b16,0xcf2573d802573d74,0x69169905a6216791,0x65cf2573d805d0d2,0x73d80247]) (lf 39 [0x65cf4d4a418c2b70,0x29a4566998896627,0xd1cf65101380ad5,0xcf651743473d7445,0x25144050dcf6ec95,0x93473d494d4d1cf5,0x10dcf65091cf6514,0xcf5d091cf5d14945,0x473d94404b42c149,0xe02dd0dcf5d1143,0x4373d49450d1cf65,0x51013473dbb380b8,0x53473d74450d1cf6,0x5d0e02f50dcf5253,0xbf4373d49404d1cf,0xf5d1143473d94404,0xd1cf651013350dc,0xcf6ece04373d7445,0x485dcf45101438a9,0xdcf650d21773d353,0x1144391c5a311685,0x91c5a2a1685dcf5d,0xd1cf65101360cd52,0xb600e04373d74450,0x73db])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g52 : t6g52.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g53 : BankTree := (br [v43,v109,v121,v164,v306,v329,v463] (br [v43,v99,v257,v404,v463,v583,v597] (lf 38 [0x51013c0cd18c2b70,0x14373d74450d1cf6,0x571143473d944290,0x5c3473d5c4d4d1cf,0x3765cf650d1cf651,0x1144373d494d50a4,0xcf601743473d7457,0x510138149d973c95,0xdcf4d50a4391dd96,0x4391dd95d1144385,0x65bb3491dd965174,0xa1773dbb6010e477,0x73d14404f05291c5,0x943485dcf4d4d217,0xd1144391c5a1773d,0x45d10e471685dcf5,0x91dcf6ecd24773d9,0xd21773d144290152,0x9525144391dcf650,0xc5a1773d5c3491dd,0x85c9617765cf3491,0xd247765494d50e21,0x9651494391dcf570,0x91dcf6515c4391dd,0x91dd973d9443]) (lf 39 [0x1dcf6510118c2b70,0x54294a4776492559,0x525145291dcf5253,0x3d745710e4776574,0x24773d805d10e477,0x956472591dd973cd,0xa41b8666191dd924,0xf524f03473d5c380,0x73d74380a41e549c,0xa421949cf5250134,0x41b4676173d49380,0x524f03473d5c380a,0x3d94404a41e549cf,0x11b185cf5d114347,0x3c0d1cf570e02907,0x80a41d46d6173d49,0x4e0290785273d493,0x44380a41e549cf52,0x59ed1673d492573d,0x3d6a2573d5c257f0,0x573d912573d74257,0xf2573db82573d942,0xd493c0d23e1685dc,0x404d1cf524fb3473,0xd1cf525103473d49,0x73d49450])) (br [v43,v113,v120,v164,v257,v329,v463] (lf 38 [0x2532290791b42b70,0xdcf524e02f90dcf5,0x3810dcf524e03350,0xcf2491c5a1773d49,0xc524e0290855285d,0x949cf524e03350df,0xf03473d5c380a422,0x9380b029149cf524,0x73d5c380cd437f14,0xe03610dcf524f034,0xc524f03810dcf524,0x1cf257f15c524d1f,0x821fc257f1d92582,0x493c10dfc73d5c34,0x9380cd2c149fc73d,0x524e0360cd5273d4,0xd1cf524f03810dcf,0x4765cf2573d5c524,0x791c46e6173d5c2,0x5c380cd4385dcf38,0xf6ece0290795273d,0x1143473d94404d1c,0x6173d494d4d1cf5d,0x173d49380a41e46f,0x73d49380a41e4706,0x3d74380a41d47161,0x41e149cf52501347,0x73d74380a]) (lf 39 [0x2501290781c42b70,0xdcf380861e549cf5,0x2575149380a44385,0x742573d6f2573d53,0xa9cf2573d80257f1,0x473d493acd262168,0xd743ecd1cf5d0f03,0x52495cf511013473,0xcf5a895cf57095fc,0x95cf65095cf5d095,0xf85a1773c95cf6ec,0x473d49428d262168,0xd744d4d1cf5d1143,0x4373d49380ab4373,0x80cd4385dcf380b8,0xdcf525013473d743,0x524d21773d013810,0x5a1773d743491de4,0x5c9617791cf3491c,0xa4773d494050e2a8,0x5273d49380a42054,0x1949cf524e029084,0x7f149380a42])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g53 : t6g53.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g54 : BankTree := (br [v43,v121,v141,v164,v257,v329,v463] (br [v43,v113,v184,v205,v240,v329,v463] (lf 38 [0x24e0334861c42b70,0x174380b029149cf5,0x2e90dfc52501347f,0xe03350dfc524e0,0x13473d743c0d1cf6,0x73d49428d1cf5710,0x13473d74380d843,0xc5d0f03810dcf525,0x149347f149428d1f,0x798960879095fc60,0x8810960c7f095fc,0xf1e4257f174570d2,0x873c95fc60174347,0x2087f095fc764960,0x404f0437f1cf600d,0xd1fc79149347f149,0x942901437f1cf5d0,0xc95fc57149347f14,0x7f095fc764960873,0xa437f1cf570d208,0x2e0b0527f1cf525,0x5d0e03350dfc524e,0xb85273d49404d1cf,0x1cf570e0334]) (lf 39 [0x24f0334b81c42b70,0x9cf524e03610dcf5,0x5273d49380cd2e94,0x610dcf570e034ccd,0xd49404d1cf5d0e03,0x4373d49380db4373,0x71013473d743c0e0,0x93473d49428d1cf5,0x495e673c95cf6014,0x2573d74570d1e476,0x7434791cf2573d80,0x91d973c95cf601,0xdcf525013c10dcf6,0x524d1cf5250a4050,0x5c24765cf2573d5c,0xf524e0360d35273d,0x65101380a41d585c,0x743473d74450d1cf,0x50dcf6ec95cf651,0xd494d4d1cf525144,0x65091cf651493473,0x91cf5d1494510dcf,0x290821e585cf5d0,0x404a422949cf524e,0x49cf5d1143473d94,0x73d74380a4235])) (br [v43,v164,v176,v276,v372,v508] (lf 38 [0x25012908d1e42b70,0xd94404cd29149cf5,0x3810dcf5d1143473,0xf174450d1fc65101,0xf6d895cf6316f347,0x1bb257f1945d0d1c,0x347f14945101437f,0xf194524d1fc52535,0x37f055fc73d94347,0xd74347f174525144,0x380cd527f055fc73,0x3d74450d1cf65101,0xf6ec95cf65174347,0x4d1cf525144050dc,0xcf651493473d494d,0xd1494510dcf65091,0x29185cf5d091cf5,0x450d1fc65101380b,0x95fc65174347f174,0xc525144050dfc6ec,0x149347f1494d4d1f,0x157f1cf650d1fc65,0xd1fc5d1494510dfc,0x7f1cf5d0]) (lf 39 [0xf174450b02902b60,0x1cf57114404cd527,0x4d50a4373d5c4d4d,0x51013c0e05273d49,0x4347f174450d1fc6,0x50dfc6ec95fc6517,0x94570d1fc6510a40,0xf095fc76594347f1,0xdfc525354290e087,0x5d0d1fc5d15c4510,0xfc257f1d9257f180,0x37f1bb6014943821,0x1bb257f1945d15c4,0x257f19460174437f,0x95fc76594347f1bb,0x57f1d96ecd2087f0,0x1cf6ed8043821fc2,0x451013c149fc157f,0xd1fc52535347f149,0xc73d94347f194524,0x17452514437f055f,0x7f055fc73d74347f,0xbb347f1cf6517443,0x94510a40549fc73d,0x7f14])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g54 : t6g54.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g55 : BankTree := (br [v49,v63,v72,v164,v251,v362,v508] (br [v43,v205,v216,v257,v309,v329,v463] (lf 38 [0x2535429012902b70,0x4347f194524d1fc5,0x514437f055fc73d9,0x257f1d9257f15c52,0xdfc73d5c34821fc,0xc76495fc571494d5,0x1cf570d2087f095f,0x347f19457149437f,0xe087f095fc76594,0x37f055fc73d94571,0x1fc257f1d973d944,0x821fc247f1d92482,0x55fc73d494d50a52,0xc5d15c52514527f0,0x1d9257f1805d0d1f,0x5d15c43821fc257f,0x805d10dfc157f1cf,0x65cf347f055fc73d,0xc76492087f095fc7,0x4cd2c186087f091f,0x494d4d1cf5251440,0x945101360cd6173d,0x73d4]) (lf 39 [0x2535404d83342b70,0xd5c4510138149cf5,0x4290dcf571353473,0x51013c149cf52535,0x9cf525353473d494,0x3473d494510a4054,0x71494510dcf52535,0xf57091d973c95cf5,0xc95cf571494d50dc,0x42909cf57091d973,0x20310b1c1cf52535,0xcd4385dcf380791,0x14290635273d5c38,0x418c310b5c1cf571,0xc42e7073d943c0a,0x350e1773ce01e460,0xa418d49cf570e03,0xd7525143475d9438,0x50d1cf650e02b50d,0xa418c3c6173d494,0xcf525143473d9438,0xf5d0f02906318185,0xc2f7073d5c404d1c,0xdfc524e0290600f,0x618185cf524e0335,0xc1c1cf524e02908,0x73d49380a41e460,0x524e0290600ec317,0x85cf524e03350dfc,0xdfc524e0290600f1,0xfd85cf524e03350,0x910e475a0e018c48,0x1fc5a0e02])) (br [v49,v63,v99,v164,v251,v426,v463] (lf 38 [0xa8fb290480fc3170,0x1cf5a0e03350dfc5,0x18c5d5273d6a3ecd,0x24e02910e1773ce0,0x9cf524e03350dfc5,0x348e9cf290631814,0xd21273c9647510e0,0x4380a44385dcf3ec,0x174257f16a257f14,0x7f1aa257f194257f,0xfc524fb348f9fc25,0x2514347f149404d1,0xd437f1494a0d1fc5,0x7f1492573d44380c,0x2573d6a2573d5c25,0x942573d802573d74,0x5dcf2573daa2573d,0x473d493ecd23e168,0xd49450d1cf525013,0x3810dcf525283473,0x5a477f0968f73d49,0xf6a0e02906352a3c,0x1c]) (lf 39 [0xa8fb290630fc3170,0x83473d68450d1cf6,0x985cf6a895cf5a92,0xd1cf570e02904410,0x1e4485273d493c0,0x570e03350e1773ce,0x3d943c0a418d49cf,0x10d85cf57114347,0x3350e1773ce01e46,0xe45d11185cf570e0,0xe03350e1773ce01,0x683c0a418d49cf57,0xf5a0e0290795273d,0x8a5273d6a3ecd1c,0x5c3ecd1cf5a8f029,0xf38079174486173d,0x73d5c380cd4385dc,0xe47554e018c6052,0x4380d23a73ca41e5,0xcfb34849cf2591d4,0x7524e02910e1773,0x350dfc524e02b50e,0x1cf55495d7524e03,0x380d64373d5c3ecd,0x5dcf380d84373d49,0x825a3dd9524e0438,0x7918d4a8f1691e0,0xcf2cca44391d6838,0x1de580e03493d])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g55 : t6g55.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g56 : BankTree := (br [v49,v72,v121,v164,v251,v360,v463] (br [v49,v72,v99,v180,v245,v329,v463] (lf 38 [0x84e0290631203170,0xe58c95de58895de5,0x1dd76495d75a095d,0x5a0ec347795c398d,0x5125779503c0d1cf,0x96471673d6825779,0xccd1dd73c95cf5a4,0x1de524f434779493,0x524fb3473d5c3e8d,0xd75a895cf59895dc,0x3d683473d68428d1,0x1de570e02a90e4b7,0x380ad43779493c0d,0xdcf5a8fb3473d68,0x32c10dcf5a8fb2bd,0x91d68380d23e73cb,0xcf3ecd1cf524fa34,0x377949380b143895,0xb34373d493ecb24,0xcf570e934885cf38,0x24f73485dcf3c0d1,0x1db524e02d10dcf5,0x74d493c0d]) (lf 39 [0x24f52d0631203170,0xb3473d493d8d1cf5,0x5a0f03810e2173cf,0x5c3491d68554d247,0x591dd95a0d2475a1,0xd68510f043956472,0x5a0d2475a1493491,0x3491c564716849cf,0x3d493e90e477796a,0xf570d24776496557,0x91dde570fb4391dc,0x2173cd2477656a34,0xd54a17779d934896,0x8fb3473d68380a41,0x6a3eca41d949cf5a,0xf5a8fb290775273d,0x85dcf3ec8a1e549c,0xe034905492909243,0xf5a8fb28d0e1773c,0xd23e73cb32910dc,0x7f059d21673d6838,0x6a095cf5a4964716,0x683c0d1dd73c95cf,0x1cf524fa3473d])) (br [v49,v72,v164,v224,v341,v360,v508] (lf 38 [0xa0fb290791203170,0xf6a895fc5a895cf5,0xd68404d22573c95c,0x4a0d1cf5a1143473,0x683473daa2573d6a,0x80b3439605a3a73d,0xdcf524e93485dcf3,0x3350e1773cfb2d10,0x3d6a3ecd1cf5a0e0,0x93491d68510e0437,0x849cf5a0d2475a14,0x8d2471591c5a1716,0xcf524fa4391dde5a,0x491dde524fb4391d,0xf3491c5a1773d6a3,0x54a2585c9617779c,0x8a5273d493eca420,0x424949cf570fb334,0x380cd437f1493c0a,0xa0e02c0a45273d5c,0xd437f16a3ecd1fc5,0x380d84373d683c0c,0xdcf5a8fb3473d68,0x1fc5a0f0381]) (lf 39 [0xa155380a41203170,0x8347f168570d1fc5,0x4960873c95cf6f96,0x5a8d2087f095fc76,0xf04383e0825821de,0xf6b568347f16a3ec,0x1de5a8d1fc73c95c,0x25821de524fb437f,0x95fc5a95c3483e08,0x5821cf5a8d1fc778,0x52821fc257f1d92,0x2d10dfc524e02ccb,0xa0e03350dfc524fb,0x35273d6a3ecd1cf5,0x3c0d1cf570e0334b,0x3d49380d84373d49,0xdcf570fb334b4527,0x33549cf524fb3610,0xa8fb3473d68380d8,0xdcf570fb3750dcf5,0x554d1cf5a0f03810,0xd1cf5a15c3473d68,0xe7656a34765cf5a0,0xd0dcf5a8fb3c10dd,0x6a570d1de765493e,0x73d])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g56 : t6g56.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g57 : BankTree := (br [v49,v93,v121,v224,v329,v463,v535] (br [v49,v93,v99,v164,v257,v348,v463] (lf 38 [0x3d5c3eccd1203170,0x852765cf5a8d1de7,0x15585cf524fb374d,0x350dfc524e029060,0xc5d15d85cf524e03,0xe02910e1773ce018,0xf524e03350dfc524,0x7f149380a418149c,0x596173d49380cd43,0xa617f149380a4180,0x617f149380a41805,0x173d49380cd1805b,0x73d49380cd1805c6,0x5dcf3807918c5d61,0x52575d49380a4438,0xd5c2573d592573d5,0x895cf60095ed1673,0x93c5a2173c95cf68,0x443c0d1cf524ec34,0x95ed1673d492573d,0xd095cf5a895cf570,0xf65095cf64495cf5,0xa1773c95cf6a495c,0xd5c3ecd24f168f85,0x73]) (lf 39 [0x7101290631743170,0x3473d49428d1cf5,0x73d5c450d1cf5711,0x5c498d1cf5252134,0x373d49380ad4373d,0xbe4385dcf380b04,0xcf524f03473d5c38,0x810dcf570e03350d,0xdd9524d21773cf03,0x91c5a1773d5c3491,0x2185c9617765cf34,0xd54a4773d493c10e,0x795273d49380a41,0xcf52495cf510e029,0xcf57095fc167b459,0x95cf5d095cf5a895,0xa495cf65095cf644,0x48f85a1773c95cf6,0xd493ecd1cf524f03,0x440d1cf525013473,0xd1cf525143473d49,0x9380be4373d49498,0x73d49380cd4373d4])) (br [v49,v96,v99,v164,v224,v329,v519] (lf 38 [0x3d49380791743170,0x285dcf2491c5a177,0x50dfc524e02c0a45,0x493c0d1cf570e033,0x373d49380d84373d,0x149347f1493c0e04,0x764960873c95fc57,0xcf570d2087f095fc,0x27f1cf524f0437f1,0x549cf524e0334b05,0xe04373d49380d833,0xf571493473d493c0,0x5cf57091d973c95c,0xcf570e0290631798,0x173d49380a41e549,0x73d493c0a418c5f6,0x85cf524e02907952,0x23a73ca41e463181,0x849cf2591d44380d,0xb02890e1773cfb34,0xf570fb28d0e3e73c,0xd23e73cac2910dc,0xd7510e0348e9cf2c,0xdb1676059d752495,0x1f11677059]) (lf 39 [0x24e0290631803170,0xf55495cf55096075,0x72573d562591c59c,0xd5c2575d592573d5,0x73d612573d602575,0x2575d742575d6a25,0xaa2575d942573d7d,0x55cf25765cc2575d,0xf85a1775c961e167,0xf56495d7524ec348,0x1cf5a895cf57095c,0x5a8ef3473d493b8d,0x552575d493c0d1cf,0x3d682573d592573d,0x573d802573d6b257,0x516885cf2573d852,0xd552575d493ecd22,0x73d5b2573d592573])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g57 : t6g57.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g58 : BankTree := (br [v49,v96,v99,v224,v329,v520,v583] (br [v49,v96,v99,v175,v224,v362,v463] (lf 38 [0xfb290631803170,0xc3f0d22173c95cf6,0x495d7525013473d5,0x2573d5c428d1cf55,0xe3473d802573d6a,0x575d49450d1cf571,0x5d7525283473d552,0x8e9cf554d1cf5549,0x168e9d973cd24b16,0x95cf510e02b50e3d,0x95fc1675c59cf524,0xa895cf57095cf564,0xf65095cf5d095cf5,0xa1773c95cf6a895c,0xd493b0d23e1687c5,0x3ecd1cf524f03473,0xd1cf525013473d49,0xf525283473d49450,0xd0dcf524e02b90dc,0x1cf524e02b]) (lf 39 [0xa8e02bc631803170,0xf2c10dcf6a895cf5,0x91d44380d1cf524d,0x16845cf258fd4925,0x8c45a2a168945a12,0x3485dcf3ecd23316,0x5dcf450d21773d01,0x2c50e1773d28348,0x524e02c90dcf524e,0xd22173ce02d10dcf,0xf380ba4385dcf3c0,0x73d49380c24385dc,0x552575d49380cd43,0x590dcf570fb3473d,0xce03610dcf524e03,0x5573d4937d0e1773,0x55443810e4776496,0x591c964776496475,0x5483491dd9514d25,0x2591d55524d24776,0x541691dd725951cf,0x247798968f76496])) (br [v49,v96,v117,v164,v224,v345,v463] (lf 38 [0x2149380631803170,0x273d5534a3c5a478,0xf558d2471591c5a1,0x896477655c3491dc,0x3491dd95a8d24777,0x1dd9650d24776574,0x973cd247765aa349,0x61e848961516849d,0x85dde764d25585c9,0x4391e3e2591e1725,0x24f04391dcf524ee,0xc3491dde2591dd95,0x91dcf5a8d24773d5,0x5c3491dd9524fb43,0x65cf3491c5a1773d,0x94050e2185c96177,0x765494510e477654,0x4a47765494a10e47,0x55273d49380a41d1,0x52495cf510e02907,0x81c59fc1675c59cf]) (lf 39 [0x64e0290751803170,0xf5a895cf57095cf5,0x5cf65095cf5d095c,0x85a1773c95cf6a89,0x3c0d1cf524ec348f,0xd1cf524fb3473d49,0xf525143473d49404,0xad4373d494a0d1c,0x49380cd4373d4938,0x373d49380d64373d,0x765291dcf524e04,0x493ecd1cf524e029,0xdd49cf525283473d,0xd6a2573d49380a41,0x290785273daa2573,0x808a1e549cf524e0,0xdcf3808e4385dcf3,0x438f9cf290a24385,0x24fb3473d49380a3,0x44373d494a0d1cf5,0x510e03473d4937ca,0x5149647167f059cf,0xcf51c95cf51895cf,0x1cf52095])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g58 : t6g58.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g59 : BankTree := (br [v49,v96,v121,v164,v251,v329,v508] (br [v49,v96,v121,v164,v224,v427,v463] (lf 38 [0x24e0290791803170,0x4c59d11674059cf5,0x59e11675c59d4167,0x4a258fc59f1167b4,0x3d4c2573d4b2573d,0x573d4e2573d4d257,0x12573d502573d4f2,0xd532573d522573d5,0x73d592573d552573,0x257f16a2573d6825,0x6f2573d6d2573d6b,0x3d80257f1742573d,0x573d8c2573d85257,0x257f1942573d912,0xda82573da32573da,0x1fc1673daa2573]) (lf 39 [0xace0290791803170,0xf72c95cf6ec95cf6,0x5cf73495cf73095c,0xa21168485a1173c9,0x3168c45a2a168945,0x693c5a44168e85a3,0x205a78169885a591,0xf524e1348f9fc25a,0x4e33473d49388d1c,0x3473d49390d1cf52,0x3d49398d1cf524e5,0x93acd1cf524e7347,0xd1cf524ec3473d4,0x2573d5c2573d443c,0x942573d742573d6a,0x5dcf2573daa2573d,0x10fb3493c5a3e168,0x1cf5])) (br [v49,v96,v121,v164,v296,v329,v508] (lf 38 [0x24fb290791803170,0xf5a895cf57095fc5,0x5cf65095cf5d095c,0x85a1773c95cf6a89,0x73d493f0d259168f,0x44404d1cf524fd34,0x3d5c257f1492573d,0x573d742573d6a257,0xf2573daa2573d942,0xa349885a3e1685dc,0x73d49438d1cf5250,0x44450d1cf5251034,0x3d5c257f1492573d,0x573d742573d6a257,0xf2573daa2573d942,0xf349e05a3e1685dc,0x73d49488d1cf5251,0xcf52495cf5112834,0x1]) (lf 39 [0x2528290791803170,0xf5a895cf57095fc5,0x5cf65095cf5d095c,0x85a1773c95cf6a89,0x73d494a4d288168f,0x494d4d23e73d2b34,0xcd23e73d3a3473d,0x23a73d443473d495,0x8e9cf248e9cf524d,0x49380a5439063e25,0x373d49380a64373d,0xa94373d49380a74,0x49380aa4373d4938,0x373d49380ab4373d,0xb04373d49380ad4,0xcf380b44385dcf38,0x373d49380b64385d,0xbe4385dcf380b84,0x49380c24373d4938,0x573d44380cd4373d,0xa2573d5c257f1492,0xd942573d742573d6,0x85dcf2573daa2573])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g59 : t6g59.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g60 : BankTree := (br [v49,v96,v164,v216,v224,v324,v463] (br [v49,v96,v121,v251,v463,v535] (lf 38 [0x3ce0334791803170,0x13473d493ecd23e7,0x73d49450d1cf5250,0xe03610dcf5252834,0x773d4937d0e1773c,0x4d1cf524e83810e4,0x1773cfb3485dcf3a,0x49cf2591d49510d2,0x3d453491c5647168,0xf16849cf524d2477,0x6477789647764968,0x496477b896477909,0xa3c5a477f096477d,0x3491e412591e0825,0x1dcf5a8d24773d5c,0xf650d24773d74349,0xcd24773daa3491dc,0x85c96121585dde73,0x493c10e478f89647,0x773d493ed0e4773d,0x91c5a1]) (lf 39 [0x5dcf3ec791803160,0x44391dcf52501438,0x525284391dcf5251,0x24e02907a5291dcf,0xd49380a41f149cf5,0xcf524e02907d5273,0x273d49380a41f949,0x549cf524e02907f5,0x845273d49380a420,0x421949cf524e0290,0x380cd437f149380a,0x70e03348a5273d49,0x149380a424549cf5,0x5273d49380cd437f,0x8949cf524e0290a0,0xd8437f149380b02,0xe02b0a45273d4938,0xc524e02b50dfc524,0x895fc510e02c10df,0x65095fc5d095fc5a,0x3e7f095fc6a895fc,0x2501347f1493ecd2,0x8347f149450d1fc5,0x524e02e90dfc5252,0x95d7524e03350dfc,0x573d5c3c0d1cf554,0xdcf570fb3473d6a2,0x3590dcf524e03510,0x1cf524e0])) (br [v49,v96,v164,v224,v329,v508,v519] (lf 38 [0x10e0360a41803170,0x57f059cf52495cf5,0x42573d6a2573d5c2,0xdaa2573d942573d7,0x85a211685dcf2573,0x3ecd1cf524f0348f,0xd1cf525013473d49,0xf525283473d49450,0xd1fc5a8f03810dc,0x2573dbe257f15551,0xfc257f1d925821cf,0x64960873d4834821,0x5524d2087f095fc7,0xdcf2573dbe257f15,0x1d725a6c5a081681,0x8968f7649607167f,0x7989608790960877,0x87d496087b895fc,0x2]) (lf 39 [0xf149380a41803170,0x545a0c168205a077,0x1096087f4969b169,0x683e082581c56088,0x54d28f1691c5a101,0xf2573dbe2573dad5,0x8960873d5c347f1c,0x25821cf5a8d1fc77,0x7434821fc257f1d9,0xf095fc764960873d,0x925821cf650d2087,0xdaa34821fc257f1d,0x7f095fc764960873,0x3e1685e0873cd208,0xd23e1685dfc764d2,0xf524f0438fa087f0,0xd5c347f1de25821c,0x437f1cf5a8d1fc73,0x7f15c524fb])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g60 : t6g60.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g61 : BankTree := (br [v49,v96,v205,v224,v329,v463,v597] (br [v49,v96,v176,v224,v329,v463,v655] (lf 38 [0x3d493eca41803170,0x87f095fc76496087,0x501437f1cf570d20,0x257f1d925821cf52,0x21cf5251443821fc,0x3821fc257f1d9258,0x1d925821cf525284,0x334ac52821fc257f,0x80cd2b549cf524e0,0xd49380d64373d493,0x157f1cf524e04373,0xf149380b42c149fc,0xf437f149380b8437,0x380c6437f149380b,0x3d49380c8437f149,0x92573d44380cd437,0xd6a2573d5c257f14,0x73d942573d742573,0x1685dcf2573daa25,0xcf524fb348f85a21,0x25143473d49404d1,0x84373d494a0d1cf5,0x85dcf380d]) (lf 39 [0x3d49380b01803170,0x691c5a177f0968f7,0x45285dfc73cd28f1,0x3c0d1cf570e0334b,0x3d49380d84373d49,0x9cf524e0360b8527,0x5273d49380cd2e94,0x1949cf524e0360bf,0x8cd5273d49380d83,0xe03610dcf524e035,0xf059cf52495cf510,0x573d6a2573d5c257,0xa2573d942573d742,0x23e1685dcf2573da,0x525013473d493ecd,0x283473d49450d1cf,0xf524e036d0dcf525,0x10dcf570e03750dc,0xcf5a895cf570f038,0x55443473d5c3ecd1,0xf520d1d973c95cf5,0xc95cf5554934765c,0x2081679859d773])) (br [v49,v96,v224,v329,v463,v520,v655] (lf 38 [0x3d49380cd1803170,0x6495d715a6c5a557,0xd459ee1679059de7,0x968f1691c59fc167,0x70d1cf55492087f0,0xf5a8d1de16765cf5,0xd1d973d7434765c,0xd973daa34765cf65,0xe3e1685dd973cd1,0x973c95cf571493ed,0xd494050dcf57091d,0xd973d494510dd973,0x3949d973d494a10d,0xd35273d49380d83,0xe035909cf524e036,0x9380dd36149cf524,0x73d49380de4373d4,0x361685dcf524e043,0x1773c928f1691c5a,0x5a3dd973d493814a,0x91e082]) (lf 39 [0x21cf524e01803170,0xf954969b91c968f8,0xdfc764d29ba3c968,0xc9647820968f1691,0x821fc34a3c568f91,0x259564725a3c5a47,0x8f1591e0824a6e8f,0xf570e02908918986,0x4636173d493c0d1c,0x795273d683c0a41c,0xa3ecd1cf6a0e0290,0xd1cf5a1143473da,0x5273daa2573d6a4a,0xc0d1cf570e029089,0x8f02908a5273d493,0x5273d5c4a0d1cf6a,0x50d1cf650f029092,0xe02c0a45273d5c4,0x3473daa3ecd1cf6a,0x3d6a4a0d1cf5a114,0x43c0b34373daa257,0x10dcf571143473d9,0x553810dcf571282d,0x765cf6a0d1cf6a1])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g61 : t6g61.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g62 : BankTree := (br [v60,v96,v99,v164,v251,v329,v463] (br [v49,v121,v164,v197,v224,v329,v463] (lf 38 [0x65aa380a418c3170,0x8450f0437d459de7,0xd1cf5a9283473d6,0x2573d942573d8c5a,0xdde73daa3473da8,0x9650d1cf6a95c3ed,0x10dd973daa34779d,0x68570d1cf5a15545,0xa8d1d973d683473d,0x9d95252843779d95,0x779cf570d1f51677,0xcf6a8d1d973d6a34,0xf650e02ccb052765,0xcb44373d49450d1c,0xcf525283473d943e,0x190dcf524e03150d,0x791c585cf525283,0x6a3ecd1cf5a0e029,0x9380a4224786173d,0x380a4224796173d4,0xa8e02908a5273d49,0x43473d943ecd1cf6,0x73d494a0d1cf5a91,0x49cf524e02908b52,0x83473daa380a4231,0x380a426d49cf5252,0x73d49]) (lf 39 [0x24e0314a41e43170,0xdcf525283190dcf5,0x510d1cf6a9283810,0xd1cf6a1493473da8,0x473da82573d8c5a0,0x1cf6a091cf6a18c3,0x52528437d5cf6a8d,0xaa247d5cf2573daa,0x29079180347073d,0x18c480e5c1cf524e,0x24f0347795c380a4,0x4e02907918185de5,0xb418c480e9c1cf52,0x41e4606173d493c0,0x1203c7073d49380a,0x350dfc524e029060,0xa418d49cf524e03,0xcf5a8fb3473d6838,0xf524e02906317585,0x510e02906318185c,0x1675c59cf52495cf,0xcf57095cf56495fc,0x95cf5d095cf5a895,0xa895cf65095cf5f8,0x48f85a1773c95cf6,0xd493c0d1cf524ec3,0x73])) (br [v63,v96,v98,v164,v224,v329,v463] (lf 38 [0x24fb290631803c70,0x83473d49404d1cf5,0x73d49450d1cf5250,0xe02b50dcf5252834,0xf524e03350dcf524,0x54a4773d493810dc,0x795273d49380a41d,0xd29149cf524e0290,0x524e04373d49380c,0xe033509fc157f1cf,0x418c480f5c1cf524,0x18c606173d6a3eca,0x24fb3473d49380a4,0xe7073d494a0d1cf5,0xcf5a8fb290631203,0xf524e02906318185,0x1cf6a895cf5a895c,0x49380a4110420fdc,0x773ce018c485273d,0x50dfc524e02910e1,0xa418d49cf524e033,0xf525143473d94380,0x73ce018c6010d85c,0xdfc524e02910e17,0x12185cf524e0335,0x404d1fc5d0e02906,0x3d74380cd437f149,0x418d49cf52501347,0x18c5d6173d68404a,0x25013473d74380a4,0x1cf5]) (lf 39 [0x24e0290621803f70,0x549380a418d49cf5,0x73d6f2573d6d2578,0x2573d85257f17425,0xcf2573dcb2573dbb,0x3d743c0d262168a9,0x93f4d1cf5d0fb347,0x495cf511013473d4,0x5a895cf57095fc52,0xcf60095cf5d095cf,0x95cf6a895cf65095,0xd262168f85a1773c,0xf5250e3473d74428,0x1283473d74450d1c,0x3473d494d4d1cf5d,0x24e02d90dcf52543,0xe1773ce02e10dcf5,0x404d1cf5d0e03350,0x1de4524e04373d49,0x94050e4773d74349,0x380a41c54a4773d4,0x3d49380cd437f149,0x7])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g62 : t6g62.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6g63 : BankTree := (br [v93,v99,v109,v164,v224,v348,v463] (br [v67,v72,v121,v164,v224,v329,v468] (lf 38 [0x24e02908d1803f70,0x9cf524e03350dfc5,0x437f149380b82914,0x25013473d74380cd,0x1fc525013810dcf5,0x7f1e4257f174524d,0x437f055fc73d7434,0x49fc157f1cf52501,0xd5273d49380cd2e1,0x524d1cf52501380c,0x7424791cf2573d74,0x8985cf525013373d,0xd85cf524e0290891,0xd1cf5a0e02907118,0x290895273d6a3ec,0x380a422d49cf524e,0x9063120407073d49,0x6318185de524e02,0x48105c1cf524e029,0x6173d49380b418c,0x7073d49380a418c6,0xf600e02906312042,0x1013473d743c0d1c,0x5273d49428d1cf57,0xc0d1cf570e02906e,0xe0290795273d493,0x5273d49404d1cf5d,0xdc1cf524e029086,0x77149380a418c481,0x73d49380b243]) (lf 39 [0x24e0290791204370,0x9cf524e02ad0dd45,0x5273d49380a42054,0x8185cf524e029084,0xd1cf600e0290631,0xcf571013473d743c,0x90795273d49428d1,0xd49404d1cf5d0e02,0xf029063174447073,0x73d5c404d1cf5d0,0x5d0f029063174487,0x606173d5c404d1cf,0x13473d6f380a41e4,0x2907918d85cf5d10,0xc0a424949cf5a101,0x9cf571013473d743,0x4373d68404b02914,0x71013473d743c0b3,0x1cf5a1013c10dcf5,0x73d742573d6f5a0d,0x143779d95d0fb43,0xf5a1553473d68429,0xd683473d68570d1c,0x52779d95a8d1d973,0x4d1cf5d0e02ccb0,0xd743ecb44373d494,0x743eca4228796173,0x9149cf5a9013473d,0x4577073d6f5a0e02,0xd1cf5d0e02906317,0x73d49404])) (br [v96,v99,v164,v224,v370,v463,v473] (lf 39 [0x70e02906d18c5d70,0x95273d493c0d1cf5,0x404d1cf5d0e02907,0xd0e02c0a45273d49,0x4373d49404d1cf5,0x571013473d743c0e,0x743473d74570d1cf,0xc10dd973c95cf601,0xd74524d1cf525013,0x429014373d742473,0x95cf571493473d49,0xb585cf57091d973c,0x1c1cf524e0290791,0x3d6f380a41e46318,0xa404d1cf5d0fb347,0x825273d742573d6,0xa421949cf524e029,0xf525013473d74380,0x73d743c0a422949c,0xb029149cf5710134,0xf5d0fb3473d6f380,0xd742573d6a404d1c,0x3473d743c0b44373,0xd0e02e90dcf57101,0x4373d49404d1cf5,0x5f56f3473d6f554e,0x1d973c95cf]) (lf 39 [0x3d72380a418c6070,0x925799cf5d0d1d97,0x9013c10de416779d,0x43779cf5d0d1cf5a,0x1743473d74570fb,0xa4050dd973c95cf6,0x799cf524d1cf5a90,0x570d1e416779d925,0xd1d973d6a34779cf,0x2d0b052765cf5d0,0x73d49404d1cf5d0e,0xb84373d49380b743,0xf525013473d74380,0x524e0290791b585c,0xd0e0290791b985cf,0x96173d49404d1cf5,0x5273d49380a42087,0x4d1cf5d0e02908a,0x4e0290945273d494,0x49380b729149cf52,0x473d74380b84373d,0x1013810dcf525013,0x3473d6f510d1cf5d,0xd1cf5bc91cf5bd49,0x45250143791cf5d0,0xd7424791cf2573d7,0x73])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t6g63 : t6g63.rows.all (refuses 5 t5_0) = true := by decide +kernel
def t6_0 : BankTree := (br [v43,v49,v99,v164,v289,v401,v463] (br [v27,v43,v205,v257,v276,v404,v463] (br [v27,v43,v72,v99,v257,v336,v583] (br [v27,v43,v49,v164,v224,v404,v507] (br [v23,v49,v96,v205,v251,v329,v463] (br [v23,v43,v60,v164,v224,v404,v508] t6g0 t6g1) (br [v27,v43,v49,v72,v224,v329,v654] t6g2 t6g3)) (br [v27,v43,v49,v205,v276,v463,v627] (br [v27,v43,v49,v164,v309,v443,v508] t6g4 t6g5) (br [v27,v43,v49,v276,v329,v520,v655] t6g6 t6g7))) (br [v27,v43,v99,v164,v276,v372,v493] (br [v27,v43,v72,v224,v372,v508,v656] (br [v27,v43,v72,v168,v224,v372,v508] t6g8 t6g9) (br [v27,v43,v98,v164,v240,v372,v463] t6g10 t6g11)) (br [v27,v43,v117,v164,v257,v404,v463] (br [v27,v43,v99,v272,v306,v463,v535] t6g12 t6g13) (br [v27,v43,v164,v257,v329,v508,v632] t6g14 t6g15)))) (br [v33,v43,v72,v164,v224,v372,v508] (br [v27,v49,v96,v224,v426,v508,v655] (br [v27,v49,v96,v99,v463,v530,v570] (br [v27,v49,v72,v164,v360,v508,v600] t6g16 t6g17) (br [v27,v49,v96,v205,v224,v339,v463] t6g18 t6g19)) (br [v27,v72,v99,v170,v257,v329,v478] (br [v27,v49,v164,v224,v251,v426,v508] t6g20 t6g21) (br [v27,v96,v99,v257,v372,v463,v583] t6g22 t6g23))) (br [v43,v49,v72,v205,v224,v381,v463] (br [v43,v49,v72,v99,v236,v463,v530] (br [v43,v49,v63,v72,v205,v463,v570] t6g24 t6g25) (br [v43,v49,v72,v125,v224,v463,v535] t6g26 t6g27)) (br [v43,v49,v86,v99,v236,v463,v535] (br [v43,v49,v72,v224,v328,v473,v655] t6g28 t6g29) (br [v43,v49,v99,v164,v236,v417,v463] t6g30 t6g31))))) (br [v43,v72,v205,v257,v348,v463,v484] (br [v43,v63,v98,v164,v224,v362,v463] (br [v43,v49,v164,v240,v404,v508,v583] (br [v43,v49,v117,v164,v224,v396,v463] (br [v43,v49,v99,v224,v404,v583,v594] t6g32 t6g33) (br [v43,v49,v141,v205,v224,v348,v463] t6g34 t6g35)) (br [v43,v49,v206,v216,v276,v329,v463] (br [v43,v49,v191,v216,v276,v329,v463] t6g36 t6g37) (br [v43,v60,v99,v164,v224,v401,v463] t6g38 t6g39))) (br [v43,v72,v99,v256,v348,v463,v583] (br [v43,v72,v99,v164,v239,v372,v463] (br [v43,v63,v164,v276,v372,v508] t6g40 t6g41) (br [v43,v72,v99,v164,v367,v463,v587] t6g42 t6g43)) (br [v43,v72,v164,v236,v329,v372,v508] (br [v43,v72,v121,v205,v257,v372,v463] t6g44 t6g45) (br [v43,v72,v176,v205,v257,v362,v463] t6g46 t6g47)))) (br [v49,v72,v99,v164,v224,v353,v478] (br [v43,v99,v164,v262,v266,v404,v463] (br [v43,v99,v112,v164,v240,v329,v463] (br [v43,v96,v99,v164,v257,v329,v471] t6g48 t6g49) (br [v43,v99,v164,v224,v257,v404,v471] t6g50 t6g51)) (br [v43,v113,v134,v205,v224,v329,v463] (br [v43,v99,v205,v240,v257,v404,v463] t6g52 t6g53) (br [v43,v164,v257,v266,v309,v329,v508] t6g54 t6g55))) (br [v49,v96,v121,v205,v224,v463,v574] (br [v49,v96,v99,v164,v251,v384,v463] (br [v49,v72,v205,v251,v348,v463,v478] t6g56 t6g57) (br [v49,v96,v121,v164,v224,v329,v463] t6g58 t6g59)) (br [v49,v99,v164,v224,v426,v473,v478] (br [v49,v96,v164,v251,v329,v463,v520] t6g60 t6g61) (br [v63,v96,v141,v164,v224,v329,v508] t6g62 t6g63))))))
theorem safe6 : Safe 6 t6_0 := certify 5 t5_0 t6_0 safe5 (mergeOK (p := [v43,v49,v99,v164,v289,v401,v463]) (mergeOK (p := [v27,v43,v205,v257,v276,v404,v463]) (mergeOK (p := [v27,v43,v72,v99,v257,v336,v583]) (mergeOK (p := [v27,v43,v49,v164,v224,v404,v507]) (mergeOK (p := [v23,v49,v96,v205,v251,v329,v463]) (mergeOK (p := [v23,v43,v60,v164,v224,v404,v508]) vfy_t6g0 vfy_t6g1) (mergeOK (p := [v27,v43,v49,v72,v224,v329,v654]) vfy_t6g2 vfy_t6g3)) (mergeOK (p := [v27,v43,v49,v205,v276,v463,v627]) (mergeOK (p := [v27,v43,v49,v164,v309,v443,v508]) vfy_t6g4 vfy_t6g5) (mergeOK (p := [v27,v43,v49,v276,v329,v520,v655]) vfy_t6g6 vfy_t6g7))) (mergeOK (p := [v27,v43,v99,v164,v276,v372,v493]) (mergeOK (p := [v27,v43,v72,v224,v372,v508,v656]) (mergeOK (p := [v27,v43,v72,v168,v224,v372,v508]) vfy_t6g8 vfy_t6g9) (mergeOK (p := [v27,v43,v98,v164,v240,v372,v463]) vfy_t6g10 vfy_t6g11)) (mergeOK (p := [v27,v43,v117,v164,v257,v404,v463]) (mergeOK (p := [v27,v43,v99,v272,v306,v463,v535]) vfy_t6g12 vfy_t6g13) (mergeOK (p := [v27,v43,v164,v257,v329,v508,v632]) vfy_t6g14 vfy_t6g15)))) (mergeOK (p := [v33,v43,v72,v164,v224,v372,v508]) (mergeOK (p := [v27,v49,v96,v224,v426,v508,v655]) (mergeOK (p := [v27,v49,v96,v99,v463,v530,v570]) (mergeOK (p := [v27,v49,v72,v164,v360,v508,v600]) vfy_t6g16 vfy_t6g17) (mergeOK (p := [v27,v49,v96,v205,v224,v339,v463]) vfy_t6g18 vfy_t6g19)) (mergeOK (p := [v27,v72,v99,v170,v257,v329,v478]) (mergeOK (p := [v27,v49,v164,v224,v251,v426,v508]) vfy_t6g20 vfy_t6g21) (mergeOK (p := [v27,v96,v99,v257,v372,v463,v583]) vfy_t6g22 vfy_t6g23))) (mergeOK (p := [v43,v49,v72,v205,v224,v381,v463]) (mergeOK (p := [v43,v49,v72,v99,v236,v463,v530]) (mergeOK (p := [v43,v49,v63,v72,v205,v463,v570]) vfy_t6g24 vfy_t6g25) (mergeOK (p := [v43,v49,v72,v125,v224,v463,v535]) vfy_t6g26 vfy_t6g27)) (mergeOK (p := [v43,v49,v86,v99,v236,v463,v535]) (mergeOK (p := [v43,v49,v72,v224,v328,v473,v655]) vfy_t6g28 vfy_t6g29) (mergeOK (p := [v43,v49,v99,v164,v236,v417,v463]) vfy_t6g30 vfy_t6g31))))) (mergeOK (p := [v43,v72,v205,v257,v348,v463,v484]) (mergeOK (p := [v43,v63,v98,v164,v224,v362,v463]) (mergeOK (p := [v43,v49,v164,v240,v404,v508,v583]) (mergeOK (p := [v43,v49,v117,v164,v224,v396,v463]) (mergeOK (p := [v43,v49,v99,v224,v404,v583,v594]) vfy_t6g32 vfy_t6g33) (mergeOK (p := [v43,v49,v141,v205,v224,v348,v463]) vfy_t6g34 vfy_t6g35)) (mergeOK (p := [v43,v49,v206,v216,v276,v329,v463]) (mergeOK (p := [v43,v49,v191,v216,v276,v329,v463]) vfy_t6g36 vfy_t6g37) (mergeOK (p := [v43,v60,v99,v164,v224,v401,v463]) vfy_t6g38 vfy_t6g39))) (mergeOK (p := [v43,v72,v99,v256,v348,v463,v583]) (mergeOK (p := [v43,v72,v99,v164,v239,v372,v463]) (mergeOK (p := [v43,v63,v164,v276,v372,v508]) vfy_t6g40 vfy_t6g41) (mergeOK (p := [v43,v72,v99,v164,v367,v463,v587]) vfy_t6g42 vfy_t6g43)) (mergeOK (p := [v43,v72,v164,v236,v329,v372,v508]) (mergeOK (p := [v43,v72,v121,v205,v257,v372,v463]) vfy_t6g44 vfy_t6g45) (mergeOK (p := [v43,v72,v176,v205,v257,v362,v463]) vfy_t6g46 vfy_t6g47)))) (mergeOK (p := [v49,v72,v99,v164,v224,v353,v478]) (mergeOK (p := [v43,v99,v164,v262,v266,v404,v463]) (mergeOK (p := [v43,v99,v112,v164,v240,v329,v463]) (mergeOK (p := [v43,v96,v99,v164,v257,v329,v471]) vfy_t6g48 vfy_t6g49) (mergeOK (p := [v43,v99,v164,v224,v257,v404,v471]) vfy_t6g50 vfy_t6g51)) (mergeOK (p := [v43,v113,v134,v205,v224,v329,v463]) (mergeOK (p := [v43,v99,v205,v240,v257,v404,v463]) vfy_t6g52 vfy_t6g53) (mergeOK (p := [v43,v164,v257,v266,v309,v329,v508]) vfy_t6g54 vfy_t6g55))) (mergeOK (p := [v49,v96,v121,v205,v224,v463,v574]) (mergeOK (p := [v49,v96,v99,v164,v251,v384,v463]) (mergeOK (p := [v49,v72,v205,v251,v348,v463,v478]) vfy_t6g56 vfy_t6g57) (mergeOK (p := [v49,v96,v121,v164,v224,v329,v463]) vfy_t6g58 vfy_t6g59)) (mergeOK (p := [v49,v99,v164,v224,v426,v473,v478]) (mergeOK (p := [v49,v96,v164,v251,v329,v463,v520]) vfy_t6g60 vfy_t6g61) (mergeOK (p := [v63,v96,v141,v164,v224,v329,v508]) vfy_t6g62 vfy_t6g63))))))
def t7g0 : BankTree := (br [v6,v27,v43,v72,v164,v257,v329,v508] (br [v3,v27,v43,v49,v205,v276,v329,v463] (lf 53 [0x80a40c42b06c0080,0x1fc52514357f1943,0x1214dcf525143351,0x2501357f174380a4,0xdcf5250133511fc5,0x3573d94404a418d4,0x90600c589cf5d114,0x4e033511fc524e02,0x79120310adc5cf52,0xc380cd4485dcf380,0x650f0290635373d5,0x486273d5c450d5cf,0x13573d743c0a418c,0x1e4600c5c5cf5710,0x6c018073d49380a4,0x7f194380a40c42b0,0x1433511fc5251435,0x4380a41214dcf525,0x511fc52501357f17,0xa418d4dcf5250133,0xf5d1143573d94404,0x524e0290600c589c,0xc5cf524e033511fc,0xdcf38079120310ad,0x5373d5c380cd4485,0x50d5cf650f029063,0xa418c486273d5c4,0xcf571013573d743c,0x9380a41e4600c5c5,0xc42b06c028073d4,0x2514357f194380a4,0xdcf5251433511fc5,0x357f174380a41214,0x250133511fc52501,0xd94404a418d4dcf5,0xc589cf5d1143573,0x3511fc524e029060,0x310adc5cf524e03,0xcd4485dcf3807912,0x290635373d5c380,0x73d5c450d5cf650f,0x3d743c0a418c4862,0xc5c5cf57101357,0x8073d49380a41e46,0x4380a40c42b06c03,0x1fc52514357f19]) (lf 53 [0x50cd0c42b06c0380,0xe0290485373d494,0x447f149404d5fc5d,0x90635373d49404cd,0xd74450d5cf651012,0x49380a4180316273,0x173d49380cd447f1,0x73ce01e4480c42b7,0x4dcf570e03351217,0x43573d943c0a418d,0x2906312189cf5711,0x3d5c404d5cf5d0f0,0x4e02907918031717,0x310ac1b01201cf52,0x9450d5fc650e0290,0x73d49450cd447f14,0xd5fc5d0e02904853,0x9404cd447f149404,0x65101290635373d4,0x316273d74450d5cf,0xd447f149380a4180,0xc42b7173d49380c,0x35121773ce01e448,0xa418d4dcf570e03,0xcf571143573d943c,0xf5d0f02906312189,0x317173d5c404d5c,0x1cf524e02907918,0xe0290310ac1b016,0x447f149450d5fc65,0x90485373d49450cd,0x149404d5fc5d0e02,0x5373d49404cd447f,0x50d5cf6510129063,0xa4180316273d744,0x49380cd447f14938,0x1e4480c42b7173d,0x570e0335121773ce,0x3d943c0a418d4dcf,0x312189cf57114357,0x404d5cf5d0f02906,0x9079180317173d5c,0xc1b01a01cf524e02,0xd5fc650e0290310a,0x9450cd447f149450,0x5d0e0290485373d4,0x1fc])) (br [v10,v27,v43,v72,v205,v257,v329,v463] (lf 53 [0x4a41202b06c0680,0xd49404cd447f1494,0xcf65101290635373,0x80316273d74450d5,0xcd447f149380a41,0x480c42b7173d4938,0x335121773ce01e4,0x3c0a418d4dcf570e,0x89cf571143573d94,0x5cf5d0f029063121,0x180317173d5c404d,0x1e01cf524e029079,0x650e0290310ac1b0,0xcd447f149450d5fc,0x290485373d49450,0x7f149404d5fc5d0e,0x635373d49404cd44,0x4450d5cf65101290,0x380a4180316273d7,0x3d49380cd447f149,0xce01e4480c42b717,0xcf570e0335121773,0x573d943c0a418d4d,0x6312189cf571143,0x5c404d5cf5d0f029,0x29079180317173d,0xac1b02201cf524e,0x50d5fc650e029031,0xd49450cd447f1494,0xfc5d0e0290485373,0x4cd447f149404d5,0x101290635373d494,0x6273d74450d5cf65,0x47f149380a418031,0x42b7173d49380cd4,0x121773ce01e4480c,0x418d4dcf570e0335,0x571143573d943c0a,0xd0f02906312189cf,0x17173d5c404d5cf5,0xcf524e0290791803,0x334480c42b02601,0xac1b02a01cf570e,0x50d5fc650e029031,0xd49450cd447f1494,0xfc5d0e0290485373,0x7f149404d5]) (lf 53 [0x4cd1202b06c0a80,0x101290635373d494,0x6273d74450d5cf65,0x47f149380a418031,0x42b7173d49380cd4,0x121773ce01e4480c,0x418d4dcf570e0335,0x571143573d943c0a,0xd0f02906312189cf,0x17173d5c404d5cf5,0xcf524e0290791803,0x1290630ac1b02e01,0x1202b03201cf6510,0x3601cf5710129063,0x650e0290310ac1b0,0xcd447f149450d5fc,0x290485373d49450,0x7f149404d5fc5d0e,0x635373d49404cd44,0x4450d5cf65101290,0x380a4180316273d7,0x3d49380cd447f149,0xce01e4480c42b717,0xcf570e0335121773,0x573d943c0a418d4d,0x6312189cf571143,0x5c404d5cf5d0f029,0x29079180317173d,0xac1b03a01cf524e,0x3e01cf5d11429063,0x57114290630c42b0,0x90310ac1b04201cf,0x149450d5fc650e02,0x5373d49450cd447f,0x4d5fc5d0e029048,0xd49404cd447f1494,0xcf65101290635373,0x80316273d74450d5,0xcd447f149380a41,0x480c42b7173d4938,0x335121773ce01e4,0x3c0a418d4dcf570e,0x89cf571143573d94,0x5cf5d0f029063121,0x180317173d5c404d,0x4601cf524e029079,0x73ce01e4480c42b0,0x90631202b04a0217,0x42b04e01cf5d0f02,0x1cf650f0290630c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g0 : t7g0.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g1 : BankTree := (br [v23,v43,v49,v72,v164,v224,v404,v508] (br [v22,v27,v43,v99,v164,v276,v372,v463] (lf 53 [0x80a40c42b06c1480,0x1fc52514357f1943,0x1214dcf525143351,0x2501357f174380a4,0xdcf5250133511fc5,0x3573d94404a418d4,0x8c480c589cf5d114,0xa41814e17778e01,0x49380cd447f14938,0x4380a418c486273d,0xdc5de52501357797,0x5dcf38079120310a,0x35373d5c380cd448,0x450d5cf650f02906,0xc0a418c486273d5c,0x5cf571013573d743,0x5c380a418c480c5c,0x8189de524f035779,0x601cf524e0290791,0x50e0290310ac1b05,0xd447f149450d5fc6,0x290485373d49450c,0xf149404d5fc5d0e0,0x35373d49404cd447,0x450d5cf651012906,0x8063180316273d74,0x149380a44485dcf3,0x5373d49380cd447f,0x2189cf650e02d063,0xdc5cf525012d0631,0x5dcf38079120310a,0x35373d5c380cd448,0x450d5cf650f02906,0xc0a418c486273d5c,0x5cf571013573d743,0x493c0b418c480c5c,0x9380a41e4606273d,0xc42b06c168073d4,0x2514357f194380a4,0xdcf5251433511fc5,0x357f174380a41214,0x250133511fc52501,0xd49380a41894dcf5,0x1773ce01c4635373,0x4d5cf6ece029112,0x73d944]) (lf 53 [0x50a418c2b06c1680,0xdcf525353573d744,0x447f149380a41c54,0x80316273d49380cd,0xcd447f149380a41,0xa4120436273d4938,0x9380cd447f149380,0x650e0290635373d4,0x606273d49450d5cf,0x13573d74380a418c,0x2908d18d89cf5250,0x20310adc5cf524e0,0xcd4485dcf380791,0xf0290635373d5c38,0x273d5c450d5cf650,0x73d743c0a418c486,0x7118d89cf5710135,0x93c0d5cf570e0290,0x380a41e4716273d4,0x9079180317173d49,0x44810dc5cf524e02,0x178073d49380a41e,0x194380a40c42b06c,0x33511fc52514357f,0x80a41214dcf52514,0x1fc52501357f1743,0x18d4dcf525013351,0xd1143573d94404a4,0x4e0290600c589cf5,0xcf524e033511fc52,0xf38063110310adc5,0x7f149380a44485dc,0x485373d49380cd44,0x4380d63a73ca418c,0xe1717849cf2691d4,0xcec3585dd72687c5,0x4485dcf3ecd61773,0x80794485dcf38075,0x144380a44485dcf3,0x49a07177f149267f,0x5d099fc5a899fc56,0x1fc])) (br [v23,v43,v49,v99,v164,v276,v329,v508] (lf 53 [0x80a4120310ac1780,0xc358f9fc267f1943,0x7f1493ecd5fc524e,0x49450d5fc5250135,0x47f149380ad447f1,0xd492673d44380cd4,0xd59267f05dd71773,0x73d6a2673d5c2673,0x2673d942673d7426,0x493b0d63e1785dcf,0x4d5cf524fb3573d,0x1cf525143573d494,0x38111cf524e03591,0x5e177f09a8f73d49,0x5dfc73cd68f1791c,0x21773ce018c56538,0x33511fc524e02911,0x80631814dcf524e0,0x149380a44485dcf3,0x5373d49380cd447f,0x8d4dcf524e029062,0xa44485dcf380711,0x2673d912673d8c38,0x267f05dd71773d94,0xbb2673daa2673da1,0x50ec359e1cf2673d,0xb3573d943c0d5cf6,0x73d94404d5cf650f,0x44450d5cf5251035,0x1d71773d492673d]) (lf 54 [0x50a418c310ac1780,0xc2673d59267f1494,0xd742673d6a2673d5,0x85dcf2673d942673,0x52520359e05e3e17,0x353573d494a0d5cf,0xf650e02b511cf525,0xcd4473d49450d5c,0xcf525143573d9438,0x50d61773d1438111,0x945112471785dcf6,0x380a41c54e4773d4,0x3d49380cd447f149,0x5cf650e029075537,0x334a45373d49450d,0x251438111cf52514,0x4357f194524d5fc5,0x514447f059fc73d9,0x3354dfc167f1cf52,0x25143473d49450e0,0xce018c480f189cf5,0xfc524e0291121773,0x8d4dcf524e033511,0x5143573d94380a41,0xe02906311189cf52,0x273d49404d5cf5d0,0x73d6f380a418c486,0x7f05dd71773d7426,0x35989cf2673d7e26,0x3d743c0d5cf5d0ec,0x4404d5cf5d0fb357,0xdd71773d492673d4,0x73d59267f05])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g1 : t7g1.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g2 : BankTree := (br [v26,v43,v49,v72,v164,v224,v329,v508] (br [v23,v49,v96,v99,v164,v224,v329,v463] (lf 53 [0x4a418c480ac1780,0x42673d6a2673d5c4,0xdcf2673d942673d7,0x508359885e3e1785,0x4473d74450d5cf52,0x25013573d74380ad,0x5cf5d0e033511cf5,0x404e04473d49404d,0x5e1773d743585dcf,0x391dcf525014491c,0x4d5cf5d0e0290755,0x1334a45373d4940,0xc5250138111cf525,0xd74357f174524d5f,0x52501447f059fc73,0xe03354dfc167f1cf,0xf525013473d49404,0x5d0e02906315989c,0x606273d49404d5cf,0x13573d74380a418c,0x2906d18d89cf5250,0x80a41c54dcf524e0,0xdcf525013573d743,0x3573d94404e02914,0x3d945d0d5cf5d114,0x9451014473dbb267,0x4d5cf525353573d4,0x4473d942573d9452,0x3d742573d7452514,0xe0290630c42e717,0x7173d49450d5cf65,0xc524e02906012031,0xd4dcf524e033511f,0xfb3573d68380a418,0x2906317589cf5a8,0x2906318189cf524e,0x1cf510e0]) (lf 53 [0x80a418c600c41780,0x67f05dd71773d493,0xa2673d5c2673d592,0xd942673d742673d6,0x85dcf2673daa2673,0x3573d493b0d63e17,0x3d493ecd5cf524f0,0x9450d5cf52501357,0x511cf525283573d4,0xe033511cf524e02b,0x773d4938111cf524,0x73d49380a41d54e4,0x4dcf524e02907953,0x4473d49380cd291,0x50dfc167f1cf524e,0x600f1c5cf524e033,0x88073d49380a418c,0xcf38063120310ac1,0x47f149380a44485d,0x635373d49380cd4,0x49450d5cf650e029,0x4380a418c486273d,0x5c5cf525013573d7,0x3d49380a418c600c,0x63120310ac19807,0x1773cfb3585dcf38,0xecd5fc524e029112,0xd49380cd447f1493,0x18d4dcf524fb3573,0x50fb3573d94380a4,0x83573d49450d5cf6,0x2906312189cf5252,0x3d743ecd5cf5d0e0,0x80c5c5cf52501357,0x6273d6a3eca418c4,0x573d49380a418c60,0xd494a0d5cf524fb3,0x63120310ac1a8073,0x85dcf380])) (br [v27,v43,v49,v68,v99,v224,v493,v535] (lf 53 [0x80a4120310ac1a80,0xd447f16a267f1493,0x73d6a2673d49380c,0x99cf650e02906353,0x673d49450d5cf6a8,0xa418c486273d6a2,0xcf525013573d7438,0x8c480c5c5cf5a899,0xc606273d6a3eca41,0x6a2673d49380a418,0xac1b8073daa2673d,0x7f194380a40c42e0,0x1433511fc5251435,0x4380a41214dcf525,0x511fc52501357f17,0xa418d4dcf5250133,0xf5d1143573d94404,0x73ce0110310bd89c,0xd5fc650e02911217,0x9450cd447f149450,0x5d0e0290445373d4,0x485373d49404d5cf,0x291121773ce01b8,0x7f149404d5fc5d0e,0x13573d74380cd44,0x4404a418d4dcf525,0x189cf5d1143573d9,0x4dcf524e0290440c,0x44485dcf38063121,0x380cd447f149380a,0x50e0290635373d49,0x16273d49450d5cf6,0x357f194380a40fc3,0x251433511fc52514,0x194380a410d4dcf5,0x33511fc52514357f,0x90631114dcf52514,0xa47510e0358e9cf2,0x2301785c5e1273c9]) (lf 54 [0x8063110310ac1b80,0x61773cfb3585ded3,0x380674485dcf440d,0x5dcf380794485dcf,0x44485dcf3808a448,0x78549267f144380a,0x5d099fc5a899fc17,0xfc65099fc64499fc,0xf1493ecd63e7f099,0x9440d5fc52501357,0x911fc52514357f14,0xe02f911cf524e02d,0xf510e033511fc524,0xc177b45dcf52499c,0x9cf5a899cf57099f,0x99cf64499cf5d09,0x8f85e1773c99cf65,0x49404d5cf524fb35,0x50d5cf525103573d,0xdcf524e04473d494,0xc5e471785dfc26a3,0x1154e177f1cf35a3,0x80a44485dcf38063,0xd49380cd447f1493,0x1773ce018c465373,0x3511fc524e029112,0x6311d4dcf524e03,0x49380a44485dcf38,0x373d49380cd447f1,0xd121773ce0188485,0xcf288d64185c9018,0x645e3e73ca335911,0x9])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g2 : t7g2.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g3 : BankTree := (br [v27,v43,v49,v72,v164,v224,v326,v508] (br [v27,v43,v49,v72,v99,v224,v493,v535] (lf 53 [0x9063120310ac1b80,0xc26738fb26738e02,0x9cf26905cd26905c,0xe3d178f05e3b178e,0xf179605e4b179005,0xc268e9d2269cc5e5,0xe3e2691e3a268e9f,0x37cd63a73ccd358f,0xe03585dcf2691d44,0x9a8f179205e47510,0x209a4751c9a47518,0x75409a465249a475,0xa475a09a475549a4,0x9a476309a475bc9,0x84c5e1273c9a4773,0xc5e16178545e1417,0xe1a178645e181785,0x178a05e1f1786c5,0x77449a43179085e3,0xa177509a1774c9a1,0x2177849a1775c9]) (lf 53 [0x8063120310ac1b80,0xa268fe172685ded3,0x8d61773ce13591e3,0x1773ce63585dcf38,0x24e83585dcf39cd6,0xa358fd493a4d6415,0x85dcf3acd5cf524e,0x443c0d61773cec35,0x10fb35849cf2691d,0x273c9a465249a475,0x61773cfd358585e1,0x849cf2691d44404d,0x44450d61773d1035,0xe94435849cf2691d,0xf3591e3a524d6478,0x89a3a85c9a3a849c,0x8f8d6478e896478e,0x5dcf380644491e41,0x84485dcf38065448,0x380694485dcf3806,0x5dcf3806a4485dcf,0x54485dcf3806c448,0x290794485dcf3807,0x9a47510e0358e9cf,0x485dcf3ecd61273c,0xa24485dcf3809d4,0x3e73ccd358f9fc29,0xecd5fc524e028d12,0x9cf320a4447f1493,0x37cd63a73ccd358f,0x5dfc510e0357f149,0x7f14526a3c])) (br [v27,v43,v49,v72,v164,v257,v372,v508] (lf 53 [0x80a4120310ac1b80,0x8267f147267f1463,0xdfc177ed49267f14,0xb1781c5e03178005,0x9fc53499fc5289a8,0x99fc53c99fc5389,0x54899fc54499fc54,0xfc56499fc54c99fc,0x99fc5b099fc5a099,0x1499fc5bc99fc5b4,0xc63099fc61899fc6,0x9fc6a899fc64499f,0x499fc73099fc6ec9,0x8e85e117f099fc73,0x4d678179885e5917,0xfc524e3357f14938,0x24e5357f149390d5,0x7357f149398d5fc5,0x7f1493acd5fc524e,0xfc3c0d5fc524ec35,0xa899fc510fb358f9,0xc65099fc5d099fc5,0xd359645e3e7f099f,0x7f144404d5fc524f,0x7f16a26]) (lf 54 [0x4a4120310ac1b80,0xc267f194267f1744,0x149438d662178f9f,0x450d5fc52510357f,0x74267f16a267f144,0xf9fc267f194267f1,0x57f1494a0d678178,0x1494d4d63e7f12b3,0x524d63a7f144357f,0xd63a73dad358e9fc,0x68e9fc258e9fc73c,0x295128c179063e2,0x524e029911fc524e,0x11fc524e029d11fc,0x2a511fc524e02a1,0x524e02a911fc524e,0x11fc524e02ad11fc,0x2d911fc524e02b5,0x524e02f911fc524e,0x121773ce032111fc,0x93ecd5cf524e032d,0x73d49380cc4473d4,0xe03573d4937ccd44,0x5dfc177485dcf510,0x99cf5149a8f1791c,0x2099cf51c99cf518,0x77405dcf52499cf5,0x5c5dd41774c5dd11,0x7b45de1177])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g3 : t7g3.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g4 : BankTree := (br [v27,v43,v49,v72,v224,v324,v508,v655] (br [v27,v43,v49,v72,v205,v251,v329,v508] (lf 53 [0x80cd120310ac1b80,0xb2673d4a268fd493,0xd4d2673d4c2673d4,0x73d4f2673d4e2673,0x2673d512673d5026,0x552673d532673d52,0x3d682673d592673d,0x673d6b267f16a267,0x42673d6f2673d6d2,0xd852673d80267f17,0x73d912673d8c2673,0x2673da3267f19426,0xcc2673dbb2673daa,0x45cf2673dcd2673d,0x5e25178845e12178,0x44178e85e31178a8,0x179885e591793c5e,0x49384d63e7f09a78,0x90d5cf524e33573d,0x5cf524e53573d493,0x524e73573d49398d,0xec3573d493acd5cf,0x785dcf3c0d5cf524,0x73d443ecd63e1]) (lf 53 [0xeccd120310ac1b80,0xa2673d5c267f1493,0xd942673d742673d6,0x45e3e1785dcf2673,0x404d5cf524fd3596,0x5c267f1492673d44,0x3d742673d6a2673d,0x785dcf2673d94267,0xf5250e359885e3e1,0x1143573d49440d5c,0x57099fc52499cf51,0xcf5d099cf5a899cf,0x5e1773c99cf65099,0x3d494a0d678178f8,0x94d4d63e73d2b357,0x4d63a73d443573d4,0x268e9cf258e9cf52,0x3d49380cf449063e,0x24473d49380d0447,0x380d64473d49380d,0x5dcf380d84473d49,0xc26a3dcf524df448,0x4e8381128f1791df,0x3573d494b8d5fc52,0x9a476b49a8f52544,0x49fc26a3c5e3473c,0x91c5e17178])) (br [v27,v43,v49,v72,v224,v508,v535,v577] (lf 53 [0x10e0120310ac1b80,0xf16a3e4726a3dfc5,0xdfc26a3dcf514d68,0x91dad524d68f1791,0x7649a8f178d1cf26,0x8f7909a8f7789a8f,0x5e127f09a8f7b89a,0x9017a3c5e48178d8,0x9a8f8109a8f7f49a,0x3e0f26a3c5e47820,0x5a3e8c26a3e4126a,0xe177f09a8f73d5c3,0x9a8f73d6a3591c5,0xd68f1791c5e177f,0x1785dfc26a3dcf5d,0x8f73d9435a3c5e47,0x8f1791c5e177f09a,0xd61717849cf6b4d6,0x685e0826849fc73c,0xe26a3e17268d2122,0x4d6177f1d235a3e3,0x177f1de3585dfc76,0xf1ee3585dfc790d6,0x8fa177f0d6177]) (lf 54 [0xf0e0120310ac1b80,0xf1791e3e26906177,0xd12477f1493c1128,0x177f09a8f73d493e,0xfc73cd68f1791c5e,0x6a3dcf525014485d,0x9451128f1791dfc2,0xc5e477f09a8f73d4,0x1773ce018c4953a3,0x3511fc524e029112,0x631294dcf524e03,0x49380a44485dcf38,0x373d49380cd447f1,0x1121773ce018c4b5,0x631314dfc524e029,0x9380a44485dcf380,0x73d49380cd447f14,0x121773ce018c4e53,0x33511fc524e0291,0x380a41414dcf524e,0x3ce018c51537f149,0x1fc524e029112177,0x1494dcf524e03351,0x8c535373d49380cd,0x4e0291121773ce01,0xcf524e033511fc52,0x485dcf380631514d,0xcd447f149380a44,0xe018c565373d4938,0xc524e0291121773c,0x14dcf524e033511f,0x14357f194380a416,0xf650e033511fc525,0xc5d5373d49450d5c,0xe0291121773ce018,0xf524e033511fc524,0x8e9cf290631814dc,0x1273c9a47510e035,0x85dcf3ecd6])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g4 : t7g4.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g5 : BankTree := (br [v27,v43,v49,v99,v164,v224,v438,v463] (br [v27,v43,v49,v98,v224,v463,v535] (lf 53 [0x8079180310ac1b80,0x144380a44485dcf3,0x7f174267f16a267f,0x267f1aa267f19426,0xd5fc524fb358f9fc,0xc52514357f149404,0xcd447f1494a0d5f,0x267f1492673d4438,0x742673d6a2673d5c,0x3daa2673d942673d,0xecd63e1785dcf267,0x5cf525013573d493,0x525283573d49450d,0x9a8f73d4938111cf,0xd68f1791c5e177f0,0x18c625385dfc73c,0x73ce01c5121773ce,0x99cf510e02911217,0x99fc177ec5dcf524,0xd099cf5a899cf570,0xf6bc99cf65099cf5,0xe1773c99cf6ec99c,0xcd5cf524f0358f85,0xcf525013573d493e,0x252a3573d49450d5,0xc4473d494d4d5cf5,0x380cd4473d49380c,0x5dcf524e04473d49,0x247178]) (lf 53 [0x3ce0188310ac1b70,0xdcf3806618d4e177,0x4485dcf3806d4485,0x10e0358e9cf29071,0xf3ecd61273c9a475,0x85dcf3808d4485dc,0xa24485dcf3809844,0xf650e9359e1cf290,0xa34485dcf450d5c,0xcf650fb3573d9438,0x25283573d49450d5,0x63e73cbd29111cf5,0x618e03573d9437cd,0x1773d8c267f05dcf,0x2673d8d2691c5dfc,0x912673d902673d8e,0x92267f05ded1773d,0x3d942673d932673d,0x5dd3177445dd0177,0xed177845dd717750,0x962673d95268fc5d,0x3d9a2673d982673d,0x673d9d2673d9c267,0x92673da82673da12,0x9fc1773daa2673da,0x1cf6c499cf6bc9])) (br [v27,v43,v49,v99,v164,v272,v401,v463] (lf 53 [0x80a418c310ac1b80,0xb2673db82673db63,0x9cf72c99fc1773db,0xe2e177b05dea73c9,0x8179e05e77179cc5,0x1359e1fc26a585e8,0x73d94388d5cf650e,0x94390d5cf650e335,0x98d5cf650e53573d,0x5cf650e73573d943,0x650ec3573d943acd,0x912673d8c3c0d5cf,0x3dbb2673daa2673d,0xf630fb359e1cf267,0x9fc65099cf64499c,0xc99cf6ec99cf6a89,0x650fc35a205e7873,0x13573d943f4d5cf,0x5099cf64499cf631,0xf6ec99cf6a899fc6,0xa35a585e7873c99c,0x73d94438d5cf6510,0xcf52499cf5111035,0xcf57099fc177b45d,0x1cf5d099cf5a899]) (lf 54 [0x40a418c310ac1b80,0xf2673d942673d914,0x1359dc5e3e1785dc,0x73d49448d5cf5251,0x44450d5cf5251335,0x452691c5dfc1773d,0x3d472673d462673d,0x773d492673d48267,0x505dd3177445dd01,0x5ded177845dd7177,0x3d4b2673d4a268fc,0x673d4d2673d4c267,0x2673d4f2673d4e2,0xd522673d512673d5,0x73d552673d532673,0x2673d682673d5926,0x6d2673d6b267f16a,0xf1742673d6f2673d,0x673d852673d80267,0x42673d912673d8c2,0xdaa2673da3267f19,0x73dcc2673dbb2673,0x17845cf2673dcd26,0x212])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g5 : t7g5.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g6 : BankTree := (br [v27,v43,v49,v99,v205,v276,v372,v463] (br [v27,v43,v49,v99,v164,v309,v463,v574] (lf 53 [0x50a418c310ac1b80,0x78a85e2517885cf4,0x3c5e44178e85e311,0x5e73179885e59179,0x8817a085e7d179e0,0x78178f9fc26a585e,0x25163573d49454d6,0xb3573d49460d5cf5,0x73d49478d5cf5251,0x94488d5cf5252035,0x2526359e1cf2673d,0x92673d444a0d5cf5,0x9cf57099fc1773d4,0x99cf5d099cf5a89,0x73c99cf6a899cf65,0x9e05e59178f85e17,0x3573d494a8d68817,0x3d494b0d67873d2b,0x94c8d67873d2d357,0x499cf511353573d4,0x73d5c267f05dcf52,0x2673d742673d6a26,0xcf2673dbb2673d94,0x85d]) (lf 53 [0xd4a418c310ac1b80,0x79e05e62178f9cf4,0x43573d4950cd6961,0x9cdcf524d67373d4,0x359cc5e3a73d8c35,0xce3a73cd63a73d94,0xe09a73169e241269,0x5cf650e0295127c9,0x380a64473d49450d,0x11cf525143573d94,0x9450d5cf650e029d,0x73d94380a84473d4,0x143573d94380a944,0xf650e02a911cf525,0xab4473d49450d5c,0xcf525143573d9438,0x50d5cf650e02b511,0xdcf450b04473d494,0x4485dcf450b44485,0x25143573d94380b6,0x21773d142e111cf5,0x2f9121773ce02f51,0x99cf64499ed524e0,0x573d49440d5cf650,0xe033511cf525143,0x65099cf64499cf63,0xcf6ec99cf6a899fc,0x3d943ecd67873c99,0x9440d5cf65101357,0x499cf511143573d4,0x5a899cf57099fc52,0x1cf])) (br [v27,v43,v49,v99,v272,v329,v463,v535] (lf 53 [0x50cd18c310ac1b80,0xf2673d942673d744,0x8359e05e3e1785dc,0x73d494d4d5cf5252,0xe04491dcf650df44,0x773d103573d943a0,0x9cf2691d44450d61,0x4d4d61773d283584,0x9a47631443585dcf,0x591d8c524d647650,0x71785c5e1273d8c3,0x64773d8d3591c5a4,0xc5e301785dcf644d,0x8d85e1273d943591,0x91dd926a3c5e4817,0x2691de42691dde26,0x471785dfc2691dee,0xaa3591e4126a3c5e,0x3dbb3591c5e1773d,0x885dcf3591c5e177,0x5143a1127891c9a7,0x1773d143a511cf52,0x50d61773d143c112,0xdcf450fb4491dcf6,0x650d61773d283585,0x1440512471785dcf,0x91dcf650d61773d]) (lf 54 [0x251018c310ac1b80,0x773c96471785dcf5,0x1124773d49449121,0x49510d61773d2b45,0x5a4717849cf2691d,0x24d64773d453591c,0x77649a8f17849cf5,0xa477909a477789a4,0xc5e477f09a477b89,0x9f2472691e4126a3,0xcf5a8d64773d5c35,0x50d64773d743591d,0x726849cf2591dcf6,0xa478f89a47179061,0x73d494a1127891c9,0x4e4773d494d51247,0x55373d94380a4191,0x1994dcf525142906,0x80cd447f149380a4,0xe0290675373d493,0x447f149450d5fc65,0x25143573d94380cd,0xd49450a41a14dcf5,0xcf650e0290695373,0x906a5373d49450d5,0xd49450d5cf650e02,0xcf650e02906c5373,0x906d5373d49450d5,0x4e033511fc524e02,0x94380a41b94dcf52,0x3511fc52514357f1,0xd49450d5cf650e03,0x1773ce01e4715373,0x1fc510e029112])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g6 : t7g6.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g7 : BankTree := (br [v27,v43,v49,v164,v224,v362,v426,v508] (br [v27,v43,v49,v157,v164,v276,v329,v463] (lf 53 [0x80a41c4310ac1b80,0x4267f16a267ed493,0x1bb267f194267f17,0x524fb358f9fc267f,0x14357f149404d5fc,0x47f1494d4d5fc525,0xcd4473d49380cc4,0x267f1492673d4438,0x742673d6a2673d5c,0x3dbb2673d942673d,0xecd63e1785dcf267,0x5cf525013573d493,0x525353573d49450d,0x9a8f73d4938111cf,0xd68f1791c5e177f0,0x290755385dfc73c,0x73d49450d5cf650e,0x99cf630e02907953,0x67f149450d5fc650,0xd94380cd4473d942,0x2294dcf525143573,0xf1942673d91380a4,0x9450d5cf52510357,0x73d94380cd447f14,0xa42354dcf5251435,0x9380cd447f149380,0x650e0290905373d4,0xcd447f149450d5fc,0x290975373d49450,0x7f149450d5fc524e,0x11fc524e02909853,0x42754dcf524e0335,0x73d94380a]) (lf 53 [0x50a4274310ac1b80,0xe0290a25373d494,0x447f149450d5fc65,0xc0a45373d49450cd,0x149450d5fc650e02,0x357f194380b4447f,0x50e02e111fc52514,0xd447f149450d5fc6,0x380bf447f149380b,0x11fc52514357f194,0x9450d5cf650e0321,0x73d8c380cd4473d4,0xcf52510357f19426,0xf1492673d44450d5,0x673d6a2673d5c267,0xf2673d942673d742,0x8359e05e3e1785dc,0x73d494d4d5cf5252,0xf0357f1943a4e044,0x57f1943ecd5fc650,0x149440d5fc651013,0x5a899fc51114357f,0xfc65099fc5d099fc,0x28359e05e3e7f099,0x57f1944acd5fc525,0x18c510d5fc525353,0x61949357f194267f,0xfc64499fc63099fc,0x99fc6ec99fc6a899,0x57f194570d6787f0,0x1fc6516a3])) (br [v27,v43,v49,v164,v257,v309,v329,v508] (lf 53 [0xa8e0290310ac1b80,0x9fc65174357f1aa5,0x7f194618d5fc6ec9,0x630d5fc167f1cf26,0xfc167f1cf2673dad,0xd5fc167f1cf644d5,0x67f1aa267f1a3650,0x2267f1b02673dad2,0x1d2267f1bb267f1b,0x7f1de267f1d9267f,0x267f1ee267f1e426,0xfe177f5fc267f1ef,0x178205e04177fc5d,0x8f85e311785c5e0f,0x5e781791c5e4117,0x7f1cf6a8d68f17a3,0x167f1cf6ecd5fc16,0xfc359e1fc73cd5fc,0x50e9449e05a788f9,0x149450f0447f1494,0x3ed11fc73d94357f,0xf1494a0d5fc52514,0xf650d5fc65149357,0x51440511fc167f1c,0x1fc52]) (lf 54 [0xd501290310ac1b80,0x5fc65149357f1494,0x111fc167f1cf650d,0x447f059fc73d4944,0x2522357f14947114,0xb357f1494a0d5fc5,0x7f1494b4d5fc5252,0x49510d5fc5253535,0xf1cf2673dad267f1,0x67f15c524d5fc167,0x4267f174267f16a2,0x1b02673dad267f19,0x7f1d226a3dcf267f,0x267f1de267f1d926,0xfc267f1ee267f1e4,0x8178105dfe177f5,0x178f85e171783c5e,0x9f05e781791c5e41,0xd68f17a345e8c17,0xfc73d6a357f1cf57,0x59fc73d74357f059,0xf059fc73d94357f0,0x78f85e177f1cf357,0x9e05a3e7f096781])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g7 : t7g7.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g8 : BankTree := (br [v27,v43,v51,v72,v99,v224,v463,v535] (br [v27,v43,v49,v205,v276,v329,v362,v463] (lf 53 [0x2528290310ac1b80,0x94d511fc167f1cf5,0x4b0537f059fc73d4,0xcd2d14dcf5251433,0x4334b85373d49450,0x380cd2f14dcf5251,0x4dcf525143573d49,0xf5373d49380cd2f5,0x3354dcf52514334b,0x50d34473d49450ce,0xd49450d84473d494,0x4473d49450dd4473,0x11143573d49440e0,0xf57099fc52499cf5,0x9cf5d099cf5a899c,0x85e1773c99cf6509,0x73d494a0d678178f,0x494d4d5cf6512b35,0x24d5cf631443573d,0xc257f1942673d8c5,0x5dee73d943573d8,0x525143a511fc167f,0x11cf525143c111cf,0x94a0d5cf525143ed,0x73d49451014473d4,0x49440d1cf5253535,0x573d49471144473d,0xd494a0d5cf525223,0x4b4d5cf5252b3573,0xd5cf5252f3573d49,0xf525353573d494c0,0x5cf1673d49510d5c,0x73d5c524d]) (lf 53 [0x2514334310ac1b80,0x42673d742673d6a5,0x9cf2673db02673d9,0xde4177785dd91774,0x61785c5dfc177b85,0x791c5e41178f85e3,0xf05a8f179f05e781,0x573d6a2573d5c257,0xf2573d942573d742,0x8349e05a3e1685dc,0x73d494d4d1cf5252,0x9a8f73d49450e053,0xd68f1791c5e177f0,0xc651494485dfc73c,0x444a3c5e471785df,0xc5e471785dfc73d9,0xc5a471685dfc25a3,0x477f1cf5251453a3,0x8f16a3e4726a3c5e,0x3262a3c5a477f096,0x44485dcf38063120,0x380cd447f149380a,0x50e0290635373d49,0x73d49450d5cf6])) (br [v27,v43,v68,v72,v164,v257,v329,v508] (lf 53 [0x8063120330ac1b80,0x149380a44485dcf3,0x5373d49380cd447f,0x50d5cf650e029063,0x63120346273d494,0x49380a44485dcf38,0xf650e029063537f1,0x356273d49450d5c,0xa44485dcf3806312,0x9380cd447f149380,0x650e0290635373d4,0x376273d49450d5cf,0x44485dcf38063120,0x380cd447f149380a,0x50e0290635373d49,0x96273d49450d5cf6,0x4485dcf380631203,0x80cd447f149380a4,0xe0290635373d493,0x6273d49450d5cf65,0x485dcf380631203a,0xcd447f149380a44,0xe0290635373d4938,0x273d49450d5cf650,0x85dcf380631203c6,0xcd447f149380a444,0x290635373d49380,0x73d49450d5cf650e,0xf174380a41203f62,0x33511fc52501357,0x73d49404d5cf5d0e,0x4dcf524e02906253,0x44485dcf3807118d,0x651013573dbb380a,0x353573d74450d5cf,0x9380a41c54dcf525,0x73d49380cd447f14,0xf174380a41204362,0x33511fc52501357,0x73d49404d5cf5d0e,0xd5cf651012906353,0x4120446273d74450,0x7f174380a]) (lf 54 [0x4a4120440ac1b80,0xd49404cd447f1494,0x1773ce01b4635373,0xd099cf5bce029112,0xe099fc177b45dcf5,0x43c0d66273c99cf6,0x4d5cf5d0fb3573d7,0x1773d492673d4440,0x2673d5c267f05ded,0x912673d742673d6a,0x5dcf2673d942673d,0xd110359885e3e178,0x23573d74450d5cf5,0x5d0e02f911cf5253,0xcd4473d49404d5cf,0xf525013573d74380,0xd61773d0138111c,0x40512471785dcf5d,0x80a41b54e4773d49,0xd49380cd447f1493,0xcf5d0e02908a5373,0x34a45373d49404d5,0x50138111cf525013,0x357f174524d5fc52,0x1447f059fc73d74,0x354dfc167f1cf525,0x5013473d49404e03,0xe02906311589cf52,0x273d49404d5cf5d0,0x73d74380a418c466,0x6311d89cf5250135,0x9404d5cf5d0e0290,0x380a4160486273d4,0x7f174])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g8 : t7g8.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g9 : BankTree := (br [v27,v43,v72,v99,v164,v257,v460,v463] (br [v27,v43,v72,v99,v164,v235,v372,v463] (lf 53 [0x4a4160480ac1b80,0xd49404cd447f1494,0xfc5d0e0290605373,0x4cd447f149404d5,0xe0290625373d494,0x5373d49404d5cf5d,0x51121773ce01b463,0xca4289121773ce02,0x3573d743a4d66273,0xd0e028d121773d01,0x13573d743ecd5cf5,0x73cb729111cf5250,0xe03573d7437cd63e,0x9a47177f05dcf5bc,0xc899cf5c499cf5c0,0xf5d099cf5cc99cf5,0x774c5dd1177405dc,0xb45de11775c5dd41,0xd899cf5d49a3f177,0xf5e099cf5dc99cf5,0x9cf5f899cf5e499c,0xc5de273c99cf6e09,0xa621797c5e291778,0x73d74384d6627f09,0x7438cd5cf5d0e235,0x94d5cf5d0e43573d,0x5cf5d0e63573d743,0x73d7439cd]) (lf 53 [0xaca418c480ac1b80,0x5cf5d0ec3573d743,0x989cf2673d6f3c0d,0xfc5d099cf5bcfb35,0x3d743f0d66273c99,0x93fcd5cf5d0fd357,0x4d5cf525003573d4,0x91c5dfc1773d4440,0x2673d462673d4526,0x492673d482673d47,0xd3177445dd01773d,0x177845dd7177505d,0x2673d4a268fc5ded,0x4d2673d4c2673d4b,0x3d4f2673d4e2673d,0x673d512673d50267,0x52673d532673d522,0xd682673d592673d5,0x73d6b267f16a2673,0x2673d6f2673d6d26,0x852673d80267f174,0x3d912673d8c2673d,0x673da3267f194267,0x73dbb2673daa2])) (br [v27,v43,v72,v99,v166,v257,v329,v463] (lf 53 [0x4a418c480ac1b80,0xf2673dcd2673dcc4,0x5178845e1217845c,0x78e85e31178a85e2,0x7c5e591793c5e441,0x5e69179945e62179,0xfc26a585e78179b4,0x3d49408d662178f9,0x9410d5cf52503357,0xd5cf525053573d4,0xcf5d10a3573d4942,0x3d74438d66273c99,0xf5d11035989cf267,0x1742673d6f450d5c,0x5d12235989cf267f,0x2b3573d744a0d5cf,0x573d494c8d66273d,0xd744d4d66273d333,0x73d4435989cf2673,0x6f3597dcf524d65f,0x3d743597c5e3a73d,0x12697e3a73cd63a7,0x2649889a5f1698a4,0x404d5cf5d0e02951,0x3d74380a64473d49,0x7]) (lf 54 [0x4a618c480ac1b80,0xd74380a74473d494,0x3573d74380a84473,0xd0e02a511cf52501,0xa4473d49404d5cf5,0x525013573d74380a,0xd5cf5d0e02ad11cf,0x4380ad4473d49404,0x111cf525013573d7,0x12d1121773d012c,0xf5d0e02d9121773d,0xb74473d49404d5c,0x74380be4485dcf38,0xfd11cf525013573d,0xce0335121773d012,0x73c99fc5d099cf5b,0x13573d743ecd662,0x7099fc52499cf511,0xf5d099cf5a899cf5,0xe1773c99cf65099c,0xd74450d662178f85,0x4491dcf5d0df4473,0x11013573d743a0e0,0xf510d61273c9a475,0xd493591d742691d6,0x17849cf5bcd6475b,0x5c0d6471691c5e17,0x5e1273d743591dcf,0xd926a3c5e48178d8,0x1de42691dde2691d,0x91dee269])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g9 : t7g9.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g10 : BankTree := (br [v27,v43,v72,v164,v205,v257,v463,v535] (br [v27,v43,v72,v108,v164,v257,v329,v463] (lf 53 [0xd0e018c480ac1b80,0x6a3c5e471785dfc5,0xa6285dcf3591e412,0x525013a1126291c9,0x121773d013a511cf,0xf5d0d61773d013c1,0x85dcf404fb4491dc,0x4491c5e1773d7435,0x51014491dcf52500,0x61773d2b3585dcf4,0x849cf2691d49510d,0x73d453591c5a4717,0x8f17849cf524d647,0x9a477789a477649a,0xf09a477b89a47790,0x691e4126a3c5e477,0x64773d5c35992472,0x73d743591dcf5a8d,0xcf2591dcf650d647,0x9a47179061726849,0x51126291c9a478f8,0xa41914e4773d744,0x1290655373d7438,0x4380a419d4dcf525,0x511fc52501357f17,0x49404d5cf5d0e033,0xf52501290685373d,0x73d74380a41a54dc,0xa41a94dcf5250135,0xf525013573d74380,0x73d74380a41b14dc]) (lf 53 [0x4a41b0480ac1b80,0x4e02906d5373d494,0xcf524e033511fc52,0x57f174380a41b94d,0xe033511fc525013,0x5373d49404d5cf5d,0x4d5fc5d0e029071,0xd74380cd447f1494,0x1d54dcf525013573,0x25013573d74380a4,0xd6f380a41e54dcf5,0x52501357f1742673,0xe033511cf5d099fc,0x373d49404d5cf5d0,0x4d5fc5d0e02908a5,0x74380cd447f14940,0x414dcf525013573d,0x501357f174380a42,0xcf5250133511fc52,0x37f149404a424d4d,0x511fc524e0290945,0xa42754dcf524e033,0xf525013573d74380,0x7f174380a42894dc,0x133511fc5250135,0x4380b02914dcf525,0x111fc52501357f17,0x49404d5fc5d0e02d,0x47f149380b7447f1,0x501357f174380b84,0xfc5d0e02fd11fc52,0x80c8447f149404d5,0x1cf525013573d743,0x5d099cf5bce03351,0x492673d44404d5fc,0x3d6a2673d5c267f1,0x73d942673d74267])) (br [v27,v43,v72,v164,v224,v508,v610] (lf 53 [0x4cd290480ac1b80,0x49885e3e1785dcf4,0xf0357f1743a4e04,0x357f1743ecd5fc5d,0x99fc5a899fc51101,0xf099fc65099fc5d0,0xc5d114359885e3e7,0xd44357f1744acd5f,0x524d5fc5d099fc5b,0x5c35989fc267f16f,0x57f1745a8d5fc5d1,0xdad5bcd5fc5d16c3,0xd5fc167f1cf2673,0x267f185267f1805d,0xb02673dad267f194,0xf1bb267f1b9267f1,0x67f1d9267f1d2267,0x5267f1e4267f1de2,0x5fc267f1ee267f1e,0xe05178105dfe177f,0xa1785c5e0f178205,0x791c5e41178f85e2,0x3cd68f17a305e621,0x2628f9fc35989fc7]) (lf 54 [0xf0e0290480ac1b70,0x1fc525013a512627,0x5d0d5fc525013c11,0xf149404fb447f1cf,0xf5d0d5fc5d149357,0x50640511fc167f1c,0x357f149428d5fc52,0xf149450d5fc5250e,0x94ccd5fc5252b357,0xd5fc52535357f14,0x2673dad267f14951,0x5c524d5fc167f1cf,0xf174267f16a267f1,0x673dad267f194267,0x226a3dcf267f1b02,0x1de267f1d9267f1d,0x7f1ee267f1e4267f,0x8105dfe177f5fc26,0x85e171783c5e0817,0xe621791c5e41178f,0x817a3c5e8c179905,0xd6a357f1cf570d69,0x73d74357f059fc73,0xfc73d94357f059fc,0x5e177f1cf357f059,0x8f8])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g10 : t7g10.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g11 : BankTree := (br [v27,v43,v83,v99,v164,v224,v372,v463] (br [v27,v43,v72,v205,v257,v329,v463,v473] (lf 53 [0x3d01290480ac1b80,0x2168f9fc25989fc7,0xd5fc5d149451126,0x2c14dfc167f1cf5d,0x34b45373d49404cd,0x4cd2d54dcf525013,0xe0334b75373d4940,0x9404cd2e14dcf524,0x52501334bf5373d4,0x3d49404ce3354dcf,0x84473d49404d3447,0x404dd4473d49404d,0x3d44404e04473d49,0x673d5c267f149267,0x42673d742673d6a2,0xe3e1785dcf2673d9,0xd5cf5d12b359885,0xcf5bd493573d6f51,0xd5cf5bc95fc5d099,0xf059fc17791cf5d0,0x4473d49404e9447,0x404fb4473d49404f,0x3d49419014473d49,0x9438d5cf5250a357,0xcd5cf525143573d4,0xcf5252f3573d494a,0x25353573d494ccd5,0x43573d494e0d5cf5,0x1493573c59cf5254,0x5d099cf5a899cf57,0xcf6c099cf65099cf,0x1d273c99]) (lf 53 [0x2501334480ac1b80,0x77905dde17765cf5,0xd85e17177f05dee1,0x5e47179045e3e178,0xfc16a3c5e6417988,0x95cf5a895cf57095,0x3c95cf65095cf5d0,0x814e62168f85a177,0xdfc26a3dcf525013,0x1cf35a3c5e471785,0x177f17452512177f,0xcf5d1128f1791c5e,0x968f1791c5e177f1,0x4e8f1691c5a177f0,0xf1791dfc73d49405,0xc25a3c5a8f91c9a8,0x631258a8f1691df,0x49404d5cf5d0e029,0x4380a418c4a6273d,0xd89cf525013573d7,0xd5cf5d0e02906312,0x418c4c6273d49404,0x525013573d74380a,0xd0e02906313989cf,0x16273d49404d5cf5,0x3573d74380a418c5,0x1cf52501])) (br [v27,v43,v98,v164,v224,v372,v463] (lf 53 [0x80a418c530ac1b80,0x9cf525013573d743,0xcf5d0e0290631518,0x8c566273d49404d5,0x5013573d74380a41,0x12906316189cf52,0x273d74450d5cf651,0x73d74380a418c5d6,0x6318189cf5250135,0xc5d099cf5bce0290,0xd743c0d66273c99f,0x404d5cf5d0fb3573,0x5c267f1492673d44,0x3d742673d6a2673d,0x673daa2673d94267,0x59885e3e1785dcf2,0xd744a0d5cf5d1143,0x3573d74380cd4473,0x3d0138111cf52501,0x71785dcf5d0d6177,0x14e4773d49405124,0xe04473d49404cd29,0xc5d149357f149404,0x1fc167f1cf5d0d5f,0x7f059fc73d494051,0xd1cf52501380cd53,0x418c626273d49404,0x525013573d74380a,0x3d49380a41b54dcf,0xdcf524e02906e537,0x3573d74380a41c54,0x80b82914dcf52501,0xd49404e04473d493,0x73c99cf5d1493573,0x73dbb5d0d5e4]) (lf 54 [0xd0e0290620ac1b70,0x5cf5253540511cf5,0x2906618d89cf5249,0x3d49404d5cf5d0e0,0x5cf6510129067537,0x2906d5373d74450d,0x5dcf52499cf510e0,0x99cf57099fc177b4,0x4499cf5d099cf5a8,0xf6e099cf65099cf6,0x358f85e1773c99c,0x73d493ecd5cf524f,0x49440d5cf5250135,0xc8d5cf525143573d,0xd49380be4473d494,0x4473d49380cd4473,0x96471785dcf524e0,0xf380711b94e1773c,0x73dbb380a44485dc,0x74450d5cf6510135,0xbd4dcf525353573d,0x705373d49380a41,0xa41c54dcf524e029,0x673d532675149380,0x267f1742673d6f2,0x662178a9cf2673d8,0x5d0f03573d493acd,0x13573d743ecd5cf,0x7099fc52499cf511,0xf5d099cf5a899cf5,0x1cf6ec99cf65099c])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g11 : t7g11.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g12 : BankTree := (br [v27,v43,v99,v164,v257,v276,v372,v463] (br [v27,v43,v99,v164,v224,v257,v463,v662] (lf 53 [0x4a41c4630ac1b80,0x59885e3e1785dcf4,0xd74450d5cf5250a3,0x2ad11cf5d1353573,0x3ce02e111cf524e0,0x5cf5d0e033512177,0x404e04473d49404d,0xd647791493585dcf,0x3cd6471785dcf5d0,0x1448aa172685de47,0x290795391dcf5250,0x3d74450d5cf65101,0x5cf651012908a537,0x2908d5373d74450d,0x3d49404d5cf5d0e0,0x5cf6510129090537,0x290945373d74450d,0x3d49450d5cf650e0,0x5cf5d0e029098537,0x290a25373d49404d,0x3d74450d5cf65101,0x5cf651012c0a4537,0x404b44473d74450d,0x11cf5d1143573d94,0x9450d5cf650e02dd,0x73dbb380b84473d4,0x74450d5cf6510135,0xf511cf525353573d,0xd49404d5cf5d0e02,0x3573d94404bf4473,0x510133511cf5d114,0x4473d74450d5cf6,0x73d912673d8c404e,0x2673daa267f19426,0x9e1cf2673dbb]) (lf 53 [0x4e0290630ac1b80,0x5cf5d11035a59cf4,0x7f1742673d6f450d,0xcf5d12835989cf26,0xd1353573d494c8d5,0x8524d66273c99cf5,0x99cf6316f3573db,0x5d0d5cf6d899cf65,0x942673d912673d8c,0x3db82673daa267f1,0x2c99fc1773dbb267,0x5a585e7873c99cf7,0xdb8644d5cf6ed803,0x6e0966273d943573,0xbb3573dbb6e4d5cf,0x5e2a177945de473d,0x585e78989cf35988,0x43573d94404e944a,0x651013c111cf5d11,0x743573d74450d5cf,0xed11cf6ec99cf651,0xd74450d5cf651013,0x5d0d5cf5d1283573,0x14473dbb2673d94,0xf6510a3573d94419,0x5103573d94438d5c,0x2673d44450d5cf52,0x6a2673d5c267f149,0x73d])) (br [v27,v43,v99,v164,v257,v404,v463,v577] (lf 53 [0x5101290630ac1b80,0xf2673d942673d744,0x8179885e3e1785dc,0x12b3573d494a0d67,0x3573d494c8d5cf65,0x3d444d4d5cf65133,0x7099fc1773d49267,0xf5d099cf5a899cf5,0xe1773c99cf65099c,0x335a585e62178f85,0x73d8c510d5cf5254,0xcf631493573d9426,0x99fc65099cf64499,0x3c99cf6ec99cf6a8,0xf6515c35a585e787,0xdaa2673d945a8d5c,0x6ec99cf651743573,0xcf64495cf63095cf,0x3daa2673da3650d5,0x673db22673db0267,0x917749cf2673dbb2,0x77b85de4177785dd,0xc45e17177f05def1,0x23e178]) (lf 54 [0x5101290630ac1b80,0x79885e4717905cf6,0xf05a96179e05e641,0x573dbb2573daa257,0xa969889a788f9cf3,0x5354191296169e05,0xcf5253542911cf52,0x24d5cf5253244111,0x44473d742573d745,0x5d1223573d744711,0x2b3573d744a0d5cf,0x573d744b4d5cf5d1,0xd6f510d5cf5d1353,0x5bd493573d742673,0x6273c99fc5d099cf,0xd16a3573d74570d6,0x5d0d5cf5bc95cf5,0xd942673d852673d8,0x73db92673db02673,0x17749cf2673dbb26,0x7945de4177785dd9,0x85e17177f05dee17,0xe47179045e3e178a,0x6179f05e78179885,0x29])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g12 : t7g12.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g13 : BankTree := (br [v27,v44,v49,v72,v205,v224,v329,v463] (br [v27,v43,v113,v121,v164,v257,v329,v463] (lf 53 [0xd114290630ac1b70,0x21698a3e73cd5fc5,0x95cf5d1494a1126,0x4473d494c8d1cf5d,0x25354473d494d533,0x217791cf2673d745,0xf2573d74259905e6,0x65101380cd53989c,0x743573d74450d5cf,0x511cf6ec99cf651,0xd494d4d5cf525144,0x65095cf651493573,0x95cf5d14945111cf,0xf451013814dcf5d0,0xd61773d353585dc,0x45112471785dcf65,0x744491c5e1773d74,0xecd6471785dcf651,0x44054e471785dcf6,0xc96471785dcf5251,0x4773d494d5121773,0x50d24773d9452512,0xd74525145391dcf6,0x6291dcf5d0d24773,0x273d49380a41b866,0x73d49380a41b4676,0x3d49380a41c46c62,0xd49380a41e46d627,0xcf524e02908a5373,0x473d49380cd2914d,0xdfc167f1cf524e04,0x1b989cf524e03350,0x3511fc524e029071,0x791c589cf524e03,0x1cf5d0e029]) (lf 53 [0x4a41e4710ac1b80,0x4e02e0a45373d494,0xcf5d0e033511fc52,0x4e04473d49404d5,0x9fc5d149357f1494,0xd6047f099fc7909,0x40511fc167f1cf5d,0xb8537f059fc73d49,0x33354dcf524e0334,0x404e04473d49380d,0x99cf5d1493573d49,0x4d1cf5d095e473c,0x101334a46273d494,0xcf525353573d4945,0x57f149451013814d,0x194524d5fc525353,0x7f059fc73d94357f,0x74357f1745251444,0xd149447f059fc73d,0x4447f1bb267f1945,0xcd5fc167f1cf6517,0x4054dfc167f1cf6e,0x11fc167f1cf52514,0x47f059fc73d494d5,0x1fc167f1cf651494,0x14dfc157f1cf650d,0xfc167f1cf5d14945,0x89fc157f1cf5d0d1,0x5cf52514404e0335,0x451014373d494d4d,0xc5cf525353473d49,0xdcf38063120310b1,0x7f149380a44485])) (br [v27,v49,v72,v96,v164,v276,v329,v508] (lf 53 [0x80cd120310b01b80,0xe0290635373d493,0x6273d49450d5cf65,0x173d74380a418c48,0x524e0290480c42d7,0x4dcf524e033511fc,0x43573d94380a418d,0x2906312189cf5251,0x80310b9c5cf52501,0xa44485dcf380631,0x49380cd447f14938,0x4380a418c606273d,0xdc5cf525013573d7,0xf149380a4180310b,0x6273d49380cd447,0x7173d49380a41b86,0xf524e02906318030,0x380a41803f0c5c5c,0x3d49380cd447f149,0xd49380a411042627,0x1773ce018c485373,0x3511fc524e029112,0xa418d4dcf524e03,0xcf525143573d9438,0x773ce018c6010d89,0x511fc524e0291121,0x5d11189cf524e033,0x291121773ce018c,0x524e033511fc524e,0xf149380a41814dcf,0x35373d49380cd447,0x3ecd5cf5a0e02906,0xa8e02908a5373d6a,0x86273d493ecd5cf5,0x4485dcf380631744,0x80cd447f149380a4,0xca418c605373d493,0x2691d44380d63a73,0x121773cfb35849cf,0xc5a899fc510e0291,0x9fc65099fc5d099f,0xcd63e7f099fc6a89,0xfc52501357f1493e,0x1]) (lf 54 [0x50a4180480c41b80,0x1fc52528357f1494,0x52499cf510e03351,0xcf5a899cf57099fc,0x99cf65099cf5d099,0xf85e1773c99cf6a8,0x9404d5cf524fb358,0xd5cf525143573d4,0xcf524e04473d494a,0x4e8f1791dfc26a3d,0x24485dcf3ec8a18d,0x73ce035905492909,0x11cf5a8fb28d1217,0x380d63e73cb3291,0xd682677951267795,0xa47177f05dd21773,0xc99cf6a099cf5a49,0x3577949398d5dd73,0x3d493e8d5cf5a0f0,0xc5a899cf5a0fb357,0x62573c99cf6a899f,0x5a1143573d68404d,0xaa2673d6a4a0d5cf,0x605e3a73d683573d,0x34477949380aa449,0x524e93585dcf380b,0xd5d3524e02d111cf,0x773cfb3573d4939c,0xcd5cf5a0e0335121,0x68510e04473d6a3e,0x91d])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g13 : t7g13.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g14 : BankTree := (br [v27,v49,v96,v99,v164,v224,v329,v575] (br [v27,v49,v93,v99,v164,v224,v329,v463] (lf 53 [0x24e018c480c41b80,0xe1273d683591d685,0xa3591c5a471785c5,0x73d493e912477796,0xd647779493ed1247,0x3cd6471785dcf5a8,0x953896172685dde7,0x3ecd5cf5a0e02907,0xa8e02908a5373d6a,0xd447f1493ecd5fc5,0x524fb3573d6a380c,0xf149380a42494dcf,0x45373d49380cd447,0x2d111fc524e02cca,0xa0e033511fc524fb,0x4473d6a3ecd5cf5,0x5a144357f16a3ece,0x68357f168524d5fc,0xf059fc73c99cf6b5,0xf7f099fc7796a357,0x899fc5a9493ed120,0x5a8d60f7f099fc77,0xcd2cd4dfc167f1cf,0xb334b45373d49380,0x3ecdd3354dcf524f,0x3d6a3ece04473d49,0x8524d5cf5a144357,0xd6a3573d682573d6,0xcf5a9493ed11de73,0x89cf5a895de73c99,0x9fc524e029060141,0xcf524e0334601498,0xc524e02906016189,0x589cf524e033511f,0x1cf510e02906317]) (lf 53 [0x80a418c5d0c41b80,0x67f05ded1773d493,0x42673d6a2673d5c2,0xd942673d912673d7,0x85dcf2673da92673,0x3573d493c0d63e17,0x3d49404d5cf524fb,0x9450d5cf52510357,0x911cf525263573d4,0xe033511cf524e02f,0x773d4938111cf524,0x95385dcf2591c5e1,0x2914dcf524e02907,0x24e04473d49380cd,0x3350dfc167f1cf5,0x2906317989cf524e,0x906317d89cf524e0,0x6118189cf524e02,0xe033511fc524e029,0x9380a41894dcf524,0x73ce0228635373d4,0x123e73ca42891217,0x93ecd5cf524e028d,0x111cf525283573d4,0x44380d5cf524df29,0x452691c5dfc1773d,0x3d472673d462673d,0x773d492673d48267,0x505dd3177445dd01,0x1ed177845dd7177])) (br [v27,v49,v96,v99,v164,v230,v329,v463] (lf 53 [0x80a418c600c41b80,0xb2673d4a268fd493,0xd4d2673d4c2673d4,0x73d4f2673d4e2673,0x2673d512673d5026,0x552673d532673d52,0x3d682673d592673d,0x673d6b267f16a267,0x42673d6f2673d6d2,0xd852673d80267f17,0x73d912673d8c2673,0x2673da3267f19426,0xfc1773daa2673da8,0x99cf6ec99cf6ac99,0x3499cf73099cf72c,0x78485e1173c99cf7,0xc45e2a178945e211,0x5e44178e85e33178,0x78179885e591793c,0xe1358f9fc26a205e,0x573d49388d5cf524,0xd49390d5cf524e33,0x1cf524e53573]) (lf 54 [0x98a418c600c41b80,0x5cf524e73573d493,0x524ec3573d493acd,0x5c2673d443c0d5cf,0x3d742673d6a2673d,0x673daa2673d94267,0x593c5e3e1785dcf2,0x9fc52499cf510fb3,0x99cf5a899cf5709,0x6a899cf65099cf5d,0x178f85e1773c99cf,0xfd3573d493f0d659,0x673d44404d5cf524,0xa2673d5c267f1492,0xd942673d742673d6,0x85dcf2673daa2673,0x5250a359885e3e17,0x103573d49438d5cf,0x673d44450d5cf525,0xa2673d5c267f1492,0xd942673d742673d6,0x85dcf2673daa2673,0x52522359e05e3e17,0x492673d444a0d5cf,0x99cf57099fc1773d,0x1cf5a8])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g14 : t7g14.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g15 : BankTree := (br [v27,v49,v96,v140,v205,v224,v329,v463] (br [v27,v49,v96,v99,v224,v329,v494,v583] (lf 53 [0xa0a418c600c41b80,0xa2673d942673d744,0xe3e1785dcf2673da,0xcd5cf5252935a205,0xcf52535358f9cf4a,0x3d443573d4950cd5,0xf258e9cf524d63a7,0xa5449063e268e9c,0x49380a64473d4938,0x473d49380a74473d,0xaa4473d49380a94,0x49380ab4473d4938,0x473d49380ad4473d,0xb44485dcf380b04,0x49380b64485dcf38,0x485dcf380b84473d,0xcd4473d49380be4,0x267f1492673d4438,0x742673d6a2673d5c,0x3daa2673d942673d,0xecd63e1785dcf267,0x5cf525013573d493,0x525283573d49450d,0x124773d4937d11cf,0xf3a4d5cf524e8381,0xd61773cfb3585dc,0x17849cf2691d4951,0x4773d453591c5a47,0x9a8f17849cf524d6,0x909a477789a47764,0x2477]) (lf 53 [0x24e018c600c41b80,0xc2691df52691dee5,0x6479049a8f1791df,0x73d6a3591dcf570d,0x943591dcf5d0d647,0x591dcf6a8d64773d,0x7268485a17779cf3,0x4f04491e3e2691e1,0xcf524fb4491dcf52,0x121773c96471785d,0x9451124773d49405,0x73d494a1124773d4,0x3d49380a41914e47,0xdcf524e029065537,0x447f149380a419d4,0x90685373d49380cd,0xa41a54dcf524e02,0xe02906a5373d4938,0x9380a41b14dcf524,0x524e02906e5373d4,0x4dcf524e033511fc,0xd447f149380a41c5,0x290755373d49380c,0x80a41e54dcf524e0,0xc267f1492673d443,0xd742673d6a2673d5,0x73daa2673d942673,0x3c0d63e1785dcf26,0xd5cf524fb3573d49,0xf525143573d49404,0xcd4473d494a0d5c,0xcf524e04473d4938,0xc524e02908a5391d,0x14dcf524e033511f,0x7f149380a423])) (br [v27,v49,v96,v164,v224,v329,v494,v508] (lf 53 [0x80cd230600c41b80,0x4e02908d5373d493,0xcf524e033511fc52,0x47f149380a42414d,0x9d5373d49380cd4,0xa42894dcf524e029,0x9380cd447f149380,0x524e02c0a45373d4,0x11fc524e02d111fc,0x2fd11fc524e02e1,0x524e031911fc524e,0x11cf524e032111fc,0xc52499cf510e0335,0x9cf5a899cf57099f,0x899cf65099cf5d09,0x8f85e1773c99cf6a,0x493ecd5cf524f035,0x50d5cf525013573d,0x1cf525283573d494,0x38111cf524e03611,0xf1493c0d5fc524e9,0x9404d5fc524fb357,0xd5fc52514357f14,0xfc5252b357f1494a,0x3dad267f149510d5,0x24d5fc167f1cf267,0x4267f16a267f15c5,0x1aa267f194267f17,0x7f1b02673dad267f,0x7489a8f17821cf26,0xfc77899fc76499fc,0x1fc79099]) (lf 54 [0x24e0290600c41b80,0xc267f1f5267f1ee5,0x8178105dfe177f5f,0x785c5e101783c5e0,0x305e47179045e3e1,0x57f1cf570d68f17a,0x4357f059fc73d6a3,0xd94357f059fc73d7,0x73daa357f059fc73,0x177f1cf357f059fc,0xf0448f9fc258f85e,0xf524fb447f1cf524,0xd4940511fc167f1c,0x52514447f059fc73,0x494a111fc167f1cf,0x34b0537f059fc73d,0xcd2d14dcf524e03,0xe0334b85373d4938,0x9380cd2fd4dcf524,0x524e0334c65373d4,0x3d49380ce3354dcf,0x84473d49380d3447,0x380dd4473d49380d,0x3d49380de4473d49,0x3573d493a4e0447,0x73d493ecd5cf524f,0x49450d5cf5250135,0xacd5cf525283573d,0x5cf5252f3573d494,0x73d49510d])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g15 : t7g15.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g16 : BankTree := (br [v27,v67,v96,v99,v164,v224,v372,v463] (br [v27,v49,v99,v164,v179,v276,v329,v463] (lf 53 [0x10e0334600c41b70,0xa2673d5c524d5cf5,0xd942673d742673d6,0x73db02673daa2673,0x7785dd917749cf26,0x5df5177b85de417,0xe3e178d85e17177f,0xc16a3c5e47179045,0x5cf5a895cf57095f,0x895cf65095cf5d09,0x8f85a1773c95cf6a,0x49404d1cf524fb34,0xa0d1cf525143473d,0x1cf524e05373d494,0xa3e4726a3c5e477f,0xa3c5a477f0968f16,0x3d49380a42246262,0xd68380a41c463627,0x2254dcf5a8fb3573,0x908a5373d49380a4,0xd943ecd5cf6a8e02,0x4a0d5cf5a9143573,0x24e02908b5373d49,0xdaa380a42314dcf5,0x2494dcf525283573,0x25143573d94380a4,0xd49380a426d4dcf5,0xcf650e02cca45373,0x1]) (lf 53 [0x50b3290630c41b80,0xd943ecb44473d494,0x31511cf525283573,0x252831911cf524e0,0x5cf6a8fb38111cf5,0x5a9283573d68450d,0xa8510d5cf6a899cf,0xa0d5cf6a1493573d,0x82673d942673d8c5,0x95cf6a18c3573da,0x17779cf6a8d5cf6a,0xd5cf5a9143ed11f5,0xf6a9493573d6a4a0,0xdaa2673d945a8d5c,0x73c99cf6a9943573,0x2845111cf6a895de,0x573d68510d5cf5a9,0x5cf5a095cf5a1493,0x5252844779cf5a8d,0xcf2673daa2673d6a,0x95cf5a895f517779,0x418c600cdc5cf6a8,0x180347173d49380a,0xddc5cf524e029063,0x73d49380a418c600,0x24e0290631203971,0x4e02906318189de5,0xb418c480e9c5cf52,0x418c606273d49380,0x1803c7173d49380a,0xfdc5cf524e029063,0x73d74380a418c600,0x48109c5cf5250135,0x13573d74380a418c,0x380a41b94dcf5250,0x9063120437173d49,0x4e02ad11d4524e02,0x49380a41b14dcf52,0x73d])) (br [v27,v96,v99,v164,v257,v329,v362,v463] (lf 53 [0x80a418c6010c1b80,0x5cf525013573d743,0x74380a418c5d111c,0x21c5cf525013573d,0x73d74380a418c5d1,0x6318189cf5250135,0x43ecd5cf5bce0290,0x99cf5a9013573d7,0xfb2908a18d89cf5d,0x373d6a404d5cf5d0,0x4d5cf5d0e0290925,0xe02cca45373d4940,0x473d49404d5cf5d0,0x4e04473d743ecb44,0xcf5bd683573d6840,0xa9013ed11cf5d099,0x43573d745a8d5cf5,0x5a14440511de73d7,0x682573d68524d5cf,0x75c5de73d6a3573d,0x73d49380a41b4631,0xd5cf52501380a453,0x473d742573d74524,0x463181c5cf525013,0x6e5373d49380a41b,0x9404d5cf5d0e0290,0x5d0e02908a5373d4,0x945373d49404d5cf,0x42914dcf524e0290,0x525013573d74380b,0x11cf524e02dd11cf,0x9404d5cf5d0e02e1,0x73d743ece04473d4,0xcf5d099cf5a90135,0xbd493573d6f510d5,0xf5d0d5cf5bc95cf5,0x1493ed11e417779c,0x1cf5d095cf5d]) (lf 54 [0x2501290631801b80,0xf2673d742673d6a5,0x5cf5a895e417779c,0xc42b07201cf5d09,0x91121773ce018c48,0x4e033511fc524e02,0x94380a418d4dcf52,0x2189cf525143573d,0x4d5cf5d0e0290631,0x63180317173d4940,0xb07601cf524e0290,0x1773ce018c480c42,0x3511fc524e029112,0xa418d4dcf524e03,0xcf525143573d9438,0xf5d0e02906312189,0x317173d49404d5c,0x1cf524e02906318,0xce018c480c42b07a,0xfc524e0291121773,0x8d4dcf524e033511,0x5143573d94380a41,0xe02906312189cf52,0x173d49404d5cf5d0,0x524e029063180317,0x8c480c42b07e01cf,0x4e0291121773ce01,0xcf524e033511fc52,0x573d94380a418d4d,0x6312189cf525143,0x49404d5cf5d0e029,0x3120310ac208073d,0x380a44485dcf3806,0x3d49380cd447f149,0x5cf650e029063537,0x18c486273d49450d,0x25013573d74380a4,0xa418c600c5c5cf5,0x310ac218073d4938,0x44485dcf38063120,0x380cd447f149380a,0x50e0290635373d49,0x86273d49450d5cf6,0x3573d74380a418c4,0x8c600c5c5cf52501,0xc238073d49380a41,0x5dcf38063120310a,0x8])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g16 : t7g16.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g17 : BankTree := (br [v43,v49,v63,v68,v205,v224,v329,v463] (br [v42,v43,v49,v72,v99,v224,v463,v535] (lf 53 [0x80a4120310ac2380,0xd49380cd447f1493,0xcf650e0290635373,0x8c486273d49450d5,0x5013573d74380a41,0x480c42b09601cf52,0x291121773ce018c,0x524e033511fc524e,0x3d94380a418d4dcf,0x312189cf52514357,0x404d5cf5d0e02906,0x9063120317173d49,0x6318189de524e02,0x2b09a01cf524e029,0x21773ce018c480c4,0x33511fc524e02911,0x80a418d4dcf524e0,0x9cf525143573d943,0xcf5d0e0290631218,0x20317173d49404d5,0x189de524e0290631,0x1cf524e02906318,0xce018c480c42b09e,0xfc524e0291121773,0x8d4dcf524e033511,0x5143573d94380a41,0xe02906312189cf52,0x173d49404d5cf5d0,0x524e02d063120317,0x24e02906318189cf,0xc480c42b0a201cf5,0xe0291121773ce018,0xf524e033511fc524,0x73d94380a418d4dc,0x6312189cf5251435,0x9404d5cf5d0e0290,0x2d063120317173d4,0x906318189cf524e0,0x42b0a601cf524e02,0x121773ce018c480c,0x33511fc524e0291,0x380a418d4dcf524e,0x89cf525143573d94,0x5cf5d0e029063121,0x1c4636273d49404d,0x20317173d49380a4,0x189cf524fb290631,0xc5cf524e02906318,0xd49380a418c4810d,0x73]) (lf 53 [0x8063120310ac2a80,0x149380a44485dcf3,0x5373d49380cd447f,0x50d5cf650e029063,0xa418c486273d494,0xcf525013573d7438,0xf524e02907118d89,0x380a418c600c5c5c,0x9063120437173d49,0x42e0ae01cf524e02,0x121773ce01e4480c,0x418d4dcf570e0335,0x571143573d943c0a,0xd0f02906312189cf,0xf7173d5c404d5cf5,0xcf570e0290440c42,0xe4485373d493c0d5,0xe0335121773ce01,0x943c0a418d4dcf57,0xfd89cf571143573d,0x14dcf524e0290440,0xa44485dcf3806312,0x9380cd447f149380,0x650e0290635373d4,0x486273d49450d5cf,0x3573d80380a418c,0x73d5c404d5cf5d0f,0xa41b94dcf5250a35,0xf524f03573d5c380,0x73d74380a41e54dc,0xa42194dcf5250135,0x3120307173d49380,0x3c0d5cf570e02906,0x24e0290795373d49,0xa41103b0c5c5cf5,0xe018c485373d4938,0xc524e0291121773c,0xd4dcf524e033511f,0x143573d94380a418,0x18c480f189cf525,0x524e0291121773ce,0x4dcf524e033511fc,0x43573d94380a418d,0x18c440fd89cf5251,0x24e0291121773ce0,0x1fc5])) (br [v43,v49,v63,v99,v164,v276,v404,v463] (lf 53 [0x80cd1103f0c42b80,0xca418c485373d493,0x2691d44380d63a73,0x121773cfb35849cf,0x291121773ce01e5,0x99fc5a899fc510e,0x7f099fc65099fc5d,0x1357f1493ecd63e,0x47f149450d5fc525,0x1492673d44380cd4,0x73d6a2673d5c267f,0x2673d802673d7426,0x3e1785dcf2673d94,0x25013573d493ecd6,0x4473d49450d5cf5,0x85dfc26a3dcf524e,0x7f1cf35a3c5e4717,0x5dcf380631814e17,0xd447f149380a4448,0x290625373d49380c,0x807118d4dcf524e0,0xd8c380a44485dcf3,0x7f1942673d912673,0x2673dbb2673daa26,0xd5cf650f0359e1cf,0xf651013573d943ec,0x5103573d94428d5c,0x2673d44450d5cf52,0x6a2673d5c267f149,0x3d802673d742673d,0x7]) (lf 54 [0x50a418c3f0c42b80,0xe1785dcf2673d944,0x5cf52528359e05e3,0x380cd4473d494d4d,0x11cf525143573d94,0xf650d61773d14381,0xd4945112471785dc,0x49380a41c54e4773,0x373d49380cd447f1,0x111cf52514334a45,0x94524d5fc5251438,0xf059fc73d94357f1,0xc167f1cf52514447,0x73d49450e03354df,0x4810d89cf5251434,0x335121773ce01e4,0x3c0a418d4dcf570e,0x89cf571143573d94,0x21773ce01e448111,0x15d4dcf570e03351,0x80a44485dcf38063,0xd49380cd447f1493,0x1773ce01e4635373,0x5499d7524e029112,0xf57099cf56499cf5,0x22673d80267b45dc,0x64f17885cf2673da,0x510f03573d493b0d,0x267b45dcf52499cf,0x742673d6a2673d5c,0x3d942673d912673d,0x3c5e3e1785dcf267,0x9])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g17 : t7g17.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g18 : BankTree := (br [v43,v49,v72,v99,v164,v224,v341,v583] (br [v43,v49,v68,v164,v224,v348,v463,v508] (lf 53 [0xeca418c440c42b80,0x5cf571013573d5c3,0x571103573d49428d,0x213573d5c450d5cf,0xf524e02b511cf525,0x9121773ce02c111c,0x493c0d5cf570e02f,0x473d5c380cd4473d,0x5493585dcf3c0e04,0x1785dcf570d64776,0x172685dd973cd647,0x391dcf524f044886,0xd5cf570e0290675,0xe0290755373d493c,0x4380a41e54dcf524,0xded1773d492673d4,0xd6a2673d5c267f05,0x73d912673d742673,0x1785dcf2673d9426,0xfb3573d493c0d63e,0x573d49404d5cf524,0xd49450d5cf525103,0x4473d49380be4473,0x24e04473d49380cd,0x773c96471785dcf5,0x73d5c380a42294e1,0xb02914dcf524f035,0xc380cd447f149380,0x111cf524f03573d5,0xf038111cf524e036,0x67f15c524d5fc524,0xc267f1d926821cf2,0x821f]) (lf 53 [0x70e0290440c42b80,0x1cf524f0447f1cf5,0xcf524e0334b0537f,0x473d49380d83354d,0x1493573d493c0e04,0x57095d973c99cf57,0x70e02906311589cf,0x95373d493c0d5cf5,0x11989cf524e02907,0xc0d5cf570e029063,0x4e0290795373d493,0xe02906311d89cf52,0x373d493c0d5cf570,0x189cf524e0290795,0x121773ce018c5712,0x33511fc524e0291,0x380791614dcf524e,0x3d5c380cd4485dcf,0x21773ce01e460537,0x1894dcf570e03351,0x24f03573d5c380a4,0xdcf3807518d4dcf5,0x358e9cf290794485,0xd61273c9a47510e0,0xf380864485dcf3ec,0x85dcf380914485dc,0xb03593dcf290a244,0x5885cf380d63e73c,0xdcf3c0d5cf570e93,0x28d11cf524f73585,0x3d493c0d5cf570e0,0xc29111cf570fb357,0x8e9cf2c0d63e73ca,0x44380d5cf570df35,0x5dd81775d492675d,0x542681c5ddc1776c,0x73d552673d])) (br [v43,v49,v72,v99,v164,v227,v348,v463] (lf 53 [0x80a418c480c42b80,0x72673d562691d553,0xd592673d582673d5,0xd5a267f05dd71773,0x73d5c2673d5b2673,0xc5dd41774c5dd017,0xa3f177b45de11775,0xc99cf57899cf5749,0x58499cf58099cf57,0xcf58c99cf58899cf,0x99cf59499cf59099,0xa899cf59c99cf598,0xf5ec99d75d099d75,0x9cf5f899cf5f499c,0x899d765099cf6009,0x73c99d973099cf68,0x8785e1c177585dd5,0xc5e2c178845e1f17,0xe531793c5e4e1792,0x63e1785dd7269a45,0x570e23573d5c384d,0x1cf]) (lf 54 [0x8ca418c480c42b80,0x5cf570e43573d5c3,0x570e63573d5c394d,0xeb3573d5c39cd5cf,0x673d443b0d5cf570,0x67f05dd71773d492,0xa2673d5c2673d592,0xd942673d742673d6,0x85e3e1785dcf2673,0x3b8d5cf524ed3593,0x99cf524ef3573d49,0x773d443c0d5cf5a8,0xf51899cf5149a471,0x9cf52099cf51c99c,0xdd3177405dcf5249,0xd177845dd7177505,0xb2673d4a268fc5de,0xd4d2673d4c2673d4,0x73d4f2673d4e2673,0x2673d512673d5026,0x552673d532673d52,0x3d682673d592673d,0x673d6d2673d6b267,0x52673d802673d6f2,0x73d8])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g18 : t7g18.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g19 : BankTree := (br [v43,v49,v72,v99,v173,v224,v329,v463] (br [v43,v49,v72,v99,v164,v266,v329,v463] (lf 53 [0xc0a418c480c42b80,0x32673d912673d8c3,0xdbb2673daa2673da,0x73dcd2673dcc2673,0x8845e1217845cf26,0x85e31178a85e2517,0xe4f1792c5e44178e,0x2179685e591794c5,0x6a085e78179a45e6,0x5cf524f1358f9fc2,0x524f33573d493c8d,0xf53573d493d0d5cf,0x573d493d8d5cf524,0xd493e4d5cf524f83,0x55499d7524fb3573,0xcf56c99cf56499cf,0x5e2173c99cf60099,0x3c99cf570fc3593c,0x13573d5c3f4d64f7,0x499cf55499d75250,0x73c99cf60099cf56,0x41cd6691793c5e21,0xd5cf525083573d49,0x73d44428]) (lf 53 [0x28a418c480c42b80,0xa2673d5c2673d494,0xd802673d742673d6,0x85dcf2673d942673,0x45e621793c5e3e17,0x440d5cf5710e359a,0x99d7525143573d5c,0x99cf56499cf554,0x593c5e2173c99cf6,0xd5c488d5cf525213,0x571283593dcf2673,0x353593dcf4acd5cf,0x78f9cf4e8d5cf571,0x93592dcf510d64f1,0x8e9cf554d64b73d4,0x358e9cf570d64b17,0x3a268f45e3a765cf,0x3e412694a3e2692e,0x95125293c9a4b169,0xd493c0d5cf570e02,0x4473d5c380a64473,0x24f03573d5c380a7,0x5cf570e02a111cf5,0x380a94473d493c0d,0x3d5c380aa4473d5c,0x2ad11cf524f0357,0x73d493c0d5cf570e,0xad4485dcf380ac44,0x73d44380])) (br [v43,v49,v72,v99,v205,v257,v348,v463] (lf 53 [0x80ad18c480c42b80,0x67f05dd71773d493,0xa2673d5c2673d592,0xd942673d742673d6,0x85e1f1785dcf2673,0x3c0d5cf524ec358f,0xd5cf524fb3573d49,0xf525143573d49404,0xd11cf524e02b911c,0xcf5a899cf524e02b,0x80d5cf524df2c111,0xf268fd492691d443,0xa178945e1217845c,0x61773cfb358c45e2,0x73d143585dcf404d,0x11cf524e02c51217,0x2d111cf524e02c9,0x85dcf3c0d62173ce,0xf03573d5c380b644,0x173ce02e111cf524,0xba4485dcf3c0d62,0x5c380be4485dcf38,0xfd11cf524f03573d,0xdcf3c0d62173ce02,0x2675d49380cd4485,0x802673d592673d55,0xd64f17885cf2673d,0x773cf03573d493b0,0x1cf570fb358f85e1]) (lf 54 [0x4cd18c480c42b80,0x1cf571143573d5c4,0x36111cf524e03591,0x3d4937d121773ce0,0xf570d6477649a557,0x73d5c3a0e04491dc,0x443c0d61773cec35,0x3cf735849cf2691d,0xa3585dcf428d6177,0x91d55510d61773d3,0x2691dd92691d5c26,0xd647765453595647,0x7555493591dd9520,0x7269505e1f73c9a4,0x9269505e471785dd,0xe082691de626a3dd,0x4d65291c9a8f1791,0x91c5e1717849cf55,0x3591dcf558d64716,0x471787c5e1773d59,0x5e3617849cf570d6,0x9a477649a8f17920,0xb89a477909a47778,0x691c5e177f09a477,0x6477656a3591e412,0x73d803591dd95d0d,0x91c5e17])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g19 : t7g19.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g20 : BankTree := (br [v43,v49,v72,v117,v164,v240,v329,v463] (br [v43,v49,v72,v99,v240,v329,v508,v583] (lf 53 [0x50e018c480c42b80,0x61773dc03591dd96,0x849d92685dd773cd,0x7989a177689a1517,0x1e8489a178209a17,0x2c178845e1f85c9a,0x179485e4f178e05e,0x87c5a56179545e53,0x8c45e2a178962126,0xc9a481791c5e3617,0x764d61775c964f91,0xee2685de42685dde,0x1e172685dfc2685d,0x93c0e84491e3e269,0x85dcf3c0e94473d4,0x471785dcf524ec44,0x3d493b9121773c96,0x61773cfb3c112477,0x73d143585dcf404d,0x443585dcf4acd617,0x1c5e1273c9a47525,0x591dcf514d647169,0xa477649a1273d493,0x89a477909a477789,0x2477b]) (lf 53 [0x24f018c480c42b80,0x72691e412691dfc5,0x8d64773d5c3594a4,0x4773d743591dcf5a,0x49cf2591dcf650d6,0xf89a471790617268,0x93ed124f91c9a478,0x85dcf570d6477654,0x2685dd973cd64717,0x1dd9525014488617,0x9429124773d5c359,0x76549451124773d4,0x645391dcf570d647,0x93c0d5cf570e0290,0x570e0290655373d4,0x675373d493c0d5cf,0x335121773ce01e4,0x380a41a14dcf570e,0x4dcf524f03573d5c,0x3573d5c380a41a5,0x380a41a94dcf524f,0x4dcf524f03573d5c,0x3573d5c380a41b1,0x380791b94dcf524f,0x3d5c380cd4485dcf,0x21773ce01e471537,0x1d54dcf570e03351,0x3d492673d44380a4,0x9a07177f05dd7177,0xa899cf57099cf564,0xf65099cf5d099cf5,0xc358f85e1773c99c,0x1cf524e])) (br [v43,v49,v72,v121,v164,v224,v339,v463] (lf 53 [0xc0a41d4480c42b80,0x5cf524fb3573d493,0x525143573d49404d,0x11cf524e02b511cf,0x35911cf524e0335,0x73d4938111cf524e,0x5385dcf2591c5e17,0xecd5cf524e029076,0x4e0290775373d493,0x1e14dcf5a899cf52,0xec795373d49380a4,0xce0219121773ce01,0x1773ce0229121773,0x41121773ce023912,0xdcf380d641524a42,0x358f9cf290a24485,0x3d493a4d61773ce0,0xb3573d49380a3447,0x524df29111cf524f,0xd21773d44380d5cf,0xcf5149a47177f05d,0x99cf51c99cf51899,0x405dcf52499cf520,0x5dd41774c5dd1177,0x3f177b45de11775c,0x99cf52c99cf5289a,0x3899cf53499cf530,0xf54099cf53c99cf5,0x1cf54899cf54499c]) (lf 54 [0x80a41e4480c42b80,0x92673d552673d533,0x16a2673d682673d5,0x73d6d2673d6b267f,0x267f1742673d6f26,0x8c2673d852673d80,0xf1942673d912673d,0x673daa2673da3267,0xd2673dcc2673dbb2,0xe1217845cf2673dc,0x1178a85e25178845,0x793c5e44178e85e3,0xf09a78179885e591,0x23573d49384d63e7,0x73d4938cd5cf524e,0x49394d5cf524e435,0x9cd5cf524e63573d,0x5cf524eb3573d493,0x510f03573d493b0d,0xcf5a899cf57099cf,0x99cf65099cf5d099,0xd64f178f85e1773c,0x67f1492673d443ec,0x42673d6a2673d5c2,0x73d7])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g20 : t7g20.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g21 : BankTree := (br [v43,v49,v72,v121,v224,v463,v520,v535] (br [v43,v49,v72,v121,v205,v224,v362,v463] (lf 53 [0xeca41e4480c42b80,0xe1785dcf2673d943,0x5cf524fc359645e3,0x511013573d493f4d,0xcf57099fc52499cf,0x99cf5d099cf5a899,0xf85e1773c99cf650,0x573d49428d662178,0xd49440d5cf5250e3,0x52499cf511143573,0xcf5a899cf57099fc,0x99cf65099cf5d099,0xd678178f85e1773c,0xf525283573d49488,0x535358f9cf4acd5c,0x358f9cf4e8d5cf52,0xe9cf524d63a73d44,0x49063e268e9cf258,0xa64473d49380a54,0x49380a74473d4938,0x473d49380a84473d,0xaa4473d49380a94,0x49380ab4473d4938,0x473d49380ad4473d,0xb44485dcf380b04,0x49380b64485dcf38,0x485dcf380b84473d,0xbf4473d49380be4,0x44380cd4485dcf38,0x3d5c267f1492673d,0x7]) (lf 53 [0x80cd1e4480c42b80,0x42673d742673d6a3,0x63e1785dcf2673d9,0x525013573d493ecd,0xd84473d49450d5cf,0xf524df4485dcf380,0x73d493a0e04491dc,0xcf3c0d61773ce935,0x4d61773cfb3585d,0x61773d143585dcf4,0x73d3a3585dcf4acd,0xcf2691d49510d617,0x471691c5e1717849,0x3d493591dcf514d6,0x3c5e48178d85e127,0x691dde2691dd926a,0xc2691dee2691de42,0x826a3c5e471785df,0xd5c3591e412691e0,0x73d6a3591c5e1773,0x1773d743591c5e17,0x5e1773d943591c5e,0xd61773db03591c,0xa17749cf3585dcf7,0x9a177789a177649,0x7f09a177b89a1779,0x217])) (br [v43,v49,v72,v164,v200,v240,v329,v463] (lf 53 [0x3ce01e4480c42b80,0x185c9a121685e087,0x78c45e2a178945e2,0x45e3e178e05e361,0x9a481791c5e44179,0x773d493c112478f8,0xc5e1773d493ed124,0x525014485dcf2591,0x1dcf525144491dcf,0xdcf524e02907a539,0x5373d49380a41f14,0xf94dcf524e02907d,0x7f5373d49380a41,0xa42054dcf524e029,0x290845373d49380,0x380a42194dcf524e,0x3d49380cd447f149,0xdcf570e03348a537,0x447f1493c0a42414,0x90915373d5c380cd,0x4e033511fc524e02,0x5c380a42754dcf52,0x814dcf524f03573d,0xa25373d49380a42,0xe033511fc524e02c,0x473d493c0d5cf570,0xa45373d49380d84,0xe02b511fc524e02b,0xc510e02c111fc524,0x9fc5d099fc5a899f,0xcd63e7f099fc6509,0xfc52501357f1493e,0x80ba447f149450d5,0xd5c380c8447f1493,0x73]) (lf 54 [0xc0c8290480c42b80,0xd49380cd4473d493,0x73d592673d552675,0x17885cf2673d8026,0xf03573d493b0d64f,0xa899cf57099cf510,0xf65099cf5d099cf5,0xf178f85e1773c99c,0x1013573d5c3ecd64,0x3573d49428d5cf57,0x24e035111cf57114,0x1cf524e035911cf5,0x52499cf510e03611,0x2673d5c267f05dcf,0x942673d742673d6a,0x5e211785dcf2673d,0xecd5cf524f0358f8,0x5cf525013573d493,0x3b0e04473d49450d,0x99fc510f0357f149,0x5099fc5d099fc5a8,0x93dcd63e7f099fc6,0x8d5fc5250a357f14,0xfc55544357f1494e,0x99cf6f899fc57099,0xf099fc7649a0873c,0x926821cf520d6087,0x821fc267f1d])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g21 : t7g21.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g22 : BankTree := (br [v43,v49,v72,v164,v257,v348,v463,v508] (br [v43,v49,v72,v164,v224,v362,v508,v520] (lf 53 [0x24e0290480c42b80,0x267f159267f1555,0x1c02673dbe267f18,0xc5e081781dcf267f,0x49a07177f1d726a6,0x77899fc7689a8f76,0xfc7989a087909a08,0x5e077f09a087b899,0x21178305e0917820,0x179545e521793c5e,0x26821fd26a6c5e99,0xf8209a071682204,0xad554d68f1791c5e,0xf1cf2673dbe2673d,0x57f059fc73d59357,0x9fc5d099fc5a95c3,0xc99cf6b499fc6509,0x7f1d226a3c5e0873,0x267f1e4267f1de26,0x3e1785dfc267f1ee,0xcf5a8d647179045e,0x7f1d926821]) (lf 53 [0xa8e0290480c42b80,0x9fc6017435821fc5,0x99fc7649a0873c9,0x357f1cf600d6087f,0x99fc7649a0873d94,0x7885fc73cd6087f0,0x58f85e178209a4f1,0xc358f85e177f1d93,0x5124f8f89a3e821f,0x493b111fc524f03a,0xecf0447f059fc73d,0x5fc52501357f1493,0x6b544357f149450d,0xad524d5fc73c99cf,0x9a8f17821cf2673d,0x9099fc77899fc748,0xe7f099fc7b899fc7,0xf570d647179045e3,0xd5fc73d6a357f1c,0xfc73d94357f1cf5d,0x5e3e1785dfc73cd5,0x24fb448f9fc2593c,0x926821cf267f15c5,0xd5c35821fc267f1d,0xfc5250a40511fc73,0x21cf267f15c524d5,0x821fc267f1d9268])) (br [v43,v49,v72,v205,v216,v224,v404,v463] (lf 53 [0x7101290480c42b80,0x1cf5250a447f1cf5,0x267f15c52514447f,0xfc267f1d926821cf,0xb14dfc73d5c35821,0x4ad5373d49380cd2,0xe035911cf524e033,0xc73d4938111cf524,0x4e02d0b0537f059f,0xfc524e02e111fc52,0x2111fc524e02fd11,0xe033511cf524e03,0x57099fc52499cf51,0xcf5d099cf5a899cf,0x5e1773c99cf65099,0x3d493ecd63e17884,0x9450d5cf52501357,0x85dcf380d84473d4,0xfc26a3dcf524e044,0xcf35a3c5e471785d,0xc380cd2d14e177f1,0x111cf524f03573d5,0xcd2e14dcf524e036,0xf524f03573d5c380,0x94dcf524e036111c,0xbf5373d49380cd2e,0x93c0d5cf570e0334,0x73d49380d84473d4,0x11cf570e0338cd53,0x35911cf570e034d,0x510e036111cf524e,0x267f05dcf52499cf,0x742673d6a2673d5c,0x73d]) (lf 54 [0x80d8334480c42b80,0xe1785dcf2673d943,0x5013573d493ecd63,0x4473d49450d5cf52,0x80dd4473d49380db,0xd5c3a4e04473d5c3,0x3c0d5cf524ec3573,0x5c267f1492673d44,0x3d742673d6a2673d,0x785dcf2673d94267,0xf524f73593c5e3e1,0x1013573d5c3ecd5c,0x3573d49428d5cf57,0x3d5c4acd5cf57114,0x94e8d5cf5712f357,0xd5cf5253b3573d4,0x2673d5c2673d5551,0xd5d973d4835765cf,0x673d592673d55524,0x2673d80267f15c2,0xdda1775dcf2673dc,0x8178845e08177985,0x79545e521793c5e3,0x7779d92675c5a9b1,0x1c5dfc177b85de41,0x28f179])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g22 : t7g22.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g23 : BankTree := (br [v43,v49,v72,v224,v463,v473,v520,v535] (br [v43,v49,v72,v205,v257,v329,v348,v463] (lf 53 [0x24e0334480c42b80,0x92573d5525821fc5,0xc99cf5a95c3573d5,0x60099cf5d099cf5a,0xcf68c99cf65099cf,0x99cf70099cf6c099,0x5dda177645dd273c,0xfc177b85de417778,0x178d85e211785c5d,0x91c5e41178f85e38,0x73d6a35a3c5e4f17,0xcf2673d805d0d5d9,0x3d943573d8025765,0xe1785dd973cd5d97,0xe268845a2185c9a3,0x4f03a5124f1693e3,0x4473d493b0d1cf52,0x25013573d493ecf0,0x93573d49450d5cf5,0xe41178f85e1773d4,0x23e1685dcf2591c5,0x73c99cf571493ed1,0xa40511cf57095d9,0x1cf525]) (lf 53 [0x2501334480c42b80,0xc25765cf2673d5c5,0x73d5c525144473d5,0x5373d5c25765cf26,0x4d4dcf524e0360ce,0xd64373d49380d83,0xe0374d85373d4938,0x773d4938111cf524,0x5a3c5e47178d85e1,0xd493c0e05385dcf2,0x91c5e177f09a8f73,0x4485dfc73cd68f17,0x5dfc26a3dcf57149,0x65cf35a3c5e47178,0x791c5e178209a8f7,0xf9549a9b91c9a8f1,0xdfc764d69ba3c9a8,0xe0826a3c5e471785,0xd68f16a3e472691,0xa3c5e471785e087f,0x2695647268861726,0x8f1691e0825a6e8f,0x1c5e177f1cf57112,0x3c5a8f91c9a8f179,0x3d12471685dfc25a,0x2177f1d97])) (br [v43,v49,v96,v99,v164,v224,v341,v463] (lf 53 [0x65cf380480c42b80,0xa17821fc3585e087,0x4d217820962185c9,0xcf524f05385dfc76,0xf0968f91c9a477f1,0xe0290631258a477,0x5373d493c0d5cf57,0x2989cf524e029079,0xd5cf570e0290631,0xa418c4b6273d493c,0xf524f03573d5c380,0x73d49380a41e54dc,0x3d5c380a418c4c62,0x41e54dcf524f0357,0x18c4e6273d49380a,0x24f03573d5c380a4,0xe02906314589cf5,0x5373d493c0d5cf57,0x4d89cf524e029079,0xd5cf570e0290631,0xe0290795373d493c,0x2906315189cf524,0x73d493c0d5cf570e,0x89cf524e02907953,0xdcf524e029063155,0x6273d49380a41e54,0x675d49380a418c56,0xc3573d5c2673d592,0x73d493c0d5cf524e,0x755373d49380ad44,0x41e54dcf524e0290,0x18c576273d49380a,0x3d91267b549380a4,0xf525103573d94267,0xbe4473d49450d5c,0xa418c586273d4938,0xf571143573d943c0,0x570e02906317589c,0x795373d493c0d5cf,0x318189cf524e0290,0x291121773ce01e46,0x1d7524e0]) (lf 54 [0x80a418c600c42b80,0x2673d592673d553,0x64f17885cf2673d8,0x510f03573d493b0d,0xcf5a899cf57099cf,0x99cf65099cf5d099,0xf85e1773c99cf6a8,0x573d5c3ecd64f178,0xd49428d5cf571013,0x4a0d5cf571143573,0x3d49380ad4473d5c,0xd4485dcf380b0447,0x3c0e04473d5c380c,0xd647765493585dcf,0x3cd6471785dcf570,0x44886172685dd97,0x290755391dcf524f,0x80a41e54dcf524e0,0xc267f1492673d443,0xd742673d6a2673d5,0x73daa2673d942673,0x3c0d63e1785dcf26,0xd5cf524fb3573d49,0xf525143573d49404,0xcd4473d494a0d5c,0xcf524e04473d4938,0x4e1773c96471785d,0xd447f149380b0291,0x524f03573d5c380c,0x11cf524e036111cf,0x1fc524f0381])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g23 : t7g23.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g24 : BankTree := (br [v43,v49,v99,v162,v164,v276,v348,v463] (br [v43,v49,v99,v113,v164,v309,v348,v463] (lf 53 [0x24e0290600c42b80,0x926821cf267f15c5,0xd5c35821fc267f1d,0xfc73d493c111fc73,0x373d49380cd2c14d,0x111cf524e0360cd5,0x5c524d5cf524f038,0x3d5c25765cf2673d,0xd5c380a418c62627,0x1c54dcf524f03573,0x24f03573d5c380a4,0xd49380a41e14dcf5,0xcf524e0290795373,0x473d49380b02914d,0x1493573d493c0e04,0x57095d973c99cf57,0x636273d493c0d1cf,0x3573d5c380a4198,0x3c0a419d4dcf524f,0x4dcf571143573d94,0x3573d5c380a41b5,0x3c0a41b94dcf524f,0x4dcf571143573d94,0x44485dcf380791c5,0x73d552675d49380a,0x2673d802673d5926,0x493b0d64f17885cf,0x7099cf510f03573d,0xf5d099cf5a899cf5,0x9cf6ec99cf65099c,0x64f178f85e1773c9,0x571013573d5c3ecd,0x143573d49428d5cf,0x1cf571]) (lf 53 [0xd4a41c4630c42b80,0xd49380ad4473d5c4,0x4485dcf380b04473,0xc0e04473d5c380cd,0x647765493585dcf3,0xcd6471785dcf570d,0x44886172685dd973,0x90755391dcf524f0,0xd49450d5cf650e02,0xcf630e0290795373,0x99fc65099cf64499,0x3c99cf6ec99cf6a8,0xb3573d943c0d6787,0x73d94404d5cf650f,0x44450d5cf5251035,0x3d5c267f1492673d,0x673d742673d6a267,0xe1785dcf2673d942,0x5cf52528359e05e3,0x380cd4473d494d4d,0x11cf525143573d94,0xf650d61773d14381,0xd4945112471785dc,0x94380a42194e4773,0x294dcf525143573d,0x1143573d943c0a42,0x5c380a42354dcf57,0x414dcf524f03573d,0x1143573d943c0a42,0x94380a42454dcf57,0x614dcf525143573d,0x4f03573d5c380a42,0x943c0a42894dcf52,0x73d])) (br [v43,v49,v99,v164,v224,v276,v329,v471] (lf 53 [0x50a4288630c42b80,0xd94380b04473d5c4,0x2914dcf525143573,0x25143573d94380ac,0x5cf650e02b511cf5,0x380b04473d49450d,0x942673d912673d8c,0x3dbb2673daa267f1,0xf650f0359e1cf267,0x1013573d943ecd5c,0x3573d49440d5cf65,0x99fc52499cf51114,0xd099cf5a899cf570,0x773c99cf65099cf5,0x59e05e3e178845e1,0xd494d4d5cf525283,0x3573d943c0b44473,0x50f02e111cf57114,0xa4473d5c450d5cf6,0x525143573d94380b,0xd5cf570e02f511cf,0x43c0bf4473d493c0,0x511cf571143573d9,0x5c450d5cf650f033,0x573d94380d84473d,0xec38111cf525143,0x2673d8c3c0d5cf65,0xaa267f1942673d91,0xe1cf2673dbb2673d,0x4428d5cf650f7359,0x1cf571103573d9]) (lf 54 [0x50e0290630c42b80,0x92673d552675d494,0x5cf2673d802673d5,0x73d5c4a0d64f1788,0x944e8d5cf5713535,0x54d5d7651493573d,0x93573d942673d8c5,0xd5cf68499cf6515,0x2673d912673d8c57,0xbb2673daa267f194,0x5180359e1cf2673d,0xf630d5cf6ec99cf6,0x4d5d973d9035765c,0x35765cf2673da264,0x5dd773c99cf70194,0x21178205de617768,0x169545e521793c5e,0x177905dde76499d7,0x7f09a47177f05dee,0xbb35765cf6a8d608,0x69e1d973cd5d973d,0xd943c0e9449e24f2,0x3b111cf571143573,0x3d49480d5cf52514,0xf65095cf65149357,0xcd5cf650f73c111c,0x73d943e])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g24 : t7g24.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g25 : BankTree := (br [v43,v49,v99,v164,v276,v329,v508,v520] (br [v43,v49,v99,v164,v240,v404,v463,v642] (lf 53 [0xf0f0290630c42b80,0x5cf651013573d943,0x525103573d94428d,0x492673d44450d5cf,0x3d6a2673d5c267f1,0x673d942673d74267,0x793c5e3e1785dcf2,0x83573d94488d6781,0x73d944acd5cf5252,0x944e8d5cf5253535,0x5099cf631443573d,0x12673d8c524d5cf6,0xdbb2673daa2673d9,0x6515c359e1cf2673,0xaa2673d945a8d5cf,0xec99cf651743573d,0xf64495cf63095cf6,0xdaa2673da3650d5c,0x73db22673db02673,0x17749cf2673dbb26,0x7b85de4177785dd9,0x45e17177f05def17,0xe47179045e3e178c,0x9e05e521793c5]) (lf 53 [0x50f0290630c42b80,0xb2573daa25a09cf6,0x5a788f9cf3573db,0x4473d49450f7449e,0x71283573d5c450fb,0x43573d94570d5cf5,0x6510a40511d973d9,0x353573d5c450d5cf,0x573d94570d5cf571,0x51442911d973d943,0x3573d494d4d5cf52,0x11cf65095cf65149,0xc524d5cf52521441,0xd5c25765cf2673d5,0x3573d5c471144473,0x3d5c4a0d5cf57122,0xc4b4d5cf5712b357,0x8d5cf571353573d5,0xcf555443573d494e,0xd5d973c99cf57099,0xf5554935765cf520,0x9fc57099cf56499c,0xc99cf70099cf6009,0x5de6177685dd773,0xe521793c5e211782,0xdde76499d7169545,0x7177f05dee177905,0x24])) (br [v43,v49,v99,v176,v189,v224,v329,v463] (lf 53 [0x2514290630c42b80,0x92573d5525821fc5,0xc99cf5a95c3573d5,0x60099cf5d099cf5a,0xcf68c99cf65099cf,0x99cf70099cf6c099,0x5dda177645dd273c,0xfc177b85de417778,0x178f85e211785c5d,0x9e05e4f1791c5e41,0x73d6a35a085e7c17,0xcf2673d805d0d5d9,0x3d943573d8025765,0xe1785dd973cd5d97,0x11688617269e05e3,0x84493c5a4f8f89a2,0x765cf2673d5c5252,0x5c525354473d5c25,0x3d5c25765cf2673d,0x5cf52514380ad537,0x73d942573d94524d,0xb42c14dcf5251434,0xf525143573d94380,0xd5cf650e02e111c,0x73d4945]) (lf 54 [0x80bd2c0630c42b80,0xd94380bf4473d493,0x33511cf525143573,0x3d49450d5cf650e0,0x43585dcf450e0447,0x247178c45e1773d9,0x91c5e1773d494511,0xe0360cd5385dcf25,0x473d49450d5cf650,0x1143573d943c0e04,0x3573d94570d5cf57,0x25143c111d973d94,0x9cf5714945111cf5,0x14dcf57095d973c9,0x943585dcf450f038,0x25144491c5e1773d,0xe1773d5c3591dd95,0xc9a17765cf3591c5,0x4776594525122185,0x1c5e1773d9457112,0x71785dd973d94449,0x65591c9a2185c9a4,0x525143c14e477649,0x1773c96471785dcf,0x50d24773d9452512,0xd5c525145391dcf6,0x2691dd973cd64773,0x5c3491dd92595647,0x290791998a4773d,0x2907919d89cf524e,0x3d49450d5cf650e0,0xd49380a41e46d627,0x94380a41e46e6273,0x1cf525143573d])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g25 : t7g25.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g26 : BankTree := (br [v43,v49,v164,v276,v329,v463,v473,v508] (br [v43,v49,v121,v164,v224,v324,v396,v463] (lf 53 [0x80a41d4710c42b80,0x4e0290785373d493,0x44380a41e54dcf52,0x3d5c267f1492673d,0x673d742673d6a267,0xf2673dbb2673d942,0xd493c0d63e1785dc,0x404d5cf524fb3573,0xd5cf525143573d49,0x9380cd4473d494d4,0x85dcf524e04473d4,0x2914e1773c964717,0x80cd447f149380b0,0x1cf524f03573d5c3,0x38111cf524e03611,0xf15c524d5fc524f0,0x67f1d926821cf267,0x1fc73d5c35821fc2,0x2c14dfc73d493c11,0x60cd5373d49380cd,0x4f038111cf524e03,0x2673d5c524d5cf52,0x756273d5c25765cf,0x93573d49450e0290,0xd1cf65095cf6514,0xa4228796273d4945,0xf525143573d94380,0x73d49380a42354dc,0x4dcf524e02909853,0xf4473d49380bd291,0x525143573d94380b,0xd5cf650e033511cf,0x9450e04473d49450,0x12b3573d94267f14,0x1cf65]) (lf 53 [0x10e0290790c42b80,0x9cf631493573d8c5,0xd5cf63095fc6509,0x7f059fc177b9cf65,0xb02673d945251444,0x59fc177b9cf2673d,0x80cd5373d94257f0,0xd94524d5cf525143,0x525143473d942573,0x2514334b029189cf,0x5fc5251438111cf5,0x73d94357f194524d,0xcf52514447f059fc,0x50d83354dfc167f1,0xd5c450e04473d494,0x4473d49450f04473,0x65cf2673d5c52514,0x43c0e05373d5c257,0x7f194524d5fc5251,0x447f059fc73d9435,0xf1d9267f15c52514,0xc73d5c35821fc267,0xd5fc6515c52511f,0x44821fc267f1d965,0x11fc167f1cf6515c,0x87f099fc765cf651,0xe087f095fc764960,0x167f1cf525143c14,0xd1fc73d9452511fc,0xc52514537f1cf650,0x7f059fc73d5])) (br [v43,v60,v72,v99,v164,v251,v329,v463] (lf 53 [0x3d49450a40c42b80,0x925821fc267f1d97,0xd5c34821fc257f1d,0x14380cd2c189fc73,0x273d49450d1cf525,0x73d49450e0360cd6,0xf03814dcf5251434,0xc525144473d49450,0xd5c25765cf2673d5,0x4373d49450f04373,0x65cf2573d5c52514,0x3120327173d5c247,0x3c0d5cf570e02906,0x24e0290795373d49,0xa418c480cdc5cf5,0xcf524f03573d5c38,0xc380a418c480d1c5,0x54dcf524f03573d5,0x357173d49380a41e,0x5cf570e029063120,0x290795373d493c0d,0x8c480ddc5cf524e0,0x4f03573d5c380a41,0xa418c480e5c5cf52,0xf524f03573d5c380,0x73d49380a41e54dc,0x70e0290631203a71,0x95373d493c0d5cf5,0xedc5cf524e02907,0x573d74380a418c48,0xc440f1c5cf525013,0x486273d49380a418,0x92673d44380a418c,0x9267f05dd71773d4,0xd6a2673d5c2673d5,0x73d7e2673d742673,0x1785dcf2673d9426,0xf03573d493b0d63e,0x1cf524]) (lf 54 [0xeca418c480f02b80,0x5cf525013573d493,0x525143573d49420d,0x11cf524e02b511cf,0x938111cf524e0335,0xdcf2591c5e1773d4,0xcf524e0290755385,0x373d49380a41e54d,0x111cf524e0334a45,0x437f059fc73d4938,0x8c566273d49380cd,0xc606273d49380a41,0x636273d49380a418,0x35373d49380a41c4,0x2914dcf524e02908,0x51493573d49450e0,0x9450d1cf65095cf6,0x290631203d7173d4,0x3d493ecd5cf524e0,0x4e0290631203e717,0xfdc5cf5a899cf52,0x485dcf3806312043,0xcd447f149380a44,0xe0290635373d4938,0x273d49450d5cf650,0x73d74380a418c446,0x6212189cf5250135,0x118d4dcf524e0290,0x380a44485dcf3807,0x6f2673d6d2678549,0x3d85267f1742673d,0x78a9cf2673dbb267,0xb3573d743c0d6621,0x73d493f4d5cf5d0f,0xfc52499cf5110135,0x99cf5a899cf57099,0x5099cf60099cf5d0,0x1cf6])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g26 : t7g26.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g27 : BankTree := (br [v43,v68,v99,v164,v176,v257,v329,v463] (br [v43,v63,v99,v113,v164,v240,v329,v463] (lf 53 [0x4a418c480fc2b80,0x59885e3e1785dcf4,0xd49438d5cf5d10a3,0x4d4d5cf5d1143573,0x3d49380b64473d49,0xd4485dcf380b8447,0x525013573d74380c,0xd61773d0138111cf,0x773d743591de4524,0xa17791cf3591c5e1,0x73d49405122a85c9,0xf149380a41c54e47,0x45373d49380cd447,0x33511fc524e02e0a,0x3d49404d5cf5d0e0,0x9357f149404e0447,0xd5fc79099fc5d14,0x40511fc167f1cf5d,0xb8537f059fc73d49,0x3354dcf524e0334,0x5d1493573d49404e,0xcf5d095e473c99cf,0x8c606273d49404d1,0x5013573d74380a41,0xe02906318989cf52,0x9380a41c54dcf524,0x73d49380a44373d4,0x3d49380a41986362,0xdcf524e02906d537,0x2673d44380a41c54,0x6a2673d5c267f149,0x3d802673d742673d,0x673dbb2673d94267,0x23e1785dcf2]) (lf 53 [0xc0a41c4630fc2b80,0x5cf524fb3573d493,0x5250a3573d49404d,0x353573d49450d5cf,0xf524e033511cf525,0xc5e1773d4938111c,0x2908d5385dcf2591,0x80b82914dcf524e0,0x1cf525143573d943,0x450d5cf651013811,0xd5cf525353573d74,0xf651743573dbb524,0xdbb650d5cf6ec99c,0x73dbb25791cf2673,0x353573d494510144,0x573d94524d5cf525,0xd494d5144473d942,0x73c99cf5d1493573,0x494d4d1cf5d095e4,0x9380a41e4716273d,0x524e0334a45373d4,0x59fc73d4938111cf,0x173d49380cd437f0,0x524e029063120407,0x80a418c48105c5cf,0x63120437173d493,0x743c0d5cf600e029,0x28d5cf571013573d,0xe0290795373d494,0x7173d49404d5cf5d,0xf5d0f02906312044,0xc576273d5c404d5c,0x13573d74380a418,0x2906d18d89cf525,0x73d493c0d5cf570e,0xd5cf5d0e02907953,0x2c0a45373d49404,0x1cf5d0e])) (br [v43,v72,v99,v134,v164,v224,v372,v463] (lf 53 [0x4b0290631102b80,0xd743c0e04473d494,0x570d5cf571013573,0x99cf601743573d74,0xf525013c111d973c,0xd742573d74524d5c,0x3573d49429014473,0x95d973c99cf57149,0x290791b589cf570,0x18c57121c5cf524e,0x25013573d74380a4,0xf02906316189cf5,0x6273d5c404d5cf5d,0x573d743c0a418c60,0x6718d89cf571013,0x5c404d5cf5d0f029,0xf570e02906d5373d,0x6e5373d493c0d5c,0x5c404d5cf5d0f029,0xf600e0290715373d,0x1013573d743c0d5c,0x5373d49428d5cf57,0x4d5cf5d0e029075,0xce0290795373d494,0x73c99fc5d099cf5b,0xfb3573d743c0d662,0x673d44404d5cf5d0,0xa2673d5c267f1492,0xd942673d742673d6,0x85e3e1785dcf2673,0x33511cf5d1143598,0x3d49404d5cf5d0e0,0x43585dcf404e0447,0x5014491c5e1773d7,0x91dcf52]) (lf 54 [0x80a4218631202b80,0xdcf525013573d743,0x3573d743c0a42294,0xc0a42414dcf57101,0xdcf571013573d743,0x3573d74380a42454,0x80a42514dcf52501,0xdcf524f03573d5c3,0x3573d743c0a42894,0xd0e02c111cf57101,0x45373d49404d5cf5,0x404d5cf5d0e02b0a,0x3d74380ad4473d49,0x2c111cf52501357,0xc99fc5d099cf5bce,0x3573d743c0d66273,0x3d44404d5cf5d0fb,0x673d5c267f149267,0x42673d742673d6a2,0xe211785dcf2673d9,0xd74450d662178f85,0x3573d743c0b44473,0x70e02dd11cf57101,0x84473d493c0d5cf5,0x5d0f03573d80380b,0xa3573d5c404d5cf,0xf5d0e02e911cf525,0xbf4473d49404d5c,0xcf571013573d743c,0x4d5cf5d0f033511,0xd74380d84473d5c4,0x38111cf525013573,0x3d6f3c0d5cf5d0ec,0x989cf267f174267])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g27 : t7g27.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g28 : BankTree := (br [v43,v72,v99,v164,v240,v372,v463,v591] (br [v43,v72,v99,v164,v224,v384,v463,v610] (lf 53 [0xdce0290631202b80,0x9d7525013573d743,0x99cf56499cf5549,0x93c5e2173c99cf60,0x3573d49420d66917,0xd66273c99cf5d10a,0x75d1493573d744e8,0xd6f554d5cf5f899d,0x5d1593573d742673,0x6f570d5cf5f899cf,0x89cf267f1742673d,0x973c99cf5f56f359,0x97435765cf5c8d5d,0x7f05dcf60099cf5f,0x2673dc62673dc026,0x177985dda1775dcf,0x8b05e21178205de7,0x45e55179485e4f17,0x5dde76499d7169a,0xa47177f05dee1779,0xd5cf5f896087f09,0x2673dbb2673d8560,0x8a85de517791cf]) (lf 53 [0xe0290631202b80,0xa62765cf35989cf6,0x512699889a6293c9,0x5c404d5cf5d0f03a,0x573d49404ec4473d,0xd74524d5cf525083,0x3dcf04473d742573,0xd5cf5d0fb3573d74,0xf511013573d743f0,0x9cf57099fc52499c,0x99cf5d099cf5a89,0x8f85e1773c99cf65,0x5d10a359885e4f17,0x223573d74450d5cf,0x573d744acd5cf5d1,0xd6f510d5cf5d13a3,0x5bd493573d742673,0x74570d66273c99cf,0xbc95cf5d16a3573d,0x52673d805d0d5cf5,0xdb02673d942673d8,0x73dbb2673db92673,0x7785dd917749cf26,0x5dee177945de417,0xe3e178a85e17177f,0x247179045])) (br [v43,v72,v99,v164,v257,v329,v473,v484] (lf 53 [0xd0f0290631202b80,0x79885e521793dcf5,0x21698a3e73cd6691,0xd11cf525013dd126,0x74570d5cf571013e,0x3c99cf601743573d,0x5cf5710640511d97,0x5110a3573d49420d,0x267f05dcf52499cf,0x742673d6a2673d5c,0x5dcf2673d942673d,0xd669179885e3e178,0xf5710e3573d49434,0x12b3573d5c450d5c,0x3573d5c4ccd5cf57,0x3d494e8d5cf57135,0x5510d5cf5253f357,0x5cf2673d5c2673d5,0x524d5d973d483576,0x5c2673d592673d55,0x3dc02673d80267f1,0x985dda1775dcf267,0x5e4f178845e08177,0x6b179a45e5517948,0x779d92675c5a]) (lf 54 [0x2501290631202b80,0x77f05dee17791d95,0xf55496087f09a471,0xd6a570d5cf56495c,0x73d742673d6b2673,0x2673d942673d8026,0xc02673db02673da3,0x5dd917749cf2673d,0xee177905dde17768,0x178845e17177f05d,0x93c5e47179045e3e,0x8d669179905e6217,0xcf6017435765cf5a,0xd5cf60095d973c99,0x7765cf35765cf650,0x185c9a62178f85e1,0xf1693e3e268845a2,0x6449a45a699889a4,0x525083473d494290,0xd5cf5250e42911cf,0xf5d1493573d494d4,0x4179885de473c99c,0x1cf5d0966])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g28 : t7g28.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g29 : BankTree := (br [v43,v72,v164,v176,v224,v257,v329,v508] (br [v43,v72,v99,v224,v372,v463,v583,v597] (lf 53 [0x3d0a290631202b70,0x5cf5d15c45112627,0x765cf2673d805d0d,0xd5cf52501380ad53,0x473d742573d74524,0xb42c14dcf525013,0xcf525013573d7438,0xe111cf524e02dd11,0xd49404d5cf5d0e02,0x3573d74380bf4473,0xd0e033511cf52501,0x4473d49404d5cf5,0x73d743585dcf404e,0x4051247178a85e17,0xcf2591c5e1773d49,0xf5d0e0360cd5385d,0xe04473d49404d5c,0xcf571013573d743c,0x1743573d74570d5,0x13c111d973c99cf6,0x5250a40511cf5250,0xcf2673d5c524d5cf,0xc0e05373d5c25765,0xdcf5d0d61773d013,0x73d0a40512471785,0x5c3591dd9524d617,0x65cf3591c5e1773d,0x4525122185c9a177,0x73d7457112477657,0xcf601744491c5e17,0x5dd973cd6471785d,0x22185c9a47178]) (lf 53 [0x3d74380631202b80,0x5391dd925956477,0x91c5e1773d49404f,0xcf5d1494485dcf25,0x54e4773d743491d,0x1494491dcf5250a4,0x47765cf3591dcf57,0xd247764965591c9a,0x41e4676291dcf570,0x525013573d74380a,0x24e0290791b589cf,0xe0290791b989cf5,0x6273d49404d5cf5d,0x573d74380a41e471,0xa41d589cf525013,0x74524d5cf5250138,0x25013473d742573d,0xe02908a1e589cf5,0x5373d49404d5cf5d,0x914dcf524e029094,0xb84473d49380b72,0xcf525013573d7438,0x4d5cf5d0e033511,0x149404e04473d494,0x5d12b3573d74267f,0x493573d6f510d5cf,0xbc95fc5d099cf5bd,0xc17791cf5d0d5cf5,0xd7452501447f059f,0x791cf2673db02673,0x73d74257f059fc17,0xd5cf52501380cd53,0x473d742573d74524,0x4b029189cf525013,0x1cf5250133])) (br [v43,v72,v205,v224,v257,v329,v348,v463] (lf 53 [0x4e02c0a41202b80,0x5fc5d149357f1494,0x511fc167f1cf5d0d,0x537f059fc73d4940,0x8111cf52501360cd,0x5013c111cf571013,0xcf5250a40511cf52,0x65cf2673d5c524d5,0x13c0e05373d5c257,0x7f174524d5fc5250,0x447f059fc73d7435,0x7149357f14942901,0x87f099fc76499fc5,0x149447f1cf570d60,0xfc60174357f17457,0x12087f099fc76499,0x47f059fc73d74571,0x5fc167f1cf601744,0x821fc267f1d973cd,0x53821fc257f1d925,0xf059fc73d49404f0,0x4347f1cf5d149447,0x5250a4054dfc73d7,0x5c52511fc167f1cf,0x65cf357f059fc73d,0xc76496087f099fc7,0x1cf570d2087f095f,0x49404e0334b0627f,0x3589cf525013473d,0x4d1cf52501380d83,0x13c0e05373d4940,0xf5250a40511cf525,0x1c]) (lf 54 [0x2501380cd1202b80,0xc25765cf2673d5c5,0x73d49404f04373d5,0x493473d494290143,0x7091d973c95cf571,0xa41b46315dc5cf5,0x7918c607173d4938,0x9404d5cf5d0e0290,0x5d0e02c0a45373d4,0xe04473d49404d5cf,0xf571013573d743c0,0x1743573d74570d5c,0x3c111d973c99cf60,0x3d74524d5cf52501,0x9429014473d74257,0xc99cf571493573d4,0x18dc5cf57095d973,0x373d49380a41e46d,0x14dcf524e0290855,0xe04473d49380b029,0xf571493573d493c0,0x1cf57095d973c99c,0x1c46e6273d493c0d,0x24f03573d5c380a4,0xe0290791c589cf5,0x5373d49404d5cf5d,0x914dcf524e029086,0x5013573d74380b02,0xcf570e02e111cf52,0x80ba4473d493c0d5,0xd743c0e04473d493,0x428d5cf571013573,0x99cf601493573d49,0x70d5e476499e673c,0xf2673d802673d745,0xc99cf6017435791c,0x1d973])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g29 : t7g29.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g30 : BankTree := (br [v49,v60,v96,v99,v164,v224,v329,v463] (br [v43,v99,v164,v240,v257,v276,v329,v463] (lf 53 [0xe02907118c2b70,0x5cf525013c111cf6,0x5d1493573d49428d,0xcf5d095e473c99cf,0x24d5cf5250a40511,0xc25765cf2673d5c5,0x14dcf5250a3473d5,0x796273d49380b82c,0x43573d94404e0290,0x73d945d0d5cf5d11,0x49451014473dbb26,0x24d5cf525353573d,0x44473d942573d945,0x73d742573d745251,0x3d94404e02c0a462,0x45d0d5cf5d114357,0x1014473dbb2673d9,0xcf525353573d4945,0x3d942573d94524d5,0x42573d7452514447,0x651013c0e05373d7,0x743573d74450d5cf,0x511cf6ec99cf651,0xd5c450d5cf6510a4,0x570d5cf571353573,0x11d973d943573d94,0xc45111cf52535429,0x73d805d0d5cf5d15,0xbb6014944765cf26,0x673d945d15c4473d,0xd94601744473dbb2,0x73d943573dbb2673,0x8034765cf6ecd5d9,0x1cf6ed]) (lf 53 [0x51013c0a418c2b80,0x5cf525353573d494,0x73d942573d94524d,0x742573d745251444,0x673d945d1494473d,0x5cf651743473dbb2,0x4510a4054dcf6ec9,0xd5cf525353573d49,0x473d942573d94524,0x5cf2673d5c525144,0x525354473d5c2576,0x5c25765cf2673d5c,0x573d94571494473d,0xd94570d1d973d943,0x4290dd973d943473,0x71494514dcf52535,0x9cf601743573d745,0x73d74570d1d973c9,0xd973c95cf6017434,0xf524e0290791b585,0x380a41e4711b9c5c,0x90861e4717173d49,0xb82914dcf524e02,0x49404e04473d4938,0x3c99cf5d1493573d,0x9404d1cf5d095e47,0x18c480c42c8073d4,0x90795373d5c380a4,0x310b601cf524e02,0x4dcf524f02906312,0xe8073d49380a41e5,0x49380a418c480c42,0x273d49380ad4475d,0x73d5c380a418c606,0xa41e54dcf524f035,0x31203c7173d49380,0xbe01cf524e02906,0xf524e02907918031,0x380a418c600fdc5c,0x8c600ec318073d49,0x73d49380a41])) (br [v49,v72,v96,v121,v164,v224,v348,v463] (lf 53 [0x80a418c600f03180,0x601203f7173d493,0xe033511fc524e029,0x8380a418d4dcf524,0x589cf5a8fb3573d6,0x89cf524e02906317,0x9cf510e029063181,0x899cf57099fc5249,0x60099cf5d099cf5a,0xcf6a899cf65099cf,0xf0358f85e1773c99,0x573d493ecd5cf524,0xd49428d5cf525013,0x4a0d5cf525143573,0x3d49380cd4473d49,0x95391dcf524e0447,0x2914dcf524e02907,0x24e04473d49380cd,0x3350dfc167f1cf5,0x18c48109c5cf524e,0x24f03573d5c380a4,0xd49380a41e54dcf5,0xe029063180437173,0x373d493c0d5cf570,0x1c5cf524e0290795,0x3d5c380a418c5d11,0x41e54dcf524f0357,0x1e4606273d49380a,0x74487173d49380a4,0xd5cf570e0290631,0xe0290795373d493c,0x2906318189cf524,0xd5cf55499d7524e,0x3573d6a2673d5c3c,0x24e02b511cf570fb,0x21773ce02c111cf5,0x1d54e47765493811,0x90795373d49380a4,0x1fc52499cf510e02]) (lf 54 [0x80a41e4601203180,0x42673d6a2673d5c3,0xdaa2673d942673d7,0xd63e1785dcf2673,0xcf524fb3573d493c,0x25143573d49404d5,0xd4473d494a0d5cf5,0x524e04473d49380c,0x24e02c0a45391dcf,0x1cf524e036111fc5,0x7649a0873d493811,0xcd2c14e087f099fc,0x360cd5373d49380,0x73d4938111cf524e,0xa0e02907918d89d9,0xa5373d6a3ecd5cf5,0x3ecd5cf5a8f02908,0x70e0290925373d5c,0x45373d493c0d5cf5,0x3ecd5cf5a0e02c0a,0x3d5c380b34473d6a,0xb2d111cf524f0357,0x5a0f038111cf570f,0x5c3573d68554d5cf,0x5765cf5a0d5cf5a1,0x8fb3c111de7656a3,0x3573d68510d5cf5a,0xd5cf5a095cf5a149,0x9524fb44779cf5a8,0xc99cf5a95c35779d,0x53765cf5a8d5de73,0xd111cf524e02ccb0,0x8a1e589cf524fb2,0x493ecd5cf5a8e029,0xf524e0290925373d,0x73d49380b32914dc,0x73d493ecb444])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g30 : t7g30.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7g31 : BankTree := (br [v49,v96,v99,v176,v180,v224,v329,v463] (br [v49,v96,v99,v164,v176,v224,v463,v535] (lf 53 [0xece0290791203180,0x5cf5a1443573d6a3,0x73d682573d68524d,0x493ed11de73d6a35,0xa895de73c99cf5a9,0xa418c60155c5cf5,0xe0290795373d4938,0x418c5d15dc5cf524,0x18c606273d49380a,0x80587173d49380a4,0x5c5cf524e0290791,0x3d49380a41e46317,0x1cf524e02c0a4537,0x524d5cf524f03811,0x5c25765cf2673d5c,0xe549cf524f03473d,0x4607173d49380a41,0x89cf524e02907918,0xdcf524e02907518d,0x2673d44380a41e54,0x6a2673d5c267f149,0x3d942673d742673d,0x785dcf2673daa267,0xb3573d493c0d63e1,0x73d49404d5cf524f,0x494a0d5cf5251435,0x473d49380cd4473d,0x865391dcf524e04,0xa42294dcf524e029,0xf524f03573d5c380,0x73d49380a42454dc,0x4dcf524e02c0a253,0xd4473d49380ac291,0x380b04473d49380a,0x5c267f1492673d44,0x3d742673d6a2673d,0x73daa2673d94267]) (lf 53 [0x80b0290631803180,0x58f85e211785dcf3,0xd493ecd5cf524f03,0x450d5cf525013573,0x11cf525283573d49,0x93c0d5cf570e02d1,0x73d49380ba4473d4,0xe04473d49380d844,0x573d6a2673d5c3c0,0xd55510d5cf570fb3,0x73d4835765cf2673,0xcf2673d55524d5d9,0x55178205de61775d,0xe417779d92675c5a,0x177f05df5177b85d,0xcf55496087f09a47,0xd5de17765cf570d5,0x973d7435765cf5a8,0xdaa35765cf650d5d,0x1785dd973cd5d973,0x99cf571493c1123e,0x785dd973c99cf5a8,0x473d6a2573d5c257,0x5cf2673d5c524fb4,0x525014473d5c2576,0x65cf5251444765cf,0xd43765cf52528447,0x73d49380a])) (br [v49,v96,v121,v164,v224,v329,v463,v484] (lf 53 [0x80b42c0631803180,0xd49380b84473d493,0x4473d49380bf4473,0x80cd4473d49380c6,0xdcf524e04473d493,0x54e1773c96471785,0xe04473d49380d833,0xf524e053765cf524,0x4965591c9a47765c,0xe02907919d8a4776,0x290791b989cf524,0x290791c589cf524e,0x80a41d549cf524e0,0xa41ec796273d493,0xe0290865373d4938,0x9380a42294dcf524,0x524e02908c5373d4,0x3d49380a42354dcf,0xdcf524e02908e537,0x5373d49380a423d4,0x894dcf524e029090,0xa45373d49380a42,0xe02d111cf524e02c,0xf524e02e111cf524,0x911cf524e02fd11c,0xe033511cf524e031,0xf524e036111cf524,0xd5cf524e938111c,0xcf524fb3573d493c,0x25143573d49404d5,0xb3573d494a0d5cf5,0x73d494e8d5cf5252,0x3573c59cf5254435,0x99cf5a899cf57149,0xa899cf65099cf5d0,0xf70099cf6c099cf6,0xe177645dd273c99c,0x1d]) (lf 54 [0x24e0290791803180,0x77d45dee17791cf5,0xf85e17178205dfc1,0x95fc1691c5e41178,0xd095cf5a895cf570,0xf6a895cf65095cf5,0x348f85a1773c95c,0x73d493ecd1cf524f,0x49450d1cf5250134,0x350dcf525283473d,0xd493810dcf524e03,0xe0334b02918a4773,0xf524e036111cf524,0x59fc73d4938111c,0xcf524e0360cd537f,0x610dd973d4938111,0xd493814dcf524e03,0x7f09a08177f1d973,0x257f1d9258205a08,0x24e0334b052821fc,0xd49380d833549cf5,0x80765cf524e04373,0x9380a418c601203c,0x380a418c606173d4,0x8c481083f8073d49,0x437173d49380a41,0xc5cf524e02906318,0xd74380a418c60121,0x181c5cf525013573,0x373d49380a41c463,0x14dcf524e02908d5,0xe04473d49380b829,0xf5d1493573d49404,0x1cf5d095e473c99c,0x73d49404d])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t7g31 : t7g31.rows.all (refuses 6 t6_0) = true := by decide +kernel
def t7_0 : BankTree := (br [v27,v49,v96,v205,v224,v324,v463] (br [v27,v43,v49,v164,v296,v329,v463,v508] (br [v27,v43,v49,v72,v205,v224,v329,v575] (br [v23,v43,v72,v99,v164,v257,v348,v463] (br [v20,v27,v43,v49,v164,v224,v404,v508] t7g0 t7g1) (br [v27,v43,v49,v72,v99,v164,v224,v462] t7g2 t7g3)) (br [v27,v43,v49,v99,v164,v276,v463,v545] (br [v27,v43,v49,v96,v121,v224,v463,v535] t7g4 t7g5) (br [v27,v43,v49,v113,v164,v224,v329,v507] t7g6 t7g7))) (br [v27,v43,v99,v113,v164,v257,v463,v535] (br [v27,v43,v72,v99,v224,v372,v508,v535] (br [v27,v43,v72,v88,v164,v257,v329,v508] t7g8 t7g9) (br [v27,v43,v72,v164,v257,v463,v508,v610] t7g10 t7g11)) (br [v27,v49,v72,v99,v224,v329,v360,v583] (br [v27,v43,v99,v164,v276,v372,v508] t7g12 t7g13) (br [v27,v49,v96,v99,v164,v296,v372,v463] t7g14 t7g15)))) (br [v43,v49,v96,v164,v224,v329,v348,v508] (br [v43,v49,v72,v99,v224,v404,v473,v583] (br [v43,v49,v68,v99,v164,v251,v348,v463] (br [v35,v43,v49,v72,v164,v224,v329,v508] t7g16 t7g17) (br [v43,v49,v72,v99,v164,v240,v396,v463] t7g18 t7g19)) (br [v43,v49,v72,v164,v224,v329,v341,v508] (br [v43,v49,v72,v121,v164,v251,v404,v463] t7g20 t7g21) (br [v43,v49,v72,v205,v224,v329,v508,v520] t7g22 t7g23))) (br [v43,v72,v99,v164,v224,v247,v372,v463] (br [v43,v49,v113,v117,v164,v224,v329,v463] (br [v43,v49,v99,v164,v240,v252,v404,v463] t7g24 t7g25) (br [v43,v63,v72,v99,v164,v257,v463,v535] t7g26 t7g27)) (br [v43,v99,v113,v164,v224,v384,v463] (br [v43,v72,v99,v164,v266,v463,v610] t7g28 t7g29) (br [v49,v72,v121,v164,v224,v251,v362,v463] t7g30 t7g31)))))
theorem safe7 : Safe 7 t7_0 := certify 6 t6_0 t7_0 safe6 (mergeOK (p := [v27,v49,v96,v205,v224,v324,v463]) (mergeOK (p := [v27,v43,v49,v164,v296,v329,v463,v508]) (mergeOK (p := [v27,v43,v49,v72,v205,v224,v329,v575]) (mergeOK (p := [v23,v43,v72,v99,v164,v257,v348,v463]) (mergeOK (p := [v20,v27,v43,v49,v164,v224,v404,v508]) vfy_t7g0 vfy_t7g1) (mergeOK (p := [v27,v43,v49,v72,v99,v164,v224,v462]) vfy_t7g2 vfy_t7g3)) (mergeOK (p := [v27,v43,v49,v99,v164,v276,v463,v545]) (mergeOK (p := [v27,v43,v49,v96,v121,v224,v463,v535]) vfy_t7g4 vfy_t7g5) (mergeOK (p := [v27,v43,v49,v113,v164,v224,v329,v507]) vfy_t7g6 vfy_t7g7))) (mergeOK (p := [v27,v43,v99,v113,v164,v257,v463,v535]) (mergeOK (p := [v27,v43,v72,v99,v224,v372,v508,v535]) (mergeOK (p := [v27,v43,v72,v88,v164,v257,v329,v508]) vfy_t7g8 vfy_t7g9) (mergeOK (p := [v27,v43,v72,v164,v257,v463,v508,v610]) vfy_t7g10 vfy_t7g11)) (mergeOK (p := [v27,v49,v72,v99,v224,v329,v360,v583]) (mergeOK (p := [v27,v43,v99,v164,v276,v372,v508]) vfy_t7g12 vfy_t7g13) (mergeOK (p := [v27,v49,v96,v99,v164,v296,v372,v463]) vfy_t7g14 vfy_t7g15)))) (mergeOK (p := [v43,v49,v96,v164,v224,v329,v348,v508]) (mergeOK (p := [v43,v49,v72,v99,v224,v404,v473,v583]) (mergeOK (p := [v43,v49,v68,v99,v164,v251,v348,v463]) (mergeOK (p := [v35,v43,v49,v72,v164,v224,v329,v508]) vfy_t7g16 vfy_t7g17) (mergeOK (p := [v43,v49,v72,v99,v164,v240,v396,v463]) vfy_t7g18 vfy_t7g19)) (mergeOK (p := [v43,v49,v72,v164,v224,v329,v341,v508]) (mergeOK (p := [v43,v49,v72,v121,v164,v251,v404,v463]) vfy_t7g20 vfy_t7g21) (mergeOK (p := [v43,v49,v72,v205,v224,v329,v508,v520]) vfy_t7g22 vfy_t7g23))) (mergeOK (p := [v43,v72,v99,v164,v224,v247,v372,v463]) (mergeOK (p := [v43,v49,v113,v117,v164,v224,v329,v463]) (mergeOK (p := [v43,v49,v99,v164,v240,v252,v404,v463]) vfy_t7g24 vfy_t7g25) (mergeOK (p := [v43,v63,v72,v99,v164,v257,v463,v535]) vfy_t7g26 vfy_t7g27)) (mergeOK (p := [v43,v99,v113,v164,v224,v384,v463]) (mergeOK (p := [v43,v72,v99,v164,v266,v463,v610]) vfy_t7g28 vfy_t7g29) (mergeOK (p := [v49,v72,v121,v164,v224,v251,v362,v463]) vfy_t7g30 vfy_t7g31)))))
def t8g0 : BankTree := (br [v10,v27,v43,v49,v99,v164,v224,v404,v463] (br [v4,v27,v49,v96,v99,v164,v224,v329,v463] (lf 51 [0x8c480c42b06c0090,0x4e0291161773ce01,0xcf524e033515fc52,0x673d94380a418d51,0x631218dcf525143,0x49404d9cf5d0e029,0x29063180317273d,0x120310ae05cf524e,0xc0d9cf570e029063,0x4e0290795473d493,0x310ac1b00641cf52,0x44585dcf38063120,0x380cd457f149380a,0x50e0290635473d49,0x86373d49450d9cf6,0x3673d74380a418c4,0x8c600c5c9cf52501,0x42b8173d49380a41,0x3d5c380a418c480c,0x41e551cf524f0367,0x6c029073d49380a,0x773ce018c480c42b,0x515fc524e0291161,0xa418d51cf524e033,0xf525143673d94380,0x5d0e0290631218dc,0x317273d49404d9cf,0x5cf524e029063180,0xe029063120310ae0,0x473d493c0d9cf570,0xe41cf524e0290795,0x8063120310ac1b00,0x149380a44585dcf3,0x5473d49380cd457f,0x50d9cf650e029063,0xa418c486373d494,0xcf525013673d7438,0x9380a418c600c5c9,0x18c480c42b8173d4,0x24f03673d5c380a4,0xd49380a41e551cf5,0x480c42b06c049073,0x291161773ce018c,0x524e033515fc524e,0x3d94380a418d51cf,0x31218dcf52514367,0x404d9cf5d0e02906,0x73d49]) (lf 51 [0x90631803106c0490,0x310ae05cf524e02,0xd9cf570e02906312,0x290795473d493c0,0xac1b01641cf524e,0x585dcf3806312031,0xcd457f149380a44,0xe0290635473d4938,0x373d49450d9cf650,0x73d74380a418c486,0x600c5c9cf5250136,0xb8173d49380a418c,0x5c380a418c480c42,0xe551cf524f03673d,0xc069073d49380a41,0x3ce018c480c42b06,0x5fc524e029116177,0x18d51cf524e03351,0x25143673d94380a4,0xe0290631218dcf5,0x7273d49404d9cf5d,0xf524e02906318031,0x29063120310ae05c,0x3d493c0d9cf570e0,0x1cf524e029079547,0x63120310ac1b01e4,0x9380a44585dcf380,0x73d49380cd457f14,0xd9cf650e02906354,0x418c486373d49450,0x525013673d74380a,0x80a418c600c5c9cf,0xc480c42b8173d493,0xf03673d5c380a418,0x9380a41e551cf524,0xc42b06c089073d4,0x91161773ce018c48,0x4e033515fc524e02,0x94380a418d51cf52,0x218dcf525143673d,0x4d9cf5d0e0290631,0x63180317273d4940,0x10ae05cf524e0290,0xcf570e0290631203,0x90795473d493c0d9,0xc1b02a41cf524e02,0x5dcf38063120310a,0xd457f149380a4458,0x73d49380c])) (br [v21,v43,v49,v72,v99,v164,v224,v348,v463] (lf 51 [0x90630c42b06c0a90,0xd49450d9cf650e02,0x74380a418c486373,0xc5c9cf525013673d,0x73d49380a418c600,0x80a418c480c42b81,0x1cf524f03673d5c3,0x9073d49380a41e55,0x18c480c42b06c0d,0x524e0291161773ce,0x51cf524e033515fc,0x43673d94380a418d,0x290631218dcf5251,0x3d49404d9cf5d0e0,0x4e02906318031727,0x63120310ae05cf52,0x93c0d9cf570e0290,0x524e0290795473d4,0x20310ac1b04241cf,0xa44585dcf380631,0x49380cd457f14938,0xf650e0290635473d,0xc486373d49450d9c,0x13673d74380a418,0x418c600c5c9cf525,0xc42b8173d49380a,0x673d5c380a418c48,0xa41e551cf524f03,0x2b06c149073d4938,0x61773ce018c480c4,0x33515fc524e02911,0x80a418d51cf524e0,0xdcf525143673d943,0xcf5d0e0290631218,0x20317273d49404d9,0x18dde524e0290631,0x5cf524e02906318,0xe029063120310ae,0x5473d493c0d9cf57,0x5641cf524e029079,0x38063120310ac1b0,0xf149380a44585dcf,0x35473d49380cd457,0x450d9cf650e02906,0x80a418c486373d49,0x9cf525013673d743,0x49380b418c480c5c,0x9380a418c606373d,0x73d4]) (lf 51 [0x9063120310ac1590,0xd493c0d9cf570e02,0xcf524e0290795473,0x3120310ac1b05a41,0x380a44585dcf3806,0x3d49380cd457f149,0x9cf650e029063547,0x18c486373d49450d,0x25013673d74380a4,0x4e02907118d8dcf5,0xa418c600c5c9cf52,0x3120437273d49380,0xae05cf524e02906,0xf570e02906312031,0x795473d493c0d9c,0x1b05e41cf524e029,0xdcf38063120310ac,0x457f149380a44585,0x90635473d49380cd,0xd49450d9cf650e02,0x74380a418c486373,0xc5c9cf525013673d,0x73d49380a418c600,0x80a418c440c42b81,0xa418c486373d493,0x1873d492773d4438,0x2773d59277f061d7,0x742773d6a2773d5c,0x5dcf2773d942773d,0x673d493b0da3e188,0xd493ecd9cf524f03,0x450d9cf525013673,0x3d49380ad4573d49,0x4573d49380cd457,0xc9a471885dcf524e,0x49380a41d5521773,0xf524e0290795473d,0x73d49380cd29151c,0xfc177f1cf524e045,0x1])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t8g0 : t8g0.rows.all (refuses 7 t7_0) = true := by decide +kernel
def t8g1 : BankTree := (br [v27,v43,v49,v72,v99,v164,v224,v324,v463] (br [v27,v43,v49,v68,v99,v164,v224,v324,v463] (lf 51 [0x80cd120310ac1780,0xa418c566373d493,0xa418c606373d4938,0x41c4636373d49380,0x380a45473d49380a,0x3d94524d9cf52514,0xf525143573d94267,0x380a418c480f1c9c,0x80a418c487273d49,0xd74524d9cf525013,0x525013573d742673,0x9063120310ba05cf,0x480c605cf524e02,0x89cf524e02906318,0x1cf524e029063181,0xa418c480c42b0624,0x10ac199073d49380,0xcf524e0290631203,0xac1a9073d493ecd9,0x524e029063120310,0x2b06e41cf5a89dcf,0xdcf38063120310b8,0x457f149380a44585,0x90635473d49380cd,0xd49450d9cf650e02,0x74380a418c486373,0xbdc9cf525013673d,0x73d49380a4110310,0x161773ce018c4854,0x33515fc524e0291,0x380a418d51cf524e,0x8dcf525143673d94,0x9cf5d0e029063121,0x2906e5473d49404d,0x8c480c1c9cf524e0,0xc317273d49380a41,0x161773ce018c480f,0x33515fc524e0291,0x380a418d51cf524e,0x8dcf525143673d94,0x61773ce018c4810d,0x33515fc524e02911,0x80a418d51cf524e0,0xdcf525143673d943,0x1773ce018c481118,0x3515fc524e029116,0x1cf524e03]) (lf 51 [0x9063110310ac1b90,0x1cf5249dcf510e02,0xdcf5709dfc187b46,0x49dcf5d09dcf5a89,0x73c9dcf6509dcf64,0xcf524f0368f86217,0x25013673d493ecd9,0x43673d49440d9cf5,0x524e02f915cf5251,0x15cf524e033515cf,0x691c621773d49381,0x4e0290675485dcf2,0x49380a41e551cf52,0xf524e02908a5473d,0x73d49380cd29151c,0xfc177f1cf524e045,0x158dcf524e033511,0x98dcf524e0290631,0x8dcf524e02906311,0xdcf524e02906311d,0x1773ce018c581218,0x3515fc524e029116,0x6318151cf524e03,0x49380a44585dcf38,0x473d49380cd457f1,0xd51cf524e0290625,0x6e4585dcf3806718,0xf380714585dcf380,0x85dcf380794585dc,0x904585dcf3808a45,0x773ce03690549290,0xda3e73ca4289161,0xcf524e93685dcf38,0xecd9cf524e028d15,0xd4937ca44573d493,0x73])) (br [v27,v43,v49,v72,v99,v164,v224,v463,v580] (lf 51 [0x9063120310ac1b90,0xc1874861cf510e02,0x62773d452791c61f,0xd482773d472773d4,0xc61d118741492773,0x1e11875c61d41874,0xdcf5289e3f187b46,0x49dcf5309dcf52c9,0x53c9dcf5389dcf53,0xcf5449dcf5409dcf,0x9dcf54c9dcf5489d,0xa09dcf5649dcf554,0xf5ac9dfc5a89dcf5,0xdcf5bc9dcf5b49dc,0x49dcf6009dfc5d09,0x6449dcf6309dcf61,0xcf68c9dfc6509dcf,0x9dcf6ec9dcf6a89d,0x3c9dcf7349dcf730,0x9462211884862117,0x23a188c4622a188]) (lf 51 [0x9063120310ac1b90,0x91893c624473ce02,0xe7f09e7818988625,0x4e23673d49384da3,0x3673d4938cd9cf52,0x3d49394d9cf524e4,0x939cd9cf524e6367,0xd9cf524eb3673d4,0xcf510f03673d493b,0x9dcf5a89dcf5709d,0x3c9dcf6509dcf5d0,0xecda4f188f862177,0xc277f1492773d443,0xd742773d6a2773d5,0x85dcf2773d942773,0x524fc36964623e18,0x13673d493f4d9cf,0x709dfc5249dcf511,0xf5d09dcf5a89dcf5,0x21773c9dcf6509dc,0xd49428da62188f86,0x440d9cf5250e3673,0x9dcf511143673d49,0xa89dcf5709dfc524,0x1cf5d09dcf5])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t8g1 : t8g1.rows.all (refuses 7 t7_0) = true := by decide +kernel
def t8g2 : BankTree := (br [v27,v43,v49,v72,v106,v164,v224,v329,v463] (br [v27,v43,v49,v72,v99,v224,v329,v463,v530] (lf 51 [0x9063120310ac1b90,0x21773c9dcf651142,0xd49488da78188f86,0x4acd9cf525283673,0xd9cf52535368f9cf,0xa73d49368e9cf510,0x6418f89e3a73c9a3,0x29915cf524e02951,0x24e029d15cf524e0,0x5cf524e02a115cf5,0x2a915cf524e02a51,0x24e02ad15cf524e0,0x5cf524e02b515cf5,0x2d1161773ce02c11,0x24e02d9161773ce0,0x61773ce02e115cf5,0x2fd15cf524e02f91,0x10e0335161773ce0,0xf5709dfc5249dcf5,0xdcf5d09dcf5a89dc,0x8621773c9dcf6509,0x404d9cf524fb368f,0x15cf525143673d49,0x8381164773d4937d,0x85dcf3a4d9cf524e,0xcf3ecda1773cf036,0x50da1773d013685d,0xa1773d2b3685dcf4,0x849cf2791d49510d,0x4da471791c621718,0x91dcf51]) (lf 51 [0x8063120310ac1b90,0x8188d8621273d493,0xe2791dd927a3c624,0xdee2791de42791dd,0xc62471885dfc2791,0x73d5c3691e4127a3,0x1773d6a3691c6217,0x621773d743691c62,0x1c621773d943691c,0x273cda1773db0369,0xdde2785dd92785dd,0x85dee2785de42785,0x85c9e121785dfc27,0x8c4622a188946221,0x6241188f8623618,0xe3e2792062471891,0x4591dcf524f04591,0x9a471885dcf524fb,0x773d49405161773c,0x1524773d49451164,0x655473d49380a419,0x419d51cf524e0290,0x380cd457f149380a,0x24e0290685473d49,0xd49380a41a551cf5,0x73])) (br [v27,v43,v49,v72,v164,v224,v257,v329,v508] (lf 51 [0x906a120310ac1b90,0xa41b151cf524e02,0xe02906e5473d4938,0xf524e033515fc524,0x7f149380a41c551c,0x755473d49380cd45,0x41e551cf524e0290,0x7f1492773d44380a,0x2773d6a2773d5c27,0xcf2773d942773d74,0x3d493c0da3e1885d,0x9404d9cf524fb367,0x515cf525143673d4,0x4938115cf524e033,0x5dcf2691c621773d,0x5fc524e02908a548,0x24151cf524e03351,0x80cd457f149380a4,0x4e02909d5473d493,0x49380a428951cf52,0x473d49380cd457f1,0x115fc524e02c0a45,0xe02e115fc524e02d,0xc524e02fd15fc524,0x515cf524e032115f,0xfc5249dcf510e033,0x9dcf5a89dcf5709d,0x3c9dcf6509dcf5d0,0xf524f0368f862177,0x5013673d493ecd9c,0x4573d49450d9cf52,0xa4e04573d49380d8,0x9fc524f0367f1493,0x7f1493ecd]) (lf 51 [0x80a4120310ac1b90,0x149450d9fc525013,0x510d9fc5252b367f,0xcf2773dad277f149,0xf15c524d9fc177f1,0x77f174277f16a277,0x2773dad277f1942,0xe8f18821cf277f1b,0x89dfc7649dfc7489,0x7b89dfc7909dfc77,0x187f861fd7f09dfc,0x85c620f188206204,0x624718904623e18,0x7f1cf570da8f18a3,0x367f05dfc73d6a36,0x94367f05dfc73d74,0xf1cf367f05dfc73d,0x58f9fc268f862177,0x4fb457f1cf524f04,0x40515fc177f1cf52,0x14457f05dfc73d49,0xc151fc177f1cf525,0x4b45473d49380cd2,0xcd2e151cf524e033,0x73d49380])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t8g2 : t8g2.rows.all (refuses 7 t7_0) = true := by decide +kernel
def t8g3 : BankTree := (br [v27,v43,v49,v99,v113,v164,v224,v463,v574] (br [v27,v43,v49,v74,v99,v164,v224,v329,v463] (lf 51 [0x34bf120310ac1b90,0xce33551cf524e03,0x49380d34573d4938,0x573d49380d84573d,0x4e04573d49380dd4,0xcf524f03673d493a,0x25013673d493ecd9,0xb3673d49450d9cf5,0x73d494bcd9cf5252,0x3673c5dcf5254436,0x9dcf5a89dcf57149,0xc09dcf6509dcf5d0,0x876461d273c9dcf6,0xf061ee1879061de1,0x623e188d86217187,0xfc17a3c624718904,0x99cf5a899cf57099,0x3c99cf65099cf5d0,0xf524fb358f85e177,0x5143573d49404d5c,0xfc73d4938151cf52,0x4727a3c62471885d,0x5e177f09a8f17a3e,0x5dfc73cd68f1791c,0xd49380a418c49638,0x73]) (lf 51 [0x9063128310ac1b90,0x6312d8dcf524e02,0x631318dcf524e029,0x31398dcf524e0290,0x1458dcf524e02906,0x4d8dcf524e029063,0x18dcf524e0290631,0x8dcf524e02906315,0xdcf524e029063159,0xcf650e0290631618,0x8c5d6373d49450d9,0xc606373d49380a41,0x492773d44380a418,0x3d6a2773d5c277f1,0x773d942773d74277,0xe1885dcf2773daa2,0x4fb3673d493c0da3,0x3673d49404d9cf52,0x3d494a0d9cf52514,0x4573d49380cd457,0xc9a471885dcf524e,0x49380a41e5521773,0xf524e0334a45473d,0x5dfc73d4938115c,0x6373d49380cd447f,0x473d49380a418c62,0x111cf524e0290715,0x6618d8dcf524e029,0x419d51cf524e0290,0x525143673d94380a,0x3d49380a41b551cf,0x9cf650e02906e547,0x290715473d49450d,0x9dfc5249dcf510e0,0xd09dcf5a89dcf570,0xf6ec9dcf6509dcf5,0x21773c9dc])) (br [v27,v43,v49,v99,v164,v224,v329,v401,v463] (lf 51 [0x907118c310ac1b90,0xd493c0da3e73ce02,0x404d9cf524fb3673,0xd9cf525143673d49,0x9380cd4573d494d4,0x85dcf524e04573d4,0x1e5521773c9a4718,0x25143673d94380a4,0xd94380a422951cf5,0x23551cf525143673,0x90905473d49380a4,0xd49450d9cf650e02,0xcf524e0290985473,0x673d94380a428951,0xb029151cf525143,0xcf525143673d9438,0x50d9cf650e02d115,0xd94380b84573d494,0x2f515cf525143673,0x50e02fd15cf524e0,0xd4573d49450d9cf6,0x525143673d94380c,0xd9cf650e938115cf,0xf650fb3673d943c0,0x5103673d94404d9c,0x2773d44450d9cf52,0x6a2773d5c277f149,0x3d942773d742773d,0xe0623e1885dcf277,0x44acd9cf52528369,0xd9cf525353673d9,0x3673d942773d8c51,0x1cf63149]) (lf 51 [0x80a418c310ac1b90,0xdfc6509dcf645493,0xc9dcf6ec9dcf6a89,0x3673d94570da7873,0xd9cf6a89dcf6516a,0x673dbb2773d945d0,0x43673d912673d8c2,0x9dcf6a89dcf68d9,0x6ec9dcf6c89dcf6c,0x1876461d273c9dcf,0x7bc61ee1879061de,0x862311885c61fc18,0xe781891c6241188f,0xdbb2673daa267f05,0x9e05e788f9cf3673,0xf04573d49450e945,0xf651493673d49450,0x5143ed15cf65099c,0x3673d494a0d9cf52,0x15cf65099cf65149,0x94d4d9cf52514405,0x99cf651493673d4,0x4573d49440d5cf65,0x25223673d4947114,0x73d494a0d9cf5])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t8g3 : t8g3.rows.all (refuses 7 t7_0) = true := by decide +kernel
def t8g4 : BankTree := (br [v27,v43,v72,v99,v164,v176,v257,v329,v463] (br [v27,v43,v49,v164,v224,v276,v329,v463,v508] (lf 51 [0x50a418c310ac1b90,0xd494b4d9cf5252b4,0x510d9cf525353673,0x5c524d9cf1773d49,0x3d742773d6a2773d,0x773db02773d94277,0x877861d918749cf2,0x5c61fc187b861e41,0x624718904623e188,0x5c267f05e7c189e0,0x3d742673d6a2673d,0x785dcf2673d94267,0xf52528359e05e3e1,0xcd5473d494d4d5c,0x94524d9cf5251438,0x25143573d942673d,0xdcf5251438151cf5,0x5161773c9a471885,0x3591c621773d9452,0x144491c5e1773d94,0x41e4716391dcf525,0x334a45473d49380a,0x3d4938115cf524e0,0x9380cd447f05dfc7,0x450e0334a46373d4,0x1cf525143573d49]) (lf 51 [0x50e0290310ac1b90,0x9457f05dfc73d494,0xd5fc177f1cf6514,0x45111fc167f1cf65,0xcd537f059fc73d49,0x9450d1cf52514380,0x29063120327273d4,0x8c480cdc9cf524e0,0x347273d49380a41,0xc9cf524e02906312,0xd49380a418c480d5,0xe029063120377273,0x418c480e5c9cf524,0x1203a7273d49380a,0xf1c9cf524e029063,0x73d49380a418c480,0xd0e0290631203f72,0x36373d49404d9cf5,0x7273d49380a41c46,0xf5d0e02906312043,0x447273d49404d9c,0xd9cf5d0e02906312,0x41b4636373d49404,0x380a45473d49380a,0x3d74524d9cf52501,0xf525013573d74267,0x380a418c58121c9c,0x8dcf525013673d74,0x9cf5d0e029063181,0x19c636373d49404d,0x25013673d74380a4,0xd49380a41b551cf5,0xcf5d0e02906e5473,0x90715473d49404d9,0xd49404d9cf5d0e02,0xcf5d0e0290795473,0x908a5473d49404d9,0xd49404d9cf5d0e02,0xcf5d0e0290905473,0x90945473d49404d9,0xa428951cf524e02,0xcf525013673d7438,0x73d74380b029151])) (br [v27,v43,v72,v99,v164,v224,v372,v508] (lf 51 [0xc0a418c480ac1b90,0xe02d115cf525012,0x4573d49404d9cf5d,0x80b84573d49380b7,0x5cf525013673d743,0x404d9cf5d0e02fd1,0x3d74380cd4573d49,0x938115cf52501367,0x73d743c0d9cf5d0e,0x44404d9cf5d0fb36,0x3d5c277f1492773d,0x773d742773d6a277,0xe1885dcf2773d942,0x9cf5d11436988623,0x5bd443673d744acd,0x6f524d9cf5d09dcf,0x89cf277f1742773d,0x45a8d9cf5d15c369,0x1743673d6f2673d7,0x6509dcf6149dcf60,0xcf6e49dcf6c09dcf,0x61d273c9dcf6ec9d,0xe51879061de18764,0x1885c61fc187b861,0x91c6241188f8622a,0x26218]) (lf 51 [0x80a418c480ac1b80,0xe628f9cf367f1743,0x73d49404e9459885,0x493673d49404f045,0xed15cf5d099cf5d1,0xd74524d9cf525013,0x419014573d742673,0xd9cf5250a3673d49,0xf525143673d49438,0x5333673d494acd9c,0x3673d494d4d9cf52,0x493673c5dcf52544,0xd09dcf5a89dcf571,0xf6c09dcf6509dcf5,0xe1876461d273c9dc,0x87f061ee1879061d,0x1c6241188f862171,0x99fc179906262189,0xd099cf5a899cf570,0x773c99cf65099cf5,0x94511662178f85e1,0x551cf5d099cf5d14,0x493673d49404e033,0x4d5cf5d099cf5d1,0xd49404e05473d494,0x21773])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t8g4 : t8g4.rows.all (refuses 7 t7_0) = true := by decide +kernel
def t8g5 : BankTree := (br [v27,v49,v96,v99,v162,v164,v224,v329,v463] (br [v27,v49,v63,v96,v99,v164,v224,v329,v463] (lf 51 [0x4e018c480ac1b90,0x61773c9a4773d494,0x91c621773d745251,0x4491c5e1773d7435,0x34a46391dcf52501,0x5013573d49404e03,0xcf5250138151cf52,0x3d7452515fc177f1,0xc73d74357f05dfc7,0x1cf52501447f059f,0x404e03354dfc167f,0xc9cf525013473d49,0xd49404e029063181,0x5d099cf5d1493673,0x636273d49404d5cf,0xe6373d49380a41b4,0x6373d49380a41c46,0x573d49380b829071,0x1493673d49404e04,0x5d099e473c9dcf5d,0xa46373d49404d5cf,0x53673d4945101380,0x73d94524d9cf5253,0x74525144573d9426,0xd1494573d742673d,0x43573dbb2773d945,0x511cf6ec99cf6517,0x494d4d5cf5251440,0x5095cf651493573d,0x5cf5d14945111cf6,0x120310b205cf5d09,0xb605cf524e029063,0x524e029063120310,0x9063180310ba05cf,0x310be05cf524e02,0x1cf524e02906318]) (lf 51 [0x90631803f0c41b90,0xc48109c9cf524e02,0x437273d49380a418,0x9cf524e029063180,0x49380a418c5d111c,0x9380a418c606373d,0x29063174487273d4,0x90631818dcf524e0,0xdfc5249dcf510e02,0x9dcf5a89dcf5709,0x6a89dcf6509dcf5d,0x368f8621773c9dcf,0x3d493ecd9cf524f0,0x9450d9cf52501367,0x515cf525283673d4,0x4938115cf524e033,0x9380a41e5524773d,0x524e0334a45473d4,0x5dfc73d4938115cf,0x373d49380cd447f0,0x73d6a380a4228636,0xa424951cf524fb36,0x2cca45473d49380,0x524fb2d115cf524e,0xd9cf5a8fb38115cf,0xf5a1493673d68510,0x9cf5a8d9cf5a099c,0x2773d6a524fb4577,0x587273d6a26779cf,0x9cf524e029063180,0xcf524e0290631758,0x9380a418c61181c9,0x380a419c636373d4,0x24e02906e5473d49,0xd49380a41c551cf5,0xcf524e0290795473,0x473d49380a422951,0x551cf524e02908c5,0x905473d49380a423,0x1cf524e0290])) (br [v27,v49,v96,v164,v224,v329,v508] (lf 51 [0x90a218c600c41b90,0xb029151cf524e02,0x49380b44573d4938,0x573d49380b84573d,0xc64573d49380bf4,0x49380cd4573d4938,0x673d493a4e04573d,0xd493ecd9cf524f03,0x450d9cf525013673,0xd9cf525283673d49,0xf525443673d494ac,0xdcf571493673c5dc,0x9dcf5d09dcf5a89,0x6c09dcf6a89dcf65,0x1876461d273c9dcf,0x7d461ee1879061de,0x4623e1885c61fc18,0xd5c267f05e471890,0x73d742673d6a2673,0x2673daa2673d9426,0x493c0d63e1785dcf,0x4d5cf524fb3573d,0x5cf525143573d494,0x380cd4473d494a0d,0x1dcf524e04473d49,0xdcf524e029079539,0x4473d49380cd2914,0x7f1cf524e0]) (lf 51 [0x24e0290600c41b70,0x1cf524e03350dfc5,0xa418c480c42b0724,0x10ac1d9073d49380,0xcf524e0290631203,0x418c480c42b07a41,0xac1f9073d49380a,0xf524e02906312031,0x18c480c42b08241c,0xac219073d49380a4,0x524e029063120310,0x8c480c42b08e41cf,0xc259073d49380a41,0x24e029063120310a,0xc480c42b09a41cf5,0x279073d49380a418,0x4e029063120310ac,0x480c42b0a241cf52,0x99073d49380a418c,0xe029063120310ac2,0x80c42b0aa41cf524,0x9073d49380a418c4,0x29063120310b82b,0x73d493c0d9cf570e,0x5cf524e02907954,0xe029063120310be,0x5473d493c0d9cf57,0xfdc9cf524e029079,0x73d49380a418c480,0x80a418c480ec3181,0x631203c7273d493,0x440fdc9cf524e029,0x86373d49380a418c,0x2773d44380a418c4,0x6a2773d5c277f149,0x3d802773d742773d,0x885dcf2773d94277,0xb3673d493c0da3e1,0x73d49404d9cf524f,0x49450d9cf5250a36,0x573d49380cd4573d,0xa471885dcf524e04,0x380a41e5521773c9,0x24e0334a45473d49,0xdfc73d4938115cf5,0x73d49380cd447f05,0x3d49380a418c6063,0xd49380a41c463637,0xcf52514380a45473,0x1])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t8g5 : t8g5.rows.all (refuses 7 t7_0) = true := by decide +kernel
def t8g6 : BankTree := (br [v43,v49,v72,v99,v164,v224,v324,v463,v473] (br [v43,v49,v72,v99,v144,v164,v224,v348,v463] (lf 51 [0x80a418c3f0c42b90,0x5cf65099cf651493,0x120437273d49450d,0xc0d9cf570e029063,0x4e0290795473d493,0xa418c48111c9cf52,0xf524f03673d5c380,0x73d49380a41e551c,0x3d49380a418c5763,0xd49380a41e463637,0xcf524e02c0a45473,0x24d9cf524f038115,0xc26765cf2773d5c5,0x54dcf524f03573d5,0x487273d49380a41e,0xdcf524e02906315c,0xcf570e0290631618,0x90795473d493c0d9,0x631818dcf524e02,0x493c0d9cf570e029,0xf524e0290795473d,0x570e02906718d8dc,0x6e5473d493c0d9cf,0x93c0d9cf570e0290,0x570e0290715473d4,0x755473d493c0d9cf,0x41e551cf524e0290,0x7f1492773d44380a,0x2773d6a2773d5c27,0xcf2773d942773d74,0x3d493c0da3e1885d,0x9404d9cf524fb367,0x515cf525143673d4,0x4938115cf524e033,0x5dcf2691c621773d,0x1cf524e029086548,0x3673d5c380a42295,0x1cf524f0]) (lf 51 [0x909018c480c42b90,0xd493c0d9cf570e02,0xcf524e0290915473,0x673d5c380a428951,0x4e02c115cf524f03,0x49380ac29151cf52,0x573d49380ad4573d,0x1492773d44380b04,0x73d6a2773d5c277f,0x2773d942773d7427,0x368f862211885dcf,0x3d493ecd9cf524f0,0x9450d9cf52501367,0x73d5c380b44573d4,0xe02e115cf524f036,0x573d493c0d9cf570,0xbf4573d49380ba4,0xcf524f03673d5c38,0xc0d9cf570e033515,0xd49380d84573d493,0x3673d5c3a4e04573,0x3d443c0d9cf524ec,0x773d5c277f149277,0x42773d742773d6a2,0x23e1885dcf2773d9,0xcd9cf524f73693c6,0xcf571013673d5c3e,0x71143673d49428d9,0xa3673d5c4acd9cf5,0x73d55510d9cf5253,0x73d5c27])) (br [v43,v49,v72,v99,v164,v224,v463,v473,v574] (lf 51 [0x80a418c480c42b90,0x5cf520d9d973d443,0x5649dcf555493676,0xcf6009dfc5709dcf,0x61d773c9dcf7009d,0x211882061e618768,0x1795462521893c62,0x1879061de7649dd7,0x7f09e47187f061ee,0xcf56499cf5549a08,0x3d6b2773d6a570d9,0x773d802773d74277,0x2773da32773d942,0x9cf2773dc02773db,0x1de1876861d91874,0x7187f061ee187906,0x8904623e18884621,0x973d6a3693c62471,0x5cf2773d805d0d9d,0x73d943673d802676,0x85dd973cd9d9]) (lf 51 [0x80a418c480c42b90,0xe2185c9e3e765cf3,0x64f1793e3e278845,0x3b0d5cf524f03a51,0x3d493dcf04573d49,0x93f0d9cf524fb367,0x8d9cf525013673d4,0xcf525143673d4942,0x252b3673d49488d9,0x43673d494e8d9cf5,0x1493673c5dcf5254,0x5d09dcf5a89dcf57,0xcf6c09dcf6509dcf,0xde1876461d273c9d,0x187f061ee1879061,0x91c6241188f86217,0x73d5c26948624f18,0x2673d742673d6a26,0x3e1785dcf2673d94,0x3d5c524fb4593c5e,0x573d5c26765cf277,0x1493673d49429014,0x57099d973c9dcf57,0x144573d49428d5cf,0x73d5c525])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t8g6 : t8g6.rows.all (refuses 7 t7_0) = true := by decide +kernel
def t8g7 : BankTree := (br [v43,v49,v72,v164,v224,v329,v463,v473,v508] (br [v43,v49,v72,v121,v164,v224,v299,v329,v463] (lf 51 [0x50a418c480c42b90,0x1cf57099d973d494,0x2c151cf524e02b51,0x80b84573d49380b4,0xd49380bf4573d493,0x4573d49380cd4573,0x9a471885dcf524e0,0x9380d8335521773c,0x73d493c0e04573d4,0xd973c9dcf5714936,0x24f038151cf57099,0x773c9a471885dcf5,0xc621773d5c525161,0x91c6217765cf3691,0x2695647278861727,0x5e1773d5c3591dd9,0x5c9a17765cf3591c,0xe4773d493c112218,0xcf524e02907919d8,0xf524e0290791b98d,0x524e0290791c58dc,0x3d49380a41d54dcf,0xd49380a41ec79637,0xcf524e0290865473,0x473d49380a422951,0x151cf524e02908e5,0xa25473d49380a424,0x29151cf524e0290,0x380b44573d49380b,0x3d49380b84573d49,0xd4573d49380bf457,0x380d84573d49380c,0x3d493a4e04573d49,0x93ecd9cf524f0367,0xd9cf525013673d4,0x73d4945]) (lf 51 [0x80a41e4480c42b90,0xd494e8d9cf5252b3,0x73c5dcf525443673,0xcf5a89dcf5714936,0x9dcf6509dcf5d09d,0x3c9dcf7009dcf6c0,0x9061de1876461d27,0x6208187f061ee187,0x4718904623e1885c,0x6a2673d5c267f05e,0x3d942673d742673d,0xc0d63e1785dcf267,0x5cf524fb3573d493,0x525143573d49404d,0x11cf524e033511cf,0x591c5e1773d49381,0xcd2c0a46385dcf2,0x49380d84573d4938,0x77f1cf524e04573d,0xd49380d833551fc1,0x3673d493c0e04573,0x99d973c9dcf57149,0x473d493c0d5cf570,0xe05473d49380d84,0x457f05dfc73d493c,0x1fc177f1cf57149])) (br [v43,v49,v99,v164,v276,v329,v463,v473] (lf 51 [0x24e0290480c42b90,0xc2782061fc765cf5,0x9fc7649a0817821f,0x7f1cf570d6087f09,0xb0537f1cf524f044,0x83354dcf524e0334,0x3c0e04473d49380d,0x99cf571493573d49,0x81c9cf57095d973c,0x73d49380a41e4631,0x15cf524e02c0a454,0xc524d9cf524f0381,0xd5c26765cf2773d5,0x1e54dcf524f03573,0xc4637273d49380a4,0x151cf524e0290791,0xe04573d49380b029,0xf571493673d493c0,0x5cf57099d973c9dc,0x290796373d493c0d,0x51493673d49450e0,0x9450d5cf65099cf6,0x450e02c0a46373d4,0x99cf651493673d49,0x473d49450d5cf650,0x4d9cf525143c0e05,0x4573d942673d9452,0x65cf2773d5c52514,0x4571494573d5c267,0xd5d973d943673d9,0xd973d943573d9457,0x24d5cf525143c111,0x44473d942573d945,0x73d5c5251]) (lf 51 [0x2514290630c42b80,0x16273d5c25765cf5,0x7173d49380a41e47,0xf524e0290631203c,0x29063120430fe05c,0xc463121c9cf524e0,0xa45473d49380a41,0x138115cf524e02e,0x773d74524d9cf525,0x13573d7426791cf2,0x2907118d89cf5250,0xe46312205cf524e0,0x4d9cf52501380a41,0x3573d742673d7452,0x80b02918dcf52501,0xd74524d9cf525013,0x525013573d742673,0x3d49404f038151cf,0xf5d099cf5d149367,0x4d9cf5250a40515c,0x26765cf2773d5c52,0x3d74571494573d5c,0x973c9dcf60174367,0x1743573d74570d5d,0x3c111d973c99cf60,0x3d74524d5cf52501,0x9429014473d74257,0xc99cf571493573d4,0xc641cf57095d973,0x9380a418c601203f,0x380a418c606273d4,0xe463180488173d49,0xa45473d49380a41,0x4938115cf524e02c,0x9380a41e54dd973d,0x2907918c607173d4,0x80b02914dcf524e0,0x5cf524e04473d493,0xcf524e0290795276,0x1])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t8g7 : t8g7.rows.all (refuses 7 t7_0) = true := by decide +kernel
def t8_0 : BankTree := (br [v27,v43,v49,v99,v164,v276,v299,v329,v463] (br [v27,v43,v49,v72,v99,v164,v276,v404,v463] (br [v23,v43,v49,v72,v205,v224,v329,v463] t8g0 t8g1) (br [v27,v43,v49,v72,v191,v205,v224,v329,v463] t8g2 t8g3)) (br [v43,v49,v63,v99,v164,v224,v329,v404,v463] (br [v27,v43,v72,v99,v224,v257,v329,v463,v583] t8g4 t8g5) (br [v43,v49,v72,v99,v164,v276,v329,v463,v473] t8g6 t8g7)))
theorem safe8 : Safe 8 t8_0 := certify 7 t7_0 t8_0 safe7 (mergeOK (p := [v27,v43,v49,v99,v164,v276,v299,v329,v463]) (mergeOK (p := [v27,v43,v49,v72,v99,v164,v276,v404,v463]) (mergeOK (p := [v23,v43,v49,v72,v205,v224,v329,v463]) vfy_t8g0 vfy_t8g1) (mergeOK (p := [v27,v43,v49,v72,v191,v205,v224,v329,v463]) vfy_t8g2 vfy_t8g3)) (mergeOK (p := [v43,v49,v63,v99,v164,v224,v329,v404,v463]) (mergeOK (p := [v27,v43,v72,v99,v224,v257,v329,v463,v583]) vfy_t8g4 vfy_t8g5) (mergeOK (p := [v43,v49,v72,v99,v164,v276,v329,v463,v473]) vfy_t8g6 vfy_t8g7)))
def t9g0 : BankTree := (br [v27,v43,v49,v72,v99,v164,v224,v329,v463,v466] (lf 50 [0x8c480c42b06c00a0,0xc01a073d49380a41,0x80a418c480c42b06,0x42b06c02a073d493,0x3d49380a418c480c,0xc480c42b06c03a07,0x4a073d49380a418,0xa418c480c42b06c,0x2b06c05a073d4938,0xd49380a418c480c4,0x480c42b06c06a073,0x7a073d49380a418c,0xa418c480c42b06c0,0xb06c08a073d49380,0x49380a418c480c42,0x80c42b06c0aa073d,0xa073d49380a418c4,0x418c480c42b06c0d,0x6c10a073d49380a,0x9380a418c480c42b,0xc42b06c14a073d4,0x73d49380a418c48,0x18c480c42b06c15a,0x6c16a073d49380a4,0x380a418c480c42b0,0xc42b06c17a073d49,0x73d49380a418c480,0x80a418c480c42b81,0x42e0ac1ba073d493,0x3d49380a418c480c,0xa418c480c42f827,0x480fc318273d4938,0x37373d49380a418c,0xcf524e0290631204,0x9380a418c48111cd,0x524e0290635473d4,0x80a418c58121cdcf,0xa418c606473d493,0xa419c636473d4938,0x2906e5573d49380,0x380a41c555cf524e,0x24e0290795573d49,0xd49380a422955cf5,0xcf524e0290905573,0x573d49380a428955,0x119cf524e02c0a45,0xe02e119cf524e02d,0xf524e02fd19cf524,0x119cf524e033519c,0x493c0ddcf524e938,0x4ddcf524fb3773d,0xdcf525143773d494,0x525443773d494acd,0xcf571493773c61cf,0xa1cf5d0a1cf5a8a1,0x1cf6c0a1cf650]) (lf 51 [0x9063120310ac1ba0,0x5d919749cf524e02,0xc197b865e4197786,0x9904663e1985c65f,0x773d5c277f062471,0x42773d742773d6a2,0xa3e1885dcf2773d9,0x524fb3673d493c0d,0x143673d49404d9cf,0xf524e033515cf525,0xc621773d4938115c,0x290795485dcf2691,0x80cd29151cf524e0,0x1cf524e04573d493,0x524e033511fc177f,0x24e0290631818dcf,0x4e02907118d8dcf5,0x49450e029151cf52,0x5099cf651493673d,0x87273d49450d5cf6,0xcf52501380a418c4,0x3d742673d74524d9,0x80c605cf52501357,0xcf524e0290631804,0xf524e02906318189,0x18c480fc310ae41c,0x8c487273d49380a4,0x151cf524e0290791,0xe04573d49380b029,0xf571493673d493c0,0x5cf57099d973c9dc,0x290795373d493c0d,0x1cf524e0]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vfy_t9g0 : t9g0.rows.all (refuses 8 t8_0) = true := by decide +kernel
def t9_0 : BankTree := t9g0
theorem safe9 : Safe 9 t9_0 := certify 8 t8_0 t9_0 safe8 vfy_t9g0
def t10g0 : BankTree := (lf 1 [0x9063120310ac1b90,0x1cf524e02])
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

theorem result : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (36247 : ℕ).testBit (5 * u.val + v.val)) 10) := by
  rintro ⟨C, hm, hs, hr⟩
  exact no_small C hm hs hr

end PEqualNP.Outside.L_meta_53511.Quotient

theorem PEqualNP.Outside.L_meta_53511 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (816751 : ℕ).testBit (6 * u.val + v.val)) 11) := fun h => PEqualNP.Outside.L_meta_53511.Quotient.result (PEqualNP.Outside.L_meta_53511.Short.drop 10 h)
