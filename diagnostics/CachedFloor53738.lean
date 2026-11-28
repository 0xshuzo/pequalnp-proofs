import PEqualNP.Defs

-- Wire bypass lemmas from the published L_meta_1485.
namespace PEqualNP.Outside.L_meta_53738.Pin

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

end PEqualNP.Outside.L_meta_53738.Pin


namespace PEqualNP.Outside.L_meta_53738.Shrink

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

end PEqualNP.Outside.L_meta_53738.Shrink

namespace PEqualNP.Outside.L_meta_53738.Contraction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open PEqualNP.Outside.L_meta_53738.Pin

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

end PEqualNP.Outside.L_meta_53738.Contraction

namespace PEqualNP.Outside.L_meta_53738.Contraction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open PEqualNP.Outside.L_meta_53738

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

end PEqualNP.Outside.L_meta_53738.Contraction


namespace PEqualNP.Outside.L_meta_53738.Step0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.L_meta_53738.Contraction
def embed (v : Fin 5) : Fin 6 := if v.val < 5 then ⟨v.val, by omega⟩ else ⟨v.val+1,by omega⟩
def reducedPin (S t : Nat) : Nat := if t < 9 then t else if t = 9 then S else t - 1
theorem transport : ∀ (u : Fin 4) (v : Fin 5) (i : Fin 10), i.val ≠ 9 →
    (oneEach u (embed v)).getD i.val false = (oneEach u v).getD (reducedPin 0 i.val) false := by decide +kernel
theorem noPin : ∀ (u : Fin 4) (v : Fin 5), (oneEach u (embed v)).getD 9 false = false := by decide +kernel
theorem sameLabels : ∀ (u : Fin 4) (v : Fin 5), (fun (u : Fin 4) (v : Fin 6) => (291574 : ℕ).testBit (6 * u.val + v.val)) u (embed v) = (fun (u : Fin 4) (v : Fin 5) => (40310 : ℕ).testBit (5 * u.val + v.val)) u v := by decide +kernel
theorem drop (k : Nat) : RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (291574 : ℕ).testBit (6 * u.val + v.val)) (k+1) → RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (40310 : ℕ).testBit (5 * u.val + v.val)) k := by
  rintro ⟨C,hm,hs,hr⟩
  let S := 9 + C.size
  have routes (i : Nat) (hi : i < 10) : reducedPin S i < 9 ∨ reducedPin S i = 9 + C.size := by
    by_cases h : i < 9
    · left; simpa [reducedPin,h] using (show i < 9 by omega)
    · by_cases j : i = 9
      · right; simp [reducedPin,h,j,S]
      · left; simp only [reducedPin,if_neg h,if_neg j]; omega
  let x := oneEach (0 : Fin 4) (5 : Fin 6)
  let y := oneEach (0 : Fin 4) (0 : Fin 6)
  let z := oneEach (0 : Fin 4) (1 : Fin 6)
  have cmp (i : Nat) (other : i ≠ 9) (bit : x.getD i false = true) : y.getD i false = true := by
    by_cases b : i < 10
    · exact (show ∀ t : Fin 10, t.val ≠ 9 → x.getD t.val false = true → y.getD t.val false = true by decide +kernel) ⟨i,b⟩ other bit
    · have len : x.length = 10 := by decide
      rw [List.getD_eq_default _ _ (by omega)] at bit
      contradiction
  have px : C.eval x = true := by dsimp only [x]; rw [hr] <;> decide
  have ny : C.eval y = false := by dsimp only [y]; rw [hr] <;> decide
  have pz : C.eval z = true := by dsimp only [z]; rw [hr] <;> decide
  obtain ⟨D,md,cost,eval⟩ := contractProjection (n:=10) (m:=9) (j:=9) hm (by decide)
    (reducedPin S) routes (x:=x) (y:=y) (by decide) (by decide) cmp px ny (z:=z) (by decide) (by decide) pz
  refine ⟨D,md,by omega,?_⟩
  intro u v
  have lenA : (oneEach u (embed v)).length = 10 := by simp [oneEach]
  have lenB : (oneEach u v).length = 9 := by simp [oneEach]
  have agree (i : Nat) (hi : i < 10) : (oneEach u (embed v)).getD i false =
      (oneEach u v).getD (reducedPin S i) false := by
    by_cases h : i = 9
    · subst i
      rw [noPin]
      change false = (oneEach u v).getD S false
      exact (List.getD_eq_default _ _ (by dsimp [S]; omega)).symm
    · simpa [reducedPin,h] using transport u v ⟨i,hi⟩ h
  rw [eval _ _ lenA lenB (noPin u v) agree,hr]
  exact sameLabels u v
end PEqualNP.Outside.L_meta_53738.Step0

namespace PEqualNP.Outside.L_meta_53738.Step1
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.L_meta_53738.Contraction
def embed (v : Fin 4) : Fin 5 := if v.val < 4 then ⟨v.val, by omega⟩ else ⟨v.val+1,by omega⟩
def reducedPin (S t : Nat) : Nat := if t < 8 then t else if t = 8 then S else t - 1
theorem transport : ∀ (u : Fin 4) (v : Fin 4) (i : Fin 9), i.val ≠ 8 →
    (oneEach u (embed v)).getD i.val false = (oneEach u v).getD (reducedPin 0 i.val) false := by decide +kernel
theorem noPin : ∀ (u : Fin 4) (v : Fin 4), (oneEach u (embed v)).getD 8 false = false := by decide +kernel
theorem sameLabels : ∀ (u : Fin 4) (v : Fin 4), (fun (u : Fin 4) (v : Fin 5) => (40310 : ℕ).testBit (5 * u.val + v.val)) u (embed v) = (fun (u : Fin 4) (v : Fin 4) => (6070 : ℕ).testBit (4 * u.val + v.val)) u v := by decide +kernel
theorem drop (k : Nat) : RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (40310 : ℕ).testBit (5 * u.val + v.val)) (k+1) → RepSizeAtMost (fun (u : Fin 4) (v : Fin 4) => (6070 : ℕ).testBit (4 * u.val + v.val)) k := by
  rintro ⟨C,hm,hs,hr⟩
  let S := 8 + C.size
  have routes (i : Nat) (hi : i < 9) : reducedPin S i < 8 ∨ reducedPin S i = 8 + C.size := by
    by_cases h : i < 8
    · left; simpa [reducedPin,h] using (show i < 8 by omega)
    · by_cases j : i = 8
      · right; simp [reducedPin,h,j,S]
      · left; simp only [reducedPin,if_neg h,if_neg j]; omega
  let x := oneEach (0 : Fin 4) (4 : Fin 5)
  let y := oneEach (0 : Fin 4) (0 : Fin 5)
  let z := oneEach (0 : Fin 4) (1 : Fin 5)
  have cmp (i : Nat) (other : i ≠ 8) (bit : x.getD i false = true) : y.getD i false = true := by
    by_cases b : i < 9
    · exact (show ∀ t : Fin 9, t.val ≠ 8 → x.getD t.val false = true → y.getD t.val false = true by decide +kernel) ⟨i,b⟩ other bit
    · have len : x.length = 9 := by decide
      rw [List.getD_eq_default _ _ (by omega)] at bit
      contradiction
  have px : C.eval x = true := by dsimp only [x]; rw [hr] <;> decide
  have ny : C.eval y = false := by dsimp only [y]; rw [hr] <;> decide
  have pz : C.eval z = true := by dsimp only [z]; rw [hr] <;> decide
  obtain ⟨D,md,cost,eval⟩ := contractProjection (n:=9) (m:=8) (j:=8) hm (by decide)
    (reducedPin S) routes (x:=x) (y:=y) (by decide) (by decide) cmp px ny (z:=z) (by decide) (by decide) pz
  refine ⟨D,md,by omega,?_⟩
  intro u v
  have lenA : (oneEach u (embed v)).length = 9 := by simp [oneEach]
  have lenB : (oneEach u v).length = 8 := by simp [oneEach]
  have agree (i : Nat) (hi : i < 9) : (oneEach u (embed v)).getD i false =
      (oneEach u v).getD (reducedPin S i) false := by
    by_cases h : i = 8
    · subst i
      rw [noPin]
      change false = (oneEach u v).getD S false
      exact (List.getD_eq_default _ _ (by dsimp [S]; omega)).symm
    · simpa [reducedPin,h] using transport u v ⟨i,hi⟩ h
  rw [eval _ _ lenA lenB (noPin u v) agree,hr]
  exact sameLabels u v
end PEqualNP.Outside.L_meta_53738.Step1

namespace PEqualNP.Outside.L_meta_53738
open PEqualNP.Represents
theorem minor : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (291574 : ℕ).testBit (6 * u.val + v.val)) 11 → PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 4) => (6070 : ℕ).testBit (4 * u.val + v.val)) 9 := fun h => PEqualNP.Outside.L_meta_53738.Step1.drop 9 (PEqualNP.Outside.L_meta_53738.Step0.drop 10 h)
end PEqualNP.Outside.L_meta_53738

namespace PEqualNP.Outside.L_meta_53738.Minor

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
  [(BitVec.ofNat 126 ((0x1fff * 2^64 + 0x83060c183060c183) : Nat)), (BitVec.ofNat 126 ((0x3ffffe000 * 2^64 + 0x408102040810204) : Nat)), (BitVec.ofNat 126 ((0x7ffffc00000000 * 2^64 + 0x810204081020408) : Nat)), (BitVec.ofNat 126 ((0x3f80000000000000 * 2^64 + 0x70e1c3870e1c3870) : Nat)), (BitVec.ofNat 126 ((0x3f8001fc000fe000 * 2^64 + 0x102040810204081) : Nat)), (BitVec.ofNat 126 ((0xfe0007f0003f * 2^64 + 0x9020408102040810) : Nat)), (BitVec.ofNat 126 ((0x7f000000001fc0 * 2^64 + 0x2448912244891224) : Nat)), (BitVec.ofNat 126 ((0x3f8000000 * 2^64 + 0x4a952a54a952a54a) : Nat))]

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

def A : Fin 4 → Fin 4 → Bool := fun (u : Fin 4) (v : Fin 4) => (6070 : ℕ).testBit (4 * u.val + v.val)

def posL : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 2), (1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0)]

def negL : List (Fin 4 × Fin 4) :=
  [(0, 0), (0, 3), (1, 2), (2, 3), (3, 1), (3, 2), (3, 3)]

def samp (k : Fin 126) : Fin 4 × Fin 4 :=
  if k.val < 63 then negL.getD (k.val % 7) (0, 0) else posL.getD ((k.val - 63) / 7) (0, 0)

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
def w0 : W := 0x0
def w1 : W := 0x102040810204081
def w2 : W := 0x204081020408102
def w3 : W := 0x408102040810204
def w4 : W := 0x810204081020408
def w5 : W := 0x1020408102040810
def w6 : W := 0x2040810204081020
def w7 : W := 0x4081020408102040
def w8 : W := (BitVec.ofNat 126 ((0x3f * 2^64 + 0x8000000000000000) : Nat))
def w9 : W := (BitVec.ofNat 126 ((0x1fc0 * 2^64 + 0x0) : Nat))
def w10 : W := (BitVec.ofNat 126 ((0x1fff * 2^64 + 0x8000000000000000) : Nat))
def w11 : W := (BitVec.ofNat 126 ((0x1fff * 2^64 + 0x83060c183060c183) : Nat))
def w12 : W := (BitVec.ofNat 126 ((0x1fff * 2^64 + 0x8b162c58b162c58b) : Nat))
def w13 : W := (BitVec.ofNat 126 ((0x1fff * 2^64 + 0xc3870e1c3870e1c3) : Nat))
def w14 : W := (BitVec.ofNat 126 ((0xfe000 * 2^64 + 0x0) : Nat))
def w15 : W := (BitVec.ofNat 126 ((0xfffc0 * 2^64 + 0x0) : Nat))
def w16 : W := (BitVec.ofNat 126 ((0xfffff * 2^64 + 0x83060c183060c183) : Nat))
def w17 : W := (BitVec.ofNat 126 ((0x7f00000 * 2^64 + 0x0) : Nat))
def w18 : W := (BitVec.ofNat 126 ((0x7f01fff * 2^64 + 0x83060c183060c183) : Nat))
def w19 : W := (BitVec.ofNat 126 ((0x3f8000000 * 2^64 + 0x0) : Nat))
def w20 : W := (BitVec.ofNat 126 ((0x3f8000000 * 2^64 + 0x204081020408102) : Nat))
def w21 : W := (BitVec.ofNat 126 ((0x3f8000000 * 2^64 + 0x810204081020408) : Nat))
def w22 : W := (BitVec.ofNat 126 ((0x3f8000000 * 2^64 + 0x4081020408102040) : Nat))
def w23 : W := (BitVec.ofNat 126 ((0x3f8000000 * 2^64 + 0x4a952a54a952a54a) : Nat))
def w24 : W := (BitVec.ofNat 126 ((0x3f8000000 * 2^64 + 0x4b972e5cb972e5cb) : Nat))
def w25 : W := (BitVec.ofNat 126 ((0x3f8000000 * 2^64 + 0x5ab56ad5ab56ad5a) : Nat))
def w26 : W := (BitVec.ofNat 126 ((0x3f8000000 * 2^64 + 0x6ad5ab56ad5ab56a) : Nat))
def w27 : W := (BitVec.ofNat 126 ((0x3f800003f * 2^64 + 0xca952a54a952a54a) : Nat))
def w28 : W := (BitVec.ofNat 126 ((0x3f8001fc0 * 2^64 + 0x0) : Nat))
def w29 : W := (BitVec.ofNat 126 ((0x3f8001fc0 * 2^64 + 0x4a952a54a952a54a) : Nat))
def w30 : W := (BitVec.ofNat 126 ((0x3f8001fff * 2^64 + 0x8000000000000000) : Nat))
def w31 : W := (BitVec.ofNat 126 ((0x3f8001fff * 2^64 + 0x83060c183060c183) : Nat))
def w32 : W := (BitVec.ofNat 126 ((0x3f8001fff * 2^64 + 0x8b162c58b162c58b) : Nat))
def w33 : W := (BitVec.ofNat 126 ((0x3f8001fff * 2^64 + 0xc3870e1c3870e1c3) : Nat))
def w34 : W := (BitVec.ofNat 126 ((0x3f8001fff * 2^64 + 0xca952a54a952a54a) : Nat))
def w35 : W := (BitVec.ofNat 126 ((0x3f8001fff * 2^64 + 0xcb972e5cb972e5cb) : Nat))
def w36 : W := (BitVec.ofNat 126 ((0x3f80fe000 * 2^64 + 0x0) : Nat))
def w37 : W := (BitVec.ofNat 126 ((0x3f80fe000 * 2^64 + 0x4a952a54a952a54a) : Nat))
def w38 : W := (BitVec.ofNat 126 ((0x3f80fffc0 * 2^64 + 0x0) : Nat))
def w39 : W := (BitVec.ofNat 126 ((0x3f80fffc0 * 2^64 + 0x4a952a54a952a54a) : Nat))
def w40 : W := (BitVec.ofNat 126 ((0x3f80fffff * 2^64 + 0x83060c183060c183) : Nat))
def w41 : W := (BitVec.ofNat 126 ((0x3f80fffff * 2^64 + 0xcb972e5cb972e5cb) : Nat))
def w42 : W := (BitVec.ofNat 126 ((0x3fff00000 * 2^64 + 0x0) : Nat))
def w43 : W := (BitVec.ofNat 126 ((0x3fff00000 * 2^64 + 0x4a952a54a952a54a) : Nat))
def w44 : W := (BitVec.ofNat 126 ((0x3fff01fff * 2^64 + 0x83060c183060c183) : Nat))
def w45 : W := (BitVec.ofNat 126 ((0x3fff01fff * 2^64 + 0xcb972e5cb972e5cb) : Nat))
def w46 : W := (BitVec.ofNat 126 ((0x3ffffe000 * 2^64 + 0x0) : Nat))
def w47 : W := (BitVec.ofNat 126 ((0x3ffffe000 * 2^64 + 0x408102040810204) : Nat))
def w48 : W := (BitVec.ofNat 126 ((0x3ffffe000 * 2^64 + 0x2448912244891224) : Nat))
def w49 : W := (BitVec.ofNat 126 ((0x3ffffe000 * 2^64 + 0x4e9d3a74e9d3a74e) : Nat))
def w50 : W := (BitVec.ofNat 126 ((0x3ffffe03f * 2^64 + 0x8408102040810204) : Nat))
def w51 : W := (BitVec.ofNat 126 ((0x3ffffffc0 * 2^64 + 0x408102040810204) : Nat))
def w52 : W := (BitVec.ofNat 126 ((0x3ffffffff * 2^64 + 0x870e1c3870e1c387) : Nat))
def w53 : W := (BitVec.ofNat 126 ((0x3ffffffff * 2^64 + 0xcf9f3e7cf9f3e7cf) : Nat))
def w54 : W := (BitVec.ofNat 126 ((0x1fc00000000 * 2^64 + 0x0) : Nat))
def w55 : W := (BitVec.ofNat 126 ((0x1fc00001fff * 2^64 + 0x83060c183060c183) : Nat))
def w56 : W := (BitVec.ofNat 126 ((0x1fff8000000 * 2^64 + 0x4a952a54a952a54a) : Nat))
def w57 : W := (BitVec.ofNat 126 ((0x1fff8001fff * 2^64 + 0xcb972e5cb972e5cb) : Nat))
def w58 : W := (BitVec.ofNat 126 ((0x1ffffffe000 * 2^64 + 0x408102040810204) : Nat))
def w59 : W := (BitVec.ofNat 126 ((0xfe0000000000 * 2^64 + 0x0) : Nat))
def w60 : W := (BitVec.ofNat 126 ((0xfe0000001fff * 2^64 + 0x83060c183060c183) : Nat))
def w61 : W := (BitVec.ofNat 126 ((0xfe0007f0003f * 2^64 + 0x9020408102040810) : Nat))
def w62 : W := (BitVec.ofNat 126 ((0xfe0007f0003f * 2^64 + 0xb060c183060c1830) : Nat))
def w63 : W := (BitVec.ofNat 126 ((0xfe0007f0003f * 2^64 + 0xd0a142850a142850) : Nat))
def w64 : W := (BitVec.ofNat 126 ((0xfe0007f01fff * 2^64 + 0x9020408102040810) : Nat))
def w65 : W := (BitVec.ofNat 126 ((0xfe0007f01fff * 2^64 + 0x93264c993264c993) : Nat))
def w66 : W := (BitVec.ofNat 126 ((0xfe0007ffe03f * 2^64 + 0x9020408102040810) : Nat))
def w67 : W := (BitVec.ofNat 126 ((0xfe0007ffffff * 2^64 + 0x9020408102040810) : Nat))
def w68 : W := (BitVec.ofNat 126 ((0xfe03f8000000 * 2^64 + 0x4a952a54a952a54a) : Nat))
def w69 : W := (BitVec.ofNat 126 ((0xfe03f8001fff * 2^64 + 0xcb972e5cb972e5cb) : Nat))
def w70 : W := (BitVec.ofNat 126 ((0xfe03fff0003f * 2^64 + 0x9020408102040810) : Nat))
def w71 : W := (BitVec.ofNat 126 ((0xfe03fff0003f * 2^64 + 0xd0a142850a142850) : Nat))
def w72 : W := (BitVec.ofNat 126 ((0xfe03fff0003f * 2^64 + 0xdab56ad5ab56ad5a) : Nat))
def w73 : W := (BitVec.ofNat 126 ((0xfe03fff01fff * 2^64 + 0x9020408102040810) : Nat))
def w74 : W := (BitVec.ofNat 126 ((0xfe03fff01fff * 2^64 + 0xdbb76eddbb76eddb) : Nat))
def w75 : W := (BitVec.ofNat 126 ((0xfe03ffffe000 * 2^64 + 0x408102040810204) : Nat))
def w76 : W := (BitVec.ofNat 126 ((0xfe03ffffe03f * 2^64 + 0x9020408102040810) : Nat))
def w77 : W := (BitVec.ofNat 126 ((0xfe03ffffe03f * 2^64 + 0x942850a142850a14) : Nat))
def w78 : W := (BitVec.ofNat 126 ((0xfe03ffffffff * 2^64 + 0x9020408102040810) : Nat))
def w79 : W := (BitVec.ofNat 126 ((0xfffc07f0003f * 2^64 + 0x9020408102040810) : Nat))
def w80 : W := (BitVec.ofNat 126 ((0x7f000000000000 * 2^64 + 0x0) : Nat))
def w81 : W := (BitVec.ofNat 126 ((0x7f000000001fc0 * 2^64 + 0x0) : Nat))
def w82 : W := (BitVec.ofNat 126 ((0x7f000000001fc0 * 2^64 + 0x2448912244891224) : Nat))
def w83 : W := (BitVec.ofNat 126 ((0x7f000000001fc0 * 2^64 + 0x3468d1a3468d1a34) : Nat))
def w84 : W := (BitVec.ofNat 126 ((0x7f000000001fc0 * 2^64 + 0x64c993264c993264) : Nat))
def w85 : W := (BitVec.ofNat 126 ((0x7f000000001fff * 2^64 + 0x83060c183060c183) : Nat))
def w86 : W := (BitVec.ofNat 126 ((0x7f000000001fff * 2^64 + 0xa448912244891224) : Nat))
def w87 : W := (BitVec.ofNat 126 ((0x7f000000001fff * 2^64 + 0xa74e9d3a74e9d3a7) : Nat))
def w88 : W := (BitVec.ofNat 126 ((0x7f0000000fffc0 * 2^64 + 0x2448912244891224) : Nat))
def w89 : W := (BitVec.ofNat 126 ((0x7f000007f01fc0 * 2^64 + 0x2448912244891224) : Nat))
def w90 : W := (BitVec.ofNat 126 ((0x7f0003f8000000 * 2^64 + 0x0) : Nat))
def w91 : W := (BitVec.ofNat 126 ((0x7f0003f8000000 * 2^64 + 0x4a952a54a952a54a) : Nat))
def w92 : W := (BitVec.ofNat 126 ((0x7f0003f8001fc0 * 2^64 + 0x2448912244891224) : Nat))
def w93 : W := (BitVec.ofNat 126 ((0x7f0003f8001fc0 * 2^64 + 0x6eddbb76eddbb76e) : Nat))
def w94 : W := (BitVec.ofNat 126 ((0x7f0003f8001fff * 2^64 + 0x83060c183060c183) : Nat))
def w95 : W := (BitVec.ofNat 126 ((0x7f0003f8001fff * 2^64 + 0xcb972e5cb972e5cb) : Nat))
def w96 : W := (BitVec.ofNat 126 ((0x7f0003f8001fff * 2^64 + 0xefdfbf7efdfbf7ef) : Nat))
def w97 : W := (BitVec.ofNat 126 ((0x7f0003ffffe000 * 2^64 + 0x408102040810204) : Nat))
def w98 : W := (BitVec.ofNat 126 ((0x7f0003ffffffc0 * 2^64 + 0x408102040810204) : Nat))
def w99 : W := (BitVec.ofNat 126 ((0x7f0003ffffffc0 * 2^64 + 0x2448912244891224) : Nat))
def w100 : W := (BitVec.ofNat 126 ((0x7f0003ffffffc0 * 2^64 + 0x6eddbb76eddbb76e) : Nat))
def w101 : W := (BitVec.ofNat 126 ((0x7f0003ffffffff * 2^64 + 0xa448912244891224) : Nat))
def w102 : W := (BitVec.ofNat 126 ((0x7f0003ffffffff * 2^64 + 0xa74e9d3a74e9d3a7) : Nat))
def w103 : W := (BitVec.ofNat 126 ((0x7f0003ffffffff * 2^64 + 0xefdfbf7efdfbf7ef) : Nat))
def w104 : W := (BitVec.ofNat 126 ((0x7f01fc00001fc0 * 2^64 + 0x2448912244891224) : Nat))
def w105 : W := (BitVec.ofNat 126 ((0x7f01ffffffffc0 * 2^64 + 0x2448912244891224) : Nat))
def w106 : W := (BitVec.ofNat 126 ((0x7ffe0000001fc0 * 2^64 + 0x2448912244891224) : Nat))
def w107 : W := (BitVec.ofNat 126 ((0x7ffe0000001fff * 2^64 + 0x8000000000000000) : Nat))
def w108 : W := (BitVec.ofNat 126 ((0x7ffe0007f0003f * 2^64 + 0x9020408102040810) : Nat))
def w109 : W := (BitVec.ofNat 126 ((0x7ffe0007f01fff * 2^64 + 0x9020408102040810) : Nat))
def w110 : W := (BitVec.ofNat 126 ((0x7ffe0007f01fff * 2^64 + 0xb468d1a3468d1a34) : Nat))
def w111 : W := (BitVec.ofNat 126 ((0x7ffe03fff0003f * 2^64 + 0x9020408102040810) : Nat))
def w112 : W := (BitVec.ofNat 126 ((0x7ffe03fff01fff * 2^64 + 0xb468d1a3468d1a34) : Nat))
def w113 : W := (BitVec.ofNat 126 ((0x7ffe03ffffffc0 * 2^64 + 0x2448912244891224) : Nat))
def w114 : W := (BitVec.ofNat 126 ((0x7ffe03ffffffff * 2^64 + 0xb468d1a3468d1a34) : Nat))
def w115 : W := (BitVec.ofNat 126 ((0x7ffffc00000000 * 2^64 + 0x810204081020408) : Nat))
def w116 : W := (BitVec.ofNat 126 ((0x7ffffc00000000 * 2^64 + 0xa142850a142850a) : Nat))
def w117 : W := (BitVec.ofNat 126 ((0x7ffffc00000000 * 2^64 + 0x4891224489122448) : Nat))
def w118 : W := (BitVec.ofNat 126 ((0x7ffffc0000003f * 2^64 + 0x8810204081020408) : Nat))
def w119 : W := (BitVec.ofNat 126 ((0x7ffffc00001fc0 * 2^64 + 0x810204081020408) : Nat))
def w120 : W := (BitVec.ofNat 126 ((0x7ffffc00001fc0 * 2^64 + 0x2c58b162c58b162c) : Nat))
def w121 : W := (BitVec.ofNat 126 ((0x7ffffc00001fff * 2^64 + 0x8810204081020408) : Nat))
def w122 : W := (BitVec.ofNat 126 ((0x7ffffc00001fff * 2^64 + 0x8b162c58b162c58b) : Nat))
def w123 : W := (BitVec.ofNat 126 ((0x7ffffc000fe000 * 2^64 + 0x810204081020408) : Nat))
def w124 : W := (BitVec.ofNat 126 ((0x7ffffc000fffc0 * 2^64 + 0x810204081020408) : Nat))
def w125 : W := (BitVec.ofNat 126 ((0x7ffffc07f00000 * 2^64 + 0x810204081020408) : Nat))
def w126 : W := (BitVec.ofNat 126 ((0x7ffffc07f0003f * 2^64 + 0x983060c183060c18) : Nat))
def w127 : W := (BitVec.ofNat 126 ((0x7ffffff8000000 * 2^64 + 0x810204081020408) : Nat))
def w128 : W := (BitVec.ofNat 126 ((0x7ffffff8000000 * 2^64 + 0xa142850a142850a) : Nat))
def w129 : W := (BitVec.ofNat 126 ((0x7ffffff8000000 * 2^64 + 0x4891224489122448) : Nat))
def w130 : W := (BitVec.ofNat 126 ((0x7ffffff8000000 * 2^64 + 0x4a952a54a952a54a) : Nat))
def w131 : W := (BitVec.ofNat 126 ((0x7ffffff800003f * 2^64 + 0xca952a54a952a54a) : Nat))
def w132 : W := (BitVec.ofNat 126 ((0x7ffffff8001fc0 * 2^64 + 0x810204081020408) : Nat))
def w133 : W := (BitVec.ofNat 126 ((0x7ffffff8001fc0 * 2^64 + 0x4a952a54a952a54a) : Nat))
def w134 : W := (BitVec.ofNat 126 ((0x7ffffff8001fc0 * 2^64 + 0x6eddbb76eddbb76e) : Nat))
def w135 : W := (BitVec.ofNat 126 ((0x7ffffff8001fff * 2^64 + 0x8810204081020408) : Nat))
def w136 : W := (BitVec.ofNat 126 ((0x7ffffff8001fff * 2^64 + 0x8b162c58b162c58b) : Nat))
def w137 : W := (BitVec.ofNat 126 ((0x7ffffff8001fff * 2^64 + 0xca952a54a952a54a) : Nat))
def w138 : W := (BitVec.ofNat 126 ((0x7ffffff8001fff * 2^64 + 0xcb972e5cb972e5cb) : Nat))
def w139 : W := (BitVec.ofNat 126 ((0x7ffffff80fe000 * 2^64 + 0x810204081020408) : Nat))
def w140 : W := (BitVec.ofNat 126 ((0x7ffffff80fe000 * 2^64 + 0x4a952a54a952a54a) : Nat))
def w141 : W := (BitVec.ofNat 126 ((0x7ffffff80fffc0 * 2^64 + 0x810204081020408) : Nat))
def w142 : W := (BitVec.ofNat 126 ((0x7ffffffff00000 * 2^64 + 0x810204081020408) : Nat))
def w143 : W := (BitVec.ofNat 126 ((0x7ffffffff00000 * 2^64 + 0x4a952a54a952a54a) : Nat))
def w144 : W := (BitVec.ofNat 126 ((0x7ffffffff0003f * 2^64 + 0xdab56ad5ab56ad5a) : Nat))
def w145 : W := (BitVec.ofNat 126 ((0x7fffffffffe000 * 2^64 + 0xc183060c183060c) : Nat))
def w146 : W := (BitVec.ofNat 126 ((0x7fffffffffe000 * 2^64 + 0x4e9d3a74e9d3a74e) : Nat))
def w147 : W := (BitVec.ofNat 126 ((0x7fffffffffffc0 * 2^64 + 0x2c58b162c58b162c) : Nat))
def w148 : W := (BitVec.ofNat 126 ((0x7fffffffffffc0 * 2^64 + 0x6eddbb76eddbb76e) : Nat))
def w149 : W := (BitVec.ofNat 126 ((0x3f80000000000000 * 2^64 + 0x0) : Nat))
def w150 : W := (BitVec.ofNat 126 ((0x3f80000000000000 * 2^64 + 0x1020408102040810) : Nat))
def w151 : W := (BitVec.ofNat 126 ((0x3f80000000000000 * 2^64 + 0x2040810204081020) : Nat))
def w152 : W := (BitVec.ofNat 126 ((0x3f80000000000000 * 2^64 + 0x4081020408102040) : Nat))
def w153 : W := (BitVec.ofNat 126 ((0x3f80000000000000 * 2^64 + 0x70e1c3870e1c3870) : Nat))
def w154 : W := (BitVec.ofNat 126 ((0x3f80000000000000 * 2^64 + 0x72e5cb972e5cb972) : Nat))
def w155 : W := (BitVec.ofNat 126 ((0x3f80000000000000 * 2^64 + 0x74e9d3a74e9d3a74) : Nat))
def w156 : W := (BitVec.ofNat 126 ((0x3f80000000000000 * 2^64 + 0x78f1e3c78f1e3c78) : Nat))
def w157 : W := (BitVec.ofNat 126 ((0x3f8000000000003f * 2^64 + 0x8000000000000000) : Nat))
def w158 : W := (BitVec.ofNat 126 ((0x3f8000000000003f * 2^64 + 0xf0e1c3870e1c3870) : Nat))
def w159 : W := (BitVec.ofNat 126 ((0x3f80000000001fc0 * 2^64 + 0x0) : Nat))
def w160 : W := (BitVec.ofNat 126 ((0x3f80000000001fc0 * 2^64 + 0x70e1c3870e1c3870) : Nat))
def w161 : W := (BitVec.ofNat 126 ((0x3f80000000001fff * 2^64 + 0x83060c183060c183) : Nat))
def w162 : W := (BitVec.ofNat 126 ((0x3f80000000001fff * 2^64 + 0xf3e7cf9f3e7cf9f3) : Nat))
def w163 : W := (BitVec.ofNat 126 ((0x3f800000000fe000 * 2^64 + 0x0) : Nat))
def w164 : W := (BitVec.ofNat 126 ((0x3f800000000fe000 * 2^64 + 0x70e1c3870e1c3870) : Nat))
def w165 : W := (BitVec.ofNat 126 ((0x3f800000000fffc0 * 2^64 + 0x0) : Nat))
def w166 : W := (BitVec.ofNat 126 ((0x3f800000000fffc0 * 2^64 + 0x70e1c3870e1c3870) : Nat))
def w167 : W := (BitVec.ofNat 126 ((0x3f80000007f00000 * 2^64 + 0x70e1c3870e1c3870) : Nat))
def w168 : W := (BitVec.ofNat 126 ((0x3f800003f8000000 * 2^64 + 0x0) : Nat))
def w169 : W := (BitVec.ofNat 126 ((0x3f800003f8000000 * 2^64 + 0x4a952a54a952a54a) : Nat))
def w170 : W := (BitVec.ofNat 126 ((0x3f800003f8000000 * 2^64 + 0x5ab56ad5ab56ad5a) : Nat))
def w171 : W := (BitVec.ofNat 126 ((0x3f800003f8000000 * 2^64 + 0x6ad5ab56ad5ab56a) : Nat))
def w172 : W := (BitVec.ofNat 126 ((0x3f800003f8000000 * 2^64 + 0x70e1c3870e1c3870) : Nat))
def w173 : W := (BitVec.ofNat 126 ((0x3f800003f8000000 * 2^64 + 0x72e5cb972e5cb972) : Nat))
def w174 : W := (BitVec.ofNat 126 ((0x3f800003f8000000 * 2^64 + 0x78f1e3c78f1e3c78) : Nat))
def w175 : W := (BitVec.ofNat 126 ((0x3f800003f8000000 * 2^64 + 0x7af5ebd7af5ebd7a) : Nat))
def w176 : W := (BitVec.ofNat 126 ((0x3f800003f800003f * 2^64 + 0xca952a54a952a54a) : Nat))
def w177 : W := (BitVec.ofNat 126 ((0x3f800003f800003f * 2^64 + 0xfaf5ebd7af5ebd7a) : Nat))
def w178 : W := (BitVec.ofNat 126 ((0x3f800003f8001fc0 * 2^64 + 0x4a952a54a952a54a) : Nat))
def w179 : W := (BitVec.ofNat 126 ((0x3f800003f8001fc0 * 2^64 + 0x70e1c3870e1c3870) : Nat))
def w180 : W := (BitVec.ofNat 126 ((0x3f800003f8001fc0 * 2^64 + 0x7af5ebd7af5ebd7a) : Nat))
def w181 : W := (BitVec.ofNat 126 ((0x3f800003f8001fff * 2^64 + 0xcb972e5cb972e5cb) : Nat))
def w182 : W := (BitVec.ofNat 126 ((0x3f800003f8001fff * 2^64 + 0xfbf7efdfbf7efdfb) : Nat))
def w183 : W := (BitVec.ofNat 126 ((0x3f800003f80fe000 * 2^64 + 0x4081020408102040) : Nat))
def w184 : W := (BitVec.ofNat 126 ((0x3f800003f80fe000 * 2^64 + 0x4a952a54a952a54a) : Nat))
def w185 : W := (BitVec.ofNat 126 ((0x3f800003f80fe000 * 2^64 + 0x70e1c3870e1c3870) : Nat))
def w186 : W := (BitVec.ofNat 126 ((0x3f800003f80fe000 * 2^64 + 0x7af5ebd7af5ebd7a) : Nat))
def w187 : W := (BitVec.ofNat 126 ((0x3f800003f80fffc0 * 2^64 + 0x4081020408102040) : Nat))
def w188 : W := (BitVec.ofNat 126 ((0x3f800003fff00000 * 2^64 + 0x70e1c3870e1c3870) : Nat))
def w189 : W := (BitVec.ofNat 126 ((0x3f800003fff00000 * 2^64 + 0x7af5ebd7af5ebd7a) : Nat))
def w190 : W := (BitVec.ofNat 126 ((0x3f800003ffffe000 * 2^64 + 0x408102040810204) : Nat))
def w191 : W := (BitVec.ofNat 126 ((0x3f800003ffffe000 * 2^64 + 0x2448912244891224) : Nat))
def w192 : W := (BitVec.ofNat 126 ((0x3f800003ffffe000 * 2^64 + 0x74e9d3a74e9d3a74) : Nat))
def w193 : W := (BitVec.ofNat 126 ((0x3f800003ffffe000 * 2^64 + 0x7efdfbf7efdfbf7e) : Nat))
def w194 : W := (BitVec.ofNat 126 ((0x3f800003ffffe03f * 2^64 + 0x8408102040810204) : Nat))
def w195 : W := (BitVec.ofNat 126 ((0x3f800003ffffffc0 * 2^64 + 0x408102040810204) : Nat))
def w196 : W := (BitVec.ofNat 126 ((0x3f8001fc00000000 * 2^64 + 0x0) : Nat))
def w197 : W := (BitVec.ofNat 126 ((0x3f8001fc00000000 * 2^64 + 0x70e1c3870e1c3870) : Nat))
def w198 : W := (BitVec.ofNat 126 ((0x3f8001fc000fe000 * 2^64 + 0x0) : Nat))
def w199 : W := (BitVec.ofNat 126 ((0x3f8001fc000fe000 * 2^64 + 0x102040810204081) : Nat))
def w200 : W := (BitVec.ofNat 126 ((0x3f8001fc000fe000 * 2^64 + 0x3060c183060c183) : Nat))
def w201 : W := (BitVec.ofNat 126 ((0x3f8001fc000fe000 * 2^64 + 0x71e3c78f1e3c78f1) : Nat))
def w202 : W := (BitVec.ofNat 126 ((0x3f8001fc000fe03f * 2^64 + 0x8102040810204081) : Nat))
def w203 : W := (BitVec.ofNat 126 ((0x3f8001fc000fffc0 * 2^64 + 0x102040810204081) : Nat))
def w204 : W := (BitVec.ofNat 126 ((0x3f8001fc000fffff * 2^64 + 0x8102040810204081) : Nat))
def w205 : W := (BitVec.ofNat 126 ((0x3f8001fc000fffff * 2^64 + 0x83060c183060c183) : Nat))
def w206 : W := (BitVec.ofNat 126 ((0x3f8001fc000fffff * 2^64 + 0xf3e7cf9f3e7cf9f3) : Nat))
def w207 : W := (BitVec.ofNat 126 ((0x3f8001fc07ffe000 * 2^64 + 0x102040810204081) : Nat))
def w208 : W := (BitVec.ofNat 126 ((0x3f8001fc07ffffff * 2^64 + 0x83060c183060c183) : Nat))
def w209 : W := (BitVec.ofNat 126 ((0x3f8001fff8000000 * 2^64 + 0x4a952a54a952a54a) : Nat))
def w210 : W := (BitVec.ofNat 126 ((0x3f8001fff8000000 * 2^64 + 0x7af5ebd7af5ebd7a) : Nat))
def w211 : W := (BitVec.ofNat 126 ((0x3f8001fff80fe000 * 2^64 + 0x102040810204081) : Nat))
def w212 : W := (BitVec.ofNat 126 ((0x3f8001fff80fe000 * 2^64 + 0x3060c183060c183) : Nat))
def w213 : W := (BitVec.ofNat 126 ((0x3f8001fff80fe000 * 2^64 + 0x4b972e5cb972e5cb) : Nat))
def w214 : W := (BitVec.ofNat 126 ((0x3f8001fff80fe000 * 2^64 + 0x7bf7efdfbf7efdfb) : Nat))
def w215 : W := (BitVec.ofNat 126 ((0x3f8001fff80fffc0 * 2^64 + 0x102040810204081) : Nat))
def w216 : W := (BitVec.ofNat 126 ((0x3f8001fff80fffff * 2^64 + 0x8102040810204081) : Nat))
def w217 : W := (BitVec.ofNat 126 ((0x3f8001fff80fffff * 2^64 + 0x83060c183060c183) : Nat))
def w218 : W := (BitVec.ofNat 126 ((0x3f8001fff80fffff * 2^64 + 0xcb972e5cb972e5cb) : Nat))
def w219 : W := (BitVec.ofNat 126 ((0x3f8001fff80fffff * 2^64 + 0xfbf7efdfbf7efdfb) : Nat))
def w220 : W := (BitVec.ofNat 126 ((0x3f8001ffffffe000 * 2^64 + 0x102040810204081) : Nat))
def w221 : W := (BitVec.ofNat 126 ((0x3f8001ffffffe000 * 2^64 + 0x408102040810204) : Nat))
def w222 : W := (BitVec.ofNat 126 ((0x3f8001ffffffe000 * 2^64 + 0x50a142850a14285) : Nat))
def w223 : W := (BitVec.ofNat 126 ((0x3f8001ffffffffff * 2^64 + 0x83060c183060c183) : Nat))
def w224 : W := (BitVec.ofNat 126 ((0x3f8001ffffffffff * 2^64 + 0x870e1c3870e1c387) : Nat))
def w225 : W := (BitVec.ofNat 126 ((0x3f80fe0000000000 * 2^64 + 0x70e1c3870e1c3870) : Nat))
def w226 : W := (BitVec.ofNat 126 ((0x3f80fe0007f0003f * 2^64 + 0x9020408102040810) : Nat))
def w227 : W := (BitVec.ofNat 126 ((0x3f80fe0007f0003f * 2^64 + 0xb060c183060c1830) : Nat))
def w228 : W := (BitVec.ofNat 126 ((0x3f80fe0007f0003f * 2^64 + 0xd0a142850a142850) : Nat))
def w229 : W := (BitVec.ofNat 126 ((0x3f80fe0007f0003f * 2^64 + 0xf0e1c3870e1c3870) : Nat))
def w230 : W := (BitVec.ofNat 126 ((0x3f80fe0007f01fff * 2^64 + 0x9020408102040810) : Nat))
def w231 : W := (BitVec.ofNat 126 ((0x3f80fe0007f01fff * 2^64 + 0xf0e1c3870e1c3870) : Nat))
def w232 : W := (BitVec.ofNat 126 ((0x3f80fe0007f01fff * 2^64 + 0xf3e7cf9f3e7cf9f3) : Nat))
def w233 : W := (BitVec.ofNat 126 ((0x3f80fe0007ffe03f * 2^64 + 0x9020408102040810) : Nat))
def w234 : W := (BitVec.ofNat 126 ((0x3f80fe0007ffe03f * 2^64 + 0xf0e1c3870e1c3870) : Nat))
def w235 : W := (BitVec.ofNat 126 ((0x3f80fe0007ffffff * 2^64 + 0x9020408102040810) : Nat))
def w236 : W := (BitVec.ofNat 126 ((0x3f80fe03f8000000 * 2^64 + 0x7af5ebd7af5ebd7a) : Nat))
def w237 : W := (BitVec.ofNat 126 ((0x3f80fe03fff0003f * 2^64 + 0x9020408102040810) : Nat))
def w238 : W := (BitVec.ofNat 126 ((0x3f80fe03fff0003f * 2^64 + 0xdab56ad5ab56ad5a) : Nat))
def w239 : W := (BitVec.ofNat 126 ((0x3f80fe03fff0003f * 2^64 + 0xf0e1c3870e1c3870) : Nat))
def w240 : W := (BitVec.ofNat 126 ((0x3f80fe03fff0003f * 2^64 + 0xfaf5ebd7af5ebd7a) : Nat))
def w241 : W := (BitVec.ofNat 126 ((0x3f80fe03fff01fff * 2^64 + 0xfbf7efdfbf7efdfb) : Nat))
def w242 : W := (BitVec.ofNat 126 ((0x3f80fe03ffffe03f * 2^64 + 0xd0a142850a142850) : Nat))
def w243 : W := (BitVec.ofNat 126 ((0x3f80fe03ffffe03f * 2^64 + 0xf0e1c3870e1c3870) : Nat))
def w244 : W := (BitVec.ofNat 126 ((0x3f80fe03ffffe03f * 2^64 + 0xf4e9d3a74e9d3a74) : Nat))
def w245 : W := (BitVec.ofNat 126 ((0x3f80fe03ffffffff * 2^64 + 0xd0a142850a142850) : Nat))
def w246 : W := (BitVec.ofNat 126 ((0x3f80fffc000fe000 * 2^64 + 0x102040810204081) : Nat))
def w247 : W := (BitVec.ofNat 126 ((0x3f80fffc000fffff * 2^64 + 0x83060c183060c183) : Nat))
def w248 : W := (BitVec.ofNat 126 ((0x3f80fffc07f0003f * 2^64 + 0x9020408102040810) : Nat))
def w249 : W := (BitVec.ofNat 126 ((0x3f80fffc07f0003f * 2^64 + 0xf0e1c3870e1c3870) : Nat))
def w250 : W := (BitVec.ofNat 126 ((0x3f80fffc07ffe03f * 2^64 + 0x9122448912244891) : Nat))
def w251 : W := (BitVec.ofNat 126 ((0x3f80fffc07ffe03f * 2^64 + 0xf1e3c78f1e3c78f1) : Nat))
def w252 : W := (BitVec.ofNat 126 ((0x3f80fffc07ffffff * 2^64 + 0x93264c993264c993) : Nat))
def w253 : W := (BitVec.ofNat 126 ((0x3f80fffc07ffffff * 2^64 + 0xf3e7cf9f3e7cf9f3) : Nat))
def w254 : W := (BitVec.ofNat 126 ((0x3f80ffffffffe03f * 2^64 + 0xdbb76eddbb76eddb) : Nat))
def w255 : W := (BitVec.ofNat 126 ((0x3f80ffffffffe03f * 2^64 + 0xfbf7efdfbf7efdfb) : Nat))
def w256 : W := (BitVec.ofNat 126 ((0x3f80ffffffffffff * 2^64 + 0xdbb76eddbb76eddb) : Nat))
def w257 : W := (BitVec.ofNat 126 ((0x3f80ffffffffffff * 2^64 + 0xfbf7efdfbf7efdfb) : Nat))
def w258 : W := (BitVec.ofNat 126 ((0x3fff000000000000 * 2^64 + 0x70e1c3870e1c3870) : Nat))
def w259 : W := (BitVec.ofNat 126 ((0x3fff000000001fc0 * 2^64 + 0x0) : Nat))
def w260 : W := (BitVec.ofNat 126 ((0x3fff000000001fc0 * 2^64 + 0x2448912244891224) : Nat))
def w261 : W := (BitVec.ofNat 126 ((0x3fff000000001fc0 * 2^64 + 0x3468d1a3468d1a34) : Nat))
def w262 : W := (BitVec.ofNat 126 ((0x3fff000000001fc0 * 2^64 + 0x64c993264c993264) : Nat))
def w263 : W := (BitVec.ofNat 126 ((0x3fff000000001fc0 * 2^64 + 0x70e1c3870e1c3870) : Nat))
def w264 : W := (BitVec.ofNat 126 ((0x3fff000000001fc0 * 2^64 + 0x74e9d3a74e9d3a74) : Nat))
def w265 : W := (BitVec.ofNat 126 ((0x3fff000000001fff * 2^64 + 0xa448912244891224) : Nat))
def w266 : W := (BitVec.ofNat 126 ((0x3fff000000001fff * 2^64 + 0xf4e9d3a74e9d3a74) : Nat))
def w267 : W := (BitVec.ofNat 126 ((0x3fff000000001fff * 2^64 + 0xf7efdfbf7efdfbf7) : Nat))
def w268 : W := (BitVec.ofNat 126 ((0x3fff0000000fffc0 * 2^64 + 0x2448912244891224) : Nat))
def w269 : W := (BitVec.ofNat 126 ((0x3fff0000000fffc0 * 2^64 + 0x74e9d3a74e9d3a74) : Nat))
def w270 : W := (BitVec.ofNat 126 ((0x3fff000007f01fc0 * 2^64 + 0x74e9d3a74e9d3a74) : Nat))
def w271 : W := (BitVec.ofNat 126 ((0x3fff0003f8000000 * 2^64 + 0x70e1c3870e1c3870) : Nat))
def w272 : W := (BitVec.ofNat 126 ((0x3fff0003f8000000 * 2^64 + 0x7af5ebd7af5ebd7a) : Nat))
def w273 : W := (BitVec.ofNat 126 ((0x3fff0003f8001fc0 * 2^64 + 0x74e9d3a74e9d3a74) : Nat))
def w274 : W := (BitVec.ofNat 126 ((0x3fff0003f8001fc0 * 2^64 + 0x7efdfbf7efdfbf7e) : Nat))
def w275 : W := (BitVec.ofNat 126 ((0x3fff0003ffffffc0 * 2^64 + 0x408102040810204) : Nat))
def w276 : W := (BitVec.ofNat 126 ((0x3fff0003ffffffc0 * 2^64 + 0x2448912244891224) : Nat))
def w277 : W := (BitVec.ofNat 126 ((0x3fff0003ffffffc0 * 2^64 + 0x74e9d3a74e9d3a74) : Nat))
def w278 : W := (BitVec.ofNat 126 ((0x3fff0003ffffffc0 * 2^64 + 0x7efdfbf7efdfbf7e) : Nat))
def w279 : W := (BitVec.ofNat 126 ((0x3fff0003ffffffff * 2^64 + 0xa448912244891224) : Nat))
def w280 : W := (BitVec.ofNat 126 ((0x3fff01fc00001fc0 * 2^64 + 0x2448912244891224) : Nat))
def w281 : W := (BitVec.ofNat 126 ((0x3fff01fc00001fc0 * 2^64 + 0x74e9d3a74e9d3a74) : Nat))
def w282 : W := (BitVec.ofNat 126 ((0x3fff01fc000fe000 * 2^64 + 0x102040810204081) : Nat))
def w283 : W := (BitVec.ofNat 126 ((0x3fff01fc000fffc0 * 2^64 + 0x254a952a54a952a5) : Nat))
def w284 : W := (BitVec.ofNat 126 ((0x3fff01fc000fffc0 * 2^64 + 0x75ebd7af5ebd7af5) : Nat))
def w285 : W := (BitVec.ofNat 126 ((0x3fff01fc000fffff * 2^64 + 0x83060c183060c183) : Nat))
def w286 : W := (BitVec.ofNat 126 ((0x3fff01fc000fffff * 2^64 + 0xa74e9d3a74e9d3a7) : Nat))
def w287 : W := (BitVec.ofNat 126 ((0x3fff01fc000fffff * 2^64 + 0xf7efdfbf7efdfbf7) : Nat))
def w288 : W := (BitVec.ofNat 126 ((0x3fff01fff80fe000 * 2^64 + 0x102040810204081) : Nat))
def w289 : W := (BitVec.ofNat 126 ((0x3fff01fff80fffff * 2^64 + 0x83060c183060c183) : Nat))
def w290 : W := (BitVec.ofNat 126 ((0x3fff01ffffffffc0 * 2^64 + 0x2448912244891224) : Nat))
def w291 : W := (BitVec.ofNat 126 ((0x3fff01ffffffffc0 * 2^64 + 0x254a952a54a952a5) : Nat))
def w292 : W := (BitVec.ofNat 126 ((0x3fff01ffffffffff * 2^64 + 0xa74e9d3a74e9d3a7) : Nat))
def w293 : W := (BitVec.ofNat 126 ((0x3ffffe0000001fc0 * 2^64 + 0x74e9d3a74e9d3a74) : Nat))
def w294 : W := (BitVec.ofNat 126 ((0x3ffffe0007f0003f * 2^64 + 0xf0e1c3870e1c3870) : Nat))
def w295 : W := (BitVec.ofNat 126 ((0x3ffffe0007f01fff * 2^64 + 0x9020408102040810) : Nat))
def w296 : W := (BitVec.ofNat 126 ((0x3ffffe0007f01fff * 2^64 + 0xb468d1a3468d1a34) : Nat))
def w297 : W := (BitVec.ofNat 126 ((0x3ffffe0007f01fff * 2^64 + 0xf0e1c3870e1c3870) : Nat))
def w298 : W := (BitVec.ofNat 126 ((0x3ffffe0007f01fff * 2^64 + 0xf4e9d3a74e9d3a74) : Nat))
def w299 : W := (BitVec.ofNat 126 ((0x3ffffe03fff01fff * 2^64 + 0xf4e9d3a74e9d3a74) : Nat))
def w300 : W := (BitVec.ofNat 126 ((0x3ffffe03ffffffff * 2^64 + 0xf4e9d3a74e9d3a74) : Nat))
def w301 : W := (BitVec.ofNat 126 ((0x3ffffffc00000000 * 2^64 + 0x810204081020408) : Nat))
def w302 : W := (BitVec.ofNat 126 ((0x3ffffffc00000000 * 2^64 + 0x4891224489122448) : Nat))
def w303 : W := (BitVec.ofNat 126 ((0x3ffffffc00000000 * 2^64 + 0x78f1e3c78f1e3c78) : Nat))
def w304 : W := (BitVec.ofNat 126 ((0x3ffffffc0000003f * 2^64 + 0x8810204081020408) : Nat))
def w305 : W := (BitVec.ofNat 126 ((0x3ffffffc00001fc0 * 2^64 + 0x810204081020408) : Nat))
def w306 : W := (BitVec.ofNat 126 ((0x3ffffffc00001fc0 * 2^64 + 0x7cf9f3e7cf9f3e7c) : Nat))
def w307 : W := (BitVec.ofNat 126 ((0x3ffffffc00001fff * 2^64 + 0x8b162c58b162c58b) : Nat))
def w308 : W := (BitVec.ofNat 126 ((0x3ffffffc000fe000 * 2^64 + 0x810204081020408) : Nat))
def w309 : W := (BitVec.ofNat 126 ((0x3ffffffc000fe000 * 2^64 + 0x912244891224489) : Nat))
def w310 : W := (BitVec.ofNat 126 ((0x3ffffffc000fffc0 * 2^64 + 0x810204081020408) : Nat))
def w311 : W := (BitVec.ofNat 126 ((0x3ffffffc000fffff * 2^64 + 0x8b162c58b162c58b) : Nat))
def w312 : W := (BitVec.ofNat 126 ((0x3ffffffc07f0003f * 2^64 + 0xf8f1e3c78f1e3c78) : Nat))
def w313 : W := (BitVec.ofNat 126 ((0x3ffffffff8000000 * 2^64 + 0x810204081020408) : Nat))
def w314 : W := (BitVec.ofNat 126 ((0x3ffffffff8000000 * 2^64 + 0x4a952a54a952a54a) : Nat))
def w315 : W := (BitVec.ofNat 126 ((0x3ffffffff8000000 * 2^64 + 0x78f1e3c78f1e3c78) : Nat))
def w316 : W := (BitVec.ofNat 126 ((0x3ffffffff8000000 * 2^64 + 0x7af5ebd7af5ebd7a) : Nat))
def w317 : W := (BitVec.ofNat 126 ((0x3ffffffff8001fc0 * 2^64 + 0x7efdfbf7efdfbf7e) : Nat))
def w318 : W := (BitVec.ofNat 126 ((0x3ffffffff8001fff * 2^64 + 0xcb972e5cb972e5cb) : Nat))
def w319 : W := (BitVec.ofNat 126 ((0x3ffffffff80fe000 * 2^64 + 0x4891224489122448) : Nat))
def w320 : W := (BitVec.ofNat 126 ((0x3ffffffff80fe000 * 2^64 + 0x4a952a54a952a54a) : Nat))
def w321 : W := (BitVec.ofNat 126 ((0x3ffffffff80fe000 * 2^64 + 0x4b972e5cb972e5cb) : Nat))
def w322 : W := (BitVec.ofNat 126 ((0x3ffffffff80fffc0 * 2^64 + 0x4891224489122448) : Nat))
def w323 : W := (BitVec.ofNat 126 ((0x3ffffffff80fffff * 2^64 + 0xcb972e5cb972e5cb) : Nat))
def w324 : W := (BitVec.ofNat 126 ((0x3ffffffffff0003f * 2^64 + 0xfaf5ebd7af5ebd7a) : Nat))
def w325 : W := (BitVec.ofNat 126 ((0x3fffffffffffe000 * 2^64 + 0x7cf9f3e7cf9f3e7c) : Nat))
def w326 : W := (BitVec.ofNat 126 ((0x3fffffffffffe000 * 2^64 + 0x7efdfbf7efdfbf7e) : Nat))
def w327 : W := (BitVec.ofNat 126 ((0x3fffffffffffffc0 * 2^64 + 0x7cf9f3e7cf9f3e7c) : Nat))
def w328 : W := (BitVec.ofNat 126 ((0x3fffffffffffffc0 * 2^64 + 0x7efdfbf7efdfbf7e) : Nat))
noncomputable def t0_0 : BankTree := .block []
theorem safe0 : Safe 0 t0_0 := by intro ws h; simp [t0_0,BankTree.contains] at h
noncomputable def t1_0 : BankTree := .block []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t1_0 : t1_0.rows.all (refuses 0 t0_0)=true := by decide +kernel
theorem safe1 : Safe 1 t1_0 := certify 0 t0_0 t1_0 safe0 ok_t1_0
noncomputable def t2_0 : BankTree := .block [[w61,w290,w323],[w61,w292,w322],[w99,w248,w323],[w115,w223,w300],[w115,w245,w292],[w142,w205,w300]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t2_0 : t2_0.rows.all (refuses 1 t1_0)=true := by decide +kernel
theorem safe2 : Safe 2 t2_0 := certify 1 t1_0 t2_0 safe1 ok_t2_0
noncomputable def t3_2 : BankTree := .block [[w11,w61,w290,w321],[w11,w99,w248,w321],[w11,w115,w220,w300],[w11,w142,w199,w300],[w23,w61,w290,w311],[w23,w99,w248,w311],[w23,w99,w252,w304],[w23,w115,w252,w279],[w35,w61,w290,w309],[w35,w99,w248,w309],[w42,w115,w205,w300],[w44,w115,w199,w300],[w46,w115,w205,w298],[w47,w61,w280,w323]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t3_2 : t3_2.rows.all (refuses 2 t2_0)=true := by decide +kernel
noncomputable def t3_3 : BankTree := .block [[w47,w82,w248,w323],[w47,w107,w199,w324],[w47,w115,w223,w298],[w47,w142,w205,w298],[w61,w82,w221,w323],[w61,w99,w138,w198],[w61,w99,w196,w323],[w61,w99,w205,w313],[w61,w99,w205,w319],[w61,w99,w205,w322],[w61,w99,w217,w301],[w61,w115,w187,w292],[w61,w115,w217,w276],[w61,w115,w218,w290]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t3_3 : t3_3.rows.all (refuses 2 t2_0)=true := by decide +kernel
noncomputable def t3_1 : BankTree := .fork [w47,w82,w248,w323] t3_2 t3_3
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t3_1 : t3_1.rows.all (refuses 2 t2_0)=true := by simp only [t3_1,BankTree.rows,List.all_append,ok_t3_2,ok_t3_3,Bool.true_and]
noncomputable def t3_5 : BankTree := .block [[w61,w115,w223,w277],[w61,w122,w213,w290],[w61,w127,w205,w276],[w61,w130,w205,w290],[w61,w138,w199,w290],[w61,w142,w205,w277],[w61,w147,w153,w289],[w70,w99,w205,w301],[w70,w115,w205,w276],[w77,w115,w223,w264],[w77,w142,w205,w264],[w82,w115,w223,w244],[w82,w142,w205,w244],[w99,w115,w205,w237]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t3_5 : t3_5.rows.all (refuses 2 t2_0)=true := by decide +kernel
noncomputable def t3_6 : BankTree := .block [[w99,w115,w205,w242],[w99,w115,w205,w245],[w99,w115,w217,w226],[w99,w115,w218,w248],[w99,w115,w223,w229],[w99,w122,w213,w248],[w99,w127,w205,w226],[w99,w130,w205,w248],[w99,w138,w199,w248],[w99,w142,w205,w229],[w110,w115,w192,w223],[w110,w142,w192,w205],[w111,w147,w153,w205],[w114,w115,w153,w223],[w114,w142,w153,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t3_6 : t3_6.rows.all (refuses 2 t2_0)=true := by decide +kernel
noncomputable def t3_4 : BankTree := .fork [w99,w115,w205,w242] t3_5 t3_6
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t3_4 : t3_4.rows.all (refuses 2 t2_0)=true := by simp only [t3_4,BankTree.rows,List.all_append,ok_t3_5,ok_t3_6,Bool.true_and]
noncomputable def t3_0 : BankTree := .fork [w61,w115,w223,w277] t3_1 t3_4
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t3_0 : t3_0.rows.all (refuses 2 t2_0)=true := by simp only [t3_0,BankTree.rows,List.all_append,ok_t3_1,ok_t3_4,Bool.true_and]
theorem safe3 : Safe 3 t3_0 := certify 2 t2_0 t3_0 safe2 ok_t3_0
noncomputable def t4_5 : BankTree := .block [[w11,w23,w61,w290,w309],[w11,w23,w99,w248,w309],[w11,w42,w115,w199,w300],[w11,w46,w115,w199,w298],[w11,w47,w61,w280,w321],[w11,w47,w82,w248,w321],[w11,w47,w110,w250,w314],[w11,w47,w115,w220,w298],[w11,w47,w142,w199,w298],[w11,w61,w82,w221,w321],[w11,w61,w82,w222,w319],[w11,w61,w82,w222,w320],[w11,w61,w99,w130,w198],[w11,w61,w99,w196,w321]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_5 : t4_5.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_6 : BankTree := .block [[w11,w61,w99,w199,w313],[w11,w61,w99,w199,w314],[w11,w61,w99,w199,w319],[w11,w61,w99,w199,w320],[w11,w61,w99,w211,w301],[w11,w61,w99,w250,w314],[w11,w61,w115,w211,w276],[w11,w61,w115,w213,w290],[w11,w61,w115,w220,w277],[w11,w61,w127,w199,w276],[w11,w61,w130,w199,w276],[w11,w61,w130,w199,w290],[w11,w61,w130,w250,w276],[w11,w61,w142,w199,w277],[w11,w61,w147,w153,w288]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_6 : t4_6.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_4 : BankTree := .fork [w11,w61,w99,w199,w313] t4_5 t4_6
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_4 : t4_4.rows.all (refuses 3 t3_0)=true := by simp only [t4_4,BankTree.rows,List.all_append,ok_t4_5,ok_t4_6,Bool.true_and]
noncomputable def t4_8 : BankTree := .block [[w11,w61,w199,w276,w314],[w11,w70,w99,w199,w301],[w11,w70,w115,w199,w276],[w11,w72,w99,w250,w301],[w11,w72,w115,w250,w276],[w11,w77,w115,w220,w264],[w11,w77,w142,w199,w264],[w11,w82,w115,w220,w244],[w11,w82,w115,w222,w242],[w11,w82,w115,w222,w243],[w11,w82,w130,w222,w233],[w11,w82,w139,w222,w229],[w11,w82,w142,w199,w244],[w11,w99,w115,w199,w237],[w11,w99,w115,w199,w242]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_8 : t4_8.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_9 : BankTree := .block [[w11,w99,w115,w211,w226],[w11,w99,w115,w213,w248],[w11,w99,w115,w220,w229],[w11,w99,w127,w199,w226],[w11,w99,w130,w199,w226],[w11,w99,w130,w199,w233],[w11,w99,w130,w199,w248],[w11,w99,w142,w199,w229],[w11,w99,w199,w226,w314],[w11,w110,w115,w192,w220],[w11,w110,w130,w190,w250],[w11,w110,w142,w192,w199],[w11,w111,w147,w153,w199],[w11,w114,w115,w153,w220],[w11,w114,w130,w153,w207]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_9 : t4_9.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_7 : BankTree := .fork [w11,w99,w115,w211,w226] t4_8 t4_9
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_7 : t4_7.rows.all (refuses 3 t3_0)=true := by simp only [t4_7,BankTree.rows,List.all_append,ok_t4_8,ok_t4_9,Bool.true_and]
noncomputable def t4_3 : BankTree := .fork [w11,w61,w199,w276,w314] t4_4 t4_7
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_3 : t4_3.rows.all (refuses 3 t3_0)=true := by simp only [t4_3,BankTree.rows,List.all_append,ok_t4_4,ok_t4_7,Bool.true_and]
noncomputable def t4_12 : BankTree := .block [[w11,w114,w142,w153,w199],[w11,w114,w143,w153,w199],[w11,w130,w199,w226,w276],[w18,w114,w130,w153,w199],[w19,w61,w99,w205,w301],[w19,w61,w115,w205,w276],[w19,w99,w115,w205,w226],[w23,w47,w61,w280,w311],[w23,w47,w61,w281,w311],[w23,w47,w79,w264,w311],[w23,w47,w82,w248,w311],[w23,w47,w82,w249,w311],[w23,w47,w82,w252,w304],[w23,w47,w104,w229,w311]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_12 : t4_12.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_13 : BankTree := .block [[w23,w47,w107,w199,w312],[w23,w47,w115,w205,w295],[w23,w47,w115,w205,w297],[w23,w47,w115,w208,w298],[w23,w47,w115,w252,w265],[w23,w47,w125,w205,w298],[w23,w58,w61,w264,w311],[w23,w58,w82,w229,w311],[w23,w61,w82,w221,w311],[w23,w61,w99,w122,w198],[w23,w61,w99,w196,w311],[w23,w61,w99,w197,w311],[w23,w61,w99,w205,w301],[w23,w61,w99,w205,w302],[w23,w61,w99,w205,w304]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_13 : t4_13.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_11 : BankTree := .fork [w23,w47,w107,w199,w312] t4_12 t4_13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_11 : t4_11.rows.all (refuses 3 t3_0)=true := by simp only [t4_11,BankTree.rows,List.all_append,ok_t4_12,ok_t4_13,Bool.true_and]
noncomputable def t4_15 : BankTree := .block [[w23,w61,w99,w205,w305],[w23,w61,w99,w205,w308],[w23,w61,w99,w205,w310],[w23,w61,w105,w153,w311],[w23,w61,w115,w205,w275],[w23,w61,w115,w205,w276],[w23,w61,w115,w205,w279],[w23,w61,w115,w205,w290],[w23,w61,w122,w199,w290],[w23,w61,w205,w276,w301],[w23,w77,w115,w208,w264],[w23,w77,w125,w205,w264],[w23,w79,w99,w153,w311],[w23,w82,w115,w194,w252],[w23,w98,w115,w205,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_15 : t4_15.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_16 : BankTree := .block [[w23,w99,w115,w157,w252],[w23,w99,w115,w205,w226],[w23,w99,w115,w205,w228],[w23,w99,w115,w205,w230],[w23,w99,w115,w205,w233],[w23,w99,w115,w205,w235],[w23,w99,w115,w205,w248],[w23,w99,w115,w208,w229],[w23,w99,w122,w199,w248],[w23,w99,w125,w205,w229],[w23,w99,w126,w153,w247],[w23,w99,w205,w226,w301],[w23,w113,w126,w153,w205],[w23,w114,w115,w153,w208],[w23,w114,w125,w153,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_16 : t4_16.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_14 : BankTree := .fork [w23,w99,w115,w157,w252] t4_15 t4_16
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_14 : t4_14.rows.all (refuses 3 t3_0)=true := by simp only [t4_14,BankTree.rows,List.all_append,ok_t4_15,ok_t4_16,Bool.true_and]
noncomputable def t4_10 : BankTree := .fork [w23,w61,w99,w205,w305] t4_11 t4_14
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_10 : t4_10.rows.all (refuses 3 t3_0)=true := by simp only [t4_10,BankTree.rows,List.all_append,ok_t4_11,ok_t4_14,Bool.true_and]
noncomputable def t4_2 : BankTree := .fork [w11,w114,w142,w153,w199] t4_3 t4_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_2 : t4_2.rows.all (refuses 3 t3_0)=true := by simp only [t4_2,BankTree.rows,List.all_append,ok_t4_3,ok_t4_10,Bool.true_and]
noncomputable def t4_20 : BankTree := .block [[w23,w115,w205,w226,w276],[w31,w61,w99,w199,w301],[w31,w61,w115,w199,w276],[w31,w99,w115,w199,w226],[w35,w47,w61,w280,w309],[w35,w47,w82,w248,w309],[w35,w47,w110,w250,w301],[w35,w61,w82,w221,w309],[w35,w61,w99,w115,w198],[w35,w61,w99,w196,w309],[w35,w61,w99,w197,w309],[w35,w61,w99,w199,w301],[w35,w61,w99,w199,w302],[w35,w61,w99,w199,w308]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_20 : t4_20.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_21 : BankTree := .block [[w35,w61,w99,w199,w314],[w35,w61,w99,w205,w301],[w35,w61,w99,w250,w301],[w35,w61,w105,w153,w309],[w35,w61,w115,w199,w276],[w35,w61,w115,w199,w290],[w35,w61,w115,w205,w276],[w35,w61,w115,w250,w276],[w35,w61,w130,w199,w276],[w35,w61,w199,w276,w301],[w35,w79,w99,w153,w309],[w35,w99,w115,w199,w226],[w35,w99,w115,w199,w233],[w35,w99,w115,w199,w248],[w35,w99,w115,w205,w226]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_21 : t4_21.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_19 : BankTree := .fork [w35,w61,w99,w199,w314] t4_20 t4_21
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_19 : t4_19.rows.all (refuses 3 t3_0)=true := by simp only [t4_19,BankTree.rows,List.all_append,ok_t4_20,ok_t4_21,Bool.true_and]
noncomputable def t4_23 : BankTree := .block [[w35,w99,w130,w199,w226],[w35,w99,w199,w226,w301],[w35,w110,w115,w190,w250],[w35,w114,w115,w153,w207],[w35,w114,w125,w153,w199],[w35,w115,w199,w226,w276],[w42,w47,w115,w205,w298],[w42,w61,w115,w205,w277],[w42,w77,w115,w205,w264],[w42,w82,w115,w205,w244],[w42,w99,w115,w205,w229],[w42,w110,w115,w192,w205],[w42,w114,w115,w153,w205],[w43,w47,w115,w205,w298],[w43,w77,w115,w205,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_23 : t4_23.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_24 : BankTree := .block [[w43,w99,w115,w205,w229],[w43,w114,w115,w153,w205],[w44,w47,w115,w199,w298],[w44,w61,w115,w199,w277],[w44,w77,w115,w199,w264],[w44,w82,w115,w199,w244],[w44,w99,w115,w199,w229],[w44,w110,w115,w192,w199],[w44,w114,w115,w153,w199],[w45,w114,w115,w153,w199],[w46,w61,w115,w205,w264],[w46,w82,w115,w205,w229],[w46,w110,w115,w153,w205],[w47,w61,w82,w138,w198],[w47,w61,w82,w196,w323]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_24 : t4_24.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_22 : BankTree := .fork [w43,w99,w115,w205,w229] t4_23 t4_24
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_22 : t4_22.rows.all (refuses 3 t3_0)=true := by simp only [t4_22,BankTree.rows,List.all_append,ok_t4_23,ok_t4_24,Bool.true_and]
noncomputable def t4_18 : BankTree := .fork [w35,w99,w130,w199,w226] t4_19 t4_22
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_18 : t4_18.rows.all (refuses 3 t3_0)=true := by simp only [t4_18,BankTree.rows,List.all_append,ok_t4_19,ok_t4_22,Bool.true_and]
noncomputable def t4_27 : BankTree := .block [[w47,w61,w82,w205,w313],[w47,w61,w82,w205,w319],[w47,w61,w82,w217,w301],[w47,w61,w107,w199,w316],[w47,w61,w115,w217,w260],[w47,w61,w115,w217,w264],[w47,w61,w115,w217,w273],[w47,w61,w115,w217,w277],[w47,w61,w115,w217,w298],[w47,w61,w115,w218,w280],[w47,w61,w115,w223,w264],[w47,w61,w122,w213,w280],[w47,w61,w127,w205,w260],[w47,w61,w127,w205,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_27 : t4_27.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_28 : BankTree := .block [[w47,w61,w127,w205,w273],[w47,w61,w127,w205,w277],[w47,w61,w127,w205,w298],[w47,w61,w127,w217,w264],[w47,w61,w130,w205,w280],[w47,w61,w138,w199,w280],[w47,w61,w139,w205,w264],[w47,w61,w142,w205,w264],[w47,w70,w82,w205,w301],[w47,w70,w115,w205,w260],[w47,w70,w115,w205,w264],[w47,w70,w115,w205,w273],[w47,w70,w115,w205,w277],[w47,w70,w115,w205,w298],[w47,w70,w115,w205,w299]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_28 : t4_28.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_26 : BankTree := .fork [w47,w61,w127,w205,w273] t4_27 t4_28
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_26 : t4_26.rows.all (refuses 3 t3_0)=true := by simp only [t4_26,BankTree.rows,List.all_append,ok_t4_27,ok_t4_28,Bool.true_and]
noncomputable def t4_30 : BankTree := .block [[w47,w70,w115,w217,w264],[w47,w70,w127,w205,w264],[w47,w71,w115,w205,w264],[w47,w71,w115,w205,w277],[w47,w72,w107,w199,w303],[w47,w72,w110,w205,w301],[w47,w72,w115,w204,w298],[w47,w72,w115,w205,w296],[w47,w72,w115,w205,w298],[w47,w72,w115,w205,w300],[w47,w72,w121,w199,w298],[w47,w74,w115,w205,w298],[w47,w76,w115,w205,w264],[w47,w82,w115,w205,w237],[w47,w82,w115,w205,w239]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_30 : t4_30.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_31 : BankTree := .block [[w47,w82,w115,w205,w242],[w47,w82,w115,w205,w243],[w47,w82,w115,w217,w226],[w47,w82,w115,w217,w229],[w47,w82,w115,w217,w239],[w47,w82,w115,w218,w248],[w47,w82,w115,w223,w229],[w47,w82,w122,w213,w248],[w47,w82,w127,w205,w226],[w47,w82,w127,w205,w229],[w47,w82,w127,w205,w239],[w47,w82,w127,w217,w229],[w47,w82,w130,w205,w248],[w47,w82,w138,w199,w248],[w47,w82,w139,w205,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_31 : t4_31.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_29 : BankTree := .fork [w47,w82,w115,w205,w242] t4_30 t4_31
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_29 : t4_29.rows.all (refuses 3 t3_0)=true := by simp only [t4_29,BankTree.rows,List.all_append,ok_t4_30,ok_t4_31,Bool.true_and]
noncomputable def t4_25 : BankTree := .fork [w47,w70,w115,w217,w264] t4_26 t4_29
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_25 : t4_25.rows.all (refuses 3 t3_0)=true := by simp only [t4_25,BankTree.rows,List.all_append,ok_t4_26,ok_t4_29,Bool.true_and]
noncomputable def t4_17 : BankTree := .fork [w47,w61,w82,w205,w313] t4_18 t4_25
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_17 : t4_17.rows.all (refuses 3 t3_0)=true := by simp only [t4_17,BankTree.rows,List.all_append,ok_t4_18,ok_t4_25,Bool.true_and]
noncomputable def t4_1 : BankTree := .fork [w23,w115,w205,w226,w276] t4_2 t4_17
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_1 : t4_1.rows.all (refuses 3 t3_0)=true := by simp only [t4_1,BankTree.rows,List.all_append,ok_t4_2,ok_t4_17,Bool.true_and]
noncomputable def t4_36 : BankTree := .block [[w47,w82,w142,w205,w229],[w47,w92,w115,w205,w239],[w47,w92,w115,w217,w229],[w47,w92,w127,w205,w229],[w47,w99,w115,w205,w239],[w47,w99,w115,w217,w229],[w47,w99,w127,w205,w229],[w47,w107,w115,w199,w240],[w47,w107,w126,w175,w199],[w47,w107,w130,w199,w229],[w47,w107,w144,w153,w199],[w47,w109,w122,w199,w316],[w47,w109,w138,w199,w303],[w47,w109,w138,w199,w316]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_36 : t4_36.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_37 : BankTree := .block [[w47,w110,w115,w153,w223],[w47,w110,w115,w188,w205],[w47,w110,w115,w204,w240],[w47,w110,w115,w205,w239],[w47,w110,w115,w217,w229],[w47,w110,w121,w199,w240],[w47,w110,w122,w199,w324],[w47,w110,w127,w205,w229],[w47,w110,w130,w204,w229],[w47,w110,w130,w205,w312],[w47,w110,w137,w199,w229],[w47,w110,w138,w199,w312],[w47,w110,w138,w199,w324],[w47,w110,w142,w153,w205],[w47,w112,w115,w205,w239]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_37 : t4_37.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_35 : BankTree := .fork [w47,w110,w115,w153,w223] t4_36 t4_37
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_35 : t4_35.rows.all (refuses 3 t3_0)=true := by simp only [t4_35,BankTree.rows,List.all_append,ok_t4_36,ok_t4_37,Bool.true_and]
noncomputable def t4_39 : BankTree := .block [[w47,w115,w144,w205,w298],[w47,w115,w204,w240,w298],[w47,w115,w205,w238,w296],[w47,w115,w205,w239,w264],[w47,w115,w205,w239,w273],[w47,w115,w205,w239,w298],[w47,w115,w205,w239,w299],[w47,w115,w205,w240,w298],[w47,w115,w205,w240,w300],[w47,w115,w205,w241,w298],[w47,w115,w205,w254,w298],[w47,w115,w205,w255,w298],[w47,w115,w205,w256,w298],[w47,w115,w205,w257,w298],[w47,w115,w205,w298,w324]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_39 : t4_39.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_40 : BankTree := .block [[w47,w115,w217,w229,w264],[w47,w115,w217,w229,w298],[w47,w115,w218,w252,w298],[w47,w121,w199,w240,w298],[w47,w122,w130,w199,w297],[w47,w122,w144,w199,w298],[w47,w122,w199,w298,w324],[w47,w126,w130,w205,w298],[w47,w127,w205,w229,w264],[w47,w127,w205,w229,w298],[w61,w72,w99,w205,w301],[w61,w72,w115,w205,w276],[w61,w82,w115,w190,w217],[w61,w82,w115,w192,w223],[w61,w82,w115,w218,w221]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_40 : t4_40.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_38 : BankTree := .fork [w47,w115,w217,w229,w264] t4_39 t4_40
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_38 : t4_38.rows.all (refuses 3 t3_0)=true := by simp only [t4_38,BankTree.rows,List.all_append,ok_t4_39,ok_t4_40,Bool.true_and]
noncomputable def t4_34 : BankTree := .fork [w47,w115,w144,w205,w298] t4_35 t4_38
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_34 : t4_34.rows.all (refuses 3 t3_0)=true := by simp only [t4_34,BankTree.rows,List.all_append,ok_t4_35,ok_t4_38,Bool.true_and]
noncomputable def t4_43 : BankTree := .block [[w61,w82,w122,w213,w221],[w61,w82,w127,w190,w205],[w61,w82,w130,w205,w221],[w61,w82,w138,w199,w221],[w61,w82,w142,w192,w205],[w61,w82,w145,w217,w303],[w61,w90,w147,w153,w205],[w61,w94,w147,w153,w199],[w61,w98,w122,w199,w316],[w61,w98,w138,w199,w303],[w61,w98,w138,w199,w316],[w61,w99,w115,w149,w217],[w61,w99,w115,w153,w216],[w61,w99,w115,w153,w217]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_43 : t4_43.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_44 : BankTree := .block [[w61,w99,w115,w153,w223],[w61,w99,w115,w153,w289],[w61,w99,w115,w168,w205],[w61,w99,w115,w172,w217],[w61,w99,w115,w183,w205],[w61,w99,w115,w187,w205],[w61,w99,w115,w192,w217],[w61,w99,w115,w196,w218],[w61,w99,w115,w217,w229],[w61,w99,w115,w217,w264],[w61,w99,w115,w217,w277],[w61,w99,w115,w217,w303],[w61,w99,w122,w196,w213],[w61,w99,w122,w199,w209],[w61,w99,w122,w199,w314]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_44 : t4_44.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_42 : BankTree := .fork [w61,w99,w115,w153,w223] t4_43 t4_44
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_42 : t4_42.rows.all (refuses 3 t3_0)=true := by simp only [t4_42,BankTree.rows,List.all_append,ok_t4_43,ok_t4_44,Bool.true_and]
noncomputable def t4_46 : BankTree := .block [[w61,w99,w122,w211,w303],[w61,w99,w127,w149,w205],[w61,w99,w127,w153,w205],[w61,w99,w127,w153,w217],[w61,w99,w127,w172,w205],[w61,w99,w127,w192,w205],[w61,w99,w127,w205,w229],[w61,w99,w127,w205,w264],[w61,w99,w127,w205,w277],[w61,w99,w127,w205,w303],[w61,w99,w127,w205,w315],[w61,w99,w129,w153,w205],[w61,w99,w129,w192,w205],[w61,w99,w129,w205,w277],[w61,w99,w130,w153,w204]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_46 : t4_46.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_47 : BankTree := .block [[w61,w99,w130,w196,w205],[w61,w99,w130,w197,w205],[w61,w99,w130,w205,w301],[w61,w99,w130,w205,w306],[w61,w99,w130,w205,w312],[w61,w99,w130,w205,w325],[w61,w99,w130,w205,w327],[w61,w99,w132,w153,w205],[w61,w99,w135,w153,w199],[w61,w99,w136,w199,w303],[w61,w99,w136,w199,w315],[w61,w99,w137,w153,w199],[w61,w99,w138,w196,w199],[w61,w99,w138,w197,w199],[w61,w99,w138,w199,w301]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_47 : t4_47.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_45 : BankTree := .fork [w61,w99,w130,w196,w205] t4_46 t4_47
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_45 : t4_45.rows.all (refuses 3 t3_0)=true := by simp only [t4_45,BankTree.rows,List.all_append,ok_t4_46,ok_t4_47,Bool.true_and]
noncomputable def t4_41 : BankTree := .fork [w61,w99,w122,w211,w303] t4_42 t4_45
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_41 : t4_41.rows.all (refuses 3 t3_0)=true := by simp only [t4_41,BankTree.rows,List.all_append,ok_t4_42,ok_t4_45,Bool.true_and]
noncomputable def t4_33 : BankTree := .fork [w61,w82,w122,w213,w221] t4_34 t4_41
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_33 : t4_33.rows.all (refuses 3 t3_0)=true := by simp only [t4_33,BankTree.rows,List.all_append,ok_t4_34,ok_t4_41,Bool.true_and]
noncomputable def t4_51 : BankTree := .block [[w61,w99,w138,w199,w303],[w61,w99,w138,w199,w306],[w61,w99,w138,w199,w312],[w61,w99,w138,w199,w314],[w61,w99,w138,w199,w316],[w61,w99,w138,w199,w317],[w61,w99,w138,w199,w324],[w61,w99,w138,w199,w325],[w61,w99,w138,w199,w326],[w61,w99,w138,w199,w327],[w61,w99,w138,w199,w328],[w61,w99,w138,w205,w303],[w61,w99,w139,w153,w205],[w61,w99,w141,w153,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_51 : t4_51.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_52 : BankTree := .block [[w61,w99,w142,w153,w205],[w61,w99,w161,w199,w314],[w61,w99,w169,w205,w301],[w61,w99,w181,w199,w301],[w61,w99,w181,w199,w314],[w61,w99,w199,w205,w314],[w61,w99,w199,w218,w301],[w61,w99,w199,w218,w302],[w61,w99,w199,w301,w318],[w61,w99,w199,w303,w323],[w61,w99,w199,w307,w314],[w61,w99,w199,w314,w318],[w61,w99,w199,w316,w323],[w61,w99,w205,w213,w301],[w61,w99,w205,w213,w302]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_52 : t4_52.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_50 : BankTree := .fork [w61,w99,w142,w153,w205] t4_51 t4_52
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_50 : t4_50.rows.all (refuses 3 t3_0)=true := by simp only [t4_50,BankTree.rows,List.all_append,ok_t4_51,ok_t4_52,Bool.true_and]
noncomputable def t4_54 : BankTree := .block [[w61,w99,w205,w218,w301],[w61,w99,w205,w218,w302],[w61,w99,w205,w301,w314],[w61,w99,w205,w303,w321],[w61,w99,w205,w303,w323],[w61,w105,w130,w153,w205],[w61,w105,w138,w153,w199],[w61,w115,w130,w205,w276],[w61,w115,w138,w199,w276],[w61,w115,w145,w217,w264],[w61,w115,w169,w205,w276],[w61,w115,w181,w199,w276],[w61,w115,w199,w218,w276],[w61,w115,w205,w213,w276],[w61,w115,w205,w218,w276]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_54 : t4_54.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_55 : BankTree := .block [[w61,w115,w218,w224,w277],[w61,w115,w218,w277,w291],[w61,w115,w218,w277,w292],[w61,w122,w130,w199,w276],[w61,w122,w145,w211,w264],[w61,w130,w138,w199,w276],[w61,w130,w145,w205,w277],[w61,w130,w147,w205,w277],[w61,w130,w161,w199,w276],[w61,w130,w199,w205,w276],[w61,w130,w205,w277,w291],[w61,w138,w147,w199,w277],[w70,w82,w115,w190,w205],[w70,w82,w145,w205,w303],[w70,w99,w115,w149,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_55 : t4_55.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_53 : BankTree := .fork [w61,w115,w218,w224,w277] t4_54 t4_55
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_53 : t4_53.rows.all (refuses 3 t3_0)=true := by simp only [t4_53,BankTree.rows,List.all_append,ok_t4_54,ok_t4_55,Bool.true_and]
noncomputable def t4_49 : BankTree := .fork [w61,w99,w205,w218,w301] t4_50 t4_53
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_49 : t4_49.rows.all (refuses 3 t3_0)=true := by simp only [t4_49,BankTree.rows,List.all_append,ok_t4_50,ok_t4_53,Bool.true_and]
noncomputable def t4_58 : BankTree := .block [[w70,w99,w115,w153,w205],[w70,w99,w115,w153,w217],[w70,w99,w115,w172,w205],[w70,w99,w115,w192,w205],[w70,w99,w115,w205,w229],[w70,w99,w115,w205,w239],[w70,w99,w115,w205,w264],[w70,w99,w115,w205,w277],[w70,w99,w115,w205,w303],[w70,w99,w122,w199,w303],[w70,w99,w127,w153,w205],[w70,w115,w145,w205,w264],[w70,w122,w145,w199,w264],[w71,w99,w115,w153,w205],[w71,w99,w115,w192,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_58 : t4_58.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_59 : BankTree := .block [[w71,w99,w115,w205,w277],[w72,w99,w115,w205,w226],[w72,w99,w115,w205,w244],[w72,w99,w115,w205,w298],[w72,w99,w115,w205,w300],[w72,w110,w115,w190,w205],[w73,w99,w115,w153,w205],[w74,w99,w115,w205,w229],[w76,w99,w115,w153,w205],[w77,w82,w115,w153,w223],[w77,w82,w142,w153,w205],[w78,w99,w115,w153,w205],[w79,w99,w130,w153,w205],[w79,w99,w138,w153,w199],[w82,w115,w145,w205,w239]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_59 : t4_59.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_57 : BankTree := .fork [w71,w99,w115,w205,w277] t4_58 t4_59
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_57 : t4_57.rows.all (refuses 3 t3_0)=true := by simp only [t4_57,BankTree.rows,List.all_append,ok_t4_58,ok_t4_59,Bool.true_and]
noncomputable def t4_61 : BankTree := .block [[w82,w115,w145,w217,w229],[w82,w122,w145,w199,w239],[w82,w122,w145,w211,w229],[w98,w122,w130,w199,w229],[w99,w111,w115,w153,w205],[w99,w115,w130,w205,w226],[w99,w115,w138,w199,w226],[w99,w115,w144,w205,w229],[w99,w115,w169,w205,w226],[w99,w115,w181,w199,w226],[w99,w115,w199,w218,w226],[w99,w115,w205,w213,w226],[w99,w115,w205,w213,w228],[w99,w115,w205,w218,w226],[w99,w115,w205,w218,w228]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_61 : t4_61.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_62 : BankTree := .block [[w99,w115,w205,w226,w238],[w99,w115,w205,w229,w254],[w99,w115,w205,w229,w256],[w99,w115,w218,w224,w229],[w99,w115,w218,w229,w250],[w99,w115,w218,w229,w252],[w99,w122,w130,w199,w226],[w99,w122,w144,w199,w229],[w99,w126,w130,w205,w229],[w99,w126,w138,w199,w229],[w99,w130,w138,w199,w226],[w99,w130,w145,w205,w229],[w99,w130,w161,w199,w226],[w99,w130,w199,w205,w226],[w99,w130,w205,w229,w250]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_62 : t4_62.rows.all (refuses 3 t3_0)=true := by decide +kernel
noncomputable def t4_60 : BankTree := .fork [w99,w115,w205,w226,w238] t4_61 t4_62
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_60 : t4_60.rows.all (refuses 3 t3_0)=true := by simp only [t4_60,BankTree.rows,List.all_append,ok_t4_61,ok_t4_62,Bool.true_and]
noncomputable def t4_56 : BankTree := .fork [w82,w115,w145,w217,w229] t4_57 t4_60
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_56 : t4_56.rows.all (refuses 3 t3_0)=true := by simp only [t4_56,BankTree.rows,List.all_append,ok_t4_57,ok_t4_60,Bool.true_and]
noncomputable def t4_48 : BankTree := .fork [w70,w99,w115,w153,w205] t4_49 t4_56
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_48 : t4_48.rows.all (refuses 3 t3_0)=true := by simp only [t4_48,BankTree.rows,List.all_append,ok_t4_49,ok_t4_56,Bool.true_and]
noncomputable def t4_32 : BankTree := .fork [w61,w99,w138,w199,w303] t4_33 t4_48
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_32 : t4_32.rows.all (refuses 3 t3_0)=true := by simp only [t4_32,BankTree.rows,List.all_append,ok_t4_33,ok_t4_48,Bool.true_and]
noncomputable def t4_0 : BankTree := .fork [w47,w82,w142,w205,w229] t4_1 t4_32
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t4_0 : t4_0.rows.all (refuses 3 t3_0)=true := by simp only [t4_0,BankTree.rows,List.all_append,ok_t4_1,ok_t4_32,Bool.true_and]
theorem safe4 : Safe 4 t4_0 := certify 3 t3_0 t4_0 safe3 ok_t4_0
noncomputable def t5_7 : BankTree := .block [[w10,w47,w72,w115,w199,w298],[w10,w47,w110,w115,w199,w240],[w10,w47,w110,w130,w199,w229],[w10,w47,w115,w199,w240,w298],[w10,w61,w99,w130,w153,w199],[w11,w17,w114,w130,w153,w199],[w11,w19,w61,w99,w199,w301],[w11,w19,w61,w115,w199,w276],[w11,w19,w99,w115,w199,w226],[w11,w23,w47,w61,w280,w309],[w11,w23,w47,w61,w281,w309],[w11,w23,w47,w79,w264,w309],[w11,w23,w47,w82,w248,w309]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_7 : t5_7.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_8 : BankTree := .block [[w11,w23,w47,w82,w249,w309],[w11,w23,w47,w104,w229,w309],[w11,w23,w47,w110,w250,w301],[w11,w23,w47,w115,w199,w297],[w11,w23,w47,w115,w207,w298],[w11,w23,w47,w125,w199,w298],[w11,w23,w58,w61,w264,w309],[w11,w23,w58,w82,w229,w309],[w11,w23,w61,w82,w221,w309],[w11,w23,w61,w82,w222,w308],[w11,w23,w61,w99,w115,w198],[w11,w23,w61,w99,w196,w309],[w11,w23,w61,w99,w197,w309]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_8 : t5_8.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_6 : BankTree := .fork [w11,w23,w47,w82,w249,w309] t5_7 t5_8
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_6 : t5_6.rows.all (refuses 4 t4_0)=true := by simp only [t5_6,BankTree.rows,List.all_append,ok_t5_7,ok_t5_8,Bool.true_and]
noncomputable def t5_10 : BankTree := .block [[w11,w23,w61,w99,w199,w301],[w11,w23,w61,w99,w199,w302],[w11,w23,w61,w99,w199,w308],[w11,w23,w61,w99,w199,w314],[w11,w23,w61,w99,w205,w301],[w11,w23,w61,w99,w250,w301],[w11,w23,w61,w105,w153,w309],[w11,w23,w61,w115,w199,w276],[w11,w23,w61,w115,w199,w290],[w11,w23,w61,w115,w205,w276],[w11,w23,w61,w115,w250,w276],[w11,w23,w61,w130,w199,w276],[w11,w23,w61,w199,w276,w301]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_10 : t5_10.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_11 : BankTree := .block [[w11,w23,w77,w115,w207,w264],[w11,w23,w77,w125,w199,w264],[w11,w23,w79,w99,w153,w309],[w11,w23,w82,w115,w222,w233],[w11,w23,w82,w115,w222,w234],[w11,w23,w82,w123,w222,w229],[w11,w23,w98,w115,w199,w229],[w11,w23,w99,w115,w199,w226],[w11,w23,w99,w115,w199,w228],[w11,w23,w99,w115,w199,w233],[w11,w23,w99,w115,w199,w248],[w11,w23,w99,w115,w205,w226],[w11,w23,w99,w115,w207,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_11 : t5_11.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_9 : BankTree := .fork [w11,w23,w77,w115,w207,w264] t5_10 t5_11
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_9 : t5_9.rows.all (refuses 4 t4_0)=true := by simp only [t5_9,BankTree.rows,List.all_append,ok_t5_10,ok_t5_11,Bool.true_and]
noncomputable def t5_5 : BankTree := .fork [w11,w23,w61,w99,w199,w301] t5_6 t5_9
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_5 : t5_5.rows.all (refuses 4 t4_0)=true := by simp only [t5_5,BankTree.rows,List.all_append,ok_t5_6,ok_t5_9,Bool.true_and]
noncomputable def t5_14 : BankTree := .block [[w11,w23,w99,w125,w199,w229],[w11,w23,w99,w126,w153,w246],[w11,w23,w99,w130,w199,w226],[w11,w23,w99,w199,w226,w301],[w11,w23,w110,w115,w190,w250],[w11,w23,w113,w126,w153,w199],[w11,w23,w114,w115,w153,w207],[w11,w23,w114,w125,w153,w199],[w11,w23,w115,w199,w226,w276],[w11,w35,w61,w99,w199,w301],[w11,w35,w61,w115,w199,w276],[w11,w35,w99,w115,w199,w226],[w11,w36,w82,w115,w222,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_14 : t5_14.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_15 : BankTree := .block [[w11,w37,w82,w115,w222,w229],[w11,w42,w47,w115,w199,w298],[w11,w42,w61,w115,w199,w277],[w11,w42,w77,w115,w199,w264],[w11,w42,w82,w115,w199,w244],[w11,w42,w99,w115,w199,w229],[w11,w42,w110,w115,w192,w199],[w11,w42,w114,w115,w153,w199],[w11,w43,w47,w115,w199,w298],[w11,w43,w77,w115,w199,w264],[w11,w43,w99,w115,w199,w229],[w11,w43,w114,w115,w153,w199],[w11,w46,w61,w115,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_15 : t5_15.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_13 : BankTree := .fork [w11,w37,w82,w115,w222,w229] t5_14 t5_15
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_13 : t5_13.rows.all (refuses 4 t4_0)=true := by simp only [t5_13,BankTree.rows,List.all_append,ok_t5_14,ok_t5_15,Bool.true_and]
noncomputable def t5_17 : BankTree := .block [[w11,w46,w82,w115,w199,w229],[w11,w46,w110,w115,w153,w199],[w11,w47,w61,w82,w130,w198],[w11,w47,w61,w82,w196,w321],[w11,w47,w61,w82,w199,w313],[w11,w47,w61,w82,w199,w314],[w11,w47,w61,w82,w199,w319],[w11,w47,w61,w82,w199,w320],[w11,w47,w61,w82,w211,w301],[w11,w47,w61,w82,w250,w314],[w11,w47,w61,w99,w199,w314],[w11,w47,w61,w110,w199,w314],[w11,w47,w61,w115,w211,w260]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_17 : t5_17.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_18 : BankTree := .block [[w11,w47,w61,w115,w211,w264],[w11,w47,w61,w115,w211,w273],[w11,w47,w61,w115,w211,w277],[w11,w47,w61,w115,w211,w298],[w11,w47,w61,w115,w212,w264],[w11,w47,w61,w115,w213,w280],[w11,w47,w61,w115,w217,w264],[w11,w47,w61,w115,w220,w264],[w11,w47,w61,w120,w175,w282],[w11,w47,w61,w127,w199,w260],[w11,w47,w61,w127,w199,w264],[w11,w47,w61,w127,w199,w273],[w11,w47,w61,w127,w199,w277],[w11,w47,w61,w127,w199,w298]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_18 : t5_18.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_16 : BankTree := .fork [w11,w47,w61,w115,w211,w264] t5_17 t5_18
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_16 : t5_16.rows.all (refuses 4 t4_0)=true := by simp only [t5_16,BankTree.rows,List.all_append,ok_t5_17,ok_t5_18,Bool.true_and]
noncomputable def t5_12 : BankTree := .fork [w11,w46,w82,w115,w199,w229] t5_13 t5_16
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_12 : t5_12.rows.all (refuses 4 t4_0)=true := by simp only [t5_12,BankTree.rows,List.all_append,ok_t5_13,ok_t5_16,Bool.true_and]
noncomputable def t5_4 : BankTree := .fork [w11,w23,w99,w125,w199,w229] t5_5 t5_12
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_4 : t5_4.rows.all (refuses 4 t4_0)=true := by simp only [t5_4,BankTree.rows,List.all_append,ok_t5_5,ok_t5_12,Bool.true_and]
noncomputable def t5_22 : BankTree := .block [[w11,w47,w61,w127,w205,w264],[w11,w47,w61,w127,w211,w264],[w11,w47,w61,w128,w199,w264],[w11,w47,w61,w130,w199,w260],[w11,w47,w61,w130,w199,w261],[w11,w47,w61,w130,w199,w268],[w11,w47,w61,w130,w199,w276],[w11,w47,w61,w130,w199,w280],[w11,w47,w61,w130,w199,w296],[w11,w47,w61,w130,w250,w260],[w11,w47,w61,w130,w264,w282],[w11,w47,w61,w139,w199,w264],[w11,w47,w61,w142,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_22 : t5_22.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_23 : BankTree := .block [[w11,w47,w61,w199,w260,w314],[w11,w47,w70,w82,w199,w301],[w11,w47,w70,w115,w199,w260],[w11,w47,w70,w115,w199,w264],[w11,w47,w70,w115,w199,w273],[w11,w47,w70,w115,w199,w277],[w11,w47,w70,w115,w199,w298],[w11,w47,w70,w115,w199,w299],[w11,w47,w70,w115,w205,w264],[w11,w47,w70,w115,w211,w264],[w11,w47,w70,w127,w199,w264],[w11,w47,w71,w115,w199,w264],[w11,w47,w71,w115,w199,w277]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_23 : t5_23.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_21 : BankTree := .fork [w11,w47,w61,w199,w260,w314] t5_22 t5_23
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_21 : t5_21.rows.all (refuses 4 t4_0)=true := by simp only [t5_21,BankTree.rows,List.all_append,ok_t5_22,ok_t5_23,Bool.true_and]
noncomputable def t5_25 : BankTree := .block [[w11,w47,w72,w82,w250,w301],[w11,w47,w72,w110,w199,w301],[w11,w47,w72,w115,w199,w296],[w11,w47,w72,w115,w199,w298],[w11,w47,w72,w115,w199,w300],[w11,w47,w72,w115,w205,w298],[w11,w47,w72,w115,w250,w260],[w11,w47,w74,w115,w199,w298],[w11,w47,w76,w115,w199,w264],[w11,w47,w82,w115,w199,w237],[w11,w47,w82,w115,w199,w239],[w11,w47,w82,w115,w199,w242],[w11,w47,w82,w115,w199,w243]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_25 : t5_25.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_26 : BankTree := .block [[w11,w47,w82,w115,w205,w239],[w11,w47,w82,w115,w211,w226],[w11,w47,w82,w115,w211,w229],[w11,w47,w82,w115,w211,w239],[w11,w47,w82,w115,w212,w229],[w11,w47,w82,w115,w213,w248],[w11,w47,w82,w115,w217,w229],[w11,w47,w82,w115,w220,w229],[w11,w47,w82,w126,w175,w246],[w11,w47,w82,w127,w199,w226],[w11,w47,w82,w127,w199,w229],[w11,w47,w82,w127,w199,w239],[w11,w47,w82,w127,w205,w229],[w11,w47,w82,w127,w211,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_26 : t5_26.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_24 : BankTree := .fork [w11,w47,w82,w115,w205,w239] t5_25 t5_26
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_24 : t5_24.rows.all (refuses 4 t4_0)=true := by simp only [t5_24,BankTree.rows,List.all_append,ok_t5_25,ok_t5_26,Bool.true_and]
noncomputable def t5_20 : BankTree := .fork [w11,w47,w72,w82,w250,w301] t5_21 t5_24
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_20 : t5_20.rows.all (refuses 4 t4_0)=true := by simp only [t5_20,BankTree.rows,List.all_append,ok_t5_21,ok_t5_24,Bool.true_and]
noncomputable def t5_29 : BankTree := .block [[w11,w47,w82,w128,w199,w229],[w11,w47,w82,w130,w199,w226],[w11,w47,w82,w130,w199,w227],[w11,w47,w82,w130,w199,w233],[w11,w47,w82,w130,w199,w248],[w11,w47,w82,w130,w229,w246],[w11,w47,w82,w139,w199,w229],[w11,w47,w82,w142,w199,w229],[w11,w47,w82,w199,w226,w314],[w11,w47,w92,w115,w199,w239],[w11,w47,w92,w115,w211,w229],[w11,w47,w92,w127,w199,w229],[w11,w47,w99,w115,w199,w239]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_29 : t5_29.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_30 : BankTree := .block [[w11,w47,w99,w115,w211,w229],[w11,w47,w99,w127,w199,w229],[w11,w47,w99,w130,w199,w226],[w11,w47,w106,w126,w175,w199],[w11,w47,w106,w130,w199,w229],[w11,w47,w108,w120,w175,w199],[w11,w47,w108,w130,w199,w264],[w11,w47,w109,w115,w175,w199],[w11,w47,w109,w130,w153,w199],[w11,w47,w110,w115,w153,w220],[w11,w47,w110,w115,w169,w250],[w11,w47,w110,w115,w175,w207],[w11,w47,w110,w115,w188,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_30 : t5_30.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_28 : BankTree := .fork [w11,w47,w99,w115,w211,w229] t5_29 t5_30
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_28 : t5_28.rows.all (refuses 4 t4_0)=true := by simp only [t5_28,BankTree.rows,List.all_append,ok_t5_29,ok_t5_30,Bool.true_and]
noncomputable def t5_32 : BankTree := .block [[w11,w47,w110,w115,w189,w199],[w11,w47,w110,w115,w199,w238],[w11,w47,w110,w115,w199,w239],[w11,w47,w110,w115,w199,w240],[w11,w47,w110,w115,w199,w324],[w11,w47,w110,w115,w211,w229],[w11,w47,w110,w125,w175,w199],[w11,w47,w110,w127,w199,w229],[w11,w47,w110,w130,w149,w250],[w11,w47,w110,w130,w153,w207],[w11,w47,w110,w130,w167,w199],[w11,w47,w110,w130,w199,w226],[w11,w47,w110,w130,w199,w240]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_32 : t5_32.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_33 : BankTree := .block [[w11,w47,w110,w130,w199,w312],[w11,w47,w110,w130,w199,w324],[w11,w47,w110,w142,w153,w199],[w11,w47,w110,w143,w153,w199],[w11,w47,w112,w115,w199,w239],[w11,w47,w114,w115,w199,w240],[w11,w47,w114,w130,w199,w229],[w11,w47,w115,w144,w199,w298],[w11,w47,w115,w199,w238,w296],[w11,w47,w115,w199,w239,w264],[w11,w47,w115,w199,w239,w273],[w11,w47,w115,w199,w239,w298],[w11,w47,w115,w199,w239,w299],[w11,w47,w115,w199,w240,w298]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_33 : t5_33.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_31 : BankTree := .fork [w11,w47,w110,w130,w199,w312] t5_32 t5_33
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_31 : t5_31.rows.all (refuses 4 t4_0)=true := by simp only [t5_31,BankTree.rows,List.all_append,ok_t5_32,ok_t5_33,Bool.true_and]
noncomputable def t5_27 : BankTree := .fork [w11,w47,w110,w115,w189,w199] t5_28 t5_31
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_27 : t5_27.rows.all (refuses 4 t4_0)=true := by simp only [t5_27,BankTree.rows,List.all_append,ok_t5_28,ok_t5_31,Bool.true_and]
noncomputable def t5_19 : BankTree := .fork [w11,w47,w82,w128,w199,w229] t5_20 t5_27
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_19 : t5_19.rows.all (refuses 4 t4_0)=true := by simp only [t5_19,BankTree.rows,List.all_append,ok_t5_20,ok_t5_27,Bool.true_and]
noncomputable def t5_3 : BankTree := .fork [w11,w47,w61,w127,w205,w264] t5_4 t5_19
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_3 : t5_3.rows.all (refuses 4 t4_0)=true := by simp only [t5_3,BankTree.rows,List.all_append,ok_t5_4,ok_t5_19,Bool.true_and]
noncomputable def t5_38 : BankTree := .block [[w11,w47,w115,w199,w240,w300],[w11,w47,w115,w199,w241,w298],[w11,w47,w115,w199,w254,w298],[w11,w47,w115,w199,w255,w298],[w11,w47,w115,w199,w298,w324],[w11,w47,w115,w205,w240,w298],[w11,w47,w115,w211,w229,w264],[w11,w47,w115,w211,w229,w298],[w11,w47,w115,w213,w250,w298],[w11,w47,w126,w130,w199,w298],[w11,w47,w127,w199,w229,w264],[w11,w47,w127,w199,w229,w298],[w11,w47,w130,w199,w226,w260]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_38 : t5_38.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_39 : BankTree := .block [[w11,w47,w130,w199,w226,w296],[w11,w49,w61,w115,w211,w264],[w11,w49,w70,w115,w199,w264],[w11,w61,w72,w99,w199,w301],[w11,w61,w72,w115,w199,w276],[w11,w61,w82,w99,w199,w314],[w11,w61,w82,w115,w183,w222],[w11,w61,w82,w115,w184,w222],[w11,w61,w82,w115,w185,w222],[w11,w61,w82,w115,w186,w222],[w11,w61,w82,w115,w190,w211],[w11,w61,w82,w115,w192,w220],[w11,w61,w82,w115,w213,w221]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_39 : t5_39.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_37 : BankTree := .fork [w11,w47,w130,w199,w226,w296] t5_38 t5_39
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_37 : t5_37.rows.all (refuses 4 t4_0)=true := by simp only [t5_37,BankTree.rows,List.all_append,ok_t5_38,ok_t5_39,Bool.true_and]
noncomputable def t5_41 : BankTree := .block [[w11,w61,w82,w123,w175,w222],[w11,w61,w82,w127,w190,w199],[w11,w61,w82,w130,w163,w222],[w11,w61,w82,w130,w164,w222],[w11,w61,w82,w130,w190,w199],[w11,w61,w82,w130,w190,w250],[w11,w61,w82,w130,w191,w199],[w11,w61,w82,w130,w199,w221],[w11,w61,w82,w130,w199,w276],[w11,w61,w82,w139,w153,w222],[w11,w61,w82,w140,w153,w222],[w11,w61,w82,w142,w192,w199],[w11,w61,w82,w145,w211,w303]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_41 : t5_41.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_42 : BankTree := .block [[w11,w61,w82,w190,w199,w314],[w11,w61,w90,w147,w153,w199],[w11,w61,w97,w130,w199,w264],[w11,w61,w98,w115,w175,w199],[w11,w61,w98,w130,w153,w199],[w11,w61,w99,w115,w149,w211],[w11,w61,w99,w115,w153,w211],[w11,w61,w99,w115,w153,w212],[w11,w61,w99,w115,w153,w215],[w11,w61,w99,w115,w153,w217],[w11,w61,w99,w115,w153,w220],[w11,w61,w99,w115,w153,w288],[w11,w61,w99,w115,w168,w199],[w11,w61,w99,w115,w169,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_42 : t5_42.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_40 : BankTree := .fork [w11,w61,w82,w190,w199,w314] t5_41 t5_42
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_40 : t5_40.rows.all (refuses 4 t4_0)=true := by simp only [t5_40,BankTree.rows,List.all_append,ok_t5_41,ok_t5_42,Bool.true_and]
noncomputable def t5_36 : BankTree := .fork [w11,w61,w82,w123,w175,w222] t5_37 t5_40
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_36 : t5_36.rows.all (refuses 4 t4_0)=true := by simp only [t5_36,BankTree.rows,List.all_append,ok_t5_37,ok_t5_40,Bool.true_and]
noncomputable def t5_45 : BankTree := .block [[w11,w61,w99,w115,w169,w250],[w11,w61,w99,w115,w170,w199],[w11,w61,w99,w115,w172,w211],[w11,w61,w99,w115,w175,w211],[w11,w61,w99,w115,w183,w199],[w11,w61,w99,w115,w184,w199],[w11,w61,w99,w115,w192,w211],[w11,w61,w99,w115,w196,w213],[w11,w61,w99,w115,w199,w209],[w11,w61,w99,w115,w199,w238],[w11,w61,w99,w115,w199,w314],[w11,w61,w99,w115,w211,w229],[w11,w61,w99,w115,w211,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_45 : t5_45.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_46 : BankTree := .block [[w11,w61,w99,w115,w211,w277],[w11,w61,w99,w115,w211,w303],[w11,w61,w99,w127,w149,w199],[w11,w61,w99,w127,w153,w199],[w11,w61,w99,w127,w153,w205],[w11,w61,w99,w127,w153,w211],[w11,w61,w99,w127,w172,w199],[w11,w61,w99,w127,w175,w199],[w11,w61,w99,w127,w192,w199],[w11,w61,w99,w127,w199,w229],[w11,w61,w99,w127,w199,w264],[w11,w61,w99,w127,w199,w277],[w11,w61,w99,w127,w199,w303]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_46 : t5_46.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_44 : BankTree := .fork [w11,w61,w99,w115,w211,w277] t5_45 t5_46
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_44 : t5_44.rows.all (refuses 4 t4_0)=true := by simp only [t5_44,BankTree.rows,List.all_append,ok_t5_45,ok_t5_46,Bool.true_and]
noncomputable def t5_48 : BankTree := .block [[w11,w61,w99,w127,w199,w315],[w11,w61,w99,w128,w153,w199],[w11,w61,w99,w129,w153,w199],[w11,w61,w99,w129,w192,w199],[w11,w61,w99,w129,w199,w277],[w11,w61,w99,w130,w149,w199],[w11,w61,w99,w130,w149,w250],[w11,w61,w99,w130,w150,w199],[w11,w61,w99,w130,w151,w199],[w11,w61,w99,w130,w152,w199],[w11,w61,w99,w130,w153,w199],[w11,w61,w99,w130,w153,w202],[w11,w61,w99,w130,w153,w203]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_48 : t5_48.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_49 : BankTree := .block [[w11,w61,w99,w130,w153,w207],[w11,w61,w99,w130,w153,w211],[w11,w61,w99,w130,w153,w246],[w11,w61,w99,w130,w153,w282],[w11,w61,w99,w130,w153,w288],[w11,w61,w99,w130,w154,w199],[w11,w61,w99,w130,w155,w199],[w11,w61,w99,w130,w156,w199],[w11,w61,w99,w130,w158,w199],[w11,w61,w99,w130,w160,w199],[w11,w61,w99,w130,w163,w199],[w11,w61,w99,w130,w164,w199],[w11,w61,w99,w130,w167,w199],[w11,w61,w99,w130,w169,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_49 : t5_49.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_47 : BankTree := .fork [w11,w61,w99,w130,w153,w207] t5_48 t5_49
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_47 : t5_47.rows.all (refuses 4 t4_0)=true := by simp only [t5_47,BankTree.rows,List.all_append,ok_t5_48,ok_t5_49,Bool.true_and]
noncomputable def t5_43 : BankTree := .fork [w11,w61,w99,w127,w199,w315] t5_44 t5_47
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_43 : t5_43.rows.all (refuses 4 t4_0)=true := by simp only [t5_43,BankTree.rows,List.all_append,ok_t5_44,ok_t5_47,Bool.true_and]
noncomputable def t5_35 : BankTree := .fork [w11,w61,w99,w115,w169,w250] t5_36 t5_43
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_35 : t5_35.rows.all (refuses 4 t4_0)=true := by simp only [t5_35,BankTree.rows,List.all_append,ok_t5_36,ok_t5_43,Bool.true_and]
noncomputable def t5_53 : BankTree := .block [[w11,w61,w99,w130,w172,w199],[w11,w61,w99,w130,w190,w199],[w11,w61,w99,w130,w193,w199],[w11,w61,w99,w130,w196,w199],[w11,w61,w99,w130,w197,w199],[w11,w61,w99,w130,w199,w225],[w11,w61,w99,w130,w199,w226],[w11,w61,w99,w130,w199,w240],[w11,w61,w99,w130,w199,w244],[w11,w61,w99,w130,w199,w258],[w11,w61,w99,w130,w199,w260],[w11,w61,w99,w130,w199,w271],[w11,w61,w99,w130,w199,w274]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_53 : t5_53.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_54 : BankTree := .block [[w11,w61,w99,w130,w199,w276],[w11,w61,w99,w130,w199,w277],[w11,w61,w99,w130,w199,w278],[w11,w61,w99,w130,w199,w298],[w11,w61,w99,w130,w199,w300],[w11,w61,w99,w130,w199,w301],[w11,w61,w99,w130,w199,w306],[w11,w61,w99,w130,w199,w312],[w11,w61,w99,w130,w199,w314],[w11,w61,w99,w130,w199,w316],[w11,w61,w99,w130,w199,w317],[w11,w61,w99,w130,w199,w324],[w11,w61,w99,w130,w199,w325]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_54 : t5_54.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_52 : BankTree := .fork [w11,w61,w99,w130,w199,w276] t5_53 t5_54
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_52 : t5_52.rows.all (refuses 4 t4_0)=true := by simp only [t5_52,BankTree.rows,List.all_append,ok_t5_53,ok_t5_54,Bool.true_and]
noncomputable def t5_56 : BankTree := .block [[w11,w61,w99,w130,w199,w326],[w11,w61,w99,w130,w199,w327],[w11,w61,w99,w130,w199,w328],[w11,w61,w99,w130,w205,w303],[w11,w61,w99,w131,w153,w199],[w11,w61,w99,w132,w153,w199],[w11,w61,w99,w133,w153,w199],[w11,w61,w99,w138,w199,w303],[w11,w61,w99,w138,w199,w316],[w11,w61,w99,w139,w153,w199],[w11,w61,w99,w140,w153,w199],[w11,w61,w99,w142,w153,w199],[w11,w61,w99,w143,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_56 : t5_56.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_57 : BankTree := .block [[w11,w61,w99,w145,w199,w316],[w11,w61,w99,w146,w199,w316],[w11,w61,w99,w149,w199,w314],[w11,w61,w99,w153,w199,w314],[w11,w61,w99,w169,w199,w301],[w11,w61,w99,w169,w199,w314],[w11,w61,w99,w199,w213,w301],[w11,w61,w99,w199,w213,w302],[w11,w61,w99,w199,w301,w314],[w11,w61,w99,w199,w303,w321],[w11,w61,w99,w199,w314],[w11,w61,w99,w199,w316,w321],[w11,w61,w101,w130,w153,w199],[w11,w61,w102,w130,w199,w277]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_57 : t5_57.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_55 : BankTree := .fork [w11,w61,w99,w145,w199,w316] t5_56 t5_57
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_55 : t5_55.rows.all (refuses 4 t4_0)=true := by simp only [t5_55,BankTree.rows,List.all_append,ok_t5_56,ok_t5_57,Bool.true_and]
noncomputable def t5_51 : BankTree := .fork [w11,w61,w99,w130,w199,w326] t5_52 t5_55
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_51 : t5_51.rows.all (refuses 4 t4_0)=true := by simp only [t5_51,BankTree.rows,List.all_append,ok_t5_52,ok_t5_55,Bool.true_and]
noncomputable def t5_60 : BankTree := .block [[w11,w61,w105,w130,w153,w199],[w11,w61,w110,w130,w190,w199],[w11,w61,w113,w130,w153,w199],[w11,w61,w115,w130,w199,w276],[w11,w61,w115,w145,w211,w264],[w11,w61,w115,w169,w199,w276],[w11,w61,w115,w199,w213,w276],[w11,w61,w115,w213,w222,w277],[w11,w61,w115,w213,w277,w291],[w11,w61,w130,w145,w199,w277],[w11,w61,w130,w147,w199,w277],[w11,w61,w130,w149,w199,w276],[w11,w61,w130,w153,w199,w276]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_60 : t5_60.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_61 : BankTree := .block [[w11,w61,w130,w190,w199,w260],[w11,w61,w130,w190,w199,w276],[w11,w61,w130,w199,w260,w276],[w11,w61,w130,w199,w276],[w11,w61,w130,w199,w277,w291],[w11,w64,w99,w130,w153,w199],[w11,w65,w99,w130,w199,w229],[w11,w66,w82,w115,w175,w222],[w11,w66,w82,w130,w153,w222],[w11,w66,w99,w130,w153,w199],[w11,w70,w82,w115,w190,w199],[w11,w70,w82,w145,w199,w303],[w11,w70,w99,w115,w149,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_61 : t5_61.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_59 : BankTree := .fork [w11,w61,w130,w190,w199,w260] t5_60 t5_61
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_59 : t5_59.rows.all (refuses 4 t4_0)=true := by simp only [t5_59,BankTree.rows,List.all_append,ok_t5_60,ok_t5_61,Bool.true_and]
noncomputable def t5_63 : BankTree := .block [[w11,w70,w99,w115,w153,w199],[w11,w70,w99,w115,w153,w205],[w11,w70,w99,w115,w153,w211],[w11,w70,w99,w115,w172,w199],[w11,w70,w99,w115,w175,w199],[w11,w70,w99,w115,w192,w199],[w11,w70,w99,w115,w199,w229],[w11,w70,w99,w115,w199,w239],[w11,w70,w99,w115,w199,w264],[w11,w70,w99,w115,w199,w277],[w11,w70,w99,w115,w199,w303],[w11,w70,w99,w127,w153,w199],[w11,w70,w99,w130,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_63 : t5_63.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_64 : BankTree := .block [[w11,w70,w115,w145,w199,w264],[w11,w71,w99,w115,w153,w199],[w11,w71,w99,w115,w192,w199],[w11,w71,w99,w115,w199,w277],[w11,w72,w82,w115,w190,w250],[w11,w72,w99,w115,w149,w250],[w11,w72,w99,w115,w199,w226],[w11,w72,w99,w115,w199,w244],[w11,w72,w99,w115,w199,w298],[w11,w72,w99,w115,w199,w300],[w11,w72,w99,w115,w205,w229],[w11,w72,w110,w115,w190,w199],[w11,w73,w99,w115,w153,w199],[w11,w74,w99,w115,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_64 : t5_64.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_62 : BankTree := .fork [w11,w70,w115,w145,w199,w264] t5_63 t5_64
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_62 : t5_62.rows.all (refuses 4 t4_0)=true := by simp only [t5_62,BankTree.rows,List.all_append,ok_t5_63,ok_t5_64,Bool.true_and]
noncomputable def t5_58 : BankTree := .fork [w11,w70,w99,w115,w153,w199] t5_59 t5_62
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_58 : t5_58.rows.all (refuses 4 t4_0)=true := by simp only [t5_58,BankTree.rows,List.all_append,ok_t5_59,ok_t5_62,Bool.true_and]
noncomputable def t5_50 : BankTree := .fork [w11,w61,w105,w130,w153,w199] t5_51 t5_58
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_50 : t5_50.rows.all (refuses 4 t4_0)=true := by simp only [t5_50,BankTree.rows,List.all_append,ok_t5_51,ok_t5_58,Bool.true_and]
noncomputable def t5_34 : BankTree := .fork [w11,w61,w99,w130,w172,w199] t5_35 t5_50
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_34 : t5_34.rows.all (refuses 4 t4_0)=true := by simp only [t5_34,BankTree.rows,List.all_append,ok_t5_35,ok_t5_50,Bool.true_and]
noncomputable def t5_2 : BankTree := .fork [w11,w47,w115,w199,w240,w300] t5_3 t5_34
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_2 : t5_2.rows.all (refuses 4 t4_0)=true := by simp only [t5_2,BankTree.rows,List.all_append,ok_t5_3,ok_t5_34,Bool.true_and]
noncomputable def t5_70 : BankTree := .block [[w11,w75,w82,w126,w175,w199],[w11,w75,w82,w130,w199,w229],[w11,w76,w82,w115,w153,w222],[w11,w76,w99,w115,w153,w199],[w11,w77,w82,w115,w153,w220],[w11,w77,w82,w130,w153,w207],[w11,w77,w82,w142,w153,w199],[w11,w77,w82,w143,w153,w199],[w11,w77,w99,w115,w199,w240],[w11,w77,w99,w130,w199,w229],[w11,w79,w99,w130,w153,w199],[w11,w82,w99,w130,w199,w226],[w11,w82,w115,w145,w199,w239]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_70 : t5_70.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_71 : BankTree := .block [[w11,w82,w115,w145,w211,w229],[w11,w82,w130,w190,w199,w226],[w11,w99,w108,w130,w153,w199],[w11,w99,w111,w115,w153,w199],[w11,w99,w111,w130,w153,w199],[w11,w99,w115,w130,w199,w226],[w11,w99,w115,w144,w199,w229],[w11,w99,w115,w169,w199,w226],[w11,w99,w115,w199,w213,w226],[w11,w99,w115,w199,w213,w228],[w11,w99,w115,w199,w226,w238],[w11,w99,w115,w199,w229,w254],[w11,w99,w115,w213,w222,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_71 : t5_71.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_69 : BankTree := .fork [w11,w82,w115,w145,w211,w229] t5_70 t5_71
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_69 : t5_69.rows.all (refuses 4 t4_0)=true := by simp only [t5_69,BankTree.rows,List.all_append,ok_t5_70,ok_t5_71,Bool.true_and]
noncomputable def t5_73 : BankTree := .block [[w11,w99,w115,w213,w229,w250],[w11,w99,w126,w130,w199,w229],[w11,w99,w130,w145,w199,w229],[w11,w99,w130,w149,w199,w226],[w11,w99,w130,w153,w199,w226],[w11,w99,w130,w199,w226],[w11,w99,w130,w199,w229,w250],[w12,w61,w99,w130,w153,w199],[w13,w61,w99,w130,w153,w199],[w16,w61,w99,w130,w153,w199],[w17,w23,w47,w115,w205,w298],[w17,w23,w77,w115,w205,w264],[w17,w23,w99,w115,w205,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_73 : t5_73.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_74 : BankTree := .block [[w17,w23,w114,w115,w153,w205],[w17,w35,w114,w115,w153,w199],[w18,w23,w47,w115,w199,w298],[w18,w23,w77,w115,w199,w264],[w18,w23,w99,w115,w199,w229],[w18,w23,w114,w115,w153,w199],[w18,w47,w110,w115,w175,w199],[w18,w47,w110,w130,w153,w199],[w18,w61,w99,w130,w153,w199],[w18,w77,w82,w130,w153,w199],[w19,w47,w61,w82,w205,w301],[w19,w47,w61,w115,w205,w260],[w19,w47,w61,w115,w205,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_74 : t5_74.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_72 : BankTree := .fork [w17,w23,w114,w115,w153,w205] t5_73 t5_74
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_72 : t5_72.rows.all (refuses 4 t4_0)=true := by simp only [t5_72,BankTree.rows,List.all_append,ok_t5_73,ok_t5_74,Bool.true_and]
noncomputable def t5_68 : BankTree := .fork [w11,w99,w115,w213,w229,w250] t5_69 t5_72
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_68 : t5_68.rows.all (refuses 4 t4_0)=true := by simp only [t5_68,BankTree.rows,List.all_append,ok_t5_69,ok_t5_72,Bool.true_and]
noncomputable def t5_77 : BankTree := .block [[w19,w47,w61,w115,w205,w273],[w19,w47,w61,w115,w205,w277],[w19,w47,w61,w115,w205,w298],[w19,w47,w61,w115,w217,w264],[w19,w47,w61,w127,w205,w264],[w19,w47,w70,w115,w205,w264],[w19,w47,w82,w115,w205,w226],[w19,w47,w82,w115,w205,w229],[w19,w47,w82,w115,w205,w239],[w19,w47,w82,w115,w217,w229],[w19,w47,w82,w127,w205,w229],[w19,w47,w92,w115,w205,w229],[w19,w47,w99,w115,w205,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_77 : t5_77.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_78 : BankTree := .block [[w19,w47,w110,w115,w205,w229],[w19,w47,w115,w205,w229,w264],[w19,w47,w115,w205,w229,w298],[w19,w61,w82,w115,w190,w205],[w19,w61,w82,w145,w205,w303],[w19,w61,w99,w115,w149,w205],[w19,w61,w99,w115,w153,w205],[w19,w61,w99,w115,w153,w217],[w19,w61,w99,w115,w172,w205],[w19,w61,w99,w115,w192,w205],[w19,w61,w99,w115,w205,w229],[w19,w61,w99,w115,w205,w264],[w19,w61,w99,w115,w205,w277]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_78 : t5_78.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_76 : BankTree := .fork [w19,w47,w110,w115,w205,w229] t5_77 t5_78
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_76 : t5_76.rows.all (refuses 4 t4_0)=true := by simp only [t5_76,BankTree.rows,List.all_append,ok_t5_77,ok_t5_78,Bool.true_and]
noncomputable def t5_80 : BankTree := .block [[w19,w61,w99,w115,w205,w303],[w19,w61,w99,w122,w199,w303],[w19,w61,w99,w127,w153,w205],[w19,w61,w115,w145,w205,w264],[w19,w61,w122,w145,w199,w264],[w19,w70,w99,w115,w153,w205],[w19,w82,w115,w145,w205,w229],[w19,w82,w122,w145,w199,w229],[w20,w47,w61,w115,w205,w264],[w20,w47,w82,w115,w205,w229],[w20,w61,w99,w115,w153,w205],[w21,w47,w61,w115,w205,w264],[w21,w47,w82,w115,w205,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_80 : t5_80.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_81 : BankTree := .block [[w21,w61,w99,w115,w153,w205],[w22,w47,w61,w115,w205,w264],[w22,w47,w61,w115,w205,w277],[w22,w47,w82,w115,w205,w229],[w22,w61,w99,w115,w153,w205],[w22,w61,w99,w115,w192,w205],[w22,w61,w99,w115,w205,w277],[w23,w35,w61,w99,w199,w301],[w23,w35,w61,w115,w199,w276],[w23,w35,w99,w115,w199,w226],[w23,w47,w54,w61,w264,w311],[w23,w47,w54,w82,w229,w311],[w23,w47,w61,w82,w122,w198],[w23,w47,w61,w82,w196,w311]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_81 : t5_81.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_79 : BankTree := .fork [w21,w61,w99,w115,w153,w205] t5_80 t5_81
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_79 : t5_79.rows.all (refuses 4 t4_0)=true := by simp only [t5_79,BankTree.rows,List.all_append,ok_t5_80,ok_t5_81,Bool.true_and]
noncomputable def t5_75 : BankTree := .fork [w19,w61,w99,w115,w205,w303] t5_76 t5_79
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_75 : t5_75.rows.all (refuses 4 t4_0)=true := by simp only [t5_75,BankTree.rows,List.all_append,ok_t5_76,ok_t5_79,Bool.true_and]
noncomputable def t5_67 : BankTree := .fork [w19,w47,w61,w115,w205,w273] t5_68 t5_75
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_67 : t5_67.rows.all (refuses 4 t4_0)=true := by simp only [t5_67,BankTree.rows,List.all_append,ok_t5_68,ok_t5_75,Bool.true_and]
noncomputable def t5_85 : BankTree := .block [[w23,w47,w61,w82,w197,w311],[w23,w47,w61,w82,w205,w301],[w23,w47,w61,w82,w205,w302],[w23,w47,w61,w82,w205,w304],[w23,w47,w61,w82,w205,w305],[w23,w47,w61,w82,w205,w308],[w23,w47,w61,w99,w205,w301],[w23,w47,w61,w104,w153,w311],[w23,w47,w61,w107,w199,w303],[w23,w47,w61,w110,w205,w301],[w23,w47,w61,w115,w204,w264],[w23,w47,w61,w115,w204,w298],[w23,w47,w61,w115,w205,w259]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_85 : t5_85.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_86 : BankTree := .block [[w23,w47,w61,w115,w205,w260],[w23,w47,w61,w115,w205,w261],[w23,w47,w61,w115,w205,w262],[w23,w47,w61,w115,w205,w263],[w23,w47,w61,w115,w205,w264],[w23,w47,w61,w115,w205,w265],[w23,w47,w61,w115,w205,w266],[w23,w47,w61,w115,w205,w268],[w23,w47,w61,w115,w205,w269],[w23,w47,w61,w115,w205,w270],[w23,w47,w61,w115,w205,w273],[w23,w47,w61,w115,w205,w276],[w23,w47,w61,w115,w205,w277]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_86 : t5_86.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_84 : BankTree := .fork [w23,w47,w61,w115,w205,w260] t5_85 t5_86
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_84 : t5_84.rows.all (refuses 4 t4_0)=true := by simp only [t5_84,BankTree.rows,List.all_append,ok_t5_85,ok_t5_86,Bool.true_and]
noncomputable def t5_88 : BankTree := .block [[w23,w47,w61,w115,w205,w280],[w23,w47,w61,w115,w205,w281],[w23,w47,w61,w115,w205,w293],[w23,w47,w61,w115,w205,w296],[w23,w47,w61,w115,w205,w298],[w23,w47,w61,w115,w205,w300],[w23,w47,w61,w115,w208,w264],[w23,w47,w61,w115,w217,w264],[w23,w47,w61,w115,w247,w264],[w23,w47,w61,w115,w264,w285],[w23,w47,w61,w118,w205,w264],[w23,w47,w61,w119,w205,w264],[w23,w47,w61,w120,w153,w285]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_88 : t5_88.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_89 : BankTree := .block [[w23,w47,w61,w121,w199,w264],[w23,w47,w61,w121,w199,w298],[w23,w47,w61,w122,w199,w280],[w23,w47,w61,w122,w199,w281],[w23,w47,w61,w123,w205,w264],[w23,w47,w61,w125,w205,w264],[w23,w47,w61,w127,w205,w264],[w23,w47,w61,w205,w260,w301],[w23,w47,w61,w205,w264,w301],[w23,w47,w61,w205,w264,w305],[w23,w47,w62,w115,w205,w264],[w23,w47,w63,w115,w205,w264],[w23,w47,w64,w115,w205,w264],[w23,w47,w65,w115,w205,w298]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_89 : t5_89.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_87 : BankTree := .fork [w23,w47,w61,w121,w199,w264] t5_88 t5_89
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_87 : t5_87.rows.all (refuses 4 t4_0)=true := by simp only [t5_87,BankTree.rows,List.all_append,ok_t5_88,ok_t5_89,Bool.true_and]
noncomputable def t5_83 : BankTree := .fork [w23,w47,w61,w115,w205,w280] t5_84 t5_87
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_83 : t5_83.rows.all (refuses 4 t4_0)=true := by simp only [t5_83,BankTree.rows,List.all_append,ok_t5_84,ok_t5_87,Bool.true_and]
noncomputable def t5_92 : BankTree := .block [[w23,w47,w66,w115,w205,w264],[w23,w47,w70,w115,w205,w264],[w23,w47,w72,w115,w205,w298],[w23,w47,w79,w82,w153,w311],[w23,w47,w79,w115,w205,w264],[w23,w47,w79,w122,w199,w264],[w23,w47,w81,w115,w205,w229],[w23,w47,w82,w115,w157,w252],[w23,w47,w82,w115,w204,w229],[w23,w47,w82,w115,w205,w226],[w23,w47,w82,w115,w205,w227],[w23,w47,w82,w115,w205,w228],[w23,w47,w82,w115,w205,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_92 : t5_92.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_93 : BankTree := .block [[w23,w47,w82,w115,w205,w230],[w23,w47,w82,w115,w205,w231],[w23,w47,w82,w115,w205,w233],[w23,w47,w82,w115,w205,w234],[w23,w47,w82,w115,w205,w239],[w23,w47,w82,w115,w205,w248],[w23,w47,w82,w115,w205,w249],[w23,w47,w82,w115,w205,w294],[w23,w47,w82,w115,w208,w229],[w23,w47,w82,w115,w217,w229],[w23,w47,w82,w115,w229,w247],[w23,w47,w82,w115,w229,w285],[w23,w47,w82,w118,w205,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_93 : t5_93.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_91 : BankTree := .fork [w23,w47,w82,w115,w205,w230] t5_92 t5_93
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_91 : t5_91.rows.all (refuses 4 t4_0)=true := by simp only [t5_91,BankTree.rows,List.all_append,ok_t5_92,ok_t5_93,Bool.true_and]
noncomputable def t5_95 : BankTree := .block [[w23,w47,w82,w119,w205,w229],[w23,w47,w82,w121,w199,w229],[w23,w47,w82,w122,w199,w248],[w23,w47,w82,w122,w199,w249],[w23,w47,w82,w123,w205,w229],[w23,w47,w82,w125,w205,w229],[w23,w47,w82,w126,w153,w247],[w23,w47,w82,w127,w205,w229],[w23,w47,w82,w205,w226,w301],[w23,w47,w82,w205,w229,w301],[w23,w47,w82,w205,w229,w304],[w23,w47,w83,w115,w205,w229],[w23,w47,w84,w115,w205,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_95 : t5_95.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_96 : BankTree := .block [[w23,w47,w86,w115,w205,w229],[w23,w47,w88,w115,w205,w229],[w23,w47,w89,w115,w205,w229],[w23,w47,w92,w115,w205,w229],[w23,w47,w99,w115,w205,w226],[w23,w47,w104,w115,w205,w229],[w23,w47,w104,w122,w199,w229],[w23,w47,w106,w115,w205,w229],[w23,w47,w106,w126,w153,w205],[w23,w47,w107,w115,w199,w229],[w23,w47,w107,w126,w153,w199],[w23,w47,w108,w115,w205,w264],[w23,w47,w108,w120,w153,w205],[w23,w47,w109,w115,w153,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_96 : t5_96.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_94 : BankTree := .fork [w23,w47,w86,w115,w205,w229] t5_95 t5_96
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_94 : t5_94.rows.all (refuses 4 t4_0)=true := by simp only [t5_94,BankTree.rows,List.all_append,ok_t5_95,ok_t5_96,Bool.true_and]
noncomputable def t5_90 : BankTree := .fork [w23,w47,w82,w119,w205,w229] t5_91 t5_94
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_90 : t5_90.rows.all (refuses 4 t4_0)=true := by simp only [t5_90,BankTree.rows,List.all_append,ok_t5_91,ok_t5_94,Bool.true_and]
noncomputable def t5_82 : BankTree := .fork [w23,w47,w66,w115,w205,w264] t5_83 t5_90
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_82 : t5_82.rows.all (refuses 4 t4_0)=true := by simp only [t5_82,BankTree.rows,List.all_append,ok_t5_83,ok_t5_90,Bool.true_and]
noncomputable def t5_66 : BankTree := .fork [w23,w47,w61,w82,w197,w311] t5_67 t5_82
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_66 : t5_66.rows.all (refuses 4 t4_0)=true := by simp only [t5_66,BankTree.rows,List.all_append,ok_t5_67,ok_t5_82,Bool.true_and]
noncomputable def t5_101 : BankTree := .block [[w23,w47,w109,w122,w199,w303],[w23,w47,w110,w115,w153,w208],[w23,w47,w110,w115,w167,w205],[w23,w47,w110,w115,w204,w229],[w23,w47,w110,w115,w205,w226],[w23,w47,w110,w115,w205,w312],[w23,w47,w110,w121,w199,w229],[w23,w47,w110,w122,w199,w312],[w23,w47,w110,w125,w153,w205],[w23,w47,w114,w115,w205,w229],[w23,w47,w115,w122,w199,w297],[w23,w47,w115,w126,w205,w298],[w23,w47,w115,w204,w229,w298]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_101 : t5_101.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_102 : BankTree := .block [[w23,w47,w115,w205,w226,w260],[w23,w47,w115,w205,w226,w264],[w23,w47,w115,w205,w226,w296],[w23,w47,w115,w205,w229,w260],[w23,w47,w115,w205,w229,w265],[w23,w47,w115,w205,w229,w277],[w23,w47,w115,w205,w229,w298],[w23,w47,w115,w205,w229,w300],[w23,w47,w115,w205,w230,w264],[w23,w47,w115,w205,w232,w298],[w23,w47,w115,w205,w240,w298],[w23,w47,w115,w205,w250,w298],[w23,w47,w115,w205,w251,w298]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_102 : t5_102.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_100 : BankTree := .fork [w23,w47,w115,w205,w226,w260] t5_101 t5_102
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_100 : t5_100.rows.all (refuses 4 t4_0)=true := by simp only [t5_100,BankTree.rows,List.all_append,ok_t5_101,ok_t5_102,Bool.true_and]
noncomputable def t5_104 : BankTree := .block [[w23,w47,w115,w205,w252,w298],[w23,w47,w115,w205,w253,w298],[w23,w47,w115,w205,w298,w312],[w23,w47,w121,w199,w229,w298],[w23,w47,w122,w126,w199,w298],[w23,w47,w122,w199,w298,w312],[w23,w48,w61,w115,w205,w264],[w23,w49,w99,w115,w205,w229],[w23,w50,w61,w115,w205,w264],[w23,w50,w82,w115,w205,w229],[w23,w51,w61,w115,w205,w264],[w23,w51,w82,w115,w205,w229],[w23,w52,w61,w115,w205,w277]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_104 : t5_104.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_105 : BankTree := .block [[w23,w52,w99,w115,w205,w229],[w23,w54,w61,w99,w153,w311],[w23,w58,w61,w82,w153,w311],[w23,w58,w61,w115,w205,w264],[w23,w58,w61,w122,w199,w264],[w23,w58,w82,w115,w205,w229],[w23,w58,w82,w122,w199,w229],[w23,w59,w99,w126,w153,w205],[w23,w60,w99,w126,w153,w199],[w23,w61,w75,w115,w205,w264],[w23,w61,w82,w99,w205,w301],[w23,w61,w82,w115,w190,w205],[w23,w61,w82,w115,w191,w205],[w23,w61,w82,w115,w194,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_105 : t5_105.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_103 : BankTree := .fork [w23,w52,w99,w115,w205,w229] t5_104 t5_105
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_103 : t5_103.rows.all (refuses 4 t4_0)=true := by simp only [t5_103,BankTree.rows,List.all_append,ok_t5_104,ok_t5_105,Bool.true_and]
noncomputable def t5_99 : BankTree := .fork [w23,w47,w115,w205,w252,w298] t5_100 t5_103
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_99 : t5_99.rows.all (refuses 4 t4_0)=true := by simp only [t5_99,BankTree.rows,List.all_append,ok_t5_100,ok_t5_103,Bool.true_and]
noncomputable def t5_108 : BankTree := .block [[w23,w61,w82,w115,w195,w205],[w23,w61,w82,w115,w205,w221],[w23,w61,w82,w115,w205,w276],[w23,w61,w82,w122,w199,w221],[w23,w61,w82,w190,w205,w301],[w23,w61,w97,w115,w205,w264],[w23,w61,w98,w115,w153,w205],[w23,w61,w98,w122,w199,w303],[w23,w61,w99,w115,w149,w205],[w23,w61,w99,w115,w150,w205],[w23,w61,w99,w115,w151,w205],[w23,w61,w99,w115,w152,w205],[w23,w61,w99,w115,w153,w204]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_108 : t5_108.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_109 : BankTree := .block [[w23,w61,w99,w115,w153,w205],[w23,w61,w99,w115,w153,w208],[w23,w61,w99,w115,w153,w217],[w23,w61,w99,w115,w153,w247],[w23,w61,w99,w115,w153,w285],[w23,w61,w99,w115,w155,w205],[w23,w61,w99,w115,w156,w205],[w23,w61,w99,w115,w157,w205],[w23,w61,w99,w115,w158,w205],[w23,w61,w99,w115,w159,w205],[w23,w61,w99,w115,w160,w205],[w23,w61,w99,w115,w163,w205],[w23,w61,w99,w115,w164,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_109 : t5_109.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_107 : BankTree := .fork [w23,w61,w99,w115,w153,w205] t5_108 t5_109
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_107 : t5_107.rows.all (refuses 4 t4_0)=true := by simp only [t5_107,BankTree.rows,List.all_append,ok_t5_108,ok_t5_109,Bool.true_and]
noncomputable def t5_111 : BankTree := .block [[w23,w61,w99,w115,w165,w205],[w23,w61,w99,w115,w166,w205],[w23,w61,w99,w115,w167,w205],[w23,w61,w99,w115,w172,w205],[w23,w61,w99,w115,w190,w205],[w23,w61,w99,w115,w196,w205],[w23,w61,w99,w115,w197,w205],[w23,w61,w99,w115,w205,w225],[w23,w61,w99,w115,w205,w226],[w23,w61,w99,w115,w205,w244],[w23,w61,w99,w115,w205,w258],[w23,w61,w99,w115,w205,w260],[w23,w61,w99,w115,w205,w276]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_111 : t5_111.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_112 : BankTree := .block [[w23,w61,w99,w115,w205,w277],[w23,w61,w99,w115,w205,w298],[w23,w61,w99,w115,w205,w300],[w23,w61,w99,w115,w205,w301],[w23,w61,w99,w115,w205,w306],[w23,w61,w99,w115,w205,w312],[w23,w61,w99,w115,w205,w325],[w23,w61,w99,w115,w205,w327],[w23,w61,w99,w117,w153,w205],[w23,w61,w99,w118,w153,w205],[w23,w61,w99,w119,w153,w205],[w23,w61,w99,w121,w153,w199],[w23,w61,w99,w122,w196,w199],[w23,w61,w99,w122,w197,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_112 : t5_112.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_110 : BankTree := .fork [w23,w61,w99,w115,w205,w277] t5_111 t5_112
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_110 : t5_110.rows.all (refuses 4 t4_0)=true := by simp only [t5_110,BankTree.rows,List.all_append,ok_t5_111,ok_t5_112,Bool.true_and]
noncomputable def t5_106 : BankTree := .fork [w23,w61,w99,w115,w165,w205] t5_107 t5_110
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_106 : t5_106.rows.all (refuses 4 t4_0)=true := by simp only [t5_106,BankTree.rows,List.all_append,ok_t5_107,ok_t5_110,Bool.true_and]
noncomputable def t5_98 : BankTree := .fork [w23,w61,w82,w115,w195,w205] t5_99 t5_106
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_98 : t5_98.rows.all (refuses 4 t4_0)=true := by simp only [t5_98,BankTree.rows,List.all_append,ok_t5_99,ok_t5_106,Bool.true_and]
noncomputable def t5_116 : BankTree := .block [[w23,w61,w99,w122,w199,w301],[w23,w61,w99,w122,w199,w306],[w23,w61,w99,w122,w199,w312],[w23,w61,w99,w122,w199,w316],[w23,w61,w99,w122,w199,w325],[w23,w61,w99,w122,w199,w327],[w23,w61,w99,w122,w205,w303],[w23,w61,w99,w123,w153,w205],[w23,w61,w99,w124,w153,w205],[w23,w61,w99,w125,w153,w205],[w23,w61,w99,w127,w153,w205],[w23,w61,w99,w130,w205,w303],[w23,w61,w99,w138,w199,w303]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_116 : t5_116.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_117 : BankTree := .block [[w23,w61,w99,w138,w199,w316],[w23,w61,w99,w145,w205,w303],[w23,w61,w99,w149,w205,w301],[w23,w61,w99,w153,w205,w301],[w23,w61,w99,w161,w199,w301],[w23,w61,w99,w199,w205,w301],[w23,w61,w99,w199,w301,w307],[w23,w61,w99,w199,w303,w311],[w23,w61,w99,w205,w301],[w23,w61,w99,w205,w303,w309],[w23,w61,w99,w205,w303,w311],[w23,w61,w101,w115,w153,w205],[w23,w61,w102,w115,w205,w277]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_117 : t5_117.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_115 : BankTree := .fork [w23,w61,w99,w138,w199,w316] t5_116 t5_117
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_115 : t5_115.rows.all (refuses 4 t4_0)=true := by simp only [t5_115,BankTree.rows,List.all_append,ok_t5_116,ok_t5_117,Bool.true_and]
noncomputable def t5_119 : BankTree := .block [[w23,w61,w105,w115,w153,w205],[w23,w61,w105,w122,w153,w199],[w23,w61,w110,w115,w190,w205],[w23,w61,w113,w115,w153,w205],[w23,w61,w115,w122,w199,w276],[w23,w61,w115,w145,w205,w277],[w23,w61,w115,w147,w205,w277],[w23,w61,w115,w149,w205,w276],[w23,w61,w115,w153,w205,w276],[w23,w61,w115,w161,w199,w276],[w23,w61,w115,w190,w205,w260],[w23,w61,w115,w190,w205,w264],[w23,w61,w115,w190,w205,w276]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_119 : t5_119.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_120 : BankTree := .block [[w23,w61,w115,w195,w205,w264],[w23,w61,w115,w199,w205,w276],[w23,w61,w115,w205,w222,w277],[w23,w61,w115,w205,w224,w277],[w23,w61,w115,w205,w260,w276],[w23,w61,w115,w205,w276],[w23,w61,w115,w205,w277,w291],[w23,w61,w115,w205,w277,w292],[w23,w61,w122,w145,w199,w277],[w23,w61,w122,w147,w199,w277],[w23,w63,w99,w115,w153,w205],[w23,w64,w99,w115,w153,w205],[w23,w65,w99,w115,w205,w229],[w23,w65,w99,w118,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_120 : t5_120.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_118 : BankTree := .fork [w23,w61,w115,w195,w205,w264] t5_119 t5_120
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_118 : t5_118.rows.all (refuses 4 t4_0)=true := by simp only [t5_118,BankTree.rows,List.all_append,ok_t5_119,ok_t5_120,Bool.true_and]
noncomputable def t5_114 : BankTree := .fork [w23,w61,w105,w115,w153,w205] t5_115 t5_118
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_114 : t5_114.rows.all (refuses 4 t4_0)=true := by simp only [t5_114,BankTree.rows,List.all_append,ok_t5_115,ok_t5_118,Bool.true_and]
noncomputable def t5_123 : BankTree := .block [[w23,w65,w101,w115,w153,w199],[w23,w66,w99,w115,w153,w205],[w23,w67,w99,w115,w153,w205],[w23,w70,w99,w115,w153,w205],[w23,w72,w99,w115,w205,w229],[w23,w75,w82,w115,w205,w229],[w23,w75,w82,w126,w153,w205],[w23,w77,w82,w115,w153,w208],[w23,w77,w82,w125,w153,w205],[w23,w77,w99,w115,w205,w229],[w23,w79,w99,w115,w153,w205],[w23,w79,w99,w122,w153,w199],[w23,w82,w97,w115,w205,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_123 : t5_123.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_124 : BankTree := .block [[w23,w82,w99,w115,w205,w226],[w23,w82,w115,w190,w205,w226],[w23,w82,w115,w190,w205,w229],[w23,w82,w115,w194,w205,w229],[w23,w98,w115,w122,w199,w229],[w23,w99,w108,w115,w153,w205],[w23,w99,w115,w122,w199,w226],[w23,w99,w115,w126,w205,w229],[w23,w99,w115,w145,w205,w229],[w23,w99,w115,w149,w205,w226],[w23,w99,w115,w153,w205,w226],[w23,w99,w115,w161,w199,w226],[w23,w99,w115,w199,w205,w226]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_124 : t5_124.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_122 : BankTree := .fork [w23,w82,w99,w115,w205,w226] t5_123 t5_124
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_122 : t5_122.rows.all (refuses 4 t4_0)=true := by simp only [t5_122,BankTree.rows,List.all_append,ok_t5_123,ok_t5_124,Bool.true_and]
noncomputable def t5_126 : BankTree := .block [[w23,w99,w115,w205,w222,w229],[w23,w99,w115,w205,w224,w229],[w23,w99,w115,w205,w226],[w23,w99,w115,w205,w229,w250],[w23,w99,w115,w205,w229,w252],[w23,w99,w122,w126,w199,w229],[w23,w99,w122,w145,w199,w229],[w24,w47,w61,w115,w205,w264],[w24,w47,w82,w115,w205,w229],[w24,w61,w99,w115,w153,w205],[w25,w47,w61,w115,w205,w264],[w25,w47,w82,w115,w205,w229],[w25,w61,w99,w115,w153,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_126 : t5_126.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_127 : BankTree := .block [[w26,w47,w61,w115,w205,w264],[w26,w47,w82,w115,w205,w229],[w27,w47,w61,w115,w205,w264],[w27,w47,w82,w115,w205,w229],[w27,w61,w99,w115,w153,w205],[w28,w61,w99,w115,w153,w205],[w29,w47,w61,w115,w205,w264],[w29,w47,w82,w115,w205,w229],[w29,w61,w99,w115,w153,w205],[w30,w61,w99,w115,w153,w199],[w31,w47,w61,w82,w199,w301],[w31,w47,w61,w115,w199,w260],[w31,w47,w61,w115,w199,w264],[w31,w47,w61,w115,w199,w273]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_127 : t5_127.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_125 : BankTree := .fork [w26,w47,w61,w115,w205,w264] t5_126 t5_127
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_125 : t5_125.rows.all (refuses 4 t4_0)=true := by simp only [t5_125,BankTree.rows,List.all_append,ok_t5_126,ok_t5_127,Bool.true_and]
noncomputable def t5_121 : BankTree := .fork [w23,w99,w115,w205,w222,w229] t5_122 t5_125
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_121 : t5_121.rows.all (refuses 4 t4_0)=true := by simp only [t5_121,BankTree.rows,List.all_append,ok_t5_122,ok_t5_125,Bool.true_and]
noncomputable def t5_113 : BankTree := .fork [w23,w65,w101,w115,w153,w199] t5_114 t5_121
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_113 : t5_113.rows.all (refuses 4 t4_0)=true := by simp only [t5_113,BankTree.rows,List.all_append,ok_t5_114,ok_t5_121,Bool.true_and]
noncomputable def t5_97 : BankTree := .fork [w23,w61,w99,w122,w199,w301] t5_98 t5_113
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_97 : t5_97.rows.all (refuses 4 t4_0)=true := by simp only [t5_97,BankTree.rows,List.all_append,ok_t5_98,ok_t5_113,Bool.true_and]
noncomputable def t5_65 : BankTree := .fork [w23,w47,w109,w122,w199,w303] t5_66 t5_97
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_65 : t5_65.rows.all (refuses 4 t4_0)=true := by simp only [t5_65,BankTree.rows,List.all_append,ok_t5_66,ok_t5_97,Bool.true_and]
noncomputable def t5_1 : BankTree := .fork [w11,w75,w82,w126,w175,w199] t5_2 t5_65
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_1 : t5_1.rows.all (refuses 4 t4_0)=true := by simp only [t5_1,BankTree.rows,List.all_append,ok_t5_2,ok_t5_65,Bool.true_and]
noncomputable def t5_134 : BankTree := .block [[w31,w47,w61,w115,w199,w277],[w31,w47,w61,w115,w199,w298],[w31,w47,w61,w115,w205,w264],[w31,w47,w61,w115,w211,w264],[w31,w47,w61,w115,w217,w264],[w31,w47,w61,w127,w199,w264],[w31,w47,w70,w115,w199,w264],[w31,w47,w82,w115,w199,w226],[w31,w47,w82,w115,w199,w229],[w31,w47,w82,w115,w199,w239],[w31,w47,w82,w115,w205,w229],[w31,w47,w82,w115,w211,w229],[w31,w47,w82,w115,w217,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_134 : t5_134.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_135 : BankTree := .block [[w31,w47,w82,w127,w199,w229],[w31,w47,w92,w115,w199,w229],[w31,w47,w99,w115,w199,w229],[w31,w47,w110,w115,w199,w229],[w31,w47,w115,w199,w229,w264],[w31,w47,w115,w199,w229,w298],[w31,w61,w82,w115,w190,w199],[w31,w61,w82,w145,w199,w303],[w31,w61,w99,w115,w149,w199],[w31,w61,w99,w115,w153,w199],[w31,w61,w99,w115,w153,w205],[w31,w61,w99,w115,w153,w211],[w31,w61,w99,w115,w153,w217]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_135 : t5_135.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_133 : BankTree := .fork [w31,w47,w82,w127,w199,w229] t5_134 t5_135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_133 : t5_133.rows.all (refuses 4 t4_0)=true := by simp only [t5_133,BankTree.rows,List.all_append,ok_t5_134,ok_t5_135,Bool.true_and]
noncomputable def t5_137 : BankTree := .block [[w31,w61,w99,w115,w172,w199],[w31,w61,w99,w115,w175,w199],[w31,w61,w99,w115,w192,w199],[w31,w61,w99,w115,w199,w229],[w31,w61,w99,w115,w199,w264],[w31,w61,w99,w115,w199,w277],[w31,w61,w99,w115,w199,w303],[w31,w61,w99,w127,w153,w199],[w31,w61,w99,w130,w153,w199],[w31,w61,w115,w145,w199,w264],[w31,w70,w99,w115,w153,w199],[w31,w82,w115,w145,w199,w229],[w32,w47,w61,w115,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_137 : t5_137.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_138 : BankTree := .block [[w32,w47,w82,w115,w199,w229],[w32,w61,w99,w115,w153,w199],[w33,w61,w99,w115,w153,w199],[w33,w61,w99,w115,w192,w199],[w33,w61,w99,w115,w199,w277],[w34,w47,w110,w115,w199,w229],[w34,w61,w99,w115,w153,w199],[w35,w47,w61,w82,w115,w198],[w35,w47,w61,w82,w196,w309],[w35,w47,w61,w82,w197,w309],[w35,w47,w61,w82,w199,w301],[w35,w47,w61,w82,w199,w302],[w35,w47,w61,w82,w199,w308]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_138 : t5_138.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_136 : BankTree := .fork [w32,w47,w82,w115,w199,w229] t5_137 t5_138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_136 : t5_136.rows.all (refuses 4 t4_0)=true := by simp only [t5_136,BankTree.rows,List.all_append,ok_t5_137,ok_t5_138,Bool.true_and]
noncomputable def t5_132 : BankTree := .fork [w31,w61,w99,w115,w172,w199] t5_133 t5_136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_132 : t5_132.rows.all (refuses 4 t4_0)=true := by simp only [t5_132,BankTree.rows,List.all_append,ok_t5_133,ok_t5_136,Bool.true_and]
noncomputable def t5_141 : BankTree := .block [[w35,w47,w61,w82,w199,w314],[w35,w47,w61,w82,w201,w301],[w35,w47,w61,w82,w205,w301],[w35,w47,w61,w82,w250,w301],[w35,w47,w61,w99,w199,w301],[w35,w47,w61,w104,w153,w309],[w35,w47,w61,w110,w199,w301],[w35,w47,w61,w115,w199,w260],[w35,w47,w61,w115,w199,w261],[w35,w47,w61,w115,w199,w268],[w35,w47,w61,w115,w199,w276],[w35,w47,w61,w115,w199,w280],[w35,w47,w61,w115,w199,w296]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_141 : t5_141.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_142 : BankTree := .block [[w35,w47,w61,w115,w203,w264],[w35,w47,w61,w115,w205,w260],[w35,w47,w61,w115,w205,w277],[w35,w47,w61,w115,w205,w298],[w35,w47,w61,w115,w250,w260],[w35,w47,w61,w119,w199,w264],[w35,w47,w61,w130,w199,w260],[w35,w47,w61,w199,w260,w301],[w35,w47,w64,w115,w199,w264],[w35,w47,w65,w115,w199,w298],[w35,w47,w79,w82,w153,w309],[w35,w47,w82,w115,w199,w226],[w35,w47,w82,w115,w199,w227]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_142 : t5_142.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_140 : BankTree := .fork [w35,w47,w61,w115,w203,w264] t5_141 t5_142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_140 : t5_140.rows.all (refuses 4 t4_0)=true := by simp only [t5_140,BankTree.rows,List.all_append,ok_t5_141,ok_t5_142,Bool.true_and]
noncomputable def t5_144 : BankTree := .block [[w35,w47,w82,w115,w199,w233],[w35,w47,w82,w115,w199,w248],[w35,w47,w82,w115,w202,w229],[w35,w47,w82,w115,w205,w226],[w35,w47,w82,w118,w199,w229],[w35,w47,w82,w130,w199,w226],[w35,w47,w82,w199,w226,w301],[w35,w47,w86,w115,w199,w229],[w35,w47,w99,w115,w199,w226],[w35,w47,w99,w115,w205,w229],[w35,w47,w109,w115,w153,w199],[w35,w47,w110,w115,w149,w250],[w35,w47,w110,w115,w153,w207]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_144 : t5_144.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_145 : BankTree := .block [[w35,w47,w110,w115,w167,w199],[w35,w47,w110,w115,w199,w226],[w35,w47,w110,w115,w199,w240],[w35,w47,w110,w115,w199,w312],[w35,w47,w110,w115,w205,w229],[w35,w47,w110,w125,w153,w199],[w35,w47,w110,w130,w199,w229],[w35,w47,w114,w115,w199,w229],[w35,w47,w115,w199,w226,w260],[w35,w47,w115,w199,w226,w296],[w35,w47,w115,w205,w229,w264],[w35,w47,w115,w205,w229,w298],[w35,w50,w82,w115,w199,w229],[w35,w51,w61,w115,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_145 : t5_145.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_143 : BankTree := .fork [w35,w47,w110,w115,w167,w199] t5_144 t5_145
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_143 : t5_143.rows.all (refuses 4 t4_0)=true := by simp only [t5_143,BankTree.rows,List.all_append,ok_t5_144,ok_t5_145,Bool.true_and]
noncomputable def t5_139 : BankTree := .fork [w35,w47,w82,w115,w199,w233] t5_140 t5_143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_139 : t5_139.rows.all (refuses 4 t4_0)=true := by simp only [t5_139,BankTree.rows,List.all_append,ok_t5_140,ok_t5_143,Bool.true_and]
noncomputable def t5_131 : BankTree := .fork [w35,w47,w61,w82,w199,w314] t5_132 t5_139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_131 : t5_131.rows.all (refuses 4 t4_0)=true := by simp only [t5_131,BankTree.rows,List.all_append,ok_t5_132,ok_t5_139,Bool.true_and]
noncomputable def t5_149 : BankTree := .block [[w35,w52,w61,w115,w199,w277],[w35,w52,w99,w115,w199,w229],[w35,w54,w61,w99,w153,w309],[w35,w58,w61,w82,w153,w309],[w35,w61,w82,w99,w199,w301],[w35,w61,w82,w115,w190,w199],[w35,w61,w82,w115,w190,w201],[w35,w61,w82,w115,w190,w205],[w35,w61,w82,w115,w190,w250],[w35,w61,w82,w115,w191,w199],[w35,w61,w82,w115,w199,w221],[w35,w61,w82,w115,w199,w276],[w35,w61,w82,w130,w190,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_149 : t5_149.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_150 : BankTree := .block [[w35,w61,w82,w190,w199,w301],[w35,w61,w98,w115,w153,w199],[w35,w61,w99,w115,w149,w199],[w35,w61,w99,w115,w149,w205],[w35,w61,w99,w115,w149,w250],[w35,w61,w99,w115,w150,w199],[w35,w61,w99,w115,w151,w199],[w35,w61,w99,w115,w152,w199],[w35,w61,w99,w115,w153,w199],[w35,w61,w99,w115,w153,w200],[w35,w61,w99,w115,w153,w202],[w35,w61,w99,w115,w153,w203],[w35,w61,w99,w115,w153,w207]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_150 : t5_150.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_148 : BankTree := .fork [w35,w61,w82,w190,w199,w301] t5_149 t5_150
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_148 : t5_148.rows.all (refuses 4 t4_0)=true := by simp only [t5_148,BankTree.rows,List.all_append,ok_t5_149,ok_t5_150,Bool.true_and]
noncomputable def t5_152 : BankTree := .block [[w35,w61,w99,w115,w153,w211],[w35,w61,w99,w115,w153,w215],[w35,w61,w99,w115,w153,w246],[w35,w61,w99,w115,w153,w282],[w35,w61,w99,w115,w154,w199],[w35,w61,w99,w115,w155,w199],[w35,w61,w99,w115,w156,w199],[w35,w61,w99,w115,w158,w199],[w35,w61,w99,w115,w160,w199],[w35,w61,w99,w115,w163,w199],[w35,w61,w99,w115,w164,w199],[w35,w61,w99,w115,w167,w199],[w35,w61,w99,w115,w169,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_152 : t5_152.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_153 : BankTree := .block [[w35,w61,w99,w115,w172,w199],[w35,w61,w99,w115,w179,w199],[w35,w61,w99,w115,w190,w199],[w35,w61,w99,w115,w192,w205],[w35,w61,w99,w115,w193,w199],[w35,w61,w99,w115,w196,w199],[w35,w61,w99,w115,w197,w199],[w35,w61,w99,w115,w199,w225],[w35,w61,w99,w115,w199,w226],[w35,w61,w99,w115,w199,w240],[w35,w61,w99,w115,w199,w244],[w35,w61,w99,w115,w199,w258],[w35,w61,w99,w115,w199,w260],[w35,w61,w99,w115,w199,w274]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_153 : t5_153.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_151 : BankTree := .fork [w35,w61,w99,w115,w172,w199] t5_152 t5_153
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_151 : t5_151.rows.all (refuses 4 t4_0)=true := by simp only [t5_151,BankTree.rows,List.all_append,ok_t5_152,ok_t5_153,Bool.true_and]
noncomputable def t5_147 : BankTree := .fork [w35,w61,w99,w115,w153,w211] t5_148 t5_151
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_147 : t5_147.rows.all (refuses 4 t4_0)=true := by simp only [t5_147,BankTree.rows,List.all_append,ok_t5_148,ok_t5_151,Bool.true_and]
noncomputable def t5_156 : BankTree := .block [[w35,w61,w99,w115,w199,w276],[w35,w61,w99,w115,w199,w277],[w35,w61,w99,w115,w199,w278],[w35,w61,w99,w115,w199,w298],[w35,w61,w99,w115,w199,w300],[w35,w61,w99,w115,w199,w301],[w35,w61,w99,w115,w199,w306],[w35,w61,w99,w115,w199,w312],[w35,w61,w99,w115,w199,w316],[w35,w61,w99,w115,w199,w325],[w35,w61,w99,w115,w199,w327],[w35,w61,w99,w115,w205,w229],[w35,w61,w99,w115,w205,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_156 : t5_156.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_157 : BankTree := .block [[w35,w61,w99,w115,w205,w277],[w35,w61,w99,w115,w205,w303],[w35,w61,w99,w116,w153,w199],[w35,w61,w99,w117,w153,w199],[w35,w61,w99,w118,w153,w199],[w35,w61,w99,w119,w153,w199],[w35,w61,w99,w122,w199,w303],[w35,w61,w99,w123,w153,w199],[w35,w61,w99,w125,w153,w199],[w35,w61,w99,w127,w153,w199],[w35,w61,w99,w130,w149,w199],[w35,w61,w99,w130,w175,w199],[w35,w61,w99,w130,w192,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_157 : t5_157.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_155 : BankTree := .fork [w35,w61,w99,w115,w205,w277] t5_156 t5_157
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_155 : t5_155.rows.all (refuses 4 t4_0)=true := by simp only [t5_155,BankTree.rows,List.all_append,ok_t5_156,ok_t5_157,Bool.true_and]
noncomputable def t5_159 : BankTree := .block [[w35,w61,w99,w130,w199,w229],[w35,w61,w99,w130,w199,w264],[w35,w61,w99,w130,w199,w277],[w35,w61,w99,w130,w199,w303],[w35,w61,w99,w130,w199,w316],[w35,w61,w99,w132,w153,w199],[w35,w61,w99,w138,w199,w303],[w35,w61,w99,w145,w199,w303],[w35,w61,w99,w149,w199,w301],[w35,w61,w99,w153,w199,w301],[w35,w61,w99,w199,w301],[w35,w61,w99,w199,w303,w309],[w35,w61,w101,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_159 : t5_159.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_160 : BankTree := .block [[w35,w61,w102,w115,w199,w277],[w35,w61,w105,w115,w153,w199],[w35,w61,w110,w115,w190,w199],[w35,w61,w113,w115,w153,w199],[w35,w61,w115,w147,w199,w277],[w35,w61,w115,w149,w199,w276],[w35,w61,w115,w153,w199,w276],[w35,w61,w115,w190,w199,w260],[w35,w61,w115,w190,w199,w276],[w35,w61,w115,w199,w260,w276],[w35,w61,w115,w199,w276],[w35,w61,w115,w199,w277,w291],[w35,w64,w99,w115,w153,w199],[w35,w65,w99,w115,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_160 : t5_160.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_158 : BankTree := .fork [w35,w61,w102,w115,w199,w277] t5_159 t5_160
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_158 : t5_158.rows.all (refuses 4 t4_0)=true := by simp only [t5_158,BankTree.rows,List.all_append,ok_t5_159,ok_t5_160,Bool.true_and]
noncomputable def t5_154 : BankTree := .fork [w35,w61,w99,w130,w199,w229] t5_155 t5_158
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_154 : t5_154.rows.all (refuses 4 t4_0)=true := by simp only [t5_154,BankTree.rows,List.all_append,ok_t5_155,ok_t5_158,Bool.true_and]
noncomputable def t5_146 : BankTree := .fork [w35,w61,w99,w115,w199,w276] t5_147 t5_154
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_146 : t5_146.rows.all (refuses 4 t4_0)=true := by simp only [t5_146,BankTree.rows,List.all_append,ok_t5_147,ok_t5_154,Bool.true_and]
noncomputable def t5_130 : BankTree := .fork [w35,w52,w61,w115,w199,w277] t5_131 t5_146
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_130 : t5_130.rows.all (refuses 4 t4_0)=true := by simp only [t5_130,BankTree.rows,List.all_append,ok_t5_131,ok_t5_146,Bool.true_and]
noncomputable def t5_165 : BankTree := .block [[w35,w66,w99,w115,w153,w199],[w35,w70,w99,w115,w153,w199],[w35,w73,w99,w115,w153,w199],[w35,w77,w82,w115,w153,w207],[w35,w77,w82,w125,w153,w199],[w35,w77,w99,w115,w199,w229],[w35,w79,w99,w115,w153,w199],[w35,w82,w99,w115,w199,w226],[w35,w82,w115,w190,w199,w226],[w35,w99,w108,w115,w153,w199],[w35,w99,w115,w126,w199,w229],[w35,w99,w115,w149,w199,w226],[w35,w99,w115,w153,w199,w226]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_165 : t5_165.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_166 : BankTree := .block [[w35,w99,w115,w199,w226],[w35,w99,w115,w199,w229,w250],[w36,w47,w61,w115,w205,w264],[w36,w47,w82,w115,w205,w229],[w36,w61,w99,w115,w153,w205],[w37,w47,w61,w115,w205,w264],[w37,w47,w82,w115,w205,w229],[w37,w61,w99,w115,w153,w205],[w38,w61,w99,w115,w153,w205],[w39,w61,w99,w115,w153,w205],[w40,w47,w61,w115,w199,w264],[w40,w47,w82,w115,w199,w229],[w40,w61,w99,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_166 : t5_166.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_164 : BankTree := .fork [w35,w99,w115,w199,w226] t5_165 t5_166
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_164 : t5_164.rows.all (refuses 4 t4_0)=true := by simp only [t5_164,BankTree.rows,List.all_append,ok_t5_165,ok_t5_166,Bool.true_and]
noncomputable def t5_168 : BankTree := .block [[w41,w61,w99,w115,w153,w199],[w42,w47,w61,w115,w205,w264],[w42,w47,w82,w115,w205,w229],[w42,w47,w110,w115,w153,w205],[w42,w61,w82,w115,w192,w205],[w42,w61,w99,w115,w153,w205],[w42,w77,w82,w115,w153,w205],[w43,w47,w61,w115,w205,w264],[w43,w47,w82,w115,w205,w229],[w43,w47,w110,w115,w153,w205],[w43,w61,w99,w115,w153,w205],[w43,w77,w82,w115,w153,w205],[w44,w47,w61,w115,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_168 : t5_168.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_169 : BankTree := .block [[w44,w47,w82,w115,w199,w229],[w44,w47,w110,w115,w153,w199],[w44,w61,w82,w115,w192,w199],[w44,w61,w99,w115,w153,w199],[w44,w77,w82,w115,w153,w199],[w45,w47,w110,w115,w153,w199],[w45,w61,w99,w115,w153,w199],[w45,w77,w82,w115,w153,w199],[w46,w61,w82,w115,w153,w205],[w47,w56,w61,w115,w205,w264],[w47,w56,w61,w122,w199,w264],[w47,w56,w82,w115,w205,w229],[w47,w56,w82,w122,w199,w229],[w47,w60,w82,w126,w175,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_169 : t5_169.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_167 : BankTree := .fork [w44,w47,w82,w115,w199,w229] t5_168 t5_169
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_167 : t5_167.rows.all (refuses 4 t4_0)=true := by simp only [t5_167,BankTree.rows,List.all_append,ok_t5_168,ok_t5_169,Bool.true_and]
noncomputable def t5_163 : BankTree := .fork [w41,w61,w99,w115,w153,w199] t5_164 t5_167
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_163 : t5_163.rows.all (refuses 4 t4_0)=true := by simp only [t5_163,BankTree.rows,List.all_append,ok_t5_164,ok_t5_167,Bool.true_and]
noncomputable def t5_172 : BankTree := .block [[w47,w60,w82,w130,w199,w229],[w47,w61,w68,w115,w205,w264],[w47,w61,w70,w115,w205,w264],[w47,w61,w72,w82,w205,w301],[w47,w61,w72,w115,w205,w260],[w47,w61,w72,w115,w205,w277],[w47,w61,w72,w115,w205,w298],[w47,w61,w74,w115,w205,w264],[w47,w61,w81,w122,w199,w316],[w47,w61,w81,w138,w199,w303],[w47,w61,w81,w138,w199,w316],[w47,w61,w82,w115,w149,w217],[w47,w61,w82,w115,w153,w217]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_172 : t5_172.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_173 : BankTree := .block [[w47,w61,w82,w115,w153,w223],[w47,w61,w82,w115,w168,w205],[w47,w61,w82,w115,w172,w205],[w47,w61,w82,w115,w172,w217],[w47,w61,w82,w115,w174,w205],[w47,w61,w82,w115,w175,w204],[w47,w61,w82,w115,w183,w205],[w47,w61,w82,w115,w185,w205],[w47,w61,w82,w115,w188,w205],[w47,w61,w82,w115,w192,w217],[w47,w61,w82,w115,w196,w218],[w47,w61,w82,w115,w205,w239],[w47,w61,w82,w115,w205,w315]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_173 : t5_173.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_171 : BankTree := .fork [w47,w61,w82,w115,w153,w223] t5_172 t5_173
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_171 : t5_171.rows.all (refuses 4 t4_0)=true := by simp only [t5_171,BankTree.rows,List.all_append,ok_t5_172,ok_t5_173,Bool.true_and]
noncomputable def t5_175 : BankTree := .block [[w47,w61,w82,w115,w217,w229],[w47,w61,w82,w115,w217,w264],[w47,w61,w82,w115,w217,w303],[w47,w61,w82,w121,w175,w199],[w47,w61,w82,w122,w196,w213],[w47,w61,w82,w122,w199,w209],[w47,w61,w82,w122,w199,w210],[w47,w61,w82,w122,w199,w314],[w47,w61,w82,w122,w199,w315],[w47,w61,w82,w122,w199,w316],[w47,w61,w82,w122,w199,w324],[w47,w61,w82,w122,w211,w303],[w47,w61,w82,w127,w149,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_175 : t5_175.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_176 : BankTree := .block [[w47,w61,w82,w127,w153,w205],[w47,w61,w82,w127,w153,w217],[w47,w61,w82,w127,w172,w205],[w47,w61,w82,w127,w192,w205],[w47,w61,w82,w127,w205,w229],[w47,w61,w82,w127,w205,w264],[w47,w61,w82,w127,w205,w303],[w47,w61,w82,w127,w205,w315],[w47,w61,w82,w129,w153,w205],[w47,w61,w82,w129,w192,w205],[w47,w61,w82,w130,w153,w204],[w47,w61,w82,w130,w196,w205],[w47,w61,w82,w130,w197,w205],[w47,w61,w82,w130,w205,w301]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_176 : t5_176.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_174 : BankTree := .fork [w47,w61,w82,w127,w153,w205] t5_175 t5_176
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_174 : t5_174.rows.all (refuses 4 t4_0)=true := by simp only [t5_174,BankTree.rows,List.all_append,ok_t5_175,ok_t5_176,Bool.true_and]
noncomputable def t5_170 : BankTree := .fork [w47,w61,w82,w115,w217,w229] t5_171 t5_174
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_170 : t5_170.rows.all (refuses 4 t4_0)=true := by simp only [t5_170,BankTree.rows,List.all_append,ok_t5_171,ok_t5_174,Bool.true_and]
noncomputable def t5_162 : BankTree := .fork [w47,w60,w82,w130,w199,w229] t5_163 t5_170
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_162 : t5_162.rows.all (refuses 4 t4_0)=true := by simp only [t5_162,BankTree.rows,List.all_append,ok_t5_163,ok_t5_170,Bool.true_and]
noncomputable def t5_180 : BankTree := .block [[w47,w61,w82,w130,w205,w306],[w47,w61,w82,w130,w205,w312],[w47,w61,w82,w130,w205,w325],[w47,w61,w82,w136,w199,w303],[w47,w61,w82,w136,w199,w315],[w47,w61,w82,w137,w153,w199],[w47,w61,w82,w138,w196,w199],[w47,w61,w82,w138,w197,w199],[w47,w61,w82,w138,w199,w301],[w47,w61,w82,w138,w199,w303],[w47,w61,w82,w138,w199,w306],[w47,w61,w82,w138,w199,w312],[w47,w61,w82,w138,w199,w314]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_180 : t5_180.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_181 : BankTree := .block [[w47,w61,w82,w138,w199,w316],[w47,w61,w82,w138,w199,w317],[w47,w61,w82,w138,w199,w324],[w47,w61,w82,w138,w199,w325],[w47,w61,w82,w138,w199,w326],[w47,w61,w82,w138,w205,w303],[w47,w61,w82,w139,w153,w205],[w47,w61,w82,w142,w153,w205],[w47,w61,w82,w161,w199,w314],[w47,w61,w82,w169,w205,w301],[w47,w61,w82,w175,w205,w301],[w47,w61,w82,w181,w199,w301],[w47,w61,w82,w181,w199,w314]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_181 : t5_181.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_179 : BankTree := .fork [w47,w61,w82,w138,w199,w316] t5_180 t5_181
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_179 : t5_179.rows.all (refuses 4 t4_0)=true := by simp only [t5_179,BankTree.rows,List.all_append,ok_t5_180,ok_t5_181,Bool.true_and]
noncomputable def t5_183 : BankTree := .block [[w47,w61,w82,w199,w205,w314],[w47,w61,w82,w199,w218,w301],[w47,w61,w82,w199,w218,w302],[w47,w61,w82,w199,w301,w318],[w47,w61,w82,w199,w303,w323],[w47,w61,w82,w199,w307,w314],[w47,w61,w82,w199,w311,w316],[w47,w61,w82,w199,w314,w318],[w47,w61,w82,w199,w316,w323],[w47,w61,w82,w205,w213,w301],[w47,w61,w82,w205,w213,w302],[w47,w61,w82,w205,w218,w301],[w47,w61,w82,w205,w218,w302]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_183 : t5_183.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_184 : BankTree := .block [[w47,w61,w82,w205,w301,w314],[w47,w61,w82,w205,w303,w321],[w47,w61,w82,w205,w303,w323],[w47,w61,w82,w205,w309,w316],[w47,w61,w85,w120,w175,w199],[w47,w61,w85,w130,w199,w264],[w47,w61,w87,w119,w175,w199],[w47,w61,w91,w115,w205,w264],[w47,w61,w92,w115,w153,w217],[w47,w61,w92,w115,w172,w205],[w47,w61,w92,w127,w153,w205],[w47,w61,w99,w115,w153,w217],[w47,w61,w99,w115,w172,w205],[w47,w61,w99,w122,w199,w316]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_184 : t5_184.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_182 : BankTree := .fork [w47,w61,w82,w205,w301,w314] t5_183 t5_184
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_182 : t5_182.rows.all (refuses 4 t4_0)=true := by simp only [t5_182,BankTree.rows,List.all_append,ok_t5_183,ok_t5_184,Bool.true_and]
noncomputable def t5_178 : BankTree := .fork [w47,w61,w82,w199,w205,w314] t5_179 t5_182
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_178 : t5_178.rows.all (refuses 4 t4_0)=true := by simp only [t5_178,BankTree.rows,List.all_append,ok_t5_179,ok_t5_182,Bool.true_and]
noncomputable def t5_187 : BankTree := .block [[w47,w61,w99,w127,w153,w205],[w47,w61,w99,w130,w205,w303],[w47,w61,w99,w138,w199,w303],[w47,w61,w99,w138,w199,w316],[w47,w61,w104,w122,w175,w199],[w47,w61,w104,w130,w153,w205],[w47,w61,w104,w138,w153,w199],[w47,w61,w107,w115,w175,w199],[w47,w61,w107,w130,w153,w199],[w47,w61,w110,w115,w153,w217],[w47,w61,w110,w115,w172,w205],[w47,w61,w110,w115,w175,w204],[w47,w61,w110,w121,w175,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_187 : t5_187.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_188 : BankTree := .block [[w47,w61,w110,w122,w199,w316],[w47,w61,w110,w127,w153,w205],[w47,w61,w110,w130,w153,w204],[w47,w61,w110,w130,w205,w303],[w47,w61,w110,w137,w153,w199],[w47,w61,w110,w138,w199,w303],[w47,w61,w110,w138,w199,w316],[w47,w61,w115,w122,w211,w264],[w47,w61,w115,w127,w205,w264],[w47,w61,w115,w130,w205,w260],[w47,w61,w115,w130,w205,w277],[w47,w61,w115,w130,w205,w298],[w47,w61,w115,w136,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_188 : t5_188.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_186 : BankTree := .fork [w47,w61,w110,w122,w199,w316] t5_187 t5_188
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_186 : t5_186.rows.all (refuses 4 t4_0)=true := by simp only [t5_186,BankTree.rows,List.all_append,ok_t5_187,ok_t5_188,Bool.true_and]
noncomputable def t5_190 : BankTree := .block [[w47,w61,w115,w138,w199,w260],[w47,w61,w115,w138,w205,w264],[w47,w61,w115,w144,w205,w264],[w47,w61,w115,w153,w217,w264],[w47,w61,w115,w169,w205,w260],[w47,w61,w115,w169,w205,w264],[w47,w61,w115,w172,w205,w264],[w47,w61,w115,w172,w205,w273],[w47,w61,w115,w175,w205,w260],[w47,w61,w115,w175,w205,w277],[w47,w61,w115,w175,w205,w298],[w47,w61,w115,w178,w205,w264],[w47,w61,w115,w181,w199,w260]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_190 : t5_190.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_191 : BankTree := .block [[w47,w61,w115,w182,w205,w264],[w47,w61,w115,w199,w217,w264],[w47,w61,w115,w199,w218,w260],[w47,w61,w115,w205,w211,w264],[w47,w61,w115,w205,w213,w260],[w47,w61,w115,w205,w213,w262],[w47,w61,w115,w205,w213,w277],[w47,w61,w115,w205,w213,w298],[w47,w61,w115,w205,w214,w264],[w47,w61,w115,w205,w217,w264],[w47,w61,w115,w205,w218,w260],[w47,w61,w115,w205,w218,w262],[w47,w61,w115,w205,w218,w264],[w47,w61,w115,w205,w218,w277]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_191 : t5_191.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_189 : BankTree := .fork [w47,w61,w115,w182,w205,w264] t5_190 t5_191
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_189 : t5_189.rows.all (refuses 4 t4_0)=true := by simp only [t5_189,BankTree.rows,List.all_append,ok_t5_190,ok_t5_191,Bool.true_and]
noncomputable def t5_185 : BankTree := .fork [w47,w61,w115,w138,w199,w260] t5_186 t5_189
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_185 : t5_185.rows.all (refuses 4 t4_0)=true := by simp only [t5_185,BankTree.rows,List.all_append,ok_t5_186,ok_t5_189,Bool.true_and]
noncomputable def t5_177 : BankTree := .fork [w47,w61,w99,w127,w153,w205] t5_178 t5_185
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_177 : t5_177.rows.all (refuses 4 t4_0)=true := by simp only [t5_177,BankTree.rows,List.all_append,ok_t5_178,ok_t5_185,Bool.true_and]
noncomputable def t5_161 : BankTree := .fork [w47,w61,w82,w130,w205,w306] t5_162 t5_177
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_161 : t5_161.rows.all (refuses 4 t4_0)=true := by simp only [t5_161,BankTree.rows,List.all_append,ok_t5_162,ok_t5_177,Bool.true_and]
noncomputable def t5_129 : BankTree := .fork [w35,w66,w99,w115,w153,w199] t5_130 t5_161
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_129 : t5_129.rows.all (refuses 4 t4_0)=true := by simp only [t5_129,BankTree.rows,List.all_append,ok_t5_130,ok_t5_161,Bool.true_and]
noncomputable def t5_197 : BankTree := .block [[w47,w61,w115,w205,w218,w298],[w47,w61,w115,w205,w219,w264],[w47,w61,w115,w205,w240,w264],[w47,w61,w115,w205,w240,w298],[w47,w61,w115,w205,w254,w264],[w47,w61,w115,w205,w256,w264],[w47,w61,w115,w205,w264,w316],[w47,w61,w115,w205,w264,w321],[w47,w61,w115,w205,w264,w323],[w47,w61,w115,w211,w217,w264],[w47,w61,w115,w217,w264],[w47,w61,w115,w218,w224,w264],[w47,w61,w115,w218,w252,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_197 : t5_197.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_198 : BankTree := .block [[w47,w61,w115,w218,w264,w283],[w47,w61,w115,w218,w264,w286],[w47,w61,w120,w130,w205,w264],[w47,w61,w120,w138,w199,w264],[w47,w61,w122,w127,w199,w264],[w47,w61,w122,w130,w199,w260],[w47,w61,w122,w130,w199,w263],[w47,w61,w122,w130,w199,w277],[w47,w61,w122,w130,w199,w298],[w47,w61,w122,w144,w199,w264],[w47,w61,w122,w199,w264,w316],[w47,w61,w126,w130,w205,w264],[w47,w61,w127,w136,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_198 : t5_198.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_196 : BankTree := .fork [w47,w61,w115,w218,w264,w283] t5_197 t5_198
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_196 : t5_196.rows.all (refuses 4 t4_0)=true := by simp only [t5_196,BankTree.rows,List.all_append,ok_t5_197,ok_t5_198,Bool.true_and]
noncomputable def t5_200 : BankTree := .block [[w47,w61,w127,w153,w205,w264],[w47,w61,w127,w199,w205,w264],[w47,w61,w127,w205,w264],[w47,w61,w130,w138,w199,w260],[w47,w61,w130,w145,w205,w264],[w47,w61,w130,w161,w199,w260],[w47,w61,w130,w199,w205,w260],[w47,w61,w130,w199,w264,w311],[w47,w61,w130,w205,w264,w283],[w47,w61,w130,w205,w264,w309],[w47,w64,w87,w115,w175,w199],[w47,w65,w82,w118,w175,w199],[w47,w65,w86,w115,w175,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_200 : t5_200.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_201 : BankTree := .block [[w47,w68,w82,w115,w205,w229],[w47,w70,w82,w115,w149,w205],[w47,w70,w82,w115,w153,w205],[w47,w70,w82,w115,w153,w217],[w47,w70,w82,w115,w172,w205],[w47,w70,w82,w115,w192,w205],[w47,w70,w82,w115,w205,w229],[w47,w70,w82,w115,w205,w239],[w47,w70,w82,w115,w205,w264],[w47,w70,w82,w115,w205,w303],[w47,w70,w82,w122,w199,w303],[w47,w70,w82,w127,w153,w205],[w47,w70,w92,w115,w153,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_201 : t5_201.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_199 : BankTree := .fork [w47,w68,w82,w115,w205,w229] t5_200 t5_201
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_199 : t5_199.rows.all (refuses 4 t4_0)=true := by simp only [t5_199,BankTree.rows,List.all_append,ok_t5_200,ok_t5_201,Bool.true_and]
noncomputable def t5_195 : BankTree := .fork [w47,w61,w127,w153,w205,w264] t5_196 t5_199
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_195 : t5_195.rows.all (refuses 4 t4_0)=true := by simp only [t5_195,BankTree.rows,List.all_append,ok_t5_196,ok_t5_199,Bool.true_and]
noncomputable def t5_204 : BankTree := .block [[w47,w70,w99,w115,w153,w205],[w47,w70,w110,w115,w153,w205],[w47,w70,w112,w115,w153,w205],[w47,w70,w115,w122,w199,w264],[w47,w70,w115,w153,w205,w264],[w47,w70,w115,w199,w205,w264],[w47,w70,w115,w205,w264],[w47,w71,w82,w115,w153,w205],[w47,w71,w82,w115,w192,w205],[w47,w72,w77,w115,w205,w264],[w47,w72,w82,w115,w205,w226],[w47,w72,w82,w115,w205,w244],[w47,w72,w82,w115,w205,w298]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_204 : t5_204.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_205 : BankTree := .block [[w47,w72,w99,w115,w205,w229],[w47,w72,w107,w115,w153,w199],[w47,w72,w110,w115,w149,w205],[w47,w72,w110,w115,w153,w204],[w47,w72,w110,w115,w192,w205],[w47,w72,w110,w115,w205,w229],[w47,w72,w110,w115,w205,w264],[w47,w72,w110,w115,w205,w298],[w47,w72,w110,w115,w205,w303],[w47,w72,w110,w121,w153,w199],[w47,w72,w110,w122,w199,w303],[w47,w72,w114,w115,w153,w205],[w47,w72,w115,w122,w199,w298]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_205 : t5_205.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_203 : BankTree := .fork [w47,w72,w99,w115,w205,w229] t5_204 t5_205
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_203 : t5_203.rows.all (refuses 4 t4_0)=true := by simp only [t5_203,BankTree.rows,List.all_append,ok_t5_204,ok_t5_205,Bool.true_and]
noncomputable def t5_207 : BankTree := .block [[w47,w72,w115,w153,w205,w298],[w47,w72,w115,w199,w205,w298],[w47,w72,w115,w205,w229,w264],[w47,w72,w115,w205,w229,w298],[w47,w72,w115,w205,w250,w264],[w47,w72,w115,w205,w264,w298],[w47,w72,w115,w205,w298],[w47,w74,w82,w115,w205,w229],[w47,w74,w110,w115,w153,w205],[w47,w76,w82,w115,w153,w205],[w47,w79,w82,w122,w175,w199],[w47,w79,w82,w130,w153,w205],[w47,w79,w82,w138,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_207 : t5_207.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_208 : BankTree := .block [[w47,w81,w122,w130,w199,w229],[w47,w82,w91,w115,w205,w229],[w47,w82,w115,w122,w199,w239],[w47,w82,w115,w122,w211,w229],[w47,w82,w115,w127,w205,w229],[w47,w82,w115,w130,w205,w226],[w47,w82,w115,w136,w199,w229],[w47,w82,w115,w138,w199,w226],[w47,w82,w115,w138,w205,w229],[w47,w82,w115,w144,w205,w229],[w47,w82,w115,w153,w205,w239],[w47,w82,w115,w153,w217,w229],[w47,w82,w115,w169,w205,w226],[w47,w82,w115,w169,w205,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_208 : t5_208.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_206 : BankTree := .fork [w47,w81,w122,w130,w199,w229] t5_207 t5_208
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_206 : t5_206.rows.all (refuses 4 t4_0)=true := by simp only [t5_206,BankTree.rows,List.all_append,ok_t5_207,ok_t5_208,Bool.true_and]
noncomputable def t5_202 : BankTree := .fork [w47,w72,w115,w153,w205,w298] t5_203 t5_206
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_202 : t5_202.rows.all (refuses 4 t4_0)=true := by simp only [t5_202,BankTree.rows,List.all_append,ok_t5_203,ok_t5_206,Bool.true_and]
noncomputable def t5_194 : BankTree := .fork [w47,w70,w99,w115,w153,w205] t5_195 t5_202
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_194 : t5_194.rows.all (refuses 4 t4_0)=true := by simp only [t5_194,BankTree.rows,List.all_append,ok_t5_195,ok_t5_202,Bool.true_and]
noncomputable def t5_212 : BankTree := .block [[w47,w82,w115,w172,w205,w229],[w47,w82,w115,w172,w205,w239],[w47,w82,w115,w175,w205,w226],[w47,w82,w115,w176,w205,w229],[w47,w82,w115,w181,w199,w226],[w47,w82,w115,w182,w205,w229],[w47,w82,w115,w199,w205,w239],[w47,w82,w115,w199,w217,w229],[w47,w82,w115,w199,w218,w226],[w47,w82,w115,w205,w211,w229],[w47,w82,w115,w205,w213,w226],[w47,w82,w115,w205,w213,w228],[w47,w82,w115,w205,w214,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_212 : t5_212.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_213 : BankTree := .block [[w47,w82,w115,w205,w217,w229],[w47,w82,w115,w205,w218,w226],[w47,w82,w115,w205,w218,w228],[w47,w82,w115,w205,w218,w229],[w47,w82,w115,w205,w219,w229],[w47,w82,w115,w205,w226,w238],[w47,w82,w115,w205,w229,w239],[w47,w82,w115,w205,w229,w240],[w47,w82,w115,w205,w229,w241],[w47,w82,w115,w205,w229,w254],[w47,w82,w115,w205,w229,w255],[w47,w82,w115,w205,w229,w256],[w47,w82,w115,w205,w229,w257]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_213 : t5_213.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_211 : BankTree := .fork [w47,w82,w115,w205,w217,w229] t5_212 t5_213
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_211 : t5_211.rows.all (refuses 4 t4_0)=true := by simp only [t5_211,BankTree.rows,List.all_append,ok_t5_212,ok_t5_213,Bool.true_and]
noncomputable def t5_215 : BankTree := .block [[w47,w82,w115,w205,w229,w316],[w47,w82,w115,w205,w229,w321],[w47,w82,w115,w205,w229,w323],[w47,w82,w115,w205,w229,w324],[w47,w82,w115,w205,w239],[w47,w82,w115,w205,w240,w244],[w47,w82,w115,w205,w240,w250],[w47,w82,w115,w205,w240,w251],[w47,w82,w115,w205,w240,w298],[w47,w82,w115,w211,w217,w229],[w47,w82,w115,w217,w229],[w47,w82,w115,w218,w224,w229],[w47,w82,w115,w218,w229,w250]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_215 : t5_215.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_216 : BankTree := .block [[w47,w82,w115,w218,w229,w252],[w47,w82,w115,w218,w229,w286],[w47,w82,w120,w130,w205,w229],[w47,w82,w122,w127,w199,w229],[w47,w82,w122,w130,w199,w226],[w47,w82,w122,w144,w199,w229],[w47,w82,w122,w199,w229,w316],[w47,w82,w122,w199,w229,w324],[w47,w82,w126,w130,w205,w229],[w47,w82,w126,w138,w199,w229],[w47,w82,w127,w136,w199,w229],[w47,w82,w127,w153,w205,w229],[w47,w82,w127,w199,w205,w229],[w47,w82,w127,w205,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_216 : t5_216.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_214 : BankTree := .fork [w47,w82,w115,w218,w229,w252] t5_215 t5_216
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_214 : t5_214.rows.all (refuses 4 t4_0)=true := by simp only [t5_214,BankTree.rows,List.all_append,ok_t5_215,ok_t5_216,Bool.true_and]
noncomputable def t5_210 : BankTree := .fork [w47,w82,w115,w205,w229,w316] t5_211 t5_214
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_210 : t5_210.rows.all (refuses 4 t4_0)=true := by simp only [t5_210,BankTree.rows,List.all_append,ok_t5_211,ok_t5_214,Bool.true_and]
noncomputable def t5_219 : BankTree := .block [[w47,w82,w130,w138,w199,w226],[w47,w82,w130,w145,w205,w229],[w47,w82,w130,w161,w199,w226],[w47,w82,w130,w199,w205,w226],[w47,w82,w130,w199,w229,w311],[w47,w82,w130,w205,w229,w250],[w47,w82,w130,w205,w229,w309],[w47,w99,w115,w130,w205,w229],[w47,w99,w115,w175,w205,w229],[w47,w99,w115,w205,w213,w229],[w47,w99,w115,w205,w218,w229],[w47,w99,w115,w205,w229,w240],[w47,w99,w122,w130,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_219 : t5_219.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_220 : BankTree := .block [[w47,w109,w115,w122,w175,w199],[w47,w109,w115,w138,w153,w199],[w47,w109,w122,w130,w153,w199],[w47,w109,w130,w138,w153,w199],[w47,w110,w115,w122,w199,w240],[w47,w110,w115,w130,w205,w229],[w47,w110,w115,w138,w199,w229],[w47,w110,w115,w144,w153,w205],[w47,w110,w115,w153,w205,w240],[w47,w110,w115,w153,w205,w254],[w47,w110,w115,w153,w205,w256],[w47,w110,w115,w153,w218,w250],[w47,w110,w115,w153,w218,w252]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_220 : t5_220.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_218 : BankTree := .fork [w47,w109,w115,w122,w175,w199] t5_219 t5_220
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_218 : t5_218.rows.all (refuses 4 t4_0)=true := by simp only [t5_218,BankTree.rows,List.all_append,ok_t5_219,ok_t5_220,Bool.true_and]
noncomputable def t5_222 : BankTree := .block [[w47,w110,w115,w175,w205,w229],[w47,w110,w115,w175,w205,w250],[w47,w110,w115,w199,w205,w240],[w47,w110,w115,w199,w218,w229],[w47,w110,w115,w205,w213,w229],[w47,w110,w115,w205,w218,w229],[w47,w110,w115,w205,w229,w240],[w47,w110,w122,w126,w175,w199],[w47,w110,w122,w130,w199,w229],[w47,w110,w122,w144,w153,w199],[w47,w110,w126,w130,w153,w205],[w47,w110,w126,w138,w153,w199],[w47,w110,w130,w138,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_222 : t5_222.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_223 : BankTree := .block [[w47,w110,w130,w153,w205,w250],[w47,w110,w130,w199,w205,w229],[w47,w110,w138,w144,w153,w199],[w47,w115,w122,w199,w240,w298],[w47,w115,w130,w205,w229,w264],[w47,w115,w130,w205,w229,w298],[w47,w115,w153,w205,w240,w298],[w47,w115,w175,w205,w229,w264],[w47,w115,w175,w205,w229,w298],[w47,w115,w199,w205,w240,w298],[w47,w115,w205,w213,w229,w264],[w47,w115,w205,w213,w229,w298],[w47,w115,w205,w218,w229,w264],[w47,w115,w205,w218,w229,w298]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_223 : t5_223.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_221 : BankTree := .fork [w47,w110,w130,w153,w205,w250] t5_222 t5_223
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_221 : t5_221.rows.all (refuses 4 t4_0)=true := by simp only [t5_221,BankTree.rows,List.all_append,ok_t5_222,ok_t5_223,Bool.true_and]
noncomputable def t5_217 : BankTree := .fork [w47,w110,w115,w175,w205,w229] t5_218 t5_221
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_217 : t5_217.rows.all (refuses 4 t4_0)=true := by simp only [t5_217,BankTree.rows,List.all_append,ok_t5_218,ok_t5_221,Bool.true_and]
noncomputable def t5_209 : BankTree := .fork [w47,w82,w130,w138,w199,w226] t5_210 t5_217
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_209 : t5_209.rows.all (refuses 4 t4_0)=true := by simp only [t5_209,BankTree.rows,List.all_append,ok_t5_210,ok_t5_217,Bool.true_and]
noncomputable def t5_193 : BankTree := .fork [w47,w82,w115,w172,w205,w229] t5_194 t5_209
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_193 : t5_193.rows.all (refuses 4 t4_0)=true := by simp only [t5_193,BankTree.rows,List.all_append,ok_t5_194,ok_t5_209,Bool.true_and]
noncomputable def t5_228 : BankTree := .block [[w47,w115,w205,w229,w240,w264],[w47,w115,w205,w229,w240,w298],[w47,w115,w205,w240,w298],[w47,w122,w130,w199,w229,w264],[w47,w122,w130,w199,w229,w298],[w50,w65,w82,w115,w175,w199],[w54,w61,w99,w130,w153,w205],[w54,w61,w99,w138,w153,w199],[w55,w61,w99,w130,w153,w199],[w56,w61,w99,w115,w153,w205],[w56,w61,w99,w122,w153,w199],[w57,w61,w99,w115,w153,w199],[w58,w61,w82,w122,w175,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_228 : t5_228.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_229 : BankTree := .block [[w58,w61,w82,w130,w153,w205],[w58,w61,w82,w138,w153,w199],[w60,w61,w99,w130,w153,w199],[w61,w68,w99,w115,w153,w205],[w61,w69,w99,w115,w153,w199],[w61,w70,w99,w115,w153,w205],[w61,w72,w82,w115,w190,w205],[w61,w72,w99,w115,w149,w205],[w61,w72,w99,w115,w192,w205],[w61,w72,w99,w115,w205,w229],[w61,w72,w99,w115,w205,w264],[w61,w72,w99,w115,w205,w277],[w61,w72,w99,w115,w205,w303]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_229 : t5_229.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_227 : BankTree := .fork [w58,w61,w82,w130,w153,w205] t5_228 t5_229
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_227 : t5_227.rows.all (refuses 4 t4_0)=true := by simp only [t5_227,BankTree.rows,List.all_append,ok_t5_228,ok_t5_229,Bool.true_and]
noncomputable def t5_231 : BankTree := .block [[w61,w72,w99,w122,w199,w303],[w61,w74,w99,w115,w153,w205],[w61,w82,w99,w115,w153,w217],[w61,w82,w99,w127,w153,w205],[w61,w82,w99,w130,w205,w303],[w61,w82,w99,w138,w199,w303],[w61,w82,w99,w138,w199,w316],[w61,w82,w115,w130,w190,w205],[w61,w82,w115,w138,w190,w199],[w61,w82,w115,w145,w153,w217],[w61,w82,w115,w145,w172,w205],[w61,w82,w115,w169,w190,w205],[w61,w82,w115,w175,w190,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_231 : t5_231.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_232 : BankTree := .block [[w61,w82,w115,w181,w190,w199],[w61,w82,w115,w190,w199,w218],[w61,w82,w115,w190,w205,w213],[w61,w82,w115,w190,w205,w218],[w61,w82,w115,w192,w218,w222],[w61,w82,w115,w192,w218,w224],[w61,w82,w122,w130,w190,w199],[w61,w82,w122,w145,w153,w211],[w61,w82,w122,w145,w172,w199],[w61,w82,w130,w138,w190,w199],[w61,w82,w130,w145,w192,w205],[w61,w82,w130,w161,w190,w199],[w61,w82,w130,w190,w199,w205],[w61,w82,w130,w192,w205,w222]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_232 : t5_232.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_230 : BankTree := .fork [w61,w82,w115,w181,w190,w199] t5_231 t5_232
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_230 : t5_230.rows.all (refuses 4 t4_0)=true := by simp only [t5_230,BankTree.rows,List.all_append,ok_t5_231,ok_t5_232,Bool.true_and]
noncomputable def t5_226 : BankTree := .fork [w61,w72,w99,w122,w199,w303] t5_227 t5_230
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_226 : t5_226.rows.all (refuses 4 t4_0)=true := by simp only [t5_226,BankTree.rows,List.all_append,ok_t5_227,ok_t5_230,Bool.true_and]
noncomputable def t5_235 : BankTree := .block [[w61,w82,w138,w145,w192,w199],[w61,w85,w99,w130,w153,w199],[w61,w90,w99,w115,w153,w205],[w61,w91,w99,w115,w153,w205],[w61,w94,w99,w115,w153,w199],[w61,w94,w99,w130,w153,w199],[w61,w95,w99,w115,w153,w199],[w61,w98,w115,w122,w175,w199],[w61,w98,w115,w138,w153,w199],[w61,w98,w122,w130,w153,w199],[w61,w98,w130,w138,w153,w199],[w61,w99,w115,w122,w153,w211],[w61,w99,w115,w122,w169,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_235 : t5_235.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_236 : BankTree := .block [[w61,w99,w115,w127,w153,w205],[w61,w99,w115,w130,w149,w205],[w61,w99,w115,w130,w192,w205],[w61,w99,w115,w130,w205,w229],[w61,w99,w115,w130,w205,w264],[w61,w99,w115,w130,w205,w277],[w61,w99,w115,w130,w205,w303],[w61,w99,w115,w136,w153,w199],[w61,w99,w115,w138,w149,w199],[w61,w99,w115,w138,w153,w199],[w61,w99,w115,w138,w153,w205],[w61,w99,w115,w138,w175,w199],[w61,w99,w115,w138,w192,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_236 : t5_236.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_234 : BankTree := .fork [w61,w99,w115,w127,w153,w205] t5_235 t5_236
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_234 : t5_234.rows.all (refuses 4 t4_0)=true := by simp only [t5_234,BankTree.rows,List.all_append,ok_t5_235,ok_t5_236,Bool.true_and]
noncomputable def t5_238 : BankTree := .block [[w61,w99,w115,w138,w199,w229],[w61,w99,w115,w138,w199,w264],[w61,w99,w115,w138,w199,w277],[w61,w99,w115,w138,w199,w303],[w61,w99,w115,w138,w199,w316],[w61,w99,w115,w144,w153,w205],[w61,w99,w115,w149,w169,w205],[w61,w99,w115,w149,w181,w199],[w61,w99,w115,w149,w199,w218],[w61,w99,w115,w149,w205,w213],[w61,w99,w115,w149,w205,w218],[w61,w99,w115,w152,w199,w218],[w61,w99,w115,w152,w205,w213]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_238 : t5_238.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_239 : BankTree := .block [[w61,w99,w115,w152,w205,w218],[w61,w99,w115,w153,w169,w205],[w61,w99,w115,w153,w181,w199],[w61,w99,w115,w153,w199,w217],[w61,w99,w115,w153,w199,w218],[w61,w99,w115,w153,w199,w323],[w61,w99,w115,w153,w205,w211],[w61,w99,w115,w153,w205,w217],[w61,w99,w115,w153,w205,w218],[w61,w99,w115,w153,w205,w254],[w61,w99,w115,w153,w205,w256],[w61,w99,w115,w153,w205,w321],[w61,w99,w115,w153,w205,w323],[w61,w99,w115,w153,w211,w217]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_239 : t5_239.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_237 : BankTree := .fork [w61,w99,w115,w152,w205,w218] t5_238 t5_239
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_237 : t5_237.rows.all (refuses 4 t4_0)=true := by simp only [t5_237,BankTree.rows,List.all_append,ok_t5_238,ok_t5_239,Bool.true_and]
noncomputable def t5_233 : BankTree := .fork [w61,w99,w115,w138,w199,w229] t5_234 t5_237
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_233 : t5_233.rows.all (refuses 4 t4_0)=true := by simp only [t5_233,BankTree.rows,List.all_append,ok_t5_234,ok_t5_237,Bool.true_and]
noncomputable def t5_225 : BankTree := .fork [w61,w82,w138,w145,w192,w199] t5_226 t5_233
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_225 : t5_225.rows.all (refuses 4 t4_0)=true := by simp only [t5_225,BankTree.rows,List.all_append,ok_t5_226,ok_t5_233,Bool.true_and]
noncomputable def t5_243 : BankTree := .block [[w61,w99,w115,w153,w217],[w61,w99,w115,w153,w218,w222],[w61,w99,w115,w153,w218,w224],[w61,w99,w115,w153,w218,w250],[w61,w99,w115,w153,w218,w252],[w61,w99,w115,w153,w218,w283],[w61,w99,w115,w153,w218,w286],[w61,w99,w115,w153,w218,w291],[w61,w99,w115,w153,w218,w292],[w61,w99,w115,w161,w169,w199],[w61,w99,w115,w169,w181,w199],[w61,w99,w115,w169,w199,w205],[w61,w99,w115,w175,w199,w218]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_243 : t5_243.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_244 : BankTree := .block [[w61,w99,w115,w175,w205,w222],[w61,w99,w115,w192,w199,w218],[w61,w99,w115,w192,w205,w213],[w61,w99,w115,w192,w205,w218],[w61,w99,w115,w199,w218,w229],[w61,w99,w115,w199,w218,w264],[w61,w99,w115,w199,w218,w277],[w61,w99,w115,w199,w218,w303],[w61,w99,w115,w205,w213,w229],[w61,w99,w115,w205,w213,w264],[w61,w99,w115,w205,w213,w277],[w61,w99,w115,w205,w213,w303],[w61,w99,w115,w205,w218,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_244 : t5_244.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_242 : BankTree := .fork [w61,w99,w115,w175,w205,w222] t5_243 t5_244
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_242 : t5_242.rows.all (refuses 4 t4_0)=true := by simp only [t5_242,BankTree.rows,List.all_append,ok_t5_243,ok_t5_244,Bool.true_and]
noncomputable def t5_246 : BankTree := .block [[w61,w99,w115,w205,w218,w264],[w61,w99,w115,w205,w218,w277],[w61,w99,w115,w205,w218,w303],[w61,w99,w120,w130,w153,w205],[w61,w99,w120,w138,w153,w199],[w61,w99,w122,w127,w153,w199],[w61,w99,w122,w130,w149,w199],[w61,w99,w122,w130,w175,w199],[w61,w99,w122,w130,w192,w199],[w61,w99,w122,w130,w199,w229],[w61,w99,w122,w130,w199,w264],[w61,w99,w122,w130,w199,w277],[w61,w99,w122,w130,w199,w303]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_246 : t5_246.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_247 : BankTree := .block [[w61,w99,w122,w130,w199,w316],[w61,w99,w122,w138,w199,w303],[w61,w99,w122,w144,w153,w199],[w61,w99,w122,w145,w175,w199],[w61,w99,w122,w199,w213,w303],[w61,w99,w126,w130,w153,w205],[w61,w99,w126,w138,w153,w199],[w61,w99,w127,w136,w153,w199],[w61,w99,w127,w153,w199,w205],[w61,w99,w127,w153,w205],[w61,w99,w130,w138,w149,w199],[w61,w99,w130,w138,w153,w199],[w61,w99,w130,w138,w175,w199],[w61,w99,w130,w138,w192,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_247 : t5_247.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_245 : BankTree := .fork [w61,w99,w122,w130,w199,w316] t5_246 t5_247
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_245 : t5_245.rows.all (refuses 4 t4_0)=true := by simp only [t5_245,BankTree.rows,List.all_append,ok_t5_246,ok_t5_247,Bool.true_and]
noncomputable def t5_241 : BankTree := .fork [w61,w99,w115,w205,w218,w264] t5_242 t5_245
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_241 : t5_241.rows.all (refuses 4 t4_0)=true := by simp only [t5_241,BankTree.rows,List.all_append,ok_t5_242,ok_t5_245,Bool.true_and]
noncomputable def t5_250 : BankTree := .block [[w61,w99,w130,w138,w199,w229],[w61,w99,w130,w138,w199,w264],[w61,w99,w130,w138,w199,w277],[w61,w99,w130,w138,w199,w303],[w61,w99,w130,w138,w199,w316],[w61,w99,w130,w145,w153,w205],[w61,w99,w130,w147,w153,w205],[w61,w99,w130,w149,w161,w199],[w61,w99,w130,w149,w199,w205],[w61,w99,w130,w153,w161,w199],[w61,w99,w130,w153,w199,w218],[w61,w99,w130,w153,w199,w311],[w61,w99,w130,w153,w199,w323]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_250 : t5_250.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_251 : BankTree := .block [[w61,w99,w130,w153,w201,w205],[w61,w99,w130,w153,w205,w222],[w61,w99,w130,w153,w205,w250],[w61,w99,w130,w153,w205,w283],[w61,w99,w130,w153,w205,w291],[w61,w99,w130,w153,w205,w303],[w61,w99,w130,w153,w205,w309],[w61,w99,w130,w175,w199,w205],[w61,w99,w130,w192,w199,w205],[w61,w99,w130,w199,w205,w229],[w61,w99,w130,w199,w205,w264],[w61,w99,w130,w199,w205,w277],[w61,w99,w130,w199,w205,w303]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_251 : t5_251.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_249 : BankTree := .fork [w61,w99,w130,w153,w201,w205] t5_250 t5_251
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_249 : t5_249.rows.all (refuses 4 t4_0)=true := by simp only [t5_249,BankTree.rows,List.all_append,ok_t5_250,ok_t5_251,Bool.true_and]
noncomputable def t5_253 : BankTree := .block [[w61,w99,w130,w199,w205,w316],[w61,w99,w130,w205,w303],[w61,w99,w134,w138,w153,w199],[w61,w99,w138,w144,w153,w199],[w61,w99,w138,w145,w153,w199],[w61,w99,w138,w146,w153,w199],[w61,w99,w138,w147,w153,w199],[w61,w99,w138,w148,w153,w199],[w61,w99,w138,w153,w199,w303],[w61,w99,w138,w153,w199,w316],[w61,w99,w138,w199,w303],[w61,w99,w138,w199,w316],[w70,w82,w99,w115,w153,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_253 : t5_253.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_254 : BankTree := .block [[w70,w82,w115,w145,w153,w205],[w70,w82,w122,w145,w153,w199],[w70,w99,w115,w122,w153,w199],[w70,w99,w115,w153,w199,w205],[w70,w99,w115,w153,w205],[w72,w77,w99,w115,w153,w205],[w72,w82,w99,w115,w205,w229],[w72,w99,w110,w115,w153,w205],[w72,w99,w114,w115,w153,w205],[w72,w99,w115,w122,w199,w229],[w72,w99,w115,w153,w205,w229],[w72,w99,w115,w153,w205,w250],[w72,w99,w115,w199,w205,w229],[w72,w99,w115,w205,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_254 : t5_254.rows.all (refuses 4 t4_0)=true := by decide +kernel
noncomputable def t5_252 : BankTree := .fork [w70,w82,w115,w145,w153,w205] t5_253 t5_254
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_252 : t5_252.rows.all (refuses 4 t4_0)=true := by simp only [t5_252,BankTree.rows,List.all_append,ok_t5_253,ok_t5_254,Bool.true_and]
noncomputable def t5_248 : BankTree := .fork [w61,w99,w130,w199,w205,w316] t5_249 t5_252
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_248 : t5_248.rows.all (refuses 4 t4_0)=true := by simp only [t5_248,BankTree.rows,List.all_append,ok_t5_249,ok_t5_252,Bool.true_and]
noncomputable def t5_240 : BankTree := .fork [w61,w99,w130,w138,w199,w229] t5_241 t5_248
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_240 : t5_240.rows.all (refuses 4 t4_0)=true := by simp only [t5_240,BankTree.rows,List.all_append,ok_t5_241,ok_t5_248,Bool.true_and]
noncomputable def t5_224 : BankTree := .fork [w61,w99,w115,w153,w217] t5_225 t5_240
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_224 : t5_224.rows.all (refuses 4 t4_0)=true := by simp only [t5_224,BankTree.rows,List.all_append,ok_t5_225,ok_t5_240,Bool.true_and]
noncomputable def t5_192 : BankTree := .fork [w47,w115,w205,w229,w240,w264] t5_193 t5_224
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_192 : t5_192.rows.all (refuses 4 t4_0)=true := by simp only [t5_192,BankTree.rows,List.all_append,ok_t5_193,ok_t5_224,Bool.true_and]
noncomputable def t5_128 : BankTree := .fork [w47,w61,w115,w205,w218,w298] t5_129 t5_192
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_128 : t5_128.rows.all (refuses 4 t4_0)=true := by simp only [t5_128,BankTree.rows,List.all_append,ok_t5_129,ok_t5_192,Bool.true_and]
noncomputable def t5_0 : BankTree := .fork [w31,w47,w61,w115,w199,w277] t5_1 t5_128
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t5_0 : t5_0.rows.all (refuses 4 t4_0)=true := by simp only [t5_0,BankTree.rows,List.all_append,ok_t5_1,ok_t5_128,Bool.true_and]
theorem safe5 : Safe 5 t5_0 := certify 4 t4_0 t5_0 safe4 ok_t5_0
noncomputable def t6_7 : BankTree := .block [[w0,w11,w61,w99,w130,w153,w199],[w0,w23,w47,w61,w115,w205,w264],[w0,w23,w47,w82,w115,w205,w229],[w0,w23,w61,w99,w115,w153,w205],[w0,w35,w61,w99,w115,w153,w199],[w1,w11,w61,w99,w130,w153,w199],[w1,w23,w47,w61,w115,w205,w264],[w1,w23,w47,w82,w115,w205,w229],[w1,w23,w61,w99,w115,w153,w205],[w1,w35,w61,w99,w115,w153,w199],[w2,w11,w61,w99,w130,w153,w199],[w2,w23,w47,w61,w115,w205,w264],[w2,w23,w47,w82,w115,w205,w229],[w2,w23,w61,w99,w115,w153,w205],[w2,w35,w61,w99,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_7 : t6_7.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_8 : BankTree := .block [[w3,w11,w61,w99,w130,w153,w199],[w3,w23,w47,w61,w115,w205,w264],[w3,w23,w47,w82,w115,w205,w229],[w3,w23,w61,w99,w115,w153,w205],[w3,w35,w61,w99,w115,w153,w199],[w4,w11,w61,w99,w130,w153,w199],[w4,w23,w47,w61,w115,w205,w264],[w4,w23,w47,w82,w115,w205,w229],[w4,w23,w61,w99,w115,w153,w205],[w4,w35,w61,w99,w115,w153,w199],[w5,w11,w61,w99,w130,w153,w199],[w5,w23,w47,w61,w115,w205,w264],[w5,w23,w47,w82,w115,w205,w229],[w5,w23,w61,w99,w115,w153,w205],[w5,w35,w61,w99,w115,w153,w199],[w6,w11,w61,w99,w130,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_8 : t6_8.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_6 : BankTree := .fork [w3,w11,w61,w99,w130,w153,w199] t6_7 t6_8
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_6 : t6_6.rows.all (refuses 5 t5_0)=true := by simp only [t6_6,BankTree.rows,List.all_append,ok_t6_7,ok_t6_8,Bool.true_and]
noncomputable def t6_10 : BankTree := .block [[w6,w23,w47,w61,w115,w205,w264],[w6,w23,w47,w82,w115,w205,w229],[w6,w23,w61,w99,w115,w153,w205],[w6,w35,w61,w99,w115,w153,w199],[w7,w11,w61,w99,w130,w153,w199],[w7,w23,w47,w61,w115,w205,w264],[w7,w23,w47,w82,w115,w205,w229],[w7,w23,w61,w99,w115,w153,w205],[w7,w35,w61,w99,w115,w153,w199],[w8,w11,w61,w99,w130,w153,w199],[w8,w23,w47,w61,w115,w205,w264],[w8,w23,w47,w82,w115,w205,w229],[w8,w23,w61,w99,w115,w153,w205],[w8,w23,w65,w99,w115,w153,w199],[w8,w35,w47,w82,w115,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_10 : t6_10.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_11 : BankTree := .block [[w8,w35,w61,w99,w115,w153,w199],[w8,w47,w65,w82,w115,w175,w199],[w9,w11,w61,w99,w130,w153,w199],[w9,w23,w47,w61,w115,w205,w264],[w9,w23,w47,w82,w115,w205,w229],[w9,w23,w61,w99,w115,w153,w205],[w9,w35,w47,w61,w115,w199,w264],[w9,w35,w61,w99,w115,w153,w199],[w9,w47,w61,w87,w115,w175,w199],[w10,w23,w47,w61,w115,w199,w264],[w10,w23,w47,w61,w115,w199,w298],[w10,w23,w47,w82,w115,w199,w229],[w10,w23,w47,w110,w115,w199,w229],[w10,w23,w47,w115,w199,w229,w298],[w10,w23,w61,w99,w115,w153,w199],[w10,w47,w61,w82,w115,w175,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_11 : t6_11.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_9 : BankTree := .fork [w8,w35,w61,w99,w115,w153,w199] t6_10 t6_11
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_9 : t6_9.rows.all (refuses 5 t5_0)=true := by simp only [t6_9,BankTree.rows,List.all_append,ok_t6_10,ok_t6_11,Bool.true_and]
noncomputable def t6_5 : BankTree := .fork [w6,w23,w47,w61,w115,w205,w264] t6_6 t6_9
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_5 : t6_5.rows.all (refuses 5 t5_0)=true := by simp only [t6_5,BankTree.rows,List.all_append,ok_t6_6,ok_t6_9,Bool.true_and]
noncomputable def t6_14 : BankTree := .block [[w10,w47,w61,w82,w130,w153,w199],[w10,w47,w61,w110,w115,w175,w199],[w10,w47,w61,w110,w130,w153,w199],[w10,w47,w72,w110,w115,w153,w199],[w11,w14,w23,w82,w115,w222,w229],[w11,w14,w61,w82,w115,w175,w222],[w11,w14,w61,w82,w130,w153,w222],[w11,w14,w61,w99,w130,w153,w199],[w11,w17,w23,w47,w115,w199,w298],[w11,w17,w23,w77,w115,w199,w264],[w11,w17,w23,w99,w115,w199,w229],[w11,w17,w23,w114,w115,w153,w199],[w11,w17,w47,w110,w115,w175,w199],[w11,w17,w47,w110,w130,w153,w199],[w11,w17,w61,w99,w130,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_14 : t6_14.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_15 : BankTree := .block [[w11,w17,w77,w82,w130,w153,w199],[w11,w19,w47,w61,w82,w199,w301],[w11,w19,w47,w61,w115,w199,w260],[w11,w19,w47,w61,w115,w199,w264],[w11,w19,w47,w61,w115,w199,w273],[w11,w19,w47,w61,w115,w199,w277],[w11,w19,w47,w61,w115,w199,w298],[w11,w19,w47,w61,w115,w205,w264],[w11,w19,w47,w61,w115,w211,w264],[w11,w19,w47,w61,w127,w199,w264],[w11,w19,w47,w70,w115,w199,w264],[w11,w19,w47,w82,w115,w199,w226],[w11,w19,w47,w82,w115,w199,w229],[w11,w19,w47,w82,w115,w199,w239],[w11,w19,w47,w82,w115,w205,w229],[w11,w19,w47,w82,w115,w211,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_15 : t6_15.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_13 : BankTree := .fork [w11,w17,w77,w82,w130,w153,w199] t6_14 t6_15
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_13 : t6_13.rows.all (refuses 5 t5_0)=true := by simp only [t6_13,BankTree.rows,List.all_append,ok_t6_14,ok_t6_15,Bool.true_and]
noncomputable def t6_17 : BankTree := .block [[w11,w19,w47,w82,w127,w199,w229],[w11,w19,w47,w92,w115,w199,w229],[w11,w19,w47,w99,w115,w199,w229],[w11,w19,w47,w110,w115,w199,w229],[w11,w19,w47,w115,w199,w229,w264],[w11,w19,w47,w115,w199,w229,w298],[w11,w19,w49,w61,w115,w199,w264],[w11,w19,w61,w82,w115,w190,w199],[w11,w19,w61,w82,w145,w199,w303],[w11,w19,w61,w99,w115,w149,w199],[w11,w19,w61,w99,w115,w153,w199],[w11,w19,w61,w99,w115,w153,w205],[w11,w19,w61,w99,w115,w153,w211],[w11,w19,w61,w99,w115,w172,w199],[w11,w19,w61,w99,w115,w175,w199],[w11,w19,w61,w99,w115,w192,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_17 : t6_17.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_18 : BankTree := .block [[w11,w19,w61,w99,w115,w199,w229],[w11,w19,w61,w99,w115,w199,w264],[w11,w19,w61,w99,w115,w199,w277],[w11,w19,w61,w99,w115,w199,w303],[w11,w19,w61,w99,w127,w153,w199],[w11,w19,w61,w99,w130,w153,w199],[w11,w19,w61,w115,w145,w199,w264],[w11,w19,w70,w99,w115,w153,w199],[w11,w19,w82,w115,w145,w199,w229],[w11,w20,w47,w61,w115,w199,w264],[w11,w20,w47,w82,w115,w199,w229],[w11,w20,w61,w99,w115,w153,w199],[w11,w21,w47,w61,w115,w199,w264],[w11,w21,w47,w82,w115,w199,w229],[w11,w21,w61,w99,w115,w153,w199],[w11,w22,w47,w61,w115,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_18 : t6_18.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_16 : BankTree := .fork [w11,w19,w61,w99,w115,w199,w229] t6_17 t6_18
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_16 : t6_16.rows.all (refuses 5 t5_0)=true := by simp only [t6_16,BankTree.rows,List.all_append,ok_t6_17,ok_t6_18,Bool.true_and]
noncomputable def t6_12 : BankTree := .fork [w11,w19,w47,w82,w127,w199,w229] t6_13 t6_16
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_12 : t6_12.rows.all (refuses 5 t5_0)=true := by simp only [t6_12,BankTree.rows,List.all_append,ok_t6_13,ok_t6_16,Bool.true_and]
noncomputable def t6_4 : BankTree := .fork [w10,w47,w61,w82,w130,w153,w199] t6_5 t6_12
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_4 : t6_4.rows.all (refuses 5 t5_0)=true := by simp only [t6_4,BankTree.rows,List.all_append,ok_t6_5,ok_t6_12,Bool.true_and]
noncomputable def t6_22 : BankTree := .block [[w11,w22,w47,w61,w115,w199,w277],[w11,w22,w47,w82,w115,w199,w229],[w11,w22,w61,w99,w115,w153,w199],[w11,w22,w61,w99,w115,w192,w199],[w11,w22,w61,w99,w115,w199,w277],[w11,w23,w47,w54,w61,w264,w309],[w11,w23,w47,w54,w82,w229,w309],[w11,w23,w47,w61,w82,w115,w198],[w11,w23,w47,w61,w82,w196,w309],[w11,w23,w47,w61,w82,w197,w309],[w11,w23,w47,w61,w82,w199,w301],[w11,w23,w47,w61,w82,w199,w302],[w11,w23,w47,w61,w82,w199,w308],[w11,w23,w47,w61,w82,w199,w314],[w11,w23,w47,w61,w82,w201,w301]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_22 : t6_22.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_23 : BankTree := .block [[w11,w23,w47,w61,w82,w205,w301],[w11,w23,w47,w61,w82,w250,w301],[w11,w23,w47,w61,w99,w199,w301],[w11,w23,w47,w61,w104,w153,w309],[w11,w23,w47,w61,w110,w199,w301],[w11,w23,w47,w61,w115,w199,w260],[w11,w23,w47,w61,w115,w199,w261],[w11,w23,w47,w61,w115,w199,w262],[w11,w23,w47,w61,w115,w199,w263],[w11,w23,w47,w61,w115,w199,w264],[w11,w23,w47,w61,w115,w199,w266],[w11,w23,w47,w61,w115,w199,w268],[w11,w23,w47,w61,w115,w199,w269],[w11,w23,w47,w61,w115,w199,w270],[w11,w23,w47,w61,w115,w199,w273],[w11,w23,w47,w61,w115,w199,w276]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_23 : t6_23.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_21 : BankTree := .fork [w11,w23,w47,w61,w82,w205,w301] t6_22 t6_23
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_21 : t6_21.rows.all (refuses 5 t5_0)=true := by simp only [t6_21,BankTree.rows,List.all_append,ok_t6_22,ok_t6_23,Bool.true_and]
noncomputable def t6_25 : BankTree := .block [[w11,w23,w47,w61,w115,w199,w277],[w11,w23,w47,w61,w115,w199,w280],[w11,w23,w47,w61,w115,w199,w281],[w11,w23,w47,w61,w115,w199,w293],[w11,w23,w47,w61,w115,w199,w296],[w11,w23,w47,w61,w115,w199,w298],[w11,w23,w47,w61,w115,w199,w300],[w11,w23,w47,w61,w115,w200,w264],[w11,w23,w47,w61,w115,w202,w264],[w11,w23,w47,w61,w115,w203,w264],[w11,w23,w47,w61,w115,w205,w260],[w11,w23,w47,w61,w115,w205,w277],[w11,w23,w47,w61,w115,w205,w298],[w11,w23,w47,w61,w115,w207,w264],[w11,w23,w47,w61,w115,w211,w264],[w11,w23,w47,w61,w115,w246,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_25 : t6_25.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_26 : BankTree := .block [[w11,w23,w47,w61,w115,w250,w260],[w11,w23,w47,w61,w115,w264,w282],[w11,w23,w47,w61,w116,w199,w264],[w11,w23,w47,w61,w118,w199,w264],[w11,w23,w47,w61,w119,w199,w264],[w11,w23,w47,w61,w120,w153,w282],[w11,w23,w47,w61,w123,w199,w264],[w11,w23,w47,w61,w125,w199,w264],[w11,w23,w47,w61,w127,w199,w264],[w11,w23,w47,w61,w130,w199,w260],[w11,w23,w47,w61,w199,w260,w301],[w11,w23,w47,w61,w199,w264,w301],[w11,w23,w47,w62,w115,w199,w264],[w11,w23,w47,w63,w115,w199,w264],[w11,w23,w47,w64,w115,w199,w264],[w11,w23,w47,w65,w115,w199,w298]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_26 : t6_26.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_24 : BankTree := .fork [w11,w23,w47,w61,w115,w250,w260] t6_25 t6_26
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_24 : t6_24.rows.all (refuses 5 t5_0)=true := by simp only [t6_24,BankTree.rows,List.all_append,ok_t6_25,ok_t6_26,Bool.true_and]
noncomputable def t6_20 : BankTree := .fork [w11,w23,w47,w61,w115,w199,w277] t6_21 t6_24
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_20 : t6_20.rows.all (refuses 5 t5_0)=true := by simp only [t6_20,BankTree.rows,List.all_append,ok_t6_21,ok_t6_24,Bool.true_and]
noncomputable def t6_29 : BankTree := .block [[w11,w23,w47,w66,w115,w199,w264],[w11,w23,w47,w70,w115,w199,w264],[w11,w23,w47,w72,w115,w199,w298],[w11,w23,w47,w79,w82,w153,w309],[w11,w23,w47,w79,w115,w199,w264],[w11,w23,w47,w81,w115,w199,w229],[w11,w23,w47,w82,w115,w199,w226],[w11,w23,w47,w82,w115,w199,w227],[w11,w23,w47,w82,w115,w199,w228],[w11,w23,w47,w82,w115,w199,w229],[w11,w23,w47,w82,w115,w199,w231],[w11,w23,w47,w82,w115,w199,w233],[w11,w23,w47,w82,w115,w199,w234],[w11,w23,w47,w82,w115,w199,w239],[w11,w23,w47,w82,w115,w199,w248]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_29 : t6_29.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_30 : BankTree := .block [[w11,w23,w47,w82,w115,w199,w249],[w11,w23,w47,w82,w115,w199,w294],[w11,w23,w47,w82,w115,w200,w229],[w11,w23,w47,w82,w115,w202,w229],[w11,w23,w47,w82,w115,w203,w229],[w11,w23,w47,w82,w115,w205,w226],[w11,w23,w47,w82,w115,w207,w229],[w11,w23,w47,w82,w115,w211,w229],[w11,w23,w47,w82,w115,w229,w246],[w11,w23,w47,w82,w115,w229,w282],[w11,w23,w47,w82,w116,w199,w229],[w11,w23,w47,w82,w118,w199,w229],[w11,w23,w47,w82,w119,w199,w229],[w11,w23,w47,w82,w123,w199,w229],[w11,w23,w47,w82,w125,w199,w229],[w11,w23,w47,w82,w126,w153,w246]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_30 : t6_30.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_28 : BankTree := .fork [w11,w23,w47,w82,w115,w199,w249] t6_29 t6_30
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_28 : t6_28.rows.all (refuses 5 t5_0)=true := by simp only [t6_28,BankTree.rows,List.all_append,ok_t6_29,ok_t6_30,Bool.true_and]
noncomputable def t6_32 : BankTree := .block [[w11,w23,w47,w82,w127,w199,w229],[w11,w23,w47,w82,w130,w199,w226],[w11,w23,w47,w82,w199,w226,w301],[w11,w23,w47,w82,w199,w229,w301],[w11,w23,w47,w83,w115,w199,w229],[w11,w23,w47,w84,w115,w199,w229],[w11,w23,w47,w86,w115,w199,w229],[w11,w23,w47,w88,w115,w199,w229],[w11,w23,w47,w89,w115,w199,w229],[w11,w23,w47,w92,w115,w199,w229],[w11,w23,w47,w99,w115,w199,w226],[w11,w23,w47,w99,w115,w205,w229],[w11,w23,w47,w104,w115,w199,w229],[w11,w23,w47,w106,w115,w199,w229],[w11,w23,w47,w106,w126,w153,w199],[w11,w23,w47,w108,w115,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_32 : t6_32.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_33 : BankTree := .block [[w11,w23,w47,w108,w120,w153,w199],[w11,w23,w47,w109,w115,w153,w199],[w11,w23,w47,w110,w115,w149,w250],[w11,w23,w47,w110,w115,w153,w207],[w11,w23,w47,w110,w115,w167,w199],[w11,w23,w47,w110,w115,w199,w226],[w11,w23,w47,w110,w115,w199,w240],[w11,w23,w47,w110,w115,w199,w312],[w11,w23,w47,w110,w115,w205,w229],[w11,w23,w47,w110,w125,w153,w199],[w11,w23,w47,w110,w130,w199,w229],[w11,w23,w47,w114,w115,w199,w229],[w11,w23,w47,w115,w126,w199,w298],[w11,w23,w47,w115,w199,w226,w260],[w11,w23,w47,w115,w199,w226,w264],[w11,w23,w47,w115,w199,w226,w296]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_33 : t6_33.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_31 : BankTree := .fork [w11,w23,w47,w108,w120,w153,w199] t6_32 t6_33
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_31 : t6_31.rows.all (refuses 5 t5_0)=true := by simp only [t6_31,BankTree.rows,List.all_append,ok_t6_32,ok_t6_33,Bool.true_and]
noncomputable def t6_27 : BankTree := .fork [w11,w23,w47,w82,w127,w199,w229] t6_28 t6_31
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_27 : t6_27.rows.all (refuses 5 t5_0)=true := by simp only [t6_27,BankTree.rows,List.all_append,ok_t6_28,ok_t6_31,Bool.true_and]
noncomputable def t6_19 : BankTree := .fork [w11,w23,w47,w66,w115,w199,w264] t6_20 t6_27
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_19 : t6_19.rows.all (refuses 5 t5_0)=true := by simp only [t6_19,BankTree.rows,List.all_append,ok_t6_20,ok_t6_27,Bool.true_and]
noncomputable def t6_3 : BankTree := .fork [w11,w22,w47,w61,w115,w199,w277] t6_4 t6_19
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_3 : t6_3.rows.all (refuses 5 t5_0)=true := by simp only [t6_3,BankTree.rows,List.all_append,ok_t6_4,ok_t6_19,Bool.true_and]
noncomputable def t6_38 : BankTree := .block [[w11,w23,w47,w115,w199,w229,w260],[w11,w23,w47,w115,w199,w229,w277],[w11,w23,w47,w115,w199,w229,w298],[w11,w23,w47,w115,w199,w229,w300],[w11,w23,w47,w115,w199,w232,w298],[w11,w23,w47,w115,w199,w240,w298],[w11,w23,w47,w115,w199,w250,w298],[w11,w23,w47,w115,w199,w251,w298],[w11,w23,w47,w115,w199,w298,w312],[w11,w23,w47,w115,w205,w229,w264],[w11,w23,w47,w115,w205,w229,w298],[w11,w23,w48,w61,w115,w199,w264],[w11,w23,w49,w99,w115,w199,w229],[w11,w23,w50,w61,w115,w199,w264],[w11,w23,w50,w82,w115,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_38 : t6_38.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_39 : BankTree := .block [[w11,w23,w51,w61,w115,w199,w264],[w11,w23,w51,w82,w115,w199,w229],[w11,w23,w52,w61,w115,w199,w277],[w11,w23,w52,w99,w115,w199,w229],[w11,w23,w54,w61,w99,w153,w309],[w11,w23,w58,w61,w82,w153,w309],[w11,w23,w58,w61,w115,w199,w264],[w11,w23,w58,w82,w115,w199,w229],[w11,w23,w59,w99,w126,w153,w199],[w11,w23,w61,w75,w115,w199,w264],[w11,w23,w61,w82,w99,w199,w301],[w11,w23,w61,w82,w115,w163,w222],[w11,w23,w61,w82,w115,w164,w222],[w11,w23,w61,w82,w115,w190,w199],[w11,w23,w61,w82,w115,w190,w201],[w11,w23,w61,w82,w115,w190,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_39 : t6_39.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_37 : BankTree := .fork [w11,w23,w51,w61,w115,w199,w264] t6_38 t6_39
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_37 : t6_37.rows.all (refuses 5 t5_0)=true := by simp only [t6_37,BankTree.rows,List.all_append,ok_t6_38,ok_t6_39,Bool.true_and]
noncomputable def t6_41 : BankTree := .block [[w11,w23,w61,w82,w115,w190,w250],[w11,w23,w61,w82,w115,w191,w199],[w11,w23,w61,w82,w115,w199,w221],[w11,w23,w61,w82,w115,w199,w276],[w11,w23,w61,w82,w123,w153,w222],[w11,w23,w61,w82,w130,w190,w199],[w11,w23,w61,w82,w190,w199,w301],[w11,w23,w61,w97,w115,w199,w264],[w11,w23,w61,w98,w115,w153,w199],[w11,w23,w61,w99,w115,w149,w199],[w11,w23,w61,w99,w115,w149,w205],[w11,w23,w61,w99,w115,w149,w250],[w11,w23,w61,w99,w115,w150,w199],[w11,w23,w61,w99,w115,w151,w199],[w11,w23,w61,w99,w115,w152,w199],[w11,w23,w61,w99,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_41 : t6_41.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_42 : BankTree := .block [[w11,w23,w61,w99,w115,w153,w200],[w11,w23,w61,w99,w115,w153,w202],[w11,w23,w61,w99,w115,w153,w203],[w11,w23,w61,w99,w115,w153,w207],[w11,w23,w61,w99,w115,w153,w211],[w11,w23,w61,w99,w115,w153,w246],[w11,w23,w61,w99,w115,w153,w282],[w11,w23,w61,w99,w115,w154,w199],[w11,w23,w61,w99,w115,w155,w199],[w11,w23,w61,w99,w115,w156,w199],[w11,w23,w61,w99,w115,w158,w199],[w11,w23,w61,w99,w115,w160,w199],[w11,w23,w61,w99,w115,w163,w199],[w11,w23,w61,w99,w115,w164,w199],[w11,w23,w61,w99,w115,w167,w199],[w11,w23,w61,w99,w115,w169,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_42 : t6_42.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_40 : BankTree := .fork [w11,w23,w61,w99,w115,w153,w200] t6_41 t6_42
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_40 : t6_40.rows.all (refuses 5 t5_0)=true := by simp only [t6_40,BankTree.rows,List.all_append,ok_t6_41,ok_t6_42,Bool.true_and]
noncomputable def t6_36 : BankTree := .fork [w11,w23,w61,w82,w115,w190,w250] t6_37 t6_40
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_36 : t6_36.rows.all (refuses 5 t5_0)=true := by simp only [t6_36,BankTree.rows,List.all_append,ok_t6_37,ok_t6_40,Bool.true_and]
noncomputable def t6_45 : BankTree := .block [[w11,w23,w61,w99,w115,w172,w199],[w11,w23,w61,w99,w115,w190,w199],[w11,w23,w61,w99,w115,w192,w205],[w11,w23,w61,w99,w115,w193,w199],[w11,w23,w61,w99,w115,w196,w199],[w11,w23,w61,w99,w115,w197,w199],[w11,w23,w61,w99,w115,w199,w225],[w11,w23,w61,w99,w115,w199,w226],[w11,w23,w61,w99,w115,w199,w240],[w11,w23,w61,w99,w115,w199,w244],[w11,w23,w61,w99,w115,w199,w258],[w11,w23,w61,w99,w115,w199,w260],[w11,w23,w61,w99,w115,w199,w274],[w11,w23,w61,w99,w115,w199,w276],[w11,w23,w61,w99,w115,w199,w277]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_45 : t6_45.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_46 : BankTree := .block [[w11,w23,w61,w99,w115,w199,w278],[w11,w23,w61,w99,w115,w199,w298],[w11,w23,w61,w99,w115,w199,w300],[w11,w23,w61,w99,w115,w199,w301],[w11,w23,w61,w99,w115,w199,w306],[w11,w23,w61,w99,w115,w199,w312],[w11,w23,w61,w99,w115,w199,w316],[w11,w23,w61,w99,w115,w199,w325],[w11,w23,w61,w99,w115,w199,w327],[w11,w23,w61,w99,w115,w205,w229],[w11,w23,w61,w99,w115,w205,w264],[w11,w23,w61,w99,w115,w205,w277],[w11,w23,w61,w99,w115,w205,w303],[w11,w23,w61,w99,w116,w153,w199],[w11,w23,w61,w99,w117,w153,w199],[w11,w23,w61,w99,w118,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_46 : t6_46.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_44 : BankTree := .fork [w11,w23,w61,w99,w115,w199,w278] t6_45 t6_46
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_44 : t6_44.rows.all (refuses 5 t5_0)=true := by simp only [t6_44,BankTree.rows,List.all_append,ok_t6_45,ok_t6_46,Bool.true_and]
noncomputable def t6_48 : BankTree := .block [[w11,w23,w61,w99,w119,w153,w199],[w11,w23,w61,w99,w122,w199,w303],[w11,w23,w61,w99,w123,w153,w199],[w11,w23,w61,w99,w125,w153,w199],[w11,w23,w61,w99,w127,w153,w199],[w11,w23,w61,w99,w130,w149,w199],[w11,w23,w61,w99,w130,w175,w199],[w11,w23,w61,w99,w130,w192,w199],[w11,w23,w61,w99,w130,w199,w229],[w11,w23,w61,w99,w130,w199,w264],[w11,w23,w61,w99,w130,w199,w277],[w11,w23,w61,w99,w130,w199,w303],[w11,w23,w61,w99,w130,w199,w316],[w11,w23,w61,w99,w145,w199,w303],[w11,w23,w61,w99,w149,w199,w301],[w11,w23,w61,w99,w153,w199,w301]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_48 : t6_48.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_49 : BankTree := .block [[w11,w23,w61,w99,w199,w301],[w11,w23,w61,w99,w199,w303,w309],[w11,w23,w61,w101,w115,w153,w199],[w11,w23,w61,w102,w115,w199,w277],[w11,w23,w61,w105,w115,w153,w199],[w11,w23,w61,w110,w115,w190,w199],[w11,w23,w61,w113,w115,w153,w199],[w11,w23,w61,w115,w145,w199,w277],[w11,w23,w61,w115,w147,w199,w277],[w11,w23,w61,w115,w149,w199,w276],[w11,w23,w61,w115,w153,w199,w276],[w11,w23,w61,w115,w190,w199,w260],[w11,w23,w61,w115,w190,w199,w264],[w11,w23,w61,w115,w190,w199,w276],[w11,w23,w61,w115,w199,w222,w277],[w11,w23,w61,w115,w199,w260,w276]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_49 : t6_49.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_47 : BankTree := .fork [w11,w23,w61,w99,w199,w301] t6_48 t6_49
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_47 : t6_47.rows.all (refuses 5 t5_0)=true := by simp only [t6_47,BankTree.rows,List.all_append,ok_t6_48,ok_t6_49,Bool.true_and]
noncomputable def t6_43 : BankTree := .fork [w11,w23,w61,w99,w119,w153,w199] t6_44 t6_47
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_43 : t6_43.rows.all (refuses 5 t5_0)=true := by simp only [t6_43,BankTree.rows,List.all_append,ok_t6_44,ok_t6_47,Bool.true_and]
noncomputable def t6_35 : BankTree := .fork [w11,w23,w61,w99,w115,w172,w199] t6_36 t6_43
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_35 : t6_35.rows.all (refuses 5 t5_0)=true := by simp only [t6_35,BankTree.rows,List.all_append,ok_t6_36,ok_t6_43,Bool.true_and]
noncomputable def t6_53 : BankTree := .block [[w11,w23,w61,w115,w199,w276],[w11,w23,w61,w115,w199,w277,w291],[w11,w23,w63,w99,w115,w153,w199],[w11,w23,w64,w99,w115,w153,w199],[w11,w23,w65,w99,w115,w199,w229],[w11,w23,w66,w82,w115,w153,w222],[w11,w23,w66,w99,w115,w153,w199],[w11,w23,w70,w99,w115,w153,w199],[w11,w23,w72,w99,w115,w199,w229],[w11,w23,w75,w82,w115,w199,w229],[w11,w23,w75,w82,w126,w153,w199],[w11,w23,w77,w82,w115,w153,w207],[w11,w23,w77,w82,w125,w153,w199],[w11,w23,w77,w99,w115,w199,w229],[w11,w23,w79,w99,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_53 : t6_53.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_54 : BankTree := .block [[w11,w23,w82,w97,w115,w199,w229],[w11,w23,w82,w99,w115,w199,w226],[w11,w23,w82,w115,w190,w199,w226],[w11,w23,w82,w115,w190,w199,w229],[w11,w23,w99,w108,w115,w153,w199],[w11,w23,w99,w115,w126,w199,w229],[w11,w23,w99,w115,w145,w199,w229],[w11,w23,w99,w115,w149,w199,w226],[w11,w23,w99,w115,w153,w199,w226],[w11,w23,w99,w115,w199,w222,w229],[w11,w23,w99,w115,w199,w226],[w11,w23,w99,w115,w199,w229,w250],[w11,w24,w47,w61,w115,w199,w264],[w11,w24,w47,w82,w115,w199,w229],[w11,w24,w61,w99,w115,w153,w199],[w11,w25,w47,w61,w115,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_54 : t6_54.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_52 : BankTree := .fork [w11,w23,w82,w97,w115,w199,w229] t6_53 t6_54
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_52 : t6_52.rows.all (refuses 5 t5_0)=true := by simp only [t6_52,BankTree.rows,List.all_append,ok_t6_53,ok_t6_54,Bool.true_and]
noncomputable def t6_56 : BankTree := .block [[w11,w25,w47,w82,w115,w199,w229],[w11,w25,w61,w99,w115,w153,w199],[w11,w26,w47,w61,w115,w199,w264],[w11,w26,w47,w82,w115,w199,w229],[w11,w27,w47,w61,w115,w199,w264],[w11,w27,w47,w82,w115,w199,w229],[w11,w27,w61,w99,w115,w153,w199],[w11,w28,w61,w99,w115,w153,w199],[w11,w29,w47,w61,w115,w199,w264],[w11,w29,w47,w82,w115,w199,w229],[w11,w29,w61,w99,w115,w153,w199],[w11,w31,w47,w61,w115,w199,w264],[w11,w31,w47,w82,w115,w199,w229],[w11,w31,w61,w99,w115,w153,w199],[w11,w35,w47,w61,w82,w199,w301],[w11,w35,w47,w61,w115,w199,w260]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_56 : t6_56.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_57 : BankTree := .block [[w11,w35,w47,w61,w115,w199,w277],[w11,w35,w47,w61,w115,w199,w298],[w11,w35,w47,w61,w115,w205,w264],[w11,w35,w47,w82,w115,w199,w226],[w11,w35,w47,w82,w115,w205,w229],[w11,w35,w47,w99,w115,w199,w229],[w11,w35,w47,w110,w115,w199,w229],[w11,w35,w47,w115,w199,w229,w264],[w11,w35,w47,w115,w199,w229,w298],[w11,w35,w61,w82,w115,w190,w199],[w11,w35,w61,w99,w115,w149,w199],[w11,w35,w61,w99,w115,w153,w205],[w11,w35,w61,w99,w115,w175,w199],[w11,w35,w61,w99,w115,w192,w199],[w11,w35,w61,w99,w115,w199,w229],[w11,w35,w61,w99,w115,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_57 : t6_57.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_55 : BankTree := .fork [w11,w35,w47,w61,w115,w199,w277] t6_56 t6_57
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_55 : t6_55.rows.all (refuses 5 t5_0)=true := by simp only [t6_55,BankTree.rows,List.all_append,ok_t6_56,ok_t6_57,Bool.true_and]
noncomputable def t6_51 : BankTree := .fork [w11,w25,w47,w82,w115,w199,w229] t6_52 t6_55
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_51 : t6_51.rows.all (refuses 5 t5_0)=true := by simp only [t6_51,BankTree.rows,List.all_append,ok_t6_52,ok_t6_55,Bool.true_and]
noncomputable def t6_60 : BankTree := .block [[w11,w35,w61,w99,w115,w199,w277],[w11,w35,w61,w99,w115,w199,w303],[w11,w35,w61,w99,w130,w153,w199],[w11,w36,w47,w61,w115,w199,w264],[w11,w36,w47,w82,w115,w199,w229],[w11,w36,w61,w82,w115,w153,w222],[w11,w36,w61,w99,w115,w153,w199],[w11,w37,w47,w61,w115,w199,w264],[w11,w37,w47,w82,w115,w199,w229],[w11,w37,w61,w82,w115,w153,w222],[w11,w37,w61,w99,w115,w153,w199],[w11,w42,w47,w61,w115,w199,w264],[w11,w42,w47,w82,w115,w199,w229],[w11,w42,w47,w110,w115,w153,w199],[w11,w42,w61,w82,w115,w192,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_60 : t6_60.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_61 : BankTree := .block [[w11,w42,w61,w99,w115,w153,w199],[w11,w42,w77,w82,w115,w153,w199],[w11,w43,w47,w61,w115,w199,w264],[w11,w43,w47,w82,w115,w199,w229],[w11,w43,w47,w110,w115,w153,w199],[w11,w43,w61,w99,w115,w153,w199],[w11,w43,w77,w82,w115,w153,w199],[w11,w46,w61,w82,w115,w153,w199],[w11,w47,w56,w61,w115,w199,w264],[w11,w47,w56,w82,w115,w199,w229],[w11,w47,w59,w82,w126,w175,w199],[w11,w47,w59,w82,w130,w199,w229],[w11,w47,w61,w68,w115,w199,w264],[w11,w47,w61,w70,w115,w199,w264],[w11,w47,w61,w72,w82,w199,w301],[w11,w47,w61,w72,w115,w199,w260]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_61 : t6_61.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_59 : BankTree := .fork [w11,w42,w61,w99,w115,w153,w199] t6_60 t6_61
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_59 : t6_59.rows.all (refuses 5 t5_0)=true := by simp only [t6_59,BankTree.rows,List.all_append,ok_t6_60,ok_t6_61,Bool.true_and]
noncomputable def t6_63 : BankTree := .block [[w11,w47,w61,w72,w115,w199,w277],[w11,w47,w61,w72,w115,w199,w298],[w11,w47,w61,w72,w115,w205,w264],[w11,w47,w61,w74,w115,w199,w264],[w11,w47,w61,w80,w120,w175,w199],[w11,w47,w61,w80,w130,w199,w264],[w11,w47,w61,w81,w115,w175,w199],[w11,w47,w61,w81,w130,w153,w199],[w11,w47,w61,w82,w115,w149,w211],[w11,w47,w61,w82,w115,w153,w211],[w11,w47,w61,w82,w115,w153,w212],[w11,w47,w61,w82,w115,w153,w217],[w11,w47,w61,w82,w115,w153,w220],[w11,w47,w61,w82,w115,w168,w199],[w11,w47,w61,w82,w115,w169,w199],[w11,w47,w61,w82,w115,w169,w250]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_63 : t6_63.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_64 : BankTree := .block [[w11,w47,w61,w82,w115,w170,w199],[w11,w47,w61,w82,w115,w171,w199],[w11,w47,w61,w82,w115,w172,w199],[w11,w47,w61,w82,w115,w172,w205],[w11,w47,w61,w82,w115,w172,w211],[w11,w47,w61,w82,w115,w173,w199],[w11,w47,w61,w82,w115,w174,w199],[w11,w47,w61,w82,w115,w175,w199],[w11,w47,w61,w82,w115,w175,w202],[w11,w47,w61,w82,w115,w175,w203],[w11,w47,w61,w82,w115,w175,w207],[w11,w47,w61,w82,w115,w175,w211],[w11,w47,w61,w82,w115,w175,w246],[w11,w47,w61,w82,w115,w175,w282],[w11,w47,w61,w82,w115,w177,w199],[w11,w47,w61,w82,w115,w180,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_64 : t6_64.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_62 : BankTree := .fork [w11,w47,w61,w82,w115,w170,w199] t6_63 t6_64
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_62 : t6_62.rows.all (refuses 5 t5_0)=true := by simp only [t6_62,BankTree.rows,List.all_append,ok_t6_63,ok_t6_64,Bool.true_and]
noncomputable def t6_58 : BankTree := .fork [w11,w47,w61,w72,w115,w199,w277] t6_59 t6_62
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_58 : t6_58.rows.all (refuses 5 t5_0)=true := by simp only [t6_58,BankTree.rows,List.all_append,ok_t6_59,ok_t6_62,Bool.true_and]
noncomputable def t6_50 : BankTree := .fork [w11,w35,w61,w99,w115,w199,w277] t6_51 t6_58
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_50 : t6_50.rows.all (refuses 5 t5_0)=true := by simp only [t6_50,BankTree.rows,List.all_append,ok_t6_51,ok_t6_58,Bool.true_and]
noncomputable def t6_34 : BankTree := .fork [w11,w23,w61,w115,w199,w276] t6_35 t6_50
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_34 : t6_34.rows.all (refuses 5 t5_0)=true := by simp only [t6_34,BankTree.rows,List.all_append,ok_t6_35,ok_t6_50,Bool.true_and]
noncomputable def t6_2 : BankTree := .fork [w11,w23,w47,w115,w199,w229,w260] t6_3 t6_34
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_2 : t6_2.rows.all (refuses 5 t5_0)=true := by simp only [t6_2,BankTree.rows,List.all_append,ok_t6_3,ok_t6_34,Bool.true_and]
noncomputable def t6_70 : BankTree := .block [[w11,w47,w61,w82,w115,w183,w199],[w11,w47,w61,w82,w115,w184,w199],[w11,w47,w61,w82,w115,w185,w199],[w11,w47,w61,w82,w115,w186,w199],[w11,w47,w61,w82,w115,w188,w199],[w11,w47,w61,w82,w115,w189,w199],[w11,w47,w61,w82,w115,w192,w211],[w11,w47,w61,w82,w115,w196,w213],[w11,w47,w61,w82,w115,w199,w209],[w11,w47,w61,w82,w115,w199,w210],[w11,w47,w61,w82,w115,w199,w236],[w11,w47,w61,w82,w115,w199,w238],[w11,w47,w61,w82,w115,w199,w239],[w11,w47,w61,w82,w115,w199,w240],[w11,w47,w61,w82,w115,w199,w272]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_70 : t6_70.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_71 : BankTree := .block [[w11,w47,w61,w82,w115,w199,w314],[w11,w47,w61,w82,w115,w199,w315],[w11,w47,w61,w82,w115,w199,w316],[w11,w47,w61,w82,w115,w199,w324],[w11,w47,w61,w82,w115,w211,w229],[w11,w47,w61,w82,w115,w211,w264],[w11,w47,w61,w82,w115,w211,w303],[w11,w47,w61,w82,w116,w175,w199],[w11,w47,w61,w82,w117,w175,w199],[w11,w47,w61,w82,w118,w175,w199],[w11,w47,w61,w82,w119,w175,w199],[w11,w47,w61,w82,w122,w199,w316],[w11,w47,w61,w82,w123,w175,w199],[w11,w47,w61,w82,w125,w175,w199],[w11,w47,w61,w82,w127,w149,w199],[w11,w47,w61,w82,w127,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_71 : t6_71.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_69 : BankTree := .fork [w11,w47,w61,w82,w115,w199,w314] t6_70 t6_71
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_69 : t6_69.rows.all (refuses 5 t5_0)=true := by simp only [t6_69,BankTree.rows,List.all_append,ok_t6_70,ok_t6_71,Bool.true_and]
noncomputable def t6_73 : BankTree := .block [[w11,w47,w61,w82,w127,w153,w205],[w11,w47,w61,w82,w127,w153,w211],[w11,w47,w61,w82,w127,w172,w199],[w11,w47,w61,w82,w127,w175,w199],[w11,w47,w61,w82,w127,w192,w199],[w11,w47,w61,w82,w127,w199,w229],[w11,w47,w61,w82,w127,w199,w264],[w11,w47,w61,w82,w127,w199,w303],[w11,w47,w61,w82,w127,w199,w315],[w11,w47,w61,w82,w128,w153,w199],[w11,w47,w61,w82,w129,w153,w199],[w11,w47,w61,w82,w129,w192,w199],[w11,w47,w61,w82,w130,w149,w199],[w11,w47,w61,w82,w130,w149,w250],[w11,w47,w61,w82,w130,w150,w199],[w11,w47,w61,w82,w130,w151,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_73 : t6_73.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_74 : BankTree := .block [[w11,w47,w61,w82,w130,w152,w199],[w11,w47,w61,w82,w130,w153,w199],[w11,w47,w61,w82,w130,w153,w202],[w11,w47,w61,w82,w130,w153,w203],[w11,w47,w61,w82,w130,w153,w207],[w11,w47,w61,w82,w130,w153,w211],[w11,w47,w61,w82,w130,w153,w246],[w11,w47,w61,w82,w130,w153,w282],[w11,w47,w61,w82,w130,w154,w199],[w11,w47,w61,w82,w130,w155,w199],[w11,w47,w61,w82,w130,w156,w199],[w11,w47,w61,w82,w130,w158,w199],[w11,w47,w61,w82,w130,w160,w199],[w11,w47,w61,w82,w130,w163,w199],[w11,w47,w61,w82,w130,w164,w199],[w11,w47,w61,w82,w130,w167,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_74 : t6_74.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_72 : BankTree := .fork [w11,w47,w61,w82,w130,w152,w199] t6_73 t6_74
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_72 : t6_72.rows.all (refuses 5 t5_0)=true := by simp only [t6_72,BankTree.rows,List.all_append,ok_t6_73,ok_t6_74,Bool.true_and]
noncomputable def t6_68 : BankTree := .fork [w11,w47,w61,w82,w127,w153,w205] t6_69 t6_72
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_68 : t6_68.rows.all (refuses 5 t5_0)=true := by simp only [t6_68,BankTree.rows,List.all_append,ok_t6_69,ok_t6_72,Bool.true_and]
noncomputable def t6_77 : BankTree := .block [[w11,w47,w61,w82,w130,w169,w199],[w11,w47,w61,w82,w130,w172,w199],[w11,w47,w61,w82,w130,w190,w199],[w11,w47,w61,w82,w130,w193,w199],[w11,w47,w61,w82,w130,w196,w199],[w11,w47,w61,w82,w130,w197,w199],[w11,w47,w61,w82,w130,w199,w225],[w11,w47,w61,w82,w130,w199,w226],[w11,w47,w61,w82,w130,w199,w240],[w11,w47,w61,w82,w130,w199,w244],[w11,w47,w61,w82,w130,w199,w258],[w11,w47,w61,w82,w130,w199,w260],[w11,w47,w61,w82,w130,w199,w274],[w11,w47,w61,w82,w130,w199,w277],[w11,w47,w61,w82,w130,w199,w298]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_77 : t6_77.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_78 : BankTree := .block [[w11,w47,w61,w82,w130,w199,w301],[w11,w47,w61,w82,w130,w199,w306],[w11,w47,w61,w82,w130,w199,w312],[w11,w47,w61,w82,w130,w199,w314],[w11,w47,w61,w82,w130,w199,w316],[w11,w47,w61,w82,w130,w199,w317],[w11,w47,w61,w82,w130,w199,w324],[w11,w47,w61,w82,w130,w199,w325],[w11,w47,w61,w82,w130,w199,w326],[w11,w47,w61,w82,w130,w205,w303],[w11,w47,w61,w82,w131,w153,w199],[w11,w47,w61,w82,w133,w153,w199],[w11,w47,w61,w82,w138,w199,w303],[w11,w47,w61,w82,w138,w199,w316],[w11,w47,w61,w82,w139,w153,w199],[w11,w47,w61,w82,w140,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_78 : t6_78.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_76 : BankTree := .fork [w11,w47,w61,w82,w130,w199,w301] t6_77 t6_78
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_76 : t6_76.rows.all (refuses 5 t5_0)=true := by simp only [t6_76,BankTree.rows,List.all_append,ok_t6_77,ok_t6_78,Bool.true_and]
noncomputable def t6_80 : BankTree := .block [[w11,w47,w61,w82,w142,w153,w199],[w11,w47,w61,w82,w143,w153,w199],[w11,w47,w61,w82,w145,w199,w316],[w11,w47,w61,w82,w146,w199,w316],[w11,w47,w61,w82,w149,w199,w314],[w11,w47,w61,w82,w153,w199,w314],[w11,w47,w61,w82,w169,w199,w301],[w11,w47,w61,w82,w169,w199,w314],[w11,w47,w61,w82,w175,w199,w301],[w11,w47,w61,w82,w199,w213,w301],[w11,w47,w61,w82,w199,w213,w302],[w11,w47,w61,w82,w199,w301,w314],[w11,w47,w61,w82,w199,w303,w321],[w11,w47,w61,w82,w199,w309,w316],[w11,w47,w61,w82,w199,w314],[w11,w47,w61,w82,w199,w316,w321]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_80 : t6_80.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_81 : BankTree := .block [[w11,w47,w61,w83,w115,w175,w199],[w11,w47,w61,w83,w130,w153,w199],[w11,w47,w61,w84,w115,w175,w199],[w11,w47,w61,w86,w115,w175,w199],[w11,w47,w61,w86,w130,w153,w199],[w11,w47,w61,w87,w130,w199,w264],[w11,w47,w61,w88,w115,w175,w199],[w11,w47,w61,w88,w130,w153,w199],[w11,w47,w61,w89,w115,w175,w199],[w11,w47,w61,w89,w130,w153,w199],[w11,w47,w61,w91,w115,w199,w264],[w11,w47,w61,w92,w115,w153,w211],[w11,w47,w61,w92,w115,w172,w199],[w11,w47,w61,w92,w115,w175,w199],[w11,w47,w61,w92,w127,w153,w199],[w11,w47,w61,w92,w130,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_81 : t6_81.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_79 : BankTree := .fork [w11,w47,w61,w83,w115,w175,w199] t6_80 t6_81
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_79 : t6_79.rows.all (refuses 5 t5_0)=true := by simp only [t6_79,BankTree.rows,List.all_append,ok_t6_80,ok_t6_81,Bool.true_and]
noncomputable def t6_75 : BankTree := .fork [w11,w47,w61,w82,w142,w153,w199] t6_76 t6_79
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_75 : t6_75.rows.all (refuses 5 t5_0)=true := by simp only [t6_75,BankTree.rows,List.all_append,ok_t6_76,ok_t6_79,Bool.true_and]
noncomputable def t6_67 : BankTree := .fork [w11,w47,w61,w82,w130,w169,w199] t6_68 t6_75
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_67 : t6_67.rows.all (refuses 5 t5_0)=true := by simp only [t6_67,BankTree.rows,List.all_append,ok_t6_68,ok_t6_75,Bool.true_and]
noncomputable def t6_85 : BankTree := .block [[w11,w47,w61,w99,w115,w153,w211],[w11,w47,w61,w99,w115,w169,w199],[w11,w47,w61,w99,w115,w172,w199],[w11,w47,w61,w99,w115,w199,w240],[w11,w47,w61,w99,w115,w199,w316],[w11,w47,w61,w99,w127,w153,w199],[w11,w47,w61,w99,w130,w149,w199],[w11,w47,w61,w99,w130,w175,w199],[w11,w47,w61,w99,w130,w192,w199],[w11,w47,w61,w99,w130,w199,w229],[w11,w47,w61,w99,w130,w199,w264],[w11,w47,w61,w99,w130,w199,w277],[w11,w47,w61,w99,w130,w199,w303],[w11,w47,w61,w99,w130,w199,w316],[w11,w47,w61,w104,w115,w175,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_85 : t6_85.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_86 : BankTree := .block [[w11,w47,w61,w104,w130,w153,w199],[w11,w47,w61,w106,w115,w175,w199],[w11,w47,w61,w106,w130,w153,w199],[w11,w47,w61,w110,w115,w153,w211],[w11,w47,w61,w110,w115,w169,w199],[w11,w47,w61,w110,w115,w172,w199],[w11,w47,w61,w110,w115,w199,w240],[w11,w47,w61,w110,w115,w199,w316],[w11,w47,w61,w110,w127,w153,w199],[w11,w47,w61,w110,w130,w149,w199],[w11,w47,w61,w110,w130,w175,w199],[w11,w47,w61,w110,w130,w192,w199],[w11,w47,w61,w110,w130,w199,w229],[w11,w47,w61,w110,w130,w199,w264],[w11,w47,w61,w110,w130,w199,w298],[w11,w47,w61,w110,w130,w199,w303]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_86 : t6_86.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_84 : BankTree := .fork [w11,w47,w61,w104,w130,w153,w199] t6_85 t6_86
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_84 : t6_84.rows.all (refuses 5 t5_0)=true := by simp only [t6_84,BankTree.rows,List.all_append,ok_t6_85,ok_t6_86,Bool.true_and]
noncomputable def t6_88 : BankTree := .block [[w11,w47,w61,w110,w130,w199,w316],[w11,w47,w61,w114,w115,w175,w199],[w11,w47,w61,w114,w130,w153,w199],[w11,w47,w61,w115,w127,w199,w264],[w11,w47,w61,w115,w130,w199,w260],[w11,w47,w61,w115,w130,w199,w277],[w11,w47,w61,w115,w130,w199,w298],[w11,w47,w61,w115,w130,w205,w264],[w11,w47,w61,w115,w138,w199,w264],[w11,w47,w61,w115,w144,w199,w264],[w11,w47,w61,w115,w153,w211,w264],[w11,w47,w61,w115,w169,w199,w260],[w11,w47,w61,w115,w169,w199,w264],[w11,w47,w61,w115,w172,w199,w264],[w11,w47,w61,w115,w172,w199,w273],[w11,w47,w61,w115,w175,w199,w260]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_88 : t6_88.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_89 : BankTree := .block [[w11,w47,w61,w115,w175,w199,w277],[w11,w47,w61,w115,w175,w199,w298],[w11,w47,w61,w115,w175,w205,w264],[w11,w47,w61,w115,w182,w199,w264],[w11,w47,w61,w115,w199,w211,w264],[w11,w47,w61,w115,w199,w213,w260],[w11,w47,w61,w115,w199,w213,w262],[w11,w47,w61,w115,w199,w213,w277],[w11,w47,w61,w115,w199,w213,w298],[w11,w47,w61,w115,w199,w214,w264],[w11,w47,w61,w115,w199,w218,w264],[w11,w47,w61,w115,w199,w240,w264],[w11,w47,w61,w115,w199,w240,w298],[w11,w47,w61,w115,w199,w254,w264],[w11,w47,w61,w115,w199,w264,w316],[w11,w47,w61,w115,w199,w264,w321]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_89 : t6_89.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_87 : BankTree := .fork [w11,w47,w61,w115,w175,w199,w277] t6_88 t6_89
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_87 : t6_87.rows.all (refuses 5 t5_0)=true := by simp only [t6_87,BankTree.rows,List.all_append,ok_t6_88,ok_t6_89,Bool.true_and]
noncomputable def t6_83 : BankTree := .fork [w11,w47,w61,w110,w130,w199,w316] t6_84 t6_87
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_83 : t6_83.rows.all (refuses 5 t5_0)=true := by simp only [t6_83,BankTree.rows,List.all_append,ok_t6_84,ok_t6_87,Bool.true_and]
noncomputable def t6_92 : BankTree := .block [[w11,w47,w61,w115,w205,w213,w264],[w11,w47,w61,w115,w205,w218,w264],[w11,w47,w61,w115,w211,w264],[w11,w47,w61,w115,w213,w222,w264],[w11,w47,w61,w115,w213,w250,w264],[w11,w47,w61,w115,w213,w264,w283],[w11,w47,w61,w120,w130,w199,w264],[w11,w47,w61,w122,w130,w199,w264],[w11,w47,w61,w126,w130,w199,w264],[w11,w47,w61,w127,w153,w199,w264],[w11,w47,w61,w127,w199,w264],[w11,w47,w61,w130,w145,w199,w264],[w11,w47,w61,w130,w149,w199,w260],[w11,w47,w61,w130,w153,w199,w260],[w11,w47,w61,w130,w199,w260]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_92 : t6_92.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_93 : BankTree := .block [[w11,w47,w61,w130,w199,w264,w283],[w11,w47,w61,w130,w199,w264,w309],[w11,w47,w62,w82,w115,w175,w199],[w11,w47,w62,w82,w130,w153,w199],[w11,w47,w63,w82,w115,w175,w199],[w11,w47,w64,w82,w115,w175,w199],[w11,w47,w64,w82,w130,w153,w199],[w11,w47,w65,w82,w130,w199,w229],[w11,w47,w65,w110,w115,w175,w199],[w11,w47,w65,w110,w130,w153,w199],[w11,w47,w66,w82,w115,w175,w199],[w11,w47,w66,w82,w130,w153,w199],[w11,w47,w68,w82,w115,w199,w229],[w11,w47,w70,w82,w115,w149,w199],[w11,w47,w70,w82,w115,w153,w199],[w11,w47,w70,w82,w115,w153,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_93 : t6_93.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_91 : BankTree := .fork [w11,w47,w61,w130,w199,w264,w283] t6_92 t6_93
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_91 : t6_91.rows.all (refuses 5 t5_0)=true := by simp only [t6_91,BankTree.rows,List.all_append,ok_t6_92,ok_t6_93,Bool.true_and]
noncomputable def t6_95 : BankTree := .block [[w11,w47,w70,w82,w115,w153,w211],[w11,w47,w70,w82,w115,w172,w199],[w11,w47,w70,w82,w115,w175,w199],[w11,w47,w70,w82,w115,w192,w199],[w11,w47,w70,w82,w115,w199,w229],[w11,w47,w70,w82,w115,w199,w239],[w11,w47,w70,w82,w115,w199,w264],[w11,w47,w70,w82,w115,w199,w303],[w11,w47,w70,w82,w127,w153,w199],[w11,w47,w70,w82,w130,w153,w199],[w11,w47,w70,w92,w115,w153,w199],[w11,w47,w70,w99,w115,w153,w199],[w11,w47,w70,w110,w115,w153,w199],[w11,w47,w70,w112,w115,w153,w199],[w11,w47,w70,w115,w153,w199,w264],[w11,w47,w70,w115,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_95 : t6_95.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_96 : BankTree := .block [[w11,w47,w71,w82,w115,w153,w199],[w11,w47,w71,w82,w115,w192,w199],[w11,w47,w72,w77,w115,w199,w264],[w11,w47,w72,w82,w115,w149,w250],[w11,w47,w72,w82,w115,w199,w226],[w11,w47,w72,w82,w115,w199,w244],[w11,w47,w72,w82,w115,w199,w298],[w11,w47,w72,w82,w115,w205,w229],[w11,w47,w72,w99,w115,w199,w229],[w11,w47,w72,w110,w115,w149,w199],[w11,w47,w72,w110,w115,w153,w205],[w11,w47,w72,w110,w115,w175,w199],[w11,w47,w72,w110,w115,w192,w199],[w11,w47,w72,w110,w115,w199,w229],[w11,w47,w72,w110,w115,w199,w240],[w11,w47,w72,w110,w115,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_96 : t6_96.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_94 : BankTree := .fork [w11,w47,w71,w82,w115,w153,w199] t6_95 t6_96
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_94 : t6_94.rows.all (refuses 5 t5_0)=true := by simp only [t6_94,BankTree.rows,List.all_append,ok_t6_95,ok_t6_96,Bool.true_and]
noncomputable def t6_90 : BankTree := .fork [w11,w47,w70,w82,w115,w153,w211] t6_91 t6_94
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_90 : t6_90.rows.all (refuses 5 t5_0)=true := by simp only [t6_90,BankTree.rows,List.all_append,ok_t6_91,ok_t6_94,Bool.true_and]
noncomputable def t6_82 : BankTree := .fork [w11,w47,w61,w115,w205,w213,w264] t6_83 t6_90
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_82 : t6_82.rows.all (refuses 5 t5_0)=true := by simp only [t6_82,BankTree.rows,List.all_append,ok_t6_83,ok_t6_90,Bool.true_and]
noncomputable def t6_66 : BankTree := .fork [w11,w47,w61,w99,w115,w153,w211] t6_67 t6_82
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_66 : t6_66.rows.all (refuses 5 t5_0)=true := by simp only [t6_66,BankTree.rows,List.all_append,ok_t6_67,ok_t6_82,Bool.true_and]
noncomputable def t6_101 : BankTree := .block [[w11,w47,w72,w110,w115,w199,w298],[w11,w47,w72,w110,w115,w199,w303],[w11,w47,w72,w110,w130,w153,w199],[w11,w47,w72,w114,w115,w153,w199],[w11,w47,w72,w115,w153,w199,w298],[w11,w47,w72,w115,w199,w229,w264],[w11,w47,w72,w115,w199,w229,w298],[w11,w47,w72,w115,w199,w250,w264],[w11,w47,w72,w115,w199,w264,w298],[w11,w47,w72,w115,w199,w298],[w11,w47,w74,w82,w115,w199,w229],[w11,w47,w74,w110,w115,w153,w199],[w11,w47,w76,w82,w115,w153,w199],[w11,w47,w77,w82,w115,w199,w240],[w11,w47,w77,w82,w130,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_101 : t6_101.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_102 : BankTree := .block [[w11,w47,w79,w82,w115,w175,w199],[w11,w47,w79,w82,w130,w153,w199],[w11,w47,w82,w91,w115,w199,w229],[w11,w47,w82,w108,w115,w175,w199],[w11,w47,w82,w108,w130,w153,w199],[w11,w47,w82,w110,w115,w199,w240],[w11,w47,w82,w110,w130,w199,w229],[w11,w47,w82,w115,w127,w199,w229],[w11,w47,w82,w115,w130,w199,w226],[w11,w47,w82,w115,w130,w205,w229],[w11,w47,w82,w115,w138,w199,w229],[w11,w47,w82,w115,w144,w199,w229],[w11,w47,w82,w115,w153,w199,w239],[w11,w47,w82,w115,w153,w211,w229],[w11,w47,w82,w115,w169,w199,w226],[w11,w47,w82,w115,w169,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_102 : t6_102.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_100 : BankTree := .fork [w11,w47,w79,w82,w115,w175,w199] t6_101 t6_102
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_100 : t6_100.rows.all (refuses 5 t5_0)=true := by simp only [t6_100,BankTree.rows,List.all_append,ok_t6_101,ok_t6_102,Bool.true_and]
noncomputable def t6_104 : BankTree := .block [[w11,w47,w82,w115,w172,w199,w229],[w11,w47,w82,w115,w172,w199,w239],[w11,w47,w82,w115,w175,w199,w226],[w11,w47,w82,w115,w175,w205,w229],[w11,w47,w82,w115,w182,w199,w229],[w11,w47,w82,w115,w199,w211,w229],[w11,w47,w82,w115,w199,w213,w226],[w11,w47,w82,w115,w199,w213,w228],[w11,w47,w82,w115,w199,w214,w229],[w11,w47,w82,w115,w199,w218,w229],[w11,w47,w82,w115,w199,w226,w238],[w11,w47,w82,w115,w199,w229,w239],[w11,w47,w82,w115,w199,w229,w240],[w11,w47,w82,w115,w199,w229,w241],[w11,w47,w82,w115,w199,w229,w254],[w11,w47,w82,w115,w199,w229,w255]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_104 : t6_104.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_105 : BankTree := .block [[w11,w47,w82,w115,w199,w229,w316],[w11,w47,w82,w115,w199,w229,w321],[w11,w47,w82,w115,w199,w229,w324],[w11,w47,w82,w115,w199,w239],[w11,w47,w82,w115,w199,w240,w244],[w11,w47,w82,w115,w199,w240,w250],[w11,w47,w82,w115,w199,w240,w251],[w11,w47,w82,w115,w199,w240,w298],[w11,w47,w82,w115,w205,w213,w229],[w11,w47,w82,w115,w205,w218,w229],[w11,w47,w82,w115,w205,w229,w240],[w11,w47,w82,w115,w211,w229],[w11,w47,w82,w115,w213,w222,w229],[w11,w47,w82,w115,w213,w229,w250],[w11,w47,w82,w115,w213,w229,w283],[w11,w47,w82,w120,w130,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_105 : t6_105.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_103 : BankTree := .fork [w11,w47,w82,w115,w199,w229,w316] t6_104 t6_105
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_103 : t6_103.rows.all (refuses 5 t5_0)=true := by simp only [t6_103,BankTree.rows,List.all_append,ok_t6_104,ok_t6_105,Bool.true_and]
noncomputable def t6_99 : BankTree := .fork [w11,w47,w82,w115,w172,w199,w229] t6_100 t6_103
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_99 : t6_99.rows.all (refuses 5 t5_0)=true := by simp only [t6_99,BankTree.rows,List.all_append,ok_t6_100,ok_t6_103,Bool.true_and]
noncomputable def t6_108 : BankTree := .block [[w11,w47,w82,w122,w130,w199,w229],[w11,w47,w82,w126,w130,w199,w229],[w11,w47,w82,w127,w153,w199,w229],[w11,w47,w82,w127,w199,w229],[w11,w47,w82,w130,w145,w199,w229],[w11,w47,w82,w130,w149,w199,w226],[w11,w47,w82,w130,w153,w199,w226],[w11,w47,w82,w130,w199,w226],[w11,w47,w82,w130,w199,w229,w250],[w11,w47,w82,w130,w199,w229,w309],[w11,w47,w99,w115,w130,w199,w229],[w11,w47,w99,w115,w175,w199,w229],[w11,w47,w99,w115,w199,w213,w229],[w11,w47,w99,w115,w199,w229,w240],[w11,w47,w110,w115,w126,w175,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_108 : t6_108.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_109 : BankTree := .block [[w11,w47,w110,w115,w130,w199,w229],[w11,w47,w110,w115,w144,w153,w199],[w11,w47,w110,w115,w153,w199,w240],[w11,w47,w110,w115,w153,w199,w254],[w11,w47,w110,w115,w153,w213,w250],[w11,w47,w110,w115,w175,w199,w229],[w11,w47,w110,w115,w175,w199,w240],[w11,w47,w110,w115,w175,w199,w250],[w11,w47,w110,w115,w199,w213,w229],[w11,w47,w110,w115,w199,w229,w240],[w11,w47,w110,w115,w199,w240],[w11,w47,w110,w126,w130,w153,w199],[w11,w47,w110,w130,w144,w153,w199],[w11,w47,w110,w130,w153,w199,w229],[w11,w47,w110,w130,w153,w199,w250],[w11,w47,w110,w130,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_109 : t6_109.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_107 : BankTree := .fork [w11,w47,w110,w115,w130,w199,w229] t6_108 t6_109
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_107 : t6_107.rows.all (refuses 5 t5_0)=true := by simp only [t6_107,BankTree.rows,List.all_append,ok_t6_108,ok_t6_109,Bool.true_and]
noncomputable def t6_111 : BankTree := .block [[w11,w47,w115,w130,w199,w229,w264],[w11,w47,w115,w130,w199,w229,w298],[w11,w47,w115,w153,w199,w240,w298],[w11,w47,w115,w175,w199,w229,w264],[w11,w47,w115,w175,w199,w229,w298],[w11,w47,w115,w199,w213,w229,w264],[w11,w47,w115,w199,w213,w229,w298],[w11,w47,w115,w199,w229,w240,w264],[w11,w47,w115,w199,w229,w240,w298],[w11,w47,w115,w199,w240,w298],[w11,w48,w61,w82,w130,w153,w199],[w11,w49,w61,w82,w115,w153,w211],[w11,w49,w61,w99,w115,w175,w199],[w11,w49,w61,w99,w130,w153,w199],[w11,w49,w70,w82,w115,w153,w199],[w11,w50,w61,w82,w115,w175,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_111 : t6_111.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_112 : BankTree := .block [[w11,w50,w61,w82,w130,w153,w199],[w11,w51,w61,w82,w115,w175,w199],[w11,w51,w61,w82,w130,w153,w199],[w11,w52,w61,w82,w130,w192,w199],[w11,w52,w61,w99,w115,w175,w199],[w11,w52,w61,w99,w130,w153,w199],[w11,w54,w61,w99,w130,w153,w199],[w11,w56,w61,w99,w115,w153,w199],[w11,w58,w61,w82,w115,w175,w199],[w11,w58,w61,w82,w130,w153,w199],[w11,w59,w61,w99,w130,w153,w199],[w11,w61,w65,w99,w130,w153,w199],[w11,w61,w68,w99,w115,w153,w199],[w11,w61,w70,w99,w115,w153,w199],[w11,w61,w72,w82,w115,w190,w199],[w11,w61,w72,w99,w115,w149,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_112 : t6_112.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_110 : BankTree := .fork [w11,w50,w61,w82,w130,w153,w199] t6_111 t6_112
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_110 : t6_110.rows.all (refuses 5 t5_0)=true := by simp only [t6_110,BankTree.rows,List.all_append,ok_t6_111,ok_t6_112,Bool.true_and]
noncomputable def t6_106 : BankTree := .fork [w11,w47,w115,w130,w199,w229,w264] t6_107 t6_110
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_106 : t6_106.rows.all (refuses 5 t5_0)=true := by simp only [t6_106,BankTree.rows,List.all_append,ok_t6_107,ok_t6_110,Bool.true_and]
noncomputable def t6_98 : BankTree := .fork [w11,w47,w82,w122,w130,w199,w229] t6_99 t6_106
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_98 : t6_98.rows.all (refuses 5 t5_0)=true := by simp only [t6_98,BankTree.rows,List.all_append,ok_t6_99,ok_t6_106,Bool.true_and]
noncomputable def t6_116 : BankTree := .block [[w11,w61,w72,w99,w115,w153,w205],[w11,w61,w72,w99,w115,w175,w199],[w11,w61,w72,w99,w115,w192,w199],[w11,w61,w72,w99,w115,w199,w229],[w11,w61,w72,w99,w115,w199,w240],[w11,w61,w72,w99,w115,w199,w264],[w11,w61,w72,w99,w115,w199,w277],[w11,w61,w72,w99,w115,w199,w303],[w11,w61,w72,w99,w130,w153,w199],[w11,w61,w74,w99,w115,w153,w199],[w11,w61,w75,w82,w115,w175,w199],[w11,w61,w75,w82,w130,w153,w199],[w11,w61,w77,w99,w115,w175,w199],[w11,w61,w77,w99,w130,w153,w199],[w11,w61,w80,w99,w130,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_116 : t6_116.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_117 : BankTree := .block [[w11,w61,w82,w97,w115,w175,w199],[w11,w61,w82,w97,w130,w153,w199],[w11,w61,w82,w99,w115,w153,w211],[w11,w61,w82,w99,w115,w169,w199],[w11,w61,w82,w99,w127,w153,w199],[w11,w61,w82,w99,w130,w149,w199],[w11,w61,w82,w99,w130,w175,w199],[w11,w61,w82,w99,w130,w192,w199],[w11,w61,w82,w99,w130,w199,w229],[w11,w61,w82,w99,w130,w199,w264],[w11,w61,w82,w99,w130,w199,w277],[w11,w61,w82,w99,w130,w199,w303],[w11,w61,w82,w99,w130,w199,w316],[w11,w61,w82,w115,w130,w190,w199],[w11,w61,w82,w115,w145,w153,w211],[w11,w61,w82,w115,w145,w172,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_117 : t6_117.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_115 : BankTree := .fork [w11,w61,w82,w97,w115,w175,w199] t6_116 t6_117
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_115 : t6_115.rows.all (refuses 5 t5_0)=true := by simp only [t6_115,BankTree.rows,List.all_append,ok_t6_116,ok_t6_117,Bool.true_and]
noncomputable def t6_119 : BankTree := .block [[w11,w61,w82,w115,w169,w190,w199],[w11,w61,w82,w115,w175,w190,w199],[w11,w61,w82,w115,w190,w199,w213],[w11,w61,w82,w115,w192,w213,w222],[w11,w61,w82,w130,w145,w192,w199],[w11,w61,w82,w130,w149,w190,w199],[w11,w61,w82,w130,w153,w190,w199],[w11,w61,w82,w130,w190,w199],[w11,w61,w82,w130,w192,w199,w222],[w11,w61,w87,w99,w130,w153,w199],[w11,w61,w90,w99,w115,w153,w199],[w11,w61,w90,w99,w130,w153,w199],[w11,w61,w91,w99,w115,w153,w199],[w11,w61,w93,w99,w130,w153,w199],[w11,w61,w99,w100,w130,w153,w199],[w11,w61,w99,w102,w130,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_119 : t6_119.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_120 : BankTree := .block [[w11,w61,w99,w110,w130,w153,w199],[w11,w61,w99,w114,w130,w153,w199],[w11,w61,w99,w115,w127,w153,w199],[w11,w61,w99,w115,w130,w149,w199],[w11,w61,w99,w115,w130,w153,w205],[w11,w61,w99,w115,w130,w175,w199],[w11,w61,w99,w115,w130,w192,w199],[w11,w61,w99,w115,w130,w199,w229],[w11,w61,w99,w115,w130,w199,w264],[w11,w61,w99,w115,w130,w199,w277],[w11,w61,w99,w115,w130,w199,w303],[w11,w61,w99,w115,w130,w199,w316],[w11,w61,w99,w115,w138,w153,w199],[w11,w61,w99,w115,w144,w153,w199],[w11,w61,w99,w115,w145,w175,w199],[w11,w61,w99,w115,w149,w169,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_120 : t6_120.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_118 : BankTree := .fork [w11,w61,w99,w110,w130,w153,w199] t6_119 t6_120
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_118 : t6_118.rows.all (refuses 5 t5_0)=true := by simp only [t6_118,BankTree.rows,List.all_append,ok_t6_119,ok_t6_120,Bool.true_and]
noncomputable def t6_114 : BankTree := .fork [w11,w61,w82,w115,w169,w190,w199] t6_115 t6_118
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_114 : t6_114.rows.all (refuses 5 t5_0)=true := by simp only [t6_114,BankTree.rows,List.all_append,ok_t6_115,ok_t6_118,Bool.true_and]
noncomputable def t6_123 : BankTree := .block [[w11,w61,w99,w115,w149,w199,w213],[w11,w61,w99,w115,w152,w199,w213],[w11,w61,w99,w115,w153,w169,w199],[w11,w61,w99,w115,w153,w199,w211],[w11,w61,w99,w115,w153,w199,w218],[w11,w61,w99,w115,w153,w199,w254],[w11,w61,w99,w115,w153,w199,w321],[w11,w61,w99,w115,w153,w205,w213],[w11,w61,w99,w115,w153,w205,w218],[w11,w61,w99,w115,w153,w211],[w11,w61,w99,w115,w153,w213,w222],[w11,w61,w99,w115,w153,w213,w250],[w11,w61,w99,w115,w153,w213,w283],[w11,w61,w99,w115,w153,w213,w291],[w11,w61,w99,w115,w169,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_123 : t6_123.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_124 : BankTree := .block [[w11,w61,w99,w115,w175,w199,w213],[w11,w61,w99,w115,w175,w199,w222],[w11,w61,w99,w115,w192,w199,w213],[w11,w61,w99,w115,w199,w213,w229],[w11,w61,w99,w115,w199,w213,w264],[w11,w61,w99,w115,w199,w213,w277],[w11,w61,w99,w115,w199,w213,w303],[w11,w61,w99,w120,w130,w153,w199],[w11,w61,w99,w122,w130,w153,w199],[w11,w61,w99,w126,w130,w153,w199],[w11,w61,w99,w127,w153,w199],[w11,w61,w99,w130,w134,w153,w199],[w11,w61,w99,w130,w138,w153,w199],[w11,w61,w99,w130,w144,w153,w199],[w11,w61,w99,w130,w145,w153,w199],[w11,w61,w99,w130,w146,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_124 : t6_124.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_122 : BankTree := .fork [w11,w61,w99,w115,w175,w199,w213] t6_123 t6_124
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_122 : t6_122.rows.all (refuses 5 t5_0)=true := by simp only [t6_122,BankTree.rows,List.all_append,ok_t6_123,ok_t6_124,Bool.true_and]
noncomputable def t6_126 : BankTree := .block [[w11,w61,w99,w130,w147,w153,w199],[w11,w61,w99,w130,w148,w153,w199],[w11,w61,w99,w130,w149,w153,w199],[w11,w61,w99,w130,w149,w199],[w11,w61,w99,w130,w153,w162,w199],[w11,w61,w99,w130,w153,w175,w199],[w11,w61,w99,w130,w153,w192,w199],[w11,w61,w99,w130,w153,w199,w201],[w11,w61,w99,w130,w153,w199,w205],[w11,w61,w99,w130,w153,w199,w213],[w11,w61,w99,w130,w153,w199,w222],[w11,w61,w99,w130,w153,w199,w229],[w11,w61,w99,w130,w153,w199,w250],[w11,w61,w99,w130,w153,w199,w264],[w11,w61,w99,w130,w153,w199,w277],[w11,w61,w99,w130,w153,w199,w283]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_126 : t6_126.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_127 : BankTree := .block [[w11,w61,w99,w130,w153,w199,w291],[w11,w61,w99,w130,w153,w199,w303],[w11,w61,w99,w130,w153,w199,w309],[w11,w61,w99,w130,w153,w199,w316],[w11,w61,w99,w130,w153,w199,w321],[w11,w61,w99,w130,w175,w199],[w11,w61,w99,w130,w192,w199],[w11,w61,w99,w130,w199,w229],[w11,w61,w99,w130,w199,w264],[w11,w61,w99,w130,w199,w277],[w11,w61,w99,w130,w199,w303],[w11,w61,w99,w130,w199,w316],[w11,w70,w82,w99,w115,w153,w199],[w11,w70,w82,w115,w145,w153,w199],[w11,w70,w99,w115,w153,w199],[w11,w72,w77,w99,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_127 : t6_127.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_125 : BankTree := .fork [w11,w61,w99,w130,w153,w199,w291] t6_126 t6_127
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_125 : t6_125.rows.all (refuses 5 t5_0)=true := by simp only [t6_125,BankTree.rows,List.all_append,ok_t6_126,ok_t6_127,Bool.true_and]
noncomputable def t6_121 : BankTree := .fork [w11,w61,w99,w130,w147,w153,w199] t6_122 t6_125
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_121 : t6_121.rows.all (refuses 5 t5_0)=true := by simp only [t6_121,BankTree.rows,List.all_append,ok_t6_122,ok_t6_125,Bool.true_and]
noncomputable def t6_113 : BankTree := .fork [w11,w61,w99,w115,w149,w199,w213] t6_114 t6_121
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_113 : t6_113.rows.all (refuses 5 t5_0)=true := by simp only [t6_113,BankTree.rows,List.all_append,ok_t6_114,ok_t6_121,Bool.true_and]
noncomputable def t6_97 : BankTree := .fork [w11,w61,w72,w99,w115,w153,w205] t6_98 t6_113
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_97 : t6_97.rows.all (refuses 5 t5_0)=true := by simp only [t6_97,BankTree.rows,List.all_append,ok_t6_98,ok_t6_113,Bool.true_and]
noncomputable def t6_65 : BankTree := .fork [w11,w47,w72,w110,w115,w199,w298] t6_66 t6_97
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_65 : t6_65.rows.all (refuses 5 t5_0)=true := by simp only [t6_65,BankTree.rows,List.all_append,ok_t6_66,ok_t6_97,Bool.true_and]
noncomputable def t6_1 : BankTree := .fork [w11,w47,w61,w82,w115,w183,w199] t6_2 t6_65
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_1 : t6_1.rows.all (refuses 5 t5_0)=true := by simp only [t6_1,BankTree.rows,List.all_append,ok_t6_2,ok_t6_65,Bool.true_and]
noncomputable def t6_134 : BankTree := .block [[w11,w72,w82,w99,w115,w199,w229],[w11,w72,w99,w110,w115,w153,w199],[w11,w72,w99,w114,w115,w153,w199],[w11,w72,w99,w115,w153,w199,w229],[w11,w72,w99,w115,w153,w199,w250],[w11,w72,w99,w115,w199,w229],[w12,w23,w47,w61,w115,w199,w264],[w12,w23,w47,w82,w115,w199,w229],[w12,w23,w61,w99,w115,w153,w199],[w12,w47,w61,w82,w115,w175,w199],[w12,w47,w61,w82,w130,w153,w199],[w13,w23,w61,w99,w115,w153,w199],[w13,w47,w61,w82,w115,w175,w199],[w13,w47,w61,w82,w130,w153,w199],[w14,w23,w47,w61,w115,w205,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_134 : t6_134.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_135 : BankTree := .block [[w14,w23,w47,w82,w115,w205,w229],[w14,w23,w61,w99,w115,w153,w205],[w14,w35,w61,w99,w115,w153,w199],[w15,w23,w61,w99,w115,w153,w205],[w16,w23,w47,w61,w115,w199,w264],[w16,w23,w47,w82,w115,w199,w229],[w16,w23,w61,w99,w115,w153,w199],[w16,w47,w61,w82,w115,w175,w199],[w16,w47,w61,w82,w130,w153,w199],[w17,w23,w47,w61,w115,w205,w264],[w17,w23,w47,w82,w115,w205,w229],[w17,w23,w47,w110,w115,w153,w205],[w17,w23,w61,w99,w115,w153,w205],[w17,w23,w77,w82,w115,w153,w205],[w17,w35,w47,w110,w115,w153,w199],[w17,w35,w61,w99,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_135 : t6_135.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_133 : BankTree := .fork [w14,w23,w47,w82,w115,w205,w229] t6_134 t6_135
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_133 : t6_133.rows.all (refuses 5 t5_0)=true := by simp only [t6_133,BankTree.rows,List.all_append,ok_t6_134,ok_t6_135,Bool.true_and]
noncomputable def t6_137 : BankTree := .block [[w17,w35,w77,w82,w115,w153,w199],[w18,w23,w47,w61,w115,w199,w264],[w18,w23,w47,w82,w115,w199,w229],[w18,w23,w47,w110,w115,w153,w199],[w18,w23,w61,w99,w115,w153,w199],[w18,w23,w77,w82,w115,w153,w199],[w18,w47,w61,w82,w115,w175,w199],[w18,w47,w61,w82,w130,w153,w199],[w19,w23,w47,w61,w115,w205,w264],[w19,w23,w47,w82,w115,w205,w229],[w19,w23,w61,w99,w115,w153,w205],[w19,w31,w47,w61,w115,w199,w264],[w19,w31,w47,w82,w115,w199,w229],[w19,w31,w61,w99,w115,w153,w199],[w19,w35,w61,w99,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_137 : t6_137.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_138 : BankTree := .block [[w19,w47,w61,w82,w115,w149,w205],[w19,w47,w61,w82,w115,w153,w205],[w19,w47,w61,w82,w115,w153,w217],[w19,w47,w61,w82,w115,w172,w205],[w19,w47,w61,w82,w115,w192,w205],[w19,w47,w61,w82,w115,w205,w229],[w19,w47,w61,w82,w115,w205,w264],[w19,w47,w61,w82,w115,w205,w303],[w19,w47,w61,w82,w122,w199,w303],[w19,w47,w61,w82,w127,w153,w205],[w19,w47,w61,w92,w115,w153,w205],[w19,w47,w61,w99,w115,w153,w205],[w19,w47,w61,w110,w115,w153,w205],[w19,w47,w61,w115,w122,w199,w264],[w19,w47,w61,w115,w153,w205,w264],[w19,w47,w61,w115,w199,w205,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_138 : t6_138.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_136 : BankTree := .fork [w19,w47,w61,w82,w115,w149,w205] t6_137 t6_138
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_136 : t6_136.rows.all (refuses 5 t5_0)=true := by simp only [t6_136,BankTree.rows,List.all_append,ok_t6_137,ok_t6_138,Bool.true_and]
noncomputable def t6_132 : BankTree := .fork [w17,w35,w77,w82,w115,w153,w199] t6_133 t6_136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_132 : t6_132.rows.all (refuses 5 t5_0)=true := by simp only [t6_132,BankTree.rows,List.all_append,ok_t6_133,ok_t6_136,Bool.true_and]
noncomputable def t6_141 : BankTree := .block [[w19,w47,w61,w115,w205,w264],[w19,w47,w70,w82,w115,w153,w205],[w19,w47,w82,w115,w122,w199,w229],[w19,w47,w82,w115,w153,w205,w229],[w19,w47,w82,w115,w199,w205,w229],[w19,w47,w82,w115,w205,w229],[w19,w61,w82,w99,w115,w153,w205],[w19,w61,w82,w115,w145,w153,w205],[w19,w61,w82,w122,w145,w153,w199],[w19,w61,w99,w115,w122,w153,w199],[w19,w61,w99,w115,w153,w199,w205],[w19,w61,w99,w115,w153,w205],[w20,w47,w61,w82,w115,w153,w205],[w21,w47,w61,w82,w115,w153,w205],[w22,w47,w61,w82,w115,w153,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_141 : t6_141.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_142 : BankTree := .block [[w22,w47,w61,w82,w115,w192,w205],[w23,w31,w47,w61,w115,w199,w264],[w23,w31,w47,w82,w115,w199,w229],[w23,w31,w61,w99,w115,w153,w199],[w23,w35,w47,w61,w82,w199,w301],[w23,w35,w47,w61,w115,w199,w260],[w23,w35,w47,w61,w115,w205,w264],[w23,w35,w47,w82,w115,w199,w226],[w23,w35,w47,w82,w115,w205,w229],[w23,w35,w47,w110,w115,w199,w229],[w23,w35,w61,w82,w115,w190,w199],[w23,w35,w61,w99,w115,w149,w199],[w23,w35,w61,w99,w115,w153,w205],[w23,w35,w61,w99,w115,w175,w199],[w23,w35,w61,w99,w115,w192,w199],[w23,w35,w61,w99,w115,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_142 : t6_142.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_140 : BankTree := .fork [w22,w47,w61,w82,w115,w192,w205] t6_141 t6_142
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_140 : t6_140.rows.all (refuses 5 t5_0)=true := by simp only [t6_140,BankTree.rows,List.all_append,ok_t6_141,ok_t6_142,Bool.true_and]
noncomputable def t6_144 : BankTree := .block [[w23,w35,w61,w99,w115,w199,w264],[w23,w35,w61,w99,w115,w199,w277],[w23,w35,w61,w99,w115,w199,w303],[w23,w35,w61,w99,w130,w153,w199],[w23,w47,w49,w61,w115,w205,w264],[w23,w47,w49,w82,w115,w205,w229],[w23,w47,w52,w61,w115,w205,w264],[w23,w47,w52,w82,w115,w205,w229],[w23,w47,w54,w61,w82,w153,w311],[w23,w47,w54,w61,w115,w205,w264],[w23,w47,w54,w61,w122,w199,w264],[w23,w47,w54,w82,w115,w205,w229],[w23,w47,w54,w82,w122,w199,w229],[w23,w47,w55,w61,w115,w199,w264],[w23,w47,w55,w82,w115,w199,w229],[w23,w47,w59,w61,w115,w205,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_144 : t6_144.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_145 : BankTree := .block [[w23,w47,w59,w82,w115,w205,w229],[w23,w47,w59,w82,w126,w153,w205],[w23,w47,w60,w61,w115,w199,w264],[w23,w47,w60,w82,w115,w199,w229],[w23,w47,w60,w82,w126,w153,w199],[w23,w47,w61,w65,w115,w205,w264],[w23,w47,w61,w72,w115,w205,w264],[w23,w47,w61,w77,w115,w205,w264],[w23,w47,w61,w80,w115,w205,w264],[w23,w47,w61,w80,w120,w153,w205],[w23,w47,w61,w81,w115,w153,w205],[w23,w47,w61,w81,w122,w199,w303],[w23,w47,w61,w82,w115,w149,w205],[w23,w47,w61,w82,w115,w150,w205],[w23,w47,w61,w82,w115,w151,w205],[w23,w47,w61,w82,w115,w152,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_145 : t6_145.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_143 : BankTree := .fork [w23,w47,w59,w82,w115,w205,w229] t6_144 t6_145
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_143 : t6_143.rows.all (refuses 5 t5_0)=true := by simp only [t6_143,BankTree.rows,List.all_append,ok_t6_144,ok_t6_145,Bool.true_and]
noncomputable def t6_139 : BankTree := .fork [w23,w35,w61,w99,w115,w199,w264] t6_140 t6_143
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_139 : t6_139.rows.all (refuses 5 t5_0)=true := by simp only [t6_139,BankTree.rows,List.all_append,ok_t6_140,ok_t6_143,Bool.true_and]
noncomputable def t6_131 : BankTree := .fork [w19,w47,w61,w115,w205,w264] t6_132 t6_139
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_131 : t6_131.rows.all (refuses 5 t5_0)=true := by simp only [t6_131,BankTree.rows,List.all_append,ok_t6_132,ok_t6_139,Bool.true_and]
noncomputable def t6_149 : BankTree := .block [[w23,w47,w61,w82,w115,w153,w204],[w23,w47,w61,w82,w115,w153,w205],[w23,w47,w61,w82,w115,w153,w208],[w23,w47,w61,w82,w115,w153,w217],[w23,w47,w61,w82,w115,w153,w247],[w23,w47,w61,w82,w115,w153,w285],[w23,w47,w61,w82,w115,w155,w205],[w23,w47,w61,w82,w115,w156,w205],[w23,w47,w61,w82,w115,w157,w205],[w23,w47,w61,w82,w115,w158,w205],[w23,w47,w61,w82,w115,w159,w205],[w23,w47,w61,w82,w115,w160,w205],[w23,w47,w61,w82,w115,w163,w205],[w23,w47,w61,w82,w115,w164,w205],[w23,w47,w61,w82,w115,w167,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_149 : t6_149.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_150 : BankTree := .block [[w23,w47,w61,w82,w115,w172,w205],[w23,w47,w61,w82,w115,w190,w205],[w23,w47,w61,w82,w115,w196,w205],[w23,w47,w61,w82,w115,w197,w205],[w23,w47,w61,w82,w115,w205,w225],[w23,w47,w61,w82,w115,w205,w226],[w23,w47,w61,w82,w115,w205,w244],[w23,w47,w61,w82,w115,w205,w258],[w23,w47,w61,w82,w115,w205,w260],[w23,w47,w61,w82,w115,w205,w277],[w23,w47,w61,w82,w115,w205,w298],[w23,w47,w61,w82,w115,w205,w301],[w23,w47,w61,w82,w115,w205,w306],[w23,w47,w61,w82,w115,w205,w312],[w23,w47,w61,w82,w115,w205,w325],[w23,w47,w61,w82,w117,w153,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_150 : t6_150.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_148 : BankTree := .fork [w23,w47,w61,w82,w115,w172,w205] t6_149 t6_150
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_148 : t6_148.rows.all (refuses 5 t5_0)=true := by simp only [t6_148,BankTree.rows,List.all_append,ok_t6_149,ok_t6_150,Bool.true_and]
noncomputable def t6_152 : BankTree := .block [[w23,w47,w61,w82,w118,w153,w205],[w23,w47,w61,w82,w119,w153,w205],[w23,w47,w61,w82,w121,w153,w199],[w23,w47,w61,w82,w122,w196,w199],[w23,w47,w61,w82,w122,w197,w199],[w23,w47,w61,w82,w122,w199,w301],[w23,w47,w61,w82,w122,w199,w306],[w23,w47,w61,w82,w122,w199,w312],[w23,w47,w61,w82,w122,w199,w316],[w23,w47,w61,w82,w122,w199,w325],[w23,w47,w61,w82,w122,w205,w303],[w23,w47,w61,w82,w123,w153,w205],[w23,w47,w61,w82,w125,w153,w205],[w23,w47,w61,w82,w127,w153,w205],[w23,w47,w61,w82,w130,w205,w303],[w23,w47,w61,w82,w138,w199,w303]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_152 : t6_152.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_153 : BankTree := .block [[w23,w47,w61,w82,w138,w199,w316],[w23,w47,w61,w82,w145,w205,w303],[w23,w47,w61,w82,w149,w205,w301],[w23,w47,w61,w82,w153,w205,w301],[w23,w47,w61,w82,w161,w199,w301],[w23,w47,w61,w82,w199,w205,w301],[w23,w47,w61,w82,w199,w301,w307],[w23,w47,w61,w82,w199,w303,w311],[w23,w47,w61,w82,w205,w301],[w23,w47,w61,w82,w205,w303,w309],[w23,w47,w61,w82,w205,w303,w311],[w23,w47,w61,w83,w115,w153,w205],[w23,w47,w61,w84,w115,w153,w205],[w23,w47,w61,w85,w115,w199,w264],[w23,w47,w61,w85,w120,w153,w199],[w23,w47,w61,w86,w115,w153,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_153 : t6_153.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_151 : BankTree := .fork [w23,w47,w61,w82,w138,w199,w316] t6_152 t6_153
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_151 : t6_151.rows.all (refuses 5 t5_0)=true := by simp only [t6_151,BankTree.rows,List.all_append,ok_t6_152,ok_t6_153,Bool.true_and]
noncomputable def t6_147 : BankTree := .fork [w23,w47,w61,w82,w118,w153,w205] t6_148 t6_151
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_147 : t6_147.rows.all (refuses 5 t5_0)=true := by simp only [t6_147,BankTree.rows,List.all_append,ok_t6_148,ok_t6_151,Bool.true_and]
noncomputable def t6_156 : BankTree := .block [[w23,w47,w61,w87,w115,w205,w264],[w23,w47,w61,w87,w119,w153,w199],[w23,w47,w61,w88,w115,w153,w205],[w23,w47,w61,w89,w115,w153,w205],[w23,w47,w61,w92,w115,w153,w205],[w23,w47,w61,w93,w115,w205,w264],[w23,w47,w61,w99,w115,w149,w205],[w23,w47,w61,w99,w115,w192,w205],[w23,w47,w61,w99,w115,w205,w229],[w23,w47,w61,w99,w115,w205,w264],[w23,w47,w61,w99,w115,w205,w277],[w23,w47,w61,w99,w115,w205,w303],[w23,w47,w61,w99,w122,w199,w303],[w23,w47,w61,w104,w115,w153,w205],[w23,w47,w61,w104,w122,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_156 : t6_156.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_157 : BankTree := .block [[w23,w47,w61,w106,w115,w153,w205],[w23,w47,w61,w107,w115,w153,w199],[w23,w47,w61,w110,w115,w149,w205],[w23,w47,w61,w110,w115,w153,w204],[w23,w47,w61,w110,w115,w192,w205],[w23,w47,w61,w110,w115,w205,w229],[w23,w47,w61,w110,w115,w205,w264],[w23,w47,w61,w110,w115,w205,w298],[w23,w47,w61,w110,w115,w205,w303],[w23,w47,w61,w110,w121,w153,w199],[w23,w47,w61,w110,w122,w199,w303],[w23,w47,w61,w114,w115,w153,w205],[w23,w47,w61,w115,w120,w205,w264],[w23,w47,w61,w115,w122,w199,w260],[w23,w47,w61,w115,w122,w199,w263],[w23,w47,w61,w115,w122,w199,w277]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_157 : t6_157.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_155 : BankTree := .fork [w23,w47,w61,w106,w115,w153,w205] t6_156 t6_157
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_155 : t6_155.rows.all (refuses 5 t5_0)=true := by simp only [t6_155,BankTree.rows,List.all_append,ok_t6_156,ok_t6_157,Bool.true_and]
noncomputable def t6_159 : BankTree := .block [[w23,w47,w61,w115,w122,w199,w298],[w23,w47,w61,w115,w122,w205,w264],[w23,w47,w61,w115,w126,w205,w264],[w23,w47,w61,w115,w130,w205,w264],[w23,w47,w61,w115,w145,w205,w264],[w23,w47,w61,w115,w149,w205,w260],[w23,w47,w61,w115,w149,w205,w264],[w23,w47,w61,w115,w153,w205,w260],[w23,w47,w61,w115,w153,w205,w277],[w23,w47,w61,w115,w153,w205,w298],[w23,w47,w61,w115,w159,w205,w264],[w23,w47,w61,w115,w161,w199,w260],[w23,w47,w61,w115,w161,w199,w264],[w23,w47,w61,w115,w162,w205,w264],[w23,w47,w61,w115,w175,w205,w264],[w23,w47,w61,w115,w192,w205,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_159 : t6_159.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_160 : BankTree := .block [[w23,w47,w61,w115,w192,w205,w277],[w23,w47,w61,w115,w199,w205,w260],[w23,w47,w61,w115,w199,w205,w277],[w23,w47,w61,w115,w199,w205,w298],[w23,w47,w61,w115,w199,w264,w311],[w23,w47,w61,w115,w201,w205,w264],[w23,w47,w61,w115,w205,w206,w264],[w23,w47,w61,w115,w205,w213,w264],[w23,w47,w61,w115,w205,w218,w264],[w23,w47,w61,w115,w205,w222,w264],[w23,w47,w61,w115,w205,w224,w264],[w23,w47,w61,w115,w205,w229,w264],[w23,w47,w61,w115,w205,w229,w298],[w23,w47,w61,w115,w205,w250,w264],[w23,w47,w61,w115,w205,w252,w264],[w23,w47,w61,w115,w205,w260]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_160 : t6_160.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_158 : BankTree := .fork [w23,w47,w61,w115,w192,w205,w277] t6_159 t6_160
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_158 : t6_158.rows.all (refuses 5 t5_0)=true := by simp only [t6_158,BankTree.rows,List.all_append,ok_t6_159,ok_t6_160,Bool.true_and]
noncomputable def t6_154 : BankTree := .fork [w23,w47,w61,w115,w122,w199,w298] t6_155 t6_158
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_154 : t6_154.rows.all (refuses 5 t5_0)=true := by simp only [t6_154,BankTree.rows,List.all_append,ok_t6_155,ok_t6_158,Bool.true_and]
noncomputable def t6_146 : BankTree := .fork [w23,w47,w61,w87,w115,w205,w264] t6_147 t6_154
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_146 : t6_146.rows.all (refuses 5 t5_0)=true := by simp only [t6_146,BankTree.rows,List.all_append,ok_t6_147,ok_t6_154,Bool.true_and]
noncomputable def t6_130 : BankTree := .fork [w23,w47,w61,w82,w115,w153,w204] t6_131 t6_146
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_130 : t6_130.rows.all (refuses 5 t5_0)=true := by simp only [t6_130,BankTree.rows,List.all_append,ok_t6_131,ok_t6_146,Bool.true_and]
noncomputable def t6_165 : BankTree := .block [[w23,w47,w61,w115,w205,w264,w267],[w23,w47,w61,w115,w205,w264,w274],[w23,w47,w61,w115,w205,w264,w277],[w23,w47,w61,w115,w205,w264,w283],[w23,w47,w61,w115,w205,w264,w284],[w23,w47,w61,w115,w205,w264,w286],[w23,w47,w61,w115,w205,w264,w287],[w23,w47,w61,w115,w205,w264,w298],[w23,w47,w61,w115,w205,w264,w303],[w23,w47,w61,w115,w205,w264,w306],[w23,w47,w61,w115,w205,w264,w309],[w23,w47,w61,w115,w205,w264,w311],[w23,w47,w61,w115,w205,w277],[w23,w47,w61,w115,w205,w298],[w23,w47,w61,w120,w122,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_165 : t6_165.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_166 : BankTree := .block [[w23,w47,w61,w122,w126,w199,w264],[w23,w47,w61,w122,w130,w199,w264],[w23,w47,w61,w122,w145,w199,w264],[w23,w47,w61,w122,w199,w264,w303],[w23,w47,w61,w122,w199,w264,w306],[w23,w47,w62,w82,w115,w153,w205],[w23,w47,w63,w82,w115,w153,w205],[w23,w47,w64,w82,w115,w153,w205],[w23,w47,w64,w87,w115,w153,w199],[w23,w47,w65,w82,w115,w205,w229],[w23,w47,w65,w82,w118,w153,w199],[w23,w47,w65,w86,w115,w153,w199],[w23,w47,w65,w110,w115,w153,w205],[w23,w47,w66,w82,w115,w153,w205],[w23,w47,w70,w82,w115,w153,w205],[w23,w47,w72,w82,w115,w205,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_166 : t6_166.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_164 : BankTree := .fork [w23,w47,w61,w122,w126,w199,w264] t6_165 t6_166
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_164 : t6_164.rows.all (refuses 5 t5_0)=true := by simp only [t6_164,BankTree.rows,List.all_append,ok_t6_165,ok_t6_166,Bool.true_and]
noncomputable def t6_168 : BankTree := .block [[w23,w47,w72,w110,w115,w153,w205],[w23,w47,w77,w82,w115,w205,w229],[w23,w47,w79,w82,w115,w153,w205],[w23,w47,w79,w82,w122,w153,w199],[w23,w47,w80,w82,w115,w205,w229],[w23,w47,w81,w115,w122,w199,w229],[w23,w47,w82,w85,w115,w199,w229],[w23,w47,w82,w87,w115,w205,w229],[w23,w47,w82,w93,w115,w205,w229],[w23,w47,w82,w99,w115,w205,w229],[w23,w47,w82,w108,w115,w153,w205],[w23,w47,w82,w110,w115,w205,w229],[w23,w47,w82,w115,w120,w205,w229],[w23,w47,w82,w115,w122,w199,w226],[w23,w47,w82,w115,w122,w205,w229],[w23,w47,w82,w115,w126,w205,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_168 : t6_168.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_169 : BankTree := .block [[w23,w47,w82,w115,w130,w205,w229],[w23,w47,w82,w115,w145,w205,w229],[w23,w47,w82,w115,w149,w205,w226],[w23,w47,w82,w115,w149,w205,w229],[w23,w47,w82,w115,w153,w205,w226],[w23,w47,w82,w115,w157,w205,w229],[w23,w47,w82,w115,w161,w199,w226],[w23,w47,w82,w115,w161,w199,w229],[w23,w47,w82,w115,w162,w205,w229],[w23,w47,w82,w115,w175,w205,w229],[w23,w47,w82,w115,w192,w205,w229],[w23,w47,w82,w115,w199,w205,w226],[w23,w47,w82,w115,w199,w229,w311],[w23,w47,w82,w115,w201,w205,w229],[w23,w47,w82,w115,w205,w206,w229],[w23,w47,w82,w115,w205,w213,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_169 : t6_169.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_167 : BankTree := .fork [w23,w47,w82,w115,w130,w205,w229] t6_168 t6_169
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_167 : t6_167.rows.all (refuses 5 t5_0)=true := by simp only [t6_167,BankTree.rows,List.all_append,ok_t6_168,ok_t6_169,Bool.true_and]
noncomputable def t6_163 : BankTree := .fork [w23,w47,w72,w110,w115,w153,w205] t6_164 t6_167
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_163 : t6_163.rows.all (refuses 5 t5_0)=true := by simp only [t6_163,BankTree.rows,List.all_append,ok_t6_164,ok_t6_167,Bool.true_and]
noncomputable def t6_172 : BankTree := .block [[w23,w47,w82,w115,w205,w218,w229],[w23,w47,w82,w115,w205,w222,w229],[w23,w47,w82,w115,w205,w224,w229],[w23,w47,w82,w115,w205,w226],[w23,w47,w82,w115,w205,w229,w232],[w23,w47,w82,w115,w205,w229,w240],[w23,w47,w82,w115,w205,w229,w244],[w23,w47,w82,w115,w205,w229,w250],[w23,w47,w82,w115,w205,w229,w251],[w23,w47,w82,w115,w205,w229,w252],[w23,w47,w82,w115,w205,w229,w253],[w23,w47,w82,w115,w205,w229,w264],[w23,w47,w82,w115,w205,w229,w283],[w23,w47,w82,w115,w205,w229,w286],[w23,w47,w82,w115,w205,w229,w298]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_172 : t6_172.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_173 : BankTree := .block [[w23,w47,w82,w115,w205,w229,w303],[w23,w47,w82,w115,w205,w229,w309],[w23,w47,w82,w115,w205,w229,w311],[w23,w47,w82,w115,w205,w229,w312],[w23,w47,w82,w120,w122,w199,w229],[w23,w47,w82,w122,w126,w199,w229],[w23,w47,w82,w122,w130,w199,w229],[w23,w47,w82,w122,w145,w199,w229],[w23,w47,w82,w122,w199,w229,w303],[w23,w47,w82,w122,w199,w229,w312],[w23,w47,w99,w115,w122,w199,w229],[w23,w47,w99,w115,w153,w205,w229],[w23,w47,w99,w115,w199,w205,w229],[w23,w47,w99,w115,w205,w229],[w23,w47,w109,w115,w122,w153,w199],[w23,w47,w110,w115,w122,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_173 : t6_173.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_171 : BankTree := .fork [w23,w47,w82,w115,w205,w229,w303] t6_172 t6_173
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_171 : t6_171.rows.all (refuses 5 t5_0)=true := by simp only [t6_171,BankTree.rows,List.all_append,ok_t6_172,ok_t6_173,Bool.true_and]
noncomputable def t6_175 : BankTree := .block [[w23,w47,w110,w115,w126,w153,w205],[w23,w47,w110,w115,w153,w205,w229],[w23,w47,w110,w115,w153,w205,w250],[w23,w47,w110,w115,w153,w205,w252],[w23,w47,w110,w115,w199,w205,w229],[w23,w47,w110,w115,w205,w229],[w23,w47,w110,w122,w126,w153,w199],[w23,w47,w115,w122,w199,w229,w264],[w23,w47,w115,w122,w199,w229,w298],[w23,w47,w115,w153,w205,w229,w264],[w23,w47,w115,w153,w205,w229,w298],[w23,w47,w115,w199,w205,w229,w264],[w23,w47,w115,w199,w205,w229,w298],[w23,w47,w115,w205,w229,w264],[w23,w47,w115,w205,w229,w298],[w23,w48,w61,w82,w115,w153,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_175 : t6_175.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_176 : BankTree := .block [[w23,w49,w61,w99,w115,w153,w205],[w23,w50,w61,w82,w115,w153,w205],[w23,w50,w65,w82,w115,w153,w199],[w23,w51,w61,w82,w115,w153,w205],[w23,w52,w61,w82,w115,w192,w205],[w23,w52,w61,w99,w115,w153,w205],[w23,w54,w61,w99,w115,w153,w205],[w23,w54,w61,w99,w122,w153,w199],[w23,w55,w61,w99,w115,w153,w199],[w23,w58,w61,w82,w115,w153,w205],[w23,w58,w61,w82,w122,w153,w199],[w23,w59,w61,w99,w115,w153,w205],[w23,w60,w61,w99,w115,w153,w199],[w23,w61,w65,w99,w115,w153,w205],[w23,w61,w72,w99,w115,w153,w205],[w23,w61,w75,w82,w115,w153,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_176 : t6_176.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_174 : BankTree := .fork [w23,w49,w61,w99,w115,w153,w205] t6_175 t6_176
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_174 : t6_174.rows.all (refuses 5 t5_0)=true := by simp only [t6_174,BankTree.rows,List.all_append,ok_t6_175,ok_t6_176,Bool.true_and]
noncomputable def t6_170 : BankTree := .fork [w23,w47,w110,w115,w126,w153,w205] t6_171 t6_174
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_170 : t6_170.rows.all (refuses 5 t5_0)=true := by simp only [t6_170,BankTree.rows,List.all_append,ok_t6_171,ok_t6_174,Bool.true_and]
noncomputable def t6_162 : BankTree := .fork [w23,w47,w82,w115,w205,w218,w229] t6_163 t6_170
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_162 : t6_162.rows.all (refuses 5 t5_0)=true := by simp only [t6_162,BankTree.rows,List.all_append,ok_t6_163,ok_t6_170,Bool.true_and]
noncomputable def t6_180 : BankTree := .block [[w23,w61,w77,w99,w115,w153,w205],[w23,w61,w80,w99,w115,w153,w205],[w23,w61,w82,w97,w115,w153,w205],[w23,w61,w82,w99,w115,w149,w205],[w23,w61,w82,w99,w115,w192,w205],[w23,w61,w82,w99,w115,w205,w229],[w23,w61,w82,w99,w115,w205,w264],[w23,w61,w82,w99,w115,w205,w277],[w23,w61,w82,w99,w115,w205,w303],[w23,w61,w82,w99,w122,w199,w303],[w23,w61,w82,w115,w122,w190,w199],[w23,w61,w82,w115,w145,w192,w205],[w23,w61,w82,w115,w149,w190,w205],[w23,w61,w82,w115,w153,w190,w205],[w23,w61,w82,w115,w161,w190,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_180 : t6_180.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_181 : BankTree := .block [[w23,w61,w82,w115,w190,w199,w205],[w23,w61,w82,w115,w190,w205],[w23,w61,w82,w115,w192,w205,w222],[w23,w61,w82,w115,w192,w205,w224],[w23,w61,w82,w122,w145,w192,w199],[w23,w61,w85,w99,w115,w153,w199],[w23,w61,w87,w99,w115,w153,w205],[w23,w61,w93,w99,w115,w153,w205],[w23,w61,w98,w115,w122,w153,w199],[w23,w61,w99,w100,w115,w153,w205],[w23,w61,w99,w102,w115,w153,w205],[w23,w61,w99,w110,w115,w153,w205],[w23,w61,w99,w114,w115,w153,w205],[w23,w61,w99,w115,w120,w153,w205],[w23,w61,w99,w115,w122,w149,w199],[w23,w61,w99,w115,w122,w153,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_181 : t6_181.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_179 : BankTree := .fork [w23,w61,w82,w115,w190,w199,w205] t6_180 t6_181
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_179 : t6_179.rows.all (refuses 5 t5_0)=true := by simp only [t6_179,BankTree.rows,List.all_append,ok_t6_180,ok_t6_181,Bool.true_and]
noncomputable def t6_183 : BankTree := .block [[w23,w61,w99,w115,w122,w175,w199],[w23,w61,w99,w115,w122,w192,w199],[w23,w61,w99,w115,w122,w199,w229],[w23,w61,w99,w115,w122,w199,w264],[w23,w61,w99,w115,w122,w199,w277],[w23,w61,w99,w115,w122,w199,w303],[w23,w61,w99,w115,w126,w153,w205],[w23,w61,w99,w115,w130,w153,w205],[w23,w61,w99,w115,w138,w153,w199],[w23,w61,w99,w115,w145,w153,w205],[w23,w61,w99,w115,w147,w153,w205],[w23,w61,w99,w115,w149,w153,w205],[w23,w61,w99,w115,w149,w161,w199],[w23,w61,w99,w115,w149,w199,w205],[w23,w61,w99,w115,w149,w205],[w23,w61,w99,w115,w153,w161,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_183 : t6_183.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_184 : BankTree := .block [[w23,w61,w99,w115,w153,w162,w205],[w23,w61,w99,w115,w153,w175,w205],[w23,w61,w99,w115,w153,w192,w205],[w23,w61,w99,w115,w153,w199,w218],[w23,w61,w99,w115,w153,w199,w311],[w23,w61,w99,w115,w153,w201,w205],[w23,w61,w99,w115,w153,w205,w206],[w23,w61,w99,w115,w153,w205,w213],[w23,w61,w99,w115,w153,w205,w218],[w23,w61,w99,w115,w153,w205,w222],[w23,w61,w99,w115,w153,w205,w224],[w23,w61,w99,w115,w153,w205,w229],[w23,w61,w99,w115,w153,w205,w250],[w23,w61,w99,w115,w153,w205,w252],[w23,w61,w99,w115,w153,w205,w264],[w23,w61,w99,w115,w153,w205,w277]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_184 : t6_184.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_182 : BankTree := .fork [w23,w61,w99,w115,w153,w162,w205] t6_183 t6_184
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_182 : t6_182.rows.all (refuses 5 t5_0)=true := by simp only [t6_182,BankTree.rows,List.all_append,ok_t6_183,ok_t6_184,Bool.true_and]
noncomputable def t6_178 : BankTree := .fork [w23,w61,w99,w115,w122,w175,w199] t6_179 t6_182
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_178 : t6_178.rows.all (refuses 5 t5_0)=true := by simp only [t6_178,BankTree.rows,List.all_append,ok_t6_179,ok_t6_182,Bool.true_and]
noncomputable def t6_187 : BankTree := .block [[w23,w61,w99,w115,w153,w205,w283],[w23,w61,w99,w115,w153,w205,w286],[w23,w61,w99,w115,w153,w205,w291],[w23,w61,w99,w115,w153,w205,w292],[w23,w61,w99,w115,w153,w205,w303],[w23,w61,w99,w115,w153,w205,w309],[w23,w61,w99,w115,w153,w205,w311],[w23,w61,w99,w115,w175,w199,w205],[w23,w61,w99,w115,w192,w199,w205],[w23,w61,w99,w115,w192,w205],[w23,w61,w99,w115,w199,w205,w229],[w23,w61,w99,w115,w199,w205,w264],[w23,w61,w99,w115,w199,w205,w277],[w23,w61,w99,w115,w199,w205,w303],[w23,w61,w99,w115,w205,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_187 : t6_187.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_188 : BankTree := .block [[w23,w61,w99,w115,w205,w264],[w23,w61,w99,w115,w205,w277],[w23,w61,w99,w115,w205,w303],[w23,w61,w99,w120,w122,w153,w199],[w23,w61,w99,w122,w126,w153,w199],[w23,w61,w99,w122,w130,w153,w199],[w23,w61,w99,w122,w145,w153,w199],[w23,w61,w99,w122,w147,w153,w199],[w23,w61,w99,w122,w153,w199,w303],[w23,w61,w99,w122,w199,w303],[w23,w61,w99,w130,w138,w153,w199],[w23,w61,w99,w130,w153,w199,w205],[w24,w47,w61,w82,w115,w153,w205],[w25,w47,w61,w82,w115,w153,w205],[w26,w47,w61,w82,w115,w153,w205],[w27,w47,w61,w82,w115,w153,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_188 : t6_188.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_186 : BankTree := .fork [w23,w61,w99,w115,w205,w264] t6_187 t6_188
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_186 : t6_186.rows.all (refuses 5 t5_0)=true := by simp only [t6_186,BankTree.rows,List.all_append,ok_t6_187,ok_t6_188,Bool.true_and]
noncomputable def t6_190 : BankTree := .block [[w28,w35,w61,w99,w115,w153,w199],[w29,w47,w61,w82,w115,w153,w205],[w31,w47,w61,w82,w115,w149,w199],[w31,w47,w61,w82,w115,w153,w199],[w31,w47,w61,w82,w115,w153,w205],[w31,w47,w61,w82,w115,w153,w211],[w31,w47,w61,w82,w115,w153,w217],[w31,w47,w61,w82,w115,w172,w199],[w31,w47,w61,w82,w115,w175,w199],[w31,w47,w61,w82,w115,w192,w199],[w31,w47,w61,w82,w115,w199,w229],[w31,w47,w61,w82,w115,w199,w264],[w31,w47,w61,w82,w115,w199,w303],[w31,w47,w61,w82,w127,w153,w199],[w31,w47,w61,w82,w130,w153,w199],[w31,w47,w61,w92,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_190 : t6_190.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_191 : BankTree := .block [[w31,w47,w61,w99,w115,w153,w199],[w31,w47,w61,w110,w115,w153,w199],[w31,w47,w61,w115,w153,w199,w264],[w31,w47,w61,w115,w199,w264],[w31,w47,w70,w82,w115,w153,w199],[w31,w47,w82,w115,w153,w199,w229],[w31,w47,w82,w115,w199,w229],[w31,w61,w82,w99,w115,w153,w199],[w31,w61,w82,w115,w145,w153,w199],[w31,w61,w99,w115,w153,w199],[w32,w47,w61,w82,w115,w153,w199],[w33,w47,w61,w82,w115,w153,w199],[w33,w47,w61,w82,w115,w192,w199],[w34,w47,w61,w82,w115,w153,w199],[w34,w47,w61,w110,w115,w153,w199],[w35,w47,w52,w61,w115,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_191 : t6_191.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_189 : BankTree := .fork [w31,w47,w61,w99,w115,w153,w199] t6_190 t6_191
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_189 : t6_189.rows.all (refuses 5 t5_0)=true := by simp only [t6_189,BankTree.rows,List.all_append,ok_t6_190,ok_t6_191,Bool.true_and]
noncomputable def t6_185 : BankTree := .fork [w28,w35,w61,w99,w115,w153,w199] t6_186 t6_189
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_185 : t6_185.rows.all (refuses 5 t5_0)=true := by simp only [t6_185,BankTree.rows,List.all_append,ok_t6_186,ok_t6_189,Bool.true_and]
noncomputable def t6_177 : BankTree := .fork [w23,w61,w99,w115,w153,w205,w283] t6_178 t6_185
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_177 : t6_177.rows.all (refuses 5 t5_0)=true := by simp only [t6_177,BankTree.rows,List.all_append,ok_t6_178,ok_t6_185,Bool.true_and]
noncomputable def t6_161 : BankTree := .fork [w23,w61,w77,w99,w115,w153,w205] t6_162 t6_177
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_161 : t6_161.rows.all (refuses 5 t5_0)=true := by simp only [t6_161,BankTree.rows,List.all_append,ok_t6_162,ok_t6_177,Bool.true_and]
noncomputable def t6_129 : BankTree := .fork [w23,w47,w61,w115,w205,w264,w267] t6_130 t6_161
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_129 : t6_129.rows.all (refuses 5 t5_0)=true := by simp only [t6_129,BankTree.rows,List.all_append,ok_t6_130,ok_t6_161,Bool.true_and]
noncomputable def t6_197 : BankTree := .block [[w35,w47,w52,w82,w115,w199,w229],[w35,w47,w54,w61,w82,w153,w309],[w35,w47,w61,w65,w115,w199,w264],[w35,w47,w61,w81,w115,w153,w199],[w35,w47,w61,w82,w115,w149,w199],[w35,w47,w61,w82,w115,w149,w201],[w35,w47,w61,w82,w115,w149,w205],[w35,w47,w61,w82,w115,w149,w250],[w35,w47,w61,w82,w115,w150,w199],[w35,w47,w61,w82,w115,w151,w199],[w35,w47,w61,w82,w115,w152,w199],[w35,w47,w61,w82,w115,w153,w199],[w35,w47,w61,w82,w115,w153,w200],[w35,w47,w61,w82,w115,w153,w202],[w35,w47,w61,w82,w115,w153,w203]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_197 : t6_197.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_198 : BankTree := .block [[w35,w47,w61,w82,w115,w153,w207],[w35,w47,w61,w82,w115,w153,w211],[w35,w47,w61,w82,w115,w153,w246],[w35,w47,w61,w82,w115,w153,w282],[w35,w47,w61,w82,w115,w154,w199],[w35,w47,w61,w82,w115,w155,w199],[w35,w47,w61,w82,w115,w156,w199],[w35,w47,w61,w82,w115,w158,w199],[w35,w47,w61,w82,w115,w160,w199],[w35,w47,w61,w82,w115,w163,w199],[w35,w47,w61,w82,w115,w164,w199],[w35,w47,w61,w82,w115,w167,w199],[w35,w47,w61,w82,w115,w169,w199],[w35,w47,w61,w82,w115,w172,w199],[w35,w47,w61,w82,w115,w190,w199],[w35,w47,w61,w82,w115,w192,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_198 : t6_198.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_196 : BankTree := .fork [w35,w47,w61,w82,w115,w153,w207] t6_197 t6_198
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_196 : t6_196.rows.all (refuses 5 t5_0)=true := by simp only [t6_196,BankTree.rows,List.all_append,ok_t6_197,ok_t6_198,Bool.true_and]
noncomputable def t6_200 : BankTree := .block [[w35,w47,w61,w82,w115,w193,w199],[w35,w47,w61,w82,w115,w196,w199],[w35,w47,w61,w82,w115,w197,w199],[w35,w47,w61,w82,w115,w199,w225],[w35,w47,w61,w82,w115,w199,w226],[w35,w47,w61,w82,w115,w199,w240],[w35,w47,w61,w82,w115,w199,w244],[w35,w47,w61,w82,w115,w199,w258],[w35,w47,w61,w82,w115,w199,w260],[w35,w47,w61,w82,w115,w199,w274],[w35,w47,w61,w82,w115,w199,w277],[w35,w47,w61,w82,w115,w199,w298],[w35,w47,w61,w82,w115,w199,w301],[w35,w47,w61,w82,w115,w199,w306],[w35,w47,w61,w82,w115,w199,w312],[w35,w47,w61,w82,w115,w199,w316]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_200 : t6_200.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_201 : BankTree := .block [[w35,w47,w61,w82,w115,w199,w325],[w35,w47,w61,w82,w115,w205,w229],[w35,w47,w61,w82,w115,w205,w264],[w35,w47,w61,w82,w115,w205,w303],[w35,w47,w61,w82,w116,w153,w199],[w35,w47,w61,w82,w117,w153,w199],[w35,w47,w61,w82,w118,w153,w199],[w35,w47,w61,w82,w119,w153,w199],[w35,w47,w61,w82,w122,w199,w303],[w35,w47,w61,w82,w123,w153,w199],[w35,w47,w61,w82,w125,w153,w199],[w35,w47,w61,w82,w127,w153,w199],[w35,w47,w61,w82,w130,w149,w199],[w35,w47,w61,w82,w130,w175,w199],[w35,w47,w61,w82,w130,w192,w199],[w35,w47,w61,w82,w130,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_201 : t6_201.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_199 : BankTree := .fork [w35,w47,w61,w82,w115,w199,w325] t6_200 t6_201
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_199 : t6_199.rows.all (refuses 5 t5_0)=true := by simp only [t6_199,BankTree.rows,List.all_append,ok_t6_200,ok_t6_201,Bool.true_and]
noncomputable def t6_195 : BankTree := .fork [w35,w47,w61,w82,w115,w193,w199] t6_196 t6_199
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_195 : t6_195.rows.all (refuses 5 t5_0)=true := by simp only [t6_195,BankTree.rows,List.all_append,ok_t6_196,ok_t6_199,Bool.true_and]
noncomputable def t6_204 : BankTree := .block [[w35,w47,w61,w82,w130,w199,w264],[w35,w47,w61,w82,w130,w199,w303],[w35,w47,w61,w82,w130,w199,w316],[w35,w47,w61,w82,w138,w199,w303],[w35,w47,w61,w82,w145,w199,w303],[w35,w47,w61,w82,w149,w199,w301],[w35,w47,w61,w82,w153,w199,w301],[w35,w47,w61,w82,w199,w301],[w35,w47,w61,w82,w199,w303,w309],[w35,w47,w61,w83,w115,w153,w199],[w35,w47,w61,w86,w115,w153,w199],[w35,w47,w61,w87,w115,w199,w264],[w35,w47,w61,w88,w115,w153,w199],[w35,w47,w61,w89,w115,w153,w199],[w35,w47,w61,w92,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_204 : t6_204.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_205 : BankTree := .block [[w35,w47,w61,w99,w115,w149,w199],[w35,w47,w61,w99,w115,w153,w205],[w35,w47,w61,w99,w115,w175,w199],[w35,w47,w61,w99,w115,w192,w199],[w35,w47,w61,w99,w115,w199,w229],[w35,w47,w61,w99,w115,w199,w264],[w35,w47,w61,w99,w115,w199,w277],[w35,w47,w61,w99,w115,w199,w303],[w35,w47,w61,w99,w130,w153,w199],[w35,w47,w61,w104,w115,w153,w199],[w35,w47,w61,w106,w115,w153,w199],[w35,w47,w61,w110,w115,w149,w199],[w35,w47,w61,w110,w115,w153,w205],[w35,w47,w61,w110,w115,w175,w199],[w35,w47,w61,w110,w115,w192,w199],[w35,w47,w61,w110,w115,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_205 : t6_205.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_203 : BankTree := .fork [w35,w47,w61,w99,w115,w149,w199] t6_204 t6_205
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_203 : t6_203.rows.all (refuses 5 t5_0)=true := by simp only [t6_203,BankTree.rows,List.all_append,ok_t6_204,ok_t6_205,Bool.true_and]
noncomputable def t6_207 : BankTree := .block [[w35,w47,w61,w110,w115,w199,w264],[w35,w47,w61,w110,w115,w199,w298],[w35,w47,w61,w110,w115,w199,w303],[w35,w47,w61,w110,w130,w153,w199],[w35,w47,w61,w114,w115,w153,w199],[w35,w47,w61,w115,w120,w199,w264],[w35,w47,w61,w115,w122,w199,w264],[w35,w47,w61,w115,w149,w199,w260],[w35,w47,w61,w115,w153,w199,w260],[w35,w47,w61,w115,w153,w205,w264],[w35,w47,w61,w115,w199,w205,w264],[w35,w47,w61,w115,w199,w260],[w35,w47,w61,w115,w199,w264,w283],[w35,w47,w61,w115,w205,w264],[w35,w47,w62,w82,w115,w153,w199],[w35,w47,w64,w82,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_207 : t6_207.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_208 : BankTree := .block [[w35,w47,w65,w82,w115,w199,w229],[w35,w47,w65,w110,w115,w153,w199],[w35,w47,w66,w82,w115,w153,w199],[w35,w47,w70,w82,w115,w153,w199],[w35,w47,w72,w110,w115,w153,w199],[w35,w47,w74,w110,w115,w153,w199],[w35,w47,w77,w82,w115,w199,w229],[w35,w47,w79,w82,w115,w153,w199],[w35,w47,w82,w87,w115,w199,w229],[w35,w47,w82,w108,w115,w153,w199],[w35,w47,w82,w110,w115,w199,w229],[w35,w47,w82,w115,w122,w199,w229],[w35,w47,w82,w115,w126,w199,w229],[w35,w47,w82,w115,w149,w199,w226],[w35,w47,w82,w115,w153,w199,w226],[w35,w47,w82,w115,w153,w205,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_208 : t6_208.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_206 : BankTree := .fork [w35,w47,w65,w82,w115,w199,w229] t6_207 t6_208
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_206 : t6_206.rows.all (refuses 5 t5_0)=true := by simp only [t6_206,BankTree.rows,List.all_append,ok_t6_207,ok_t6_208,Bool.true_and]
noncomputable def t6_202 : BankTree := .fork [w35,w47,w61,w110,w115,w199,w264] t6_203 t6_206
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_202 : t6_202.rows.all (refuses 5 t5_0)=true := by simp only [t6_202,BankTree.rows,List.all_append,ok_t6_203,ok_t6_206,Bool.true_and]
noncomputable def t6_194 : BankTree := .fork [w35,w47,w61,w82,w130,w199,w264] t6_195 t6_202
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_194 : t6_194.rows.all (refuses 5 t5_0)=true := by simp only [t6_194,BankTree.rows,List.all_append,ok_t6_195,ok_t6_202,Bool.true_and]
noncomputable def t6_212 : BankTree := .block [[w35,w47,w82,w115,w199,w205,w229],[w35,w47,w82,w115,w199,w226],[w35,w47,w82,w115,w199,w229,w250],[w35,w47,w82,w115,w205,w229],[w35,w47,w110,w115,w126,w153,w199],[w35,w47,w110,w115,w153,w199,w229],[w35,w47,w110,w115,w153,w199,w250],[w35,w47,w110,w115,w199,w229],[w35,w48,w61,w82,w115,w153,w199],[w35,w49,w61,w99,w115,w153,w199],[w35,w50,w61,w82,w115,w153,w199],[w35,w51,w61,w82,w115,w153,w199],[w35,w52,w61,w82,w115,w192,w199],[w35,w52,w61,w99,w115,w153,w199],[w35,w53,w61,w99,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_212 : t6_212.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_213 : BankTree := .block [[w35,w54,w61,w99,w115,w153,w199],[w35,w58,w61,w82,w115,w153,w199],[w35,w59,w61,w99,w115,w153,w199],[w35,w61,w65,w99,w115,w153,w199],[w35,w61,w72,w99,w115,w153,w199],[w35,w61,w74,w99,w115,w153,w199],[w35,w61,w75,w82,w115,w153,w199],[w35,w61,w77,w99,w115,w153,w199],[w35,w61,w80,w99,w115,w153,w199],[w35,w61,w82,w97,w115,w153,w199],[w35,w61,w82,w99,w115,w149,w199],[w35,w61,w82,w99,w115,w153,w205],[w35,w61,w82,w99,w115,w175,w199],[w35,w61,w82,w99,w115,w192,w199],[w35,w61,w82,w99,w115,w199,w229],[w35,w61,w82,w99,w115,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_213 : t6_213.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_211 : BankTree := .fork [w35,w54,w61,w99,w115,w153,w199] t6_212 t6_213
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_211 : t6_211.rows.all (refuses 5 t5_0)=true := by simp only [t6_211,BankTree.rows,List.all_append,ok_t6_212,ok_t6_213,Bool.true_and]
noncomputable def t6_215 : BankTree := .block [[w35,w61,w82,w99,w115,w199,w277],[w35,w61,w82,w99,w115,w199,w303],[w35,w61,w82,w99,w130,w153,w199],[w35,w61,w82,w115,w145,w192,w199],[w35,w61,w82,w115,w149,w190,w199],[w35,w61,w82,w115,w153,w190,w199],[w35,w61,w82,w115,w190,w199],[w35,w61,w82,w115,w192,w199,w222],[w35,w61,w87,w99,w115,w153,w199],[w35,w61,w93,w99,w115,w153,w199],[w35,w61,w96,w99,w115,w153,w199],[w35,w61,w99,w100,w115,w153,w199],[w35,w61,w99,w102,w115,w153,w199],[w35,w61,w99,w103,w115,w153,w199],[w35,w61,w99,w110,w115,w153,w199],[w35,w61,w99,w114,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_215 : t6_215.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_216 : BankTree := .block [[w35,w61,w99,w115,w120,w153,w199],[w35,w61,w99,w115,w122,w153,w199],[w35,w61,w99,w115,w126,w153,w199],[w35,w61,w99,w115,w130,w153,w199],[w35,w61,w99,w115,w138,w153,w199],[w35,w61,w99,w115,w145,w153,w199],[w35,w61,w99,w115,w147,w153,w199],[w35,w61,w99,w115,w149,w153,w199],[w35,w61,w99,w115,w149,w199],[w35,w61,w99,w115,w153,w162,w199],[w35,w61,w99,w115,w153,w175,w199],[w35,w61,w99,w115,w153,w182,w199],[w35,w61,w99,w115,w153,w192,w199],[w35,w61,w99,w115,w153,w199,w201],[w35,w61,w99,w115,w153,w199,w205],[w35,w61,w99,w115,w153,w199,w213]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_216 : t6_216.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_214 : BankTree := .fork [w35,w61,w99,w115,w120,w153,w199] t6_215 t6_216
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_214 : t6_214.rows.all (refuses 5 t5_0)=true := by simp only [t6_214,BankTree.rows,List.all_append,ok_t6_215,ok_t6_216,Bool.true_and]
noncomputable def t6_210 : BankTree := .fork [w35,w61,w82,w99,w115,w199,w277] t6_211 t6_214
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_210 : t6_210.rows.all (refuses 5 t5_0)=true := by simp only [t6_210,BankTree.rows,List.all_append,ok_t6_211,ok_t6_214,Bool.true_and]
noncomputable def t6_219 : BankTree := .block [[w35,w61,w99,w115,w153,w199,w218],[w35,w61,w99,w115,w153,w199,w222],[w35,w61,w99,w115,w153,w199,w229],[w35,w61,w99,w115,w153,w199,w250],[w35,w61,w99,w115,w153,w199,w264],[w35,w61,w99,w115,w153,w199,w277],[w35,w61,w99,w115,w153,w199,w283],[w35,w61,w99,w115,w153,w199,w291],[w35,w61,w99,w115,w153,w199,w303],[w35,w61,w99,w115,w153,w199,w309],[w35,w61,w99,w115,w153,w205],[w35,w61,w99,w115,w175,w199],[w35,w61,w99,w115,w192,w199],[w35,w61,w99,w115,w199,w229],[w35,w61,w99,w115,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_219 : t6_219.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_220 : BankTree := .block [[w35,w61,w99,w115,w199,w277],[w35,w61,w99,w115,w199,w303],[w35,w61,w99,w130,w153,w199],[w36,w47,w61,w82,w115,w153,w205],[w37,w47,w61,w82,w115,w153,w205],[w40,w47,w61,w82,w115,w153,w199],[w41,w47,w61,w82,w115,w153,w199],[w42,w47,w61,w82,w115,w153,w205],[w43,w47,w61,w82,w115,w153,w205],[w44,w47,w61,w82,w115,w153,w199],[w45,w47,w61,w82,w115,w153,w199],[w47,w54,w61,w82,w122,w175,w199],[w47,w54,w61,w82,w130,w153,w205],[w47,w54,w61,w82,w138,w153,w199],[w47,w55,w61,w82,w115,w175,w199],[w47,w55,w61,w82,w130,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_220 : t6_220.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_218 : BankTree := .fork [w35,w61,w99,w115,w199,w277] t6_219 t6_220
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_218 : t6_218.rows.all (refuses 5 t5_0)=true := by simp only [t6_218,BankTree.rows,List.all_append,ok_t6_219,ok_t6_220,Bool.true_and]
noncomputable def t6_222 : BankTree := .block [[w47,w56,w61,w82,w115,w153,w205],[w47,w56,w61,w82,w122,w153,w199],[w47,w57,w61,w82,w115,w153,w199],[w47,w60,w61,w82,w115,w175,w199],[w47,w60,w61,w82,w130,w153,w199],[w47,w61,w68,w82,w115,w153,w205],[w47,w61,w69,w82,w115,w153,w199],[w47,w61,w70,w82,w115,w153,w205],[w47,w61,w72,w82,w115,w149,w205],[w47,w61,w72,w82,w115,w192,w205],[w47,w61,w72,w82,w115,w205,w229],[w47,w61,w72,w82,w115,w205,w264],[w47,w61,w72,w82,w115,w205,w303],[w47,w61,w72,w82,w122,w199,w303],[w47,w61,w72,w99,w115,w153,w205],[w47,w61,w72,w110,w115,w153,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_222 : t6_222.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_223 : BankTree := .block [[w47,w61,w72,w115,w122,w199,w264],[w47,w61,w72,w115,w153,w205,w264],[w47,w61,w72,w115,w199,w205,w264],[w47,w61,w72,w115,w205,w264],[w47,w61,w74,w82,w115,w153,w205],[w47,w61,w81,w115,w122,w175,w199],[w47,w61,w81,w115,w138,w153,w199],[w47,w61,w81,w122,w130,w153,w199],[w47,w61,w81,w130,w138,w153,w199],[w47,w61,w82,w85,w115,w175,w199],[w47,w61,w82,w85,w130,w153,w199],[w47,w61,w82,w91,w115,w153,w205],[w47,w61,w82,w95,w115,w153,w199],[w47,w61,w82,w115,w122,w153,w211],[w47,w61,w82,w115,w122,w169,w199],[w47,w61,w82,w115,w122,w172,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_223 : t6_223.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_221 : BankTree := .fork [w47,w61,w72,w115,w122,w199,w264] t6_222 t6_223
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_221 : t6_221.rows.all (refuses 5 t5_0)=true := by simp only [t6_221,BankTree.rows,List.all_append,ok_t6_222,ok_t6_223,Bool.true_and]
noncomputable def t6_217 : BankTree := .fork [w47,w56,w61,w82,w115,w153,w205] t6_218 t6_221
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_217 : t6_217.rows.all (refuses 5 t5_0)=true := by simp only [t6_217,BankTree.rows,List.all_append,ok_t6_218,ok_t6_221,Bool.true_and]
noncomputable def t6_209 : BankTree := .fork [w35,w61,w99,w115,w153,w199,w218] t6_210 t6_217
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_209 : t6_209.rows.all (refuses 5 t5_0)=true := by simp only [t6_209,BankTree.rows,List.all_append,ok_t6_210,ok_t6_217,Bool.true_and]
noncomputable def t6_193 : BankTree := .fork [w35,w47,w82,w115,w199,w205,w229] t6_194 t6_209
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_193 : t6_193.rows.all (refuses 5 t5_0)=true := by simp only [t6_193,BankTree.rows,List.all_append,ok_t6_194,ok_t6_209,Bool.true_and]
noncomputable def t6_228 : BankTree := .block [[w47,w61,w82,w115,w122,w199,w240],[w47,w61,w82,w115,w122,w199,w316],[w47,w61,w82,w115,w127,w153,w205],[w47,w61,w82,w115,w130,w149,w205],[w47,w61,w82,w115,w130,w192,w205],[w47,w61,w82,w115,w130,w205,w229],[w47,w61,w82,w115,w130,w205,w264],[w47,w61,w82,w115,w130,w205,w303],[w47,w61,w82,w115,w136,w153,w199],[w47,w61,w82,w115,w138,w149,w199],[w47,w61,w82,w115,w138,w153,w199],[w47,w61,w82,w115,w138,w153,w205],[w47,w61,w82,w115,w138,w175,w199],[w47,w61,w82,w115,w138,w192,w199],[w47,w61,w82,w115,w138,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_228 : t6_228.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_229 : BankTree := .block [[w47,w61,w82,w115,w138,w199,w264],[w47,w61,w82,w115,w138,w199,w303],[w47,w61,w82,w115,w138,w199,w316],[w47,w61,w82,w115,w144,w153,w205],[w47,w61,w82,w115,w149,w169,w205],[w47,w61,w82,w115,w149,w175,w205],[w47,w61,w82,w115,w149,w181,w199],[w47,w61,w82,w115,w149,w199,w218],[w47,w61,w82,w115,w149,w205,w213],[w47,w61,w82,w115,w149,w205,w218],[w47,w61,w82,w115,w152,w199,w218],[w47,w61,w82,w115,w152,w205,w213],[w47,w61,w82,w115,w152,w205,w218],[w47,w61,w82,w115,w153,w169,w205],[w47,w61,w82,w115,w153,w172,w205],[w47,w61,w82,w115,w153,w181,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_229 : t6_229.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_227 : BankTree := .fork [w47,w61,w82,w115,w138,w199,w264] t6_228 t6_229
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_227 : t6_227.rows.all (refuses 5 t5_0)=true := by simp only [t6_227,BankTree.rows,List.all_append,ok_t6_228,ok_t6_229,Bool.true_and]
noncomputable def t6_231 : BankTree := .block [[w47,w61,w82,w115,w153,w182,w205],[w47,w61,w82,w115,w153,w199,w217],[w47,w61,w82,w115,w153,w199,w218],[w47,w61,w82,w115,w153,w199,w323],[w47,w61,w82,w115,w153,w205,w211],[w47,w61,w82,w115,w153,w205,w214],[w47,w61,w82,w115,w153,w205,w217],[w47,w61,w82,w115,w153,w205,w218],[w47,w61,w82,w115,w153,w205,w219],[w47,w61,w82,w115,w153,w205,w240],[w47,w61,w82,w115,w153,w205,w254],[w47,w61,w82,w115,w153,w205,w256],[w47,w61,w82,w115,w153,w205,w316],[w47,w61,w82,w115,w153,w205,w321],[w47,w61,w82,w115,w153,w205,w323],[w47,w61,w82,w115,w153,w211,w217]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_231 : t6_231.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_232 : BankTree := .block [[w47,w61,w82,w115,w153,w217],[w47,w61,w82,w115,w153,w218,w222],[w47,w61,w82,w115,w153,w218,w224],[w47,w61,w82,w115,w153,w218,w250],[w47,w61,w82,w115,w153,w218,w252],[w47,w61,w82,w115,w153,w218,w283],[w47,w61,w82,w115,w153,w218,w286],[w47,w61,w82,w115,w161,w169,w199],[w47,w61,w82,w115,w161,w175,w199],[w47,w61,w82,w115,w169,w181,w199],[w47,w61,w82,w115,w169,w199,w205],[w47,w61,w82,w115,w172,w199,w205],[w47,w61,w82,w115,w172,w205],[w47,w61,w82,w115,w175,w192,w205],[w47,w61,w82,w115,w175,w199,w218],[w47,w61,w82,w115,w175,w199,w311]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_232 : t6_232.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_230 : BankTree := .fork [w47,w61,w82,w115,w153,w217] t6_231 t6_232
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_230 : t6_230.rows.all (refuses 5 t5_0)=true := by simp only [t6_230,BankTree.rows,List.all_append,ok_t6_231,ok_t6_232,Bool.true_and]
noncomputable def t6_226 : BankTree := .fork [w47,w61,w82,w115,w153,w182,w205] t6_227 t6_230
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_226 : t6_226.rows.all (refuses 5 t5_0)=true := by simp only [t6_226,BankTree.rows,List.all_append,ok_t6_227,ok_t6_230,Bool.true_and]
noncomputable def t6_235 : BankTree := .block [[w47,w61,w82,w115,w175,w201,w205],[w47,w61,w82,w115,w175,w205,w222],[w47,w61,w82,w115,w175,w205,w229],[w47,w61,w82,w115,w175,w205,w250],[w47,w61,w82,w115,w175,w205,w264],[w47,w61,w82,w115,w175,w205,w283],[w47,w61,w82,w115,w175,w205,w303],[w47,w61,w82,w115,w175,w205,w309],[w47,w61,w82,w115,w192,w199,w218],[w47,w61,w82,w115,w192,w205,w213],[w47,w61,w82,w115,w192,w205,w218],[w47,w61,w82,w115,w199,w205,w240],[w47,w61,w82,w115,w199,w205,w316],[w47,w61,w82,w115,w199,w218,w229],[w47,w61,w82,w115,w199,w218,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_235 : t6_235.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_236 : BankTree := .block [[w47,w61,w82,w115,w199,w218,w303],[w47,w61,w82,w115,w205,w213,w229],[w47,w61,w82,w115,w205,w213,w264],[w47,w61,w82,w115,w205,w213,w303],[w47,w61,w82,w115,w205,w218,w229],[w47,w61,w82,w115,w205,w218,w264],[w47,w61,w82,w115,w205,w218,w303],[w47,w61,w82,w115,w205,w229,w240],[w47,w61,w82,w115,w205,w303,w316],[w47,w61,w82,w120,w122,w175,w199],[w47,w61,w82,w120,w130,w153,w205],[w47,w61,w82,w120,w138,w153,w199],[w47,w61,w82,w122,w126,w175,w199],[w47,w61,w82,w122,w127,w153,w199],[w47,w61,w82,w122,w130,w149,w199],[w47,w61,w82,w122,w130,w175,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_236 : t6_236.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_234 : BankTree := .fork [w47,w61,w82,w115,w199,w218,w303] t6_235 t6_236
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_234 : t6_234.rows.all (refuses 5 t5_0)=true := by simp only [t6_234,BankTree.rows,List.all_append,ok_t6_235,ok_t6_236,Bool.true_and]
noncomputable def t6_238 : BankTree := .block [[w47,w61,w82,w122,w130,w192,w199],[w47,w61,w82,w122,w130,w199,w229],[w47,w61,w82,w122,w130,w199,w264],[w47,w61,w82,w122,w130,w199,w303],[w47,w61,w82,w122,w130,w199,w316],[w47,w61,w82,w122,w138,w199,w303],[w47,w61,w82,w122,w144,w153,w199],[w47,w61,w82,w122,w145,w175,w199],[w47,w61,w82,w122,w153,w199,w316],[w47,w61,w82,w122,w175,w199,w303],[w47,w61,w82,w122,w175,w199,w316],[w47,w61,w82,w122,w199,w213,w303],[w47,w61,w82,w122,w199,w303,w316],[w47,w61,w82,w122,w199,w316],[w47,w61,w82,w126,w130,w153,w205],[w47,w61,w82,w126,w138,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_238 : t6_238.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_239 : BankTree := .block [[w47,w61,w82,w127,w136,w153,w199],[w47,w61,w82,w127,w153,w199,w205],[w47,w61,w82,w127,w153,w205],[w47,w61,w82,w130,w138,w149,w199],[w47,w61,w82,w130,w138,w153,w199],[w47,w61,w82,w130,w138,w175,w199],[w47,w61,w82,w130,w138,w192,w199],[w47,w61,w82,w130,w138,w199,w229],[w47,w61,w82,w130,w138,w199,w264],[w47,w61,w82,w130,w138,w199,w303],[w47,w61,w82,w130,w138,w199,w316],[w47,w61,w82,w130,w145,w153,w205],[w47,w61,w82,w130,w149,w161,w199],[w47,w61,w82,w130,w149,w199,w205],[w47,w61,w82,w130,w153,w161,w199],[w47,w61,w82,w130,w153,w199,w218]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_239 : t6_239.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_237 : BankTree := .fork [w47,w61,w82,w127,w136,w153,w199] t6_238 t6_239
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_237 : t6_237.rows.all (refuses 5 t5_0)=true := by simp only [t6_237,BankTree.rows,List.all_append,ok_t6_238,ok_t6_239,Bool.true_and]
noncomputable def t6_233 : BankTree := .fork [w47,w61,w82,w122,w130,w192,w199] t6_234 t6_237
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_233 : t6_233.rows.all (refuses 5 t5_0)=true := by simp only [t6_233,BankTree.rows,List.all_append,ok_t6_234,ok_t6_237,Bool.true_and]
noncomputable def t6_225 : BankTree := .fork [w47,w61,w82,w115,w175,w201,w205] t6_226 t6_233
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_225 : t6_225.rows.all (refuses 5 t5_0)=true := by simp only [t6_225,BankTree.rows,List.all_append,ok_t6_226,ok_t6_233,Bool.true_and]
noncomputable def t6_243 : BankTree := .block [[w47,w61,w82,w130,w153,w199,w311],[w47,w61,w82,w130,w153,w199,w323],[w47,w61,w82,w130,w153,w201,w205],[w47,w61,w82,w130,w153,w205,w222],[w47,w61,w82,w130,w153,w205,w250],[w47,w61,w82,w130,w153,w205,w283],[w47,w61,w82,w130,w153,w205,w303],[w47,w61,w82,w130,w153,w205,w309],[w47,w61,w82,w130,w175,w199,w205],[w47,w61,w82,w130,w192,w199,w205],[w47,w61,w82,w130,w199,w205,w229],[w47,w61,w82,w130,w199,w205,w264],[w47,w61,w82,w130,w199,w205,w303],[w47,w61,w82,w130,w199,w205,w316],[w47,w61,w82,w130,w205,w303]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_243 : t6_243.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_244 : BankTree := .block [[w47,w61,w82,w134,w138,w153,w199],[w47,w61,w82,w138,w144,w153,w199],[w47,w61,w82,w138,w145,w153,w199],[w47,w61,w82,w138,w146,w153,w199],[w47,w61,w82,w138,w153,w199,w303],[w47,w61,w82,w138,w153,w199,w316],[w47,w61,w82,w138,w199,w303],[w47,w61,w82,w138,w199,w316],[w47,w61,w99,w115,w122,w175,w199],[w47,w61,w99,w115,w130,w153,w205],[w47,w61,w99,w115,w138,w153,w199],[w47,w61,w99,w115,w153,w175,w205],[w47,w61,w99,w115,w153,w199,w218],[w47,w61,w99,w115,w153,w205,w213],[w47,w61,w99,w115,w153,w205,w218],[w47,w61,w99,w115,w175,w199,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_244 : t6_244.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_242 : BankTree := .fork [w47,w61,w82,w134,w138,w153,w199] t6_243 t6_244
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_242 : t6_242.rows.all (refuses 5 t5_0)=true := by simp only [t6_242,BankTree.rows,List.all_append,ok_t6_243,ok_t6_244,Bool.true_and]
noncomputable def t6_246 : BankTree := .block [[w47,w61,w99,w122,w130,w153,w199],[w47,w61,w99,w130,w138,w153,w199],[w47,w61,w99,w130,w153,w199,w205],[w47,w61,w110,w115,w122,w175,w199],[w47,w61,w110,w115,w130,w153,w205],[w47,w61,w110,w115,w138,w153,w199],[w47,w61,w110,w115,w153,w175,w205],[w47,w61,w110,w115,w153,w199,w218],[w47,w61,w110,w115,w153,w205,w213],[w47,w61,w110,w115,w153,w205,w218],[w47,w61,w110,w115,w175,w199,w205],[w47,w61,w110,w122,w130,w153,w199],[w47,w61,w110,w130,w138,w153,w199],[w47,w61,w110,w130,w153,w199,w205],[w47,w61,w115,w122,w130,w199,w264],[w47,w61,w115,w122,w138,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_246 : t6_246.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_247 : BankTree := .block [[w47,w61,w115,w122,w175,w199,w264],[w47,w61,w115,w122,w199,w213,w264],[w47,w61,w115,w130,w153,w205,w264],[w47,w61,w115,w130,w199,w205,w264],[w47,w61,w115,w130,w205,w264],[w47,w61,w115,w153,w175,w205,w264],[w47,w61,w115,w153,w205,w213,w264],[w47,w61,w115,w153,w205,w218,w264],[w47,w61,w115,w175,w199,w205,w264],[w47,w61,w115,w175,w205,w264],[w47,w61,w115,w199,w205,w213,w264],[w47,w61,w115,w199,w205,w218,w264],[w47,w61,w115,w205,w213,w264],[w47,w61,w115,w205,w218,w264],[w47,w61,w122,w130,w153,w199,w264],[w47,w61,w122,w130,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_247 : t6_247.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_245 : BankTree := .fork [w47,w61,w115,w122,w175,w199,w264] t6_246 t6_247
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_245 : t6_245.rows.all (refuses 5 t5_0)=true := by simp only [t6_245,BankTree.rows,List.all_append,ok_t6_246,ok_t6_247,Bool.true_and]
noncomputable def t6_241 : BankTree := .fork [w47,w61,w99,w122,w130,w153,w199] t6_242 t6_245
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_241 : t6_241.rows.all (refuses 5 t5_0)=true := by simp only [t6_241,BankTree.rows,List.all_append,ok_t6_242,ok_t6_245,Bool.true_and]
noncomputable def t6_250 : BankTree := .block [[w47,w70,w82,w115,w122,w153,w199],[w47,w70,w82,w115,w153,w199,w205],[w47,w70,w82,w115,w153,w205],[w47,w72,w77,w82,w115,w153,w205],[w47,w72,w82,w110,w115,w153,w205],[w47,w72,w82,w115,w122,w199,w229],[w47,w72,w82,w115,w153,w205,w229],[w47,w72,w82,w115,w153,w205,w250],[w47,w72,w82,w115,w199,w205,w229],[w47,w72,w82,w115,w205,w229],[w47,w72,w110,w115,w122,w153,w199],[w47,w72,w110,w115,w153,w199,w205],[w47,w72,w110,w115,w153,w205],[w47,w82,w115,w122,w130,w199,w229],[w47,w82,w115,w122,w138,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_250 : t6_250.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_251 : BankTree := .block [[w47,w82,w115,w122,w175,w199,w229],[w47,w82,w115,w122,w199,w213,w229],[w47,w82,w115,w122,w199,w229,w240],[w47,w82,w115,w130,w153,w205,w229],[w47,w82,w115,w130,w199,w205,w229],[w47,w82,w115,w130,w205,w229],[w47,w82,w115,w153,w175,w205,w229],[w47,w82,w115,w153,w205,w213,w229],[w47,w82,w115,w153,w205,w218,w229],[w47,w82,w115,w153,w205,w229,w240],[w47,w82,w115,w175,w199,w205,w229],[w47,w82,w115,w175,w205,w229],[w47,w82,w115,w199,w205,w213,w229],[w47,w82,w115,w199,w205,w218,w229],[w47,w82,w115,w199,w205,w229,w240],[w47,w82,w115,w205,w213,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_251 : t6_251.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_249 : BankTree := .fork [w47,w82,w115,w122,w175,w199,w229] t6_250 t6_251
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_249 : t6_249.rows.all (refuses 5 t5_0)=true := by simp only [t6_249,BankTree.rows,List.all_append,ok_t6_250,ok_t6_251,Bool.true_and]
noncomputable def t6_253 : BankTree := .block [[w47,w82,w115,w205,w218,w229],[w47,w82,w115,w205,w229,w240],[w47,w82,w122,w130,w153,w199,w229],[w47,w82,w122,w130,w199,w229],[w61,w72,w82,w99,w115,w153,w205],[w61,w72,w99,w115,w122,w153,w199],[w61,w72,w99,w115,w153,w199,w205],[w61,w72,w99,w115,w153,w205],[w61,w82,w99,w115,w130,w153,w205],[w61,w82,w99,w115,w138,w153,w199],[w61,w82,w99,w115,w153,w199,w218],[w61,w82,w99,w115,w153,w205,w213],[w61,w82,w99,w115,w153,w205,w218],[w61,w82,w99,w122,w130,w153,w199],[w61,w82,w99,w130,w138,w153,w199],[w61,w82,w99,w130,w153,w199,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_253 : t6_253.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_254 : BankTree := .block [[w61,w99,w115,w122,w130,w153,w199],[w61,w99,w115,w122,w138,w153,w199],[w61,w99,w115,w122,w153,w199,w213],[w61,w99,w115,w130,w138,w153,w199],[w61,w99,w115,w130,w153,w199,w205],[w61,w99,w115,w130,w153,w205],[w61,w99,w115,w138,w153,w199],[w61,w99,w115,w153,w199,w205,w213],[w61,w99,w115,w153,w199,w205,w218],[w61,w99,w115,w153,w199,w213,w218],[w61,w99,w115,w153,w199,w218],[w61,w99,w115,w153,w205,w213],[w61,w99,w115,w153,w205,w218],[w61,w99,w122,w130,w153,w199],[w61,w99,w130,w138,w153,w199],[w61,w99,w130,w153,w199,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_254 : t6_254.rows.all (refuses 5 t5_0)=true := by decide +kernel
noncomputable def t6_252 : BankTree := .fork [w61,w99,w115,w122,w130,w153,w199] t6_253 t6_254
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_252 : t6_252.rows.all (refuses 5 t5_0)=true := by simp only [t6_252,BankTree.rows,List.all_append,ok_t6_253,ok_t6_254,Bool.true_and]
noncomputable def t6_248 : BankTree := .fork [w47,w82,w115,w205,w218,w229] t6_249 t6_252
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_248 : t6_248.rows.all (refuses 5 t5_0)=true := by simp only [t6_248,BankTree.rows,List.all_append,ok_t6_249,ok_t6_252,Bool.true_and]
noncomputable def t6_240 : BankTree := .fork [w47,w70,w82,w115,w122,w153,w199] t6_241 t6_248
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_240 : t6_240.rows.all (refuses 5 t5_0)=true := by simp only [t6_240,BankTree.rows,List.all_append,ok_t6_241,ok_t6_248,Bool.true_and]
noncomputable def t6_224 : BankTree := .fork [w47,w61,w82,w130,w153,w199,w311] t6_225 t6_240
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_224 : t6_224.rows.all (refuses 5 t5_0)=true := by simp only [t6_224,BankTree.rows,List.all_append,ok_t6_225,ok_t6_240,Bool.true_and]
noncomputable def t6_192 : BankTree := .fork [w47,w61,w82,w115,w122,w199,w240] t6_193 t6_224
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_192 : t6_192.rows.all (refuses 5 t5_0)=true := by simp only [t6_192,BankTree.rows,List.all_append,ok_t6_193,ok_t6_224,Bool.true_and]
noncomputable def t6_128 : BankTree := .fork [w35,w47,w52,w82,w115,w199,w229] t6_129 t6_192
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_128 : t6_128.rows.all (refuses 5 t5_0)=true := by simp only [t6_128,BankTree.rows,List.all_append,ok_t6_129,ok_t6_192,Bool.true_and]
noncomputable def t6_0 : BankTree := .fork [w11,w72,w82,w99,w115,w199,w229] t6_1 t6_128
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t6_0 : t6_0.rows.all (refuses 5 t5_0)=true := by simp only [t6_0,BankTree.rows,List.all_append,ok_t6_1,ok_t6_128,Bool.true_and]
theorem safe6 : Safe 6 t6_0 := certify 5 t5_0 t6_0 safe5 ok_t6_0
noncomputable def t7_6 : BankTree := .block [[w0,w11,w23,w47,w61,w115,w199,w264],[w0,w11,w23,w47,w82,w115,w199,w229],[w0,w11,w23,w61,w99,w115,w153,w199],[w0,w11,w47,w61,w82,w115,w175,w199],[w0,w11,w47,w61,w82,w130,w153,w199],[w0,w23,w47,w61,w82,w115,w153,w205],[w0,w35,w47,w61,w82,w115,w153,w199],[w1,w11,w23,w47,w61,w115,w199,w264],[w1,w11,w23,w47,w82,w115,w199,w229],[w1,w11,w23,w61,w99,w115,w153,w199],[w1,w11,w47,w61,w82,w115,w175,w199],[w1,w11,w47,w61,w82,w130,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_6 : t7_6.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_7 : BankTree := .block [[w1,w23,w47,w61,w82,w115,w153,w205],[w1,w35,w47,w61,w82,w115,w153,w199],[w2,w11,w23,w47,w61,w115,w199,w264],[w2,w11,w23,w47,w82,w115,w199,w229],[w2,w11,w23,w61,w99,w115,w153,w199],[w2,w11,w47,w61,w82,w115,w175,w199],[w2,w11,w47,w61,w82,w130,w153,w199],[w2,w23,w47,w61,w82,w115,w153,w205],[w2,w35,w47,w61,w82,w115,w153,w199],[w3,w11,w23,w47,w61,w115,w199,w264],[w3,w11,w23,w47,w82,w115,w199,w229],[w3,w11,w23,w61,w99,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_7 : t7_7.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_5 : BankTree := .fork [w1,w23,w47,w61,w82,w115,w153,w205] t7_6 t7_7
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_5 : t7_5.rows.all (refuses 6 t6_0)=true := by simp only [t7_5,BankTree.rows,List.all_append,ok_t7_6,ok_t7_7,Bool.true_and]
noncomputable def t7_9 : BankTree := .block [[w3,w11,w47,w61,w82,w115,w175,w199],[w3,w11,w47,w61,w82,w130,w153,w199],[w3,w23,w47,w61,w82,w115,w153,w205],[w3,w35,w47,w61,w82,w115,w153,w199],[w4,w11,w23,w47,w61,w115,w199,w264],[w4,w11,w23,w47,w82,w115,w199,w229],[w4,w11,w23,w61,w99,w115,w153,w199],[w4,w11,w47,w61,w82,w115,w175,w199],[w4,w11,w47,w61,w82,w130,w153,w199],[w4,w23,w47,w61,w82,w115,w153,w205],[w4,w35,w47,w61,w82,w115,w153,w199],[w5,w11,w23,w47,w61,w115,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_9 : t7_9.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_10 : BankTree := .block [[w5,w11,w23,w47,w82,w115,w199,w229],[w5,w11,w23,w61,w99,w115,w153,w199],[w5,w11,w47,w61,w82,w115,w175,w199],[w5,w11,w47,w61,w82,w130,w153,w199],[w5,w23,w47,w61,w82,w115,w153,w205],[w5,w35,w47,w61,w82,w115,w153,w199],[w6,w11,w23,w47,w61,w115,w199,w264],[w6,w11,w23,w47,w82,w115,w199,w229],[w6,w11,w23,w61,w99,w115,w153,w199],[w6,w11,w47,w61,w82,w115,w175,w199],[w6,w11,w47,w61,w82,w130,w153,w199],[w6,w23,w47,w61,w82,w115,w153,w205],[w6,w35,w47,w61,w82,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_10 : t7_10.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_8 : BankTree := .fork [w5,w11,w23,w47,w82,w115,w199,w229] t7_9 t7_10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_8 : t7_8.rows.all (refuses 6 t6_0)=true := by simp only [t7_8,BankTree.rows,List.all_append,ok_t7_9,ok_t7_10,Bool.true_and]
noncomputable def t7_4 : BankTree := .fork [w3,w11,w47,w61,w82,w115,w175,w199] t7_5 t7_8
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_4 : t7_4.rows.all (refuses 6 t6_0)=true := by simp only [t7_4,BankTree.rows,List.all_append,ok_t7_5,ok_t7_8,Bool.true_and]
noncomputable def t7_13 : BankTree := .block [[w7,w11,w23,w47,w61,w115,w199,w264],[w7,w11,w23,w47,w82,w115,w199,w229],[w7,w11,w23,w61,w99,w115,w153,w199],[w7,w11,w47,w61,w82,w115,w175,w199],[w7,w11,w47,w61,w82,w130,w153,w199],[w7,w23,w47,w61,w82,w115,w153,w205],[w7,w35,w47,w61,w82,w115,w153,w199],[w8,w11,w23,w47,w61,w115,w199,w264],[w8,w11,w23,w47,w82,w115,w199,w229],[w8,w11,w23,w61,w99,w115,w153,w199],[w8,w11,w47,w61,w82,w115,w175,w199],[w8,w11,w47,w61,w82,w130,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_13 : t7_13.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_14 : BankTree := .block [[w8,w23,w47,w61,w82,w115,w153,w205],[w8,w23,w47,w65,w82,w115,w153,w199],[w8,w35,w47,w61,w82,w115,w153,w199],[w9,w11,w23,w47,w61,w115,w199,w264],[w9,w11,w23,w47,w82,w115,w199,w229],[w9,w11,w23,w61,w99,w115,w153,w199],[w9,w11,w47,w61,w82,w115,w175,w199],[w9,w11,w47,w61,w82,w130,w153,w199],[w9,w23,w47,w61,w82,w115,w153,w205],[w9,w23,w47,w61,w87,w115,w153,w199],[w9,w35,w47,w61,w82,w115,w153,w199],[w10,w23,w47,w61,w82,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_14 : t7_14.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_12 : BankTree := .fork [w8,w23,w47,w61,w82,w115,w153,w205] t7_13 t7_14
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_12 : t7_12.rows.all (refuses 6 t6_0)=true := by simp only [t7_12,BankTree.rows,List.all_append,ok_t7_13,ok_t7_14,Bool.true_and]
noncomputable def t7_16 : BankTree := .block [[w10,w23,w47,w61,w110,w115,w153,w199],[w11,w14,w23,w47,w61,w115,w199,w264],[w11,w14,w23,w47,w82,w115,w199,w229],[w11,w14,w23,w61,w82,w115,w153,w222],[w11,w14,w23,w61,w99,w115,w153,w199],[w11,w14,w47,w61,w82,w115,w175,w199],[w11,w14,w47,w61,w82,w130,w153,w199],[w11,w17,w23,w47,w61,w115,w199,w264],[w11,w17,w23,w47,w82,w115,w199,w229],[w11,w17,w23,w47,w110,w115,w153,w199],[w11,w17,w23,w61,w99,w115,w153,w199],[w11,w17,w23,w77,w82,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_16 : t7_16.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_17 : BankTree := .block [[w11,w17,w47,w61,w82,w115,w175,w199],[w11,w17,w47,w61,w82,w130,w153,w199],[w11,w19,w23,w47,w61,w115,w199,w264],[w11,w19,w23,w47,w82,w115,w199,w229],[w11,w19,w23,w61,w99,w115,w153,w199],[w11,w19,w47,w61,w82,w115,w149,w199],[w11,w19,w47,w61,w82,w115,w153,w199],[w11,w19,w47,w61,w82,w115,w153,w205],[w11,w19,w47,w61,w82,w115,w153,w211],[w11,w19,w47,w61,w82,w115,w172,w199],[w11,w19,w47,w61,w82,w115,w175,w199],[w11,w19,w47,w61,w82,w115,w192,w199],[w11,w19,w47,w61,w82,w115,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_17 : t7_17.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_15 : BankTree := .fork [w11,w17,w47,w61,w82,w115,w175,w199] t7_16 t7_17
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_15 : t7_15.rows.all (refuses 6 t6_0)=true := by simp only [t7_15,BankTree.rows,List.all_append,ok_t7_16,ok_t7_17,Bool.true_and]
noncomputable def t7_11 : BankTree := .fork [w10,w23,w47,w61,w110,w115,w153,w199] t7_12 t7_15
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_11 : t7_11.rows.all (refuses 6 t6_0)=true := by simp only [t7_11,BankTree.rows,List.all_append,ok_t7_12,ok_t7_15,Bool.true_and]
noncomputable def t7_3 : BankTree := .fork [w7,w11,w23,w47,w61,w115,w199,w264] t7_4 t7_11
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_3 : t7_3.rows.all (refuses 6 t6_0)=true := by simp only [t7_3,BankTree.rows,List.all_append,ok_t7_4,ok_t7_11,Bool.true_and]
noncomputable def t7_21 : BankTree := .block [[w11,w19,w47,w61,w82,w115,w199,w264],[w11,w19,w47,w61,w82,w115,w199,w303],[w11,w19,w47,w61,w82,w127,w153,w199],[w11,w19,w47,w61,w82,w130,w153,w199],[w11,w19,w47,w61,w92,w115,w153,w199],[w11,w19,w47,w61,w99,w115,w153,w199],[w11,w19,w47,w61,w110,w115,w153,w199],[w11,w19,w47,w61,w115,w153,w199,w264],[w11,w19,w47,w61,w115,w199,w264],[w11,w19,w47,w70,w82,w115,w153,w199],[w11,w19,w47,w82,w115,w153,w199,w229],[w11,w19,w47,w82,w115,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_21 : t7_21.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_22 : BankTree := .block [[w11,w19,w49,w61,w82,w115,w153,w199],[w11,w19,w61,w82,w99,w115,w153,w199],[w11,w19,w61,w82,w115,w145,w153,w199],[w11,w19,w61,w99,w115,w153,w199],[w11,w20,w47,w61,w82,w115,w153,w199],[w11,w21,w47,w61,w82,w115,w153,w199],[w11,w22,w47,w61,w82,w115,w153,w199],[w11,w22,w47,w61,w82,w115,w192,w199],[w11,w23,w35,w47,w61,w115,w199,w264],[w11,w23,w35,w47,w82,w115,w199,w229],[w11,w23,w35,w61,w99,w115,w153,w199],[w11,w23,w47,w49,w61,w115,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_22 : t7_22.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_20 : BankTree := .fork [w11,w19,w49,w61,w82,w115,w153,w199] t7_21 t7_22
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_20 : t7_20.rows.all (refuses 6 t6_0)=true := by simp only [t7_20,BankTree.rows,List.all_append,ok_t7_21,ok_t7_22,Bool.true_and]
noncomputable def t7_24 : BankTree := .block [[w11,w23,w47,w49,w82,w115,w199,w229],[w11,w23,w47,w52,w61,w115,w199,w264],[w11,w23,w47,w52,w82,w115,w199,w229],[w11,w23,w47,w54,w61,w82,w153,w309],[w11,w23,w47,w54,w61,w115,w199,w264],[w11,w23,w47,w54,w82,w115,w199,w229],[w11,w23,w47,w59,w61,w115,w199,w264],[w11,w23,w47,w59,w82,w115,w199,w229],[w11,w23,w47,w59,w82,w126,w153,w199],[w11,w23,w47,w61,w65,w115,w199,w264],[w11,w23,w47,w61,w72,w115,w199,w264],[w11,w23,w47,w61,w77,w115,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_24 : t7_24.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_25 : BankTree := .block [[w11,w23,w47,w61,w80,w115,w199,w264],[w11,w23,w47,w61,w80,w120,w153,w199],[w11,w23,w47,w61,w81,w115,w153,w199],[w11,w23,w47,w61,w82,w115,w149,w199],[w11,w23,w47,w61,w82,w115,w149,w201],[w11,w23,w47,w61,w82,w115,w149,w205],[w11,w23,w47,w61,w82,w115,w149,w250],[w11,w23,w47,w61,w82,w115,w150,w199],[w11,w23,w47,w61,w82,w115,w151,w199],[w11,w23,w47,w61,w82,w115,w152,w199],[w11,w23,w47,w61,w82,w115,w153,w200],[w11,w23,w47,w61,w82,w115,w153,w202],[w11,w23,w47,w61,w82,w115,w153,w203]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_25 : t7_25.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_23 : BankTree := .fork [w11,w23,w47,w61,w80,w115,w199,w264] t7_24 t7_25
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_23 : t7_23.rows.all (refuses 6 t6_0)=true := by simp only [t7_23,BankTree.rows,List.all_append,ok_t7_24,ok_t7_25,Bool.true_and]
noncomputable def t7_19 : BankTree := .fork [w11,w23,w47,w49,w82,w115,w199,w229] t7_20 t7_23
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_19 : t7_19.rows.all (refuses 6 t6_0)=true := by simp only [t7_19,BankTree.rows,List.all_append,ok_t7_20,ok_t7_23,Bool.true_and]
noncomputable def t7_28 : BankTree := .block [[w11,w23,w47,w61,w82,w115,w153,w207],[w11,w23,w47,w61,w82,w115,w153,w211],[w11,w23,w47,w61,w82,w115,w153,w246],[w11,w23,w47,w61,w82,w115,w153,w282],[w11,w23,w47,w61,w82,w115,w154,w199],[w11,w23,w47,w61,w82,w115,w155,w199],[w11,w23,w47,w61,w82,w115,w156,w199],[w11,w23,w47,w61,w82,w115,w158,w199],[w11,w23,w47,w61,w82,w115,w160,w199],[w11,w23,w47,w61,w82,w115,w163,w199],[w11,w23,w47,w61,w82,w115,w164,w199],[w11,w23,w47,w61,w82,w115,w167,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_28 : t7_28.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_29 : BankTree := .block [[w11,w23,w47,w61,w82,w115,w169,w199],[w11,w23,w47,w61,w82,w115,w172,w199],[w11,w23,w47,w61,w82,w115,w190,w199],[w11,w23,w47,w61,w82,w115,w192,w205],[w11,w23,w47,w61,w82,w115,w193,w199],[w11,w23,w47,w61,w82,w115,w196,w199],[w11,w23,w47,w61,w82,w115,w197,w199],[w11,w23,w47,w61,w82,w115,w199,w225],[w11,w23,w47,w61,w82,w115,w199,w226],[w11,w23,w47,w61,w82,w115,w199,w240],[w11,w23,w47,w61,w82,w115,w199,w244],[w11,w23,w47,w61,w82,w115,w199,w258]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_29 : t7_29.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_27 : BankTree := .fork [w11,w23,w47,w61,w82,w115,w169,w199] t7_28 t7_29
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_27 : t7_27.rows.all (refuses 6 t6_0)=true := by simp only [t7_27,BankTree.rows,List.all_append,ok_t7_28,ok_t7_29,Bool.true_and]
noncomputable def t7_31 : BankTree := .block [[w11,w23,w47,w61,w82,w115,w199,w260],[w11,w23,w47,w61,w82,w115,w199,w274],[w11,w23,w47,w61,w82,w115,w199,w277],[w11,w23,w47,w61,w82,w115,w199,w298],[w11,w23,w47,w61,w82,w115,w199,w301],[w11,w23,w47,w61,w82,w115,w199,w306],[w11,w23,w47,w61,w82,w115,w199,w312],[w11,w23,w47,w61,w82,w115,w199,w316],[w11,w23,w47,w61,w82,w115,w199,w325],[w11,w23,w47,w61,w82,w115,w205,w229],[w11,w23,w47,w61,w82,w115,w205,w264],[w11,w23,w47,w61,w82,w115,w205,w303]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_31 : t7_31.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_32 : BankTree := .block [[w11,w23,w47,w61,w82,w116,w153,w199],[w11,w23,w47,w61,w82,w117,w153,w199],[w11,w23,w47,w61,w82,w118,w153,w199],[w11,w23,w47,w61,w82,w119,w153,w199],[w11,w23,w47,w61,w82,w122,w199,w303],[w11,w23,w47,w61,w82,w123,w153,w199],[w11,w23,w47,w61,w82,w125,w153,w199],[w11,w23,w47,w61,w82,w127,w153,w199],[w11,w23,w47,w61,w82,w130,w149,w199],[w11,w23,w47,w61,w82,w130,w175,w199],[w11,w23,w47,w61,w82,w130,w192,w199],[w11,w23,w47,w61,w82,w130,w199,w229],[w11,w23,w47,w61,w82,w130,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_32 : t7_32.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_30 : BankTree := .fork [w11,w23,w47,w61,w82,w116,w153,w199] t7_31 t7_32
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_30 : t7_30.rows.all (refuses 6 t6_0)=true := by simp only [t7_30,BankTree.rows,List.all_append,ok_t7_31,ok_t7_32,Bool.true_and]
noncomputable def t7_26 : BankTree := .fork [w11,w23,w47,w61,w82,w115,w199,w260] t7_27 t7_30
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_26 : t7_26.rows.all (refuses 6 t6_0)=true := by simp only [t7_26,BankTree.rows,List.all_append,ok_t7_27,ok_t7_30,Bool.true_and]
noncomputable def t7_18 : BankTree := .fork [w11,w23,w47,w61,w82,w115,w153,w207] t7_19 t7_26
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_18 : t7_18.rows.all (refuses 6 t6_0)=true := by simp only [t7_18,BankTree.rows,List.all_append,ok_t7_19,ok_t7_26,Bool.true_and]
noncomputable def t7_2 : BankTree := .fork [w11,w19,w47,w61,w82,w115,w199,w264] t7_3 t7_18
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_2 : t7_2.rows.all (refuses 6 t6_0)=true := by simp only [t7_2,BankTree.rows,List.all_append,ok_t7_3,ok_t7_18,Bool.true_and]
noncomputable def t7_37 : BankTree := .block [[w11,w23,w47,w61,w82,w130,w199,w303],[w11,w23,w47,w61,w82,w130,w199,w316],[w11,w23,w47,w61,w82,w145,w199,w303],[w11,w23,w47,w61,w82,w149,w199,w301],[w11,w23,w47,w61,w82,w153,w199,w301],[w11,w23,w47,w61,w82,w199,w301],[w11,w23,w47,w61,w82,w199,w303,w309],[w11,w23,w47,w61,w83,w115,w153,w199],[w11,w23,w47,w61,w84,w115,w153,w199],[w11,w23,w47,w61,w86,w115,w153,w199],[w11,w23,w47,w61,w87,w115,w199,w264],[w11,w23,w47,w61,w88,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_37 : t7_37.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_38 : BankTree := .block [[w11,w23,w47,w61,w89,w115,w153,w199],[w11,w23,w47,w61,w92,w115,w153,w199],[w11,w23,w47,w61,w93,w115,w199,w264],[w11,w23,w47,w61,w99,w115,w149,w199],[w11,w23,w47,w61,w99,w115,w153,w205],[w11,w23,w47,w61,w99,w115,w175,w199],[w11,w23,w47,w61,w99,w115,w192,w199],[w11,w23,w47,w61,w99,w115,w199,w229],[w11,w23,w47,w61,w99,w115,w199,w264],[w11,w23,w47,w61,w99,w115,w199,w277],[w11,w23,w47,w61,w99,w115,w199,w303],[w11,w23,w47,w61,w99,w130,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_38 : t7_38.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_36 : BankTree := .fork [w11,w23,w47,w61,w89,w115,w153,w199] t7_37 t7_38
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_36 : t7_36.rows.all (refuses 6 t6_0)=true := by simp only [t7_36,BankTree.rows,List.all_append,ok_t7_37,ok_t7_38,Bool.true_and]
noncomputable def t7_40 : BankTree := .block [[w11,w23,w47,w61,w104,w115,w153,w199],[w11,w23,w47,w61,w106,w115,w153,w199],[w11,w23,w47,w61,w110,w115,w149,w199],[w11,w23,w47,w61,w110,w115,w153,w205],[w11,w23,w47,w61,w110,w115,w175,w199],[w11,w23,w47,w61,w110,w115,w192,w199],[w11,w23,w47,w61,w110,w115,w199,w229],[w11,w23,w47,w61,w110,w115,w199,w264],[w11,w23,w47,w61,w110,w115,w199,w298],[w11,w23,w47,w61,w110,w115,w199,w303],[w11,w23,w47,w61,w110,w130,w153,w199],[w11,w23,w47,w61,w114,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_40 : t7_40.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_41 : BankTree := .block [[w11,w23,w47,w61,w115,w120,w199,w264],[w11,w23,w47,w61,w115,w122,w199,w264],[w11,w23,w47,w61,w115,w126,w199,w264],[w11,w23,w47,w61,w115,w130,w199,w264],[w11,w23,w47,w61,w115,w145,w199,w264],[w11,w23,w47,w61,w115,w149,w199,w260],[w11,w23,w47,w61,w115,w149,w199,w264],[w11,w23,w47,w61,w115,w153,w199,w260],[w11,w23,w47,w61,w115,w153,w199,w277],[w11,w23,w47,w61,w115,w153,w199,w298],[w11,w23,w47,w61,w115,w153,w205,w264],[w11,w23,w47,w61,w115,w162,w199,w264],[w11,w23,w47,w61,w115,w175,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_41 : t7_41.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_39 : BankTree := .fork [w11,w23,w47,w61,w115,w120,w199,w264] t7_40 t7_41
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_39 : t7_39.rows.all (refuses 6 t6_0)=true := by simp only [t7_39,BankTree.rows,List.all_append,ok_t7_40,ok_t7_41,Bool.true_and]
noncomputable def t7_35 : BankTree := .fork [w11,w23,w47,w61,w104,w115,w153,w199] t7_36 t7_39
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_35 : t7_35.rows.all (refuses 6 t6_0)=true := by simp only [t7_35,BankTree.rows,List.all_append,ok_t7_36,ok_t7_39,Bool.true_and]
noncomputable def t7_44 : BankTree := .block [[w11,w23,w47,w61,w115,w192,w199,w264],[w11,w23,w47,w61,w115,w192,w199,w277],[w11,w23,w47,w61,w115,w199,w201,w264],[w11,w23,w47,w61,w115,w199,w205,w264],[w11,w23,w47,w61,w115,w199,w213,w264],[w11,w23,w47,w61,w115,w199,w222,w264],[w11,w23,w47,w61,w115,w199,w229,w264],[w11,w23,w47,w61,w115,w199,w229,w298],[w11,w23,w47,w61,w115,w199,w250,w264],[w11,w23,w47,w61,w115,w199,w260],[w11,w23,w47,w61,w115,w199,w264,w267],[w11,w23,w47,w61,w115,w199,w264,w274]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_44 : t7_44.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_45 : BankTree := .block [[w11,w23,w47,w61,w115,w199,w264,w277],[w11,w23,w47,w61,w115,w199,w264,w283],[w11,w23,w47,w61,w115,w199,w264,w284],[w11,w23,w47,w61,w115,w199,w264,w298],[w11,w23,w47,w61,w115,w199,w264,w303],[w11,w23,w47,w61,w115,w199,w264,w306],[w11,w23,w47,w61,w115,w199,w264,w309],[w11,w23,w47,w61,w115,w199,w277],[w11,w23,w47,w61,w115,w199,w298],[w11,w23,w47,w61,w115,w205,w264],[w11,w23,w47,w62,w82,w115,w153,w199],[w11,w23,w47,w63,w82,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_45 : t7_45.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_43 : BankTree := .fork [w11,w23,w47,w61,w115,w199,w264,w277] t7_44 t7_45
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_43 : t7_43.rows.all (refuses 6 t6_0)=true := by simp only [t7_43,BankTree.rows,List.all_append,ok_t7_44,ok_t7_45,Bool.true_and]
noncomputable def t7_47 : BankTree := .block [[w11,w23,w47,w64,w82,w115,w153,w199],[w11,w23,w47,w65,w82,w115,w199,w229],[w11,w23,w47,w65,w110,w115,w153,w199],[w11,w23,w47,w66,w82,w115,w153,w199],[w11,w23,w47,w70,w82,w115,w153,w199],[w11,w23,w47,w72,w82,w115,w199,w229],[w11,w23,w47,w72,w110,w115,w153,w199],[w11,w23,w47,w77,w82,w115,w199,w229],[w11,w23,w47,w79,w82,w115,w153,w199],[w11,w23,w47,w80,w82,w115,w199,w229],[w11,w23,w47,w82,w87,w115,w199,w229],[w11,w23,w47,w82,w93,w115,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_47 : t7_47.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_48 : BankTree := .block [[w11,w23,w47,w82,w99,w115,w199,w229],[w11,w23,w47,w82,w108,w115,w153,w199],[w11,w23,w47,w82,w110,w115,w199,w229],[w11,w23,w47,w82,w115,w120,w199,w229],[w11,w23,w47,w82,w115,w122,w199,w229],[w11,w23,w47,w82,w115,w126,w199,w229],[w11,w23,w47,w82,w115,w130,w199,w229],[w11,w23,w47,w82,w115,w145,w199,w229],[w11,w23,w47,w82,w115,w149,w199,w226],[w11,w23,w47,w82,w115,w149,w199,w229],[w11,w23,w47,w82,w115,w153,w199,w226],[w11,w23,w47,w82,w115,w153,w205,w229],[w11,w23,w47,w82,w115,w162,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_48 : t7_48.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_46 : BankTree := .fork [w11,w23,w47,w82,w99,w115,w199,w229] t7_47 t7_48
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_46 : t7_46.rows.all (refuses 6 t6_0)=true := by simp only [t7_46,BankTree.rows,List.all_append,ok_t7_47,ok_t7_48,Bool.true_and]
noncomputable def t7_42 : BankTree := .fork [w11,w23,w47,w64,w82,w115,w153,w199] t7_43 t7_46
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_42 : t7_42.rows.all (refuses 6 t6_0)=true := by simp only [t7_42,BankTree.rows,List.all_append,ok_t7_43,ok_t7_46,Bool.true_and]
noncomputable def t7_34 : BankTree := .fork [w11,w23,w47,w61,w115,w192,w199,w264] t7_35 t7_42
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_34 : t7_34.rows.all (refuses 6 t6_0)=true := by simp only [t7_34,BankTree.rows,List.all_append,ok_t7_35,ok_t7_42,Bool.true_and]
noncomputable def t7_52 : BankTree := .block [[w11,w23,w47,w82,w115,w175,w199,w229],[w11,w23,w47,w82,w115,w192,w199,w229],[w11,w23,w47,w82,w115,w199,w201,w229],[w11,w23,w47,w82,w115,w199,w205,w229],[w11,w23,w47,w82,w115,w199,w213,w229],[w11,w23,w47,w82,w115,w199,w222,w229],[w11,w23,w47,w82,w115,w199,w226],[w11,w23,w47,w82,w115,w199,w229,w232],[w11,w23,w47,w82,w115,w199,w229,w240],[w11,w23,w47,w82,w115,w199,w229,w244],[w11,w23,w47,w82,w115,w199,w229,w250],[w11,w23,w47,w82,w115,w199,w229,w251]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_52 : t7_52.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_53 : BankTree := .block [[w11,w23,w47,w82,w115,w199,w229,w264],[w11,w23,w47,w82,w115,w199,w229,w283],[w11,w23,w47,w82,w115,w199,w229,w298],[w11,w23,w47,w82,w115,w199,w229,w303],[w11,w23,w47,w82,w115,w199,w229,w309],[w11,w23,w47,w82,w115,w199,w229,w312],[w11,w23,w47,w82,w115,w205,w229],[w11,w23,w47,w99,w115,w153,w199,w229],[w11,w23,w47,w99,w115,w199,w229],[w11,w23,w47,w110,w115,w126,w153,w199],[w11,w23,w47,w110,w115,w153,w199,w229],[w11,w23,w47,w110,w115,w153,w199,w250]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_53 : t7_53.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_51 : BankTree := .fork [w11,w23,w47,w82,w115,w199,w229,w264] t7_52 t7_53
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_51 : t7_51.rows.all (refuses 6 t6_0)=true := by simp only [t7_51,BankTree.rows,List.all_append,ok_t7_52,ok_t7_53,Bool.true_and]
noncomputable def t7_55 : BankTree := .block [[w11,w23,w47,w110,w115,w199,w229],[w11,w23,w47,w115,w153,w199,w229,w264],[w11,w23,w47,w115,w153,w199,w229,w298],[w11,w23,w47,w115,w199,w229,w264],[w11,w23,w47,w115,w199,w229,w298],[w11,w23,w48,w61,w82,w115,w153,w199],[w11,w23,w49,w61,w99,w115,w153,w199],[w11,w23,w50,w61,w82,w115,w153,w199],[w11,w23,w51,w61,w82,w115,w153,w199],[w11,w23,w52,w61,w82,w115,w192,w199],[w11,w23,w52,w61,w99,w115,w153,w199],[w11,w23,w54,w61,w99,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_55 : t7_55.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_56 : BankTree := .block [[w11,w23,w58,w61,w82,w115,w153,w199],[w11,w23,w59,w61,w99,w115,w153,w199],[w11,w23,w61,w65,w99,w115,w153,w199],[w11,w23,w61,w72,w99,w115,w153,w199],[w11,w23,w61,w75,w82,w115,w153,w199],[w11,w23,w61,w77,w99,w115,w153,w199],[w11,w23,w61,w80,w99,w115,w153,w199],[w11,w23,w61,w82,w97,w115,w153,w199],[w11,w23,w61,w82,w99,w115,w149,w199],[w11,w23,w61,w82,w99,w115,w153,w205],[w11,w23,w61,w82,w99,w115,w175,w199],[w11,w23,w61,w82,w99,w115,w192,w199],[w11,w23,w61,w82,w99,w115,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_56 : t7_56.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_54 : BankTree := .fork [w11,w23,w58,w61,w82,w115,w153,w199] t7_55 t7_56
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_54 : t7_54.rows.all (refuses 6 t6_0)=true := by simp only [t7_54,BankTree.rows,List.all_append,ok_t7_55,ok_t7_56,Bool.true_and]
noncomputable def t7_50 : BankTree := .fork [w11,w23,w47,w110,w115,w199,w229] t7_51 t7_54
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_50 : t7_50.rows.all (refuses 6 t6_0)=true := by simp only [t7_50,BankTree.rows,List.all_append,ok_t7_51,ok_t7_54,Bool.true_and]
noncomputable def t7_59 : BankTree := .block [[w11,w23,w61,w82,w99,w115,w199,w264],[w11,w23,w61,w82,w99,w115,w199,w277],[w11,w23,w61,w82,w99,w115,w199,w303],[w11,w23,w61,w82,w99,w130,w153,w199],[w11,w23,w61,w82,w115,w145,w192,w199],[w11,w23,w61,w82,w115,w149,w190,w199],[w11,w23,w61,w82,w115,w153,w190,w199],[w11,w23,w61,w82,w115,w190,w199],[w11,w23,w61,w82,w115,w192,w199,w222],[w11,w23,w61,w87,w99,w115,w153,w199],[w11,w23,w61,w93,w99,w115,w153,w199],[w11,w23,w61,w99,w100,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_59 : t7_59.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_60 : BankTree := .block [[w11,w23,w61,w99,w102,w115,w153,w199],[w11,w23,w61,w99,w110,w115,w153,w199],[w11,w23,w61,w99,w114,w115,w153,w199],[w11,w23,w61,w99,w115,w120,w153,w199],[w11,w23,w61,w99,w115,w122,w153,w199],[w11,w23,w61,w99,w115,w126,w153,w199],[w11,w23,w61,w99,w115,w130,w153,w199],[w11,w23,w61,w99,w115,w145,w153,w199],[w11,w23,w61,w99,w115,w147,w153,w199],[w11,w23,w61,w99,w115,w149,w153,w199],[w11,w23,w61,w99,w115,w149,w199],[w11,w23,w61,w99,w115,w153,w162,w199],[w11,w23,w61,w99,w115,w153,w175,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_60 : t7_60.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_58 : BankTree := .fork [w11,w23,w61,w99,w102,w115,w153,w199] t7_59 t7_60
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_58 : t7_58.rows.all (refuses 6 t6_0)=true := by simp only [t7_58,BankTree.rows,List.all_append,ok_t7_59,ok_t7_60,Bool.true_and]
noncomputable def t7_62 : BankTree := .block [[w11,w23,w61,w99,w115,w153,w192,w199],[w11,w23,w61,w99,w115,w153,w199,w201],[w11,w23,w61,w99,w115,w153,w199,w205],[w11,w23,w61,w99,w115,w153,w199,w213],[w11,w23,w61,w99,w115,w153,w199,w222],[w11,w23,w61,w99,w115,w153,w199,w229],[w11,w23,w61,w99,w115,w153,w199,w250],[w11,w23,w61,w99,w115,w153,w199,w264],[w11,w23,w61,w99,w115,w153,w199,w277],[w11,w23,w61,w99,w115,w153,w199,w283],[w11,w23,w61,w99,w115,w153,w199,w291],[w11,w23,w61,w99,w115,w153,w199,w303]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_62 : t7_62.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_63 : BankTree := .block [[w11,w23,w61,w99,w115,w153,w199,w309],[w11,w23,w61,w99,w115,w153,w205],[w11,w23,w61,w99,w115,w175,w199],[w11,w23,w61,w99,w115,w192,w199],[w11,w23,w61,w99,w115,w199,w229],[w11,w23,w61,w99,w115,w199,w264],[w11,w23,w61,w99,w115,w199,w277],[w11,w23,w61,w99,w115,w199,w303],[w11,w23,w61,w99,w130,w153,w199],[w11,w24,w47,w61,w82,w115,w153,w199],[w11,w25,w47,w61,w82,w115,w153,w199],[w11,w26,w47,w61,w82,w115,w153,w199],[w11,w27,w47,w61,w82,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_63 : t7_63.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_61 : BankTree := .fork [w11,w23,w61,w99,w115,w153,w199,w309] t7_62 t7_63
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_61 : t7_61.rows.all (refuses 6 t6_0)=true := by simp only [t7_61,BankTree.rows,List.all_append,ok_t7_62,ok_t7_63,Bool.true_and]
noncomputable def t7_57 : BankTree := .fork [w11,w23,w61,w99,w115,w153,w192,w199] t7_58 t7_61
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_57 : t7_57.rows.all (refuses 6 t6_0)=true := by simp only [t7_57,BankTree.rows,List.all_append,ok_t7_58,ok_t7_61,Bool.true_and]
noncomputable def t7_49 : BankTree := .fork [w11,w23,w61,w82,w99,w115,w199,w264] t7_50 t7_57
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_49 : t7_49.rows.all (refuses 6 t6_0)=true := by simp only [t7_49,BankTree.rows,List.all_append,ok_t7_50,ok_t7_57,Bool.true_and]
noncomputable def t7_33 : BankTree := .fork [w11,w23,w47,w82,w115,w175,w199,w229] t7_34 t7_49
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_33 : t7_33.rows.all (refuses 6 t6_0)=true := by simp only [t7_33,BankTree.rows,List.all_append,ok_t7_34,ok_t7_49,Bool.true_and]
noncomputable def t7_1 : BankTree := .fork [w11,w23,w47,w61,w82,w130,w199,w303] t7_2 t7_33
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_1 : t7_1.rows.all (refuses 6 t6_0)=true := by simp only [t7_1,BankTree.rows,List.all_append,ok_t7_2,ok_t7_33,Bool.true_and]
noncomputable def t7_69 : BankTree := .block [[w11,w29,w47,w61,w82,w115,w153,w199],[w11,w31,w47,w61,w82,w115,w153,w199],[w11,w35,w47,w61,w82,w115,w149,w199],[w11,w35,w47,w61,w82,w115,w153,w205],[w11,w35,w47,w61,w82,w115,w175,w199],[w11,w35,w47,w61,w82,w115,w192,w199],[w11,w35,w47,w61,w82,w115,w199,w229],[w11,w35,w47,w61,w82,w115,w199,w264],[w11,w35,w47,w61,w82,w115,w199,w303],[w11,w35,w47,w61,w82,w130,w153,w199],[w11,w35,w47,w61,w99,w115,w153,w199],[w11,w35,w47,w61,w110,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_69 : t7_69.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_70 : BankTree := .block [[w11,w35,w47,w61,w115,w153,w199,w264],[w11,w35,w47,w61,w115,w199,w264],[w11,w35,w47,w82,w115,w153,w199,w229],[w11,w35,w47,w82,w115,w199,w229],[w11,w35,w61,w82,w99,w115,w153,w199],[w11,w35,w61,w99,w115,w153,w199],[w11,w36,w47,w61,w82,w115,w153,w199],[w11,w37,w47,w61,w82,w115,w153,w199],[w11,w42,w47,w61,w82,w115,w153,w199],[w11,w43,w47,w61,w82,w115,w153,w199],[w11,w47,w49,w61,w82,w115,w175,w199],[w11,w47,w49,w61,w82,w130,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_70 : t7_70.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_68 : BankTree := .fork [w11,w35,w47,w61,w115,w153,w199,w264] t7_69 t7_70
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_68 : t7_68.rows.all (refuses 6 t6_0)=true := by simp only [t7_68,BankTree.rows,List.all_append,ok_t7_69,ok_t7_70,Bool.true_and]
noncomputable def t7_72 : BankTree := .block [[w11,w47,w52,w61,w82,w115,w175,w199],[w11,w47,w52,w61,w82,w130,w153,w199],[w11,w47,w54,w61,w82,w115,w175,w199],[w11,w47,w54,w61,w82,w130,w153,w199],[w11,w47,w56,w61,w82,w115,w153,w199],[w11,w47,w59,w61,w82,w115,w175,w199],[w11,w47,w59,w61,w82,w130,w153,w199],[w11,w47,w61,w65,w82,w115,w175,w199],[w11,w47,w61,w65,w82,w130,w153,w199],[w11,w47,w61,w68,w82,w115,w153,w199],[w11,w47,w61,w70,w82,w115,w153,w199],[w11,w47,w61,w72,w82,w115,w149,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_72 : t7_72.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_73 : BankTree := .block [[w11,w47,w61,w72,w82,w115,w153,w205],[w11,w47,w61,w72,w82,w115,w175,w199],[w11,w47,w61,w72,w82,w115,w192,w199],[w11,w47,w61,w72,w82,w115,w199,w229],[w11,w47,w61,w72,w82,w115,w199,w240],[w11,w47,w61,w72,w82,w115,w199,w264],[w11,w47,w61,w72,w82,w115,w199,w303],[w11,w47,w61,w72,w82,w130,w153,w199],[w11,w47,w61,w72,w99,w115,w153,w199],[w11,w47,w61,w72,w110,w115,w153,w199],[w11,w47,w61,w72,w115,w153,w199,w264],[w11,w47,w61,w72,w115,w199,w264],[w11,w47,w61,w74,w82,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_73 : t7_73.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_71 : BankTree := .fork [w11,w47,w61,w72,w82,w115,w153,w205] t7_72 t7_73
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_71 : t7_71.rows.all (refuses 6 t6_0)=true := by simp only [t7_71,BankTree.rows,List.all_append,ok_t7_72,ok_t7_73,Bool.true_and]
noncomputable def t7_67 : BankTree := .fork [w11,w47,w52,w61,w82,w115,w175,w199] t7_68 t7_71
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_67 : t7_67.rows.all (refuses 6 t6_0)=true := by simp only [t7_67,BankTree.rows,List.all_append,ok_t7_68,ok_t7_71,Bool.true_and]
noncomputable def t7_76 : BankTree := .block [[w11,w47,w61,w77,w82,w115,w175,w199],[w11,w47,w61,w77,w82,w130,w153,w199],[w11,w47,w61,w80,w82,w115,w175,w199],[w11,w47,w61,w80,w82,w130,w153,w199],[w11,w47,w61,w82,w87,w115,w175,w199],[w11,w47,w61,w82,w87,w130,w153,w199],[w11,w47,w61,w82,w91,w115,w153,w199],[w11,w47,w61,w82,w93,w115,w175,w199],[w11,w47,w61,w82,w93,w130,w153,w199],[w11,w47,w61,w82,w99,w115,w175,w199],[w11,w47,w61,w82,w99,w130,w153,w199],[w11,w47,w61,w82,w110,w115,w175,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_76 : t7_76.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_77 : BankTree := .block [[w11,w47,w61,w82,w110,w130,w153,w199],[w11,w47,w61,w82,w115,w120,w175,w199],[w11,w47,w61,w82,w115,w122,w175,w199],[w11,w47,w61,w82,w115,w126,w175,w199],[w11,w47,w61,w82,w115,w127,w153,w199],[w11,w47,w61,w82,w115,w130,w149,w199],[w11,w47,w61,w82,w115,w130,w153,w205],[w11,w47,w61,w82,w115,w130,w175,w199],[w11,w47,w61,w82,w115,w130,w192,w199],[w11,w47,w61,w82,w115,w130,w199,w229],[w11,w47,w61,w82,w115,w130,w199,w264],[w11,w47,w61,w82,w115,w130,w199,w303]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_77 : t7_77.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_75 : BankTree := .fork [w11,w47,w61,w82,w110,w130,w153,w199] t7_76 t7_77
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_75 : t7_75.rows.all (refuses 6 t6_0)=true := by simp only [t7_75,BankTree.rows,List.all_append,ok_t7_76,ok_t7_77,Bool.true_and]
noncomputable def t7_79 : BankTree := .block [[w11,w47,w61,w82,w115,w130,w199,w316],[w11,w47,w61,w82,w115,w138,w153,w199],[w11,w47,w61,w82,w115,w144,w153,w199],[w11,w47,w61,w82,w115,w145,w175,w199],[w11,w47,w61,w82,w115,w149,w169,w199],[w11,w47,w61,w82,w115,w149,w175,w199],[w11,w47,w61,w82,w115,w149,w199,w213],[w11,w47,w61,w82,w115,w152,w199,w213],[w11,w47,w61,w82,w115,w153,w169,w199],[w11,w47,w61,w82,w115,w153,w172,w199],[w11,w47,w61,w82,w115,w153,w175,w205],[w11,w47,w61,w82,w115,w153,w182,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_79 : t7_79.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_80 : BankTree := .block [[w11,w47,w61,w82,w115,w153,w199,w211],[w11,w47,w61,w82,w115,w153,w199,w214],[w11,w47,w61,w82,w115,w153,w199,w218],[w11,w47,w61,w82,w115,w153,w199,w240],[w11,w47,w61,w82,w115,w153,w199,w254],[w11,w47,w61,w82,w115,w153,w199,w316],[w11,w47,w61,w82,w115,w153,w199,w321],[w11,w47,w61,w82,w115,w153,w205,w213],[w11,w47,w61,w82,w115,w153,w205,w218],[w11,w47,w61,w82,w115,w153,w211],[w11,w47,w61,w82,w115,w153,w213,w222],[w11,w47,w61,w82,w115,w153,w213,w250],[w11,w47,w61,w82,w115,w153,w213,w283]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_80 : t7_80.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_78 : BankTree := .fork [w11,w47,w61,w82,w115,w153,w199,w211] t7_79 t7_80
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_78 : t7_78.rows.all (refuses 6 t6_0)=true := by simp only [t7_78,BankTree.rows,List.all_append,ok_t7_79,ok_t7_80,Bool.true_and]
noncomputable def t7_74 : BankTree := .fork [w11,w47,w61,w82,w115,w130,w199,w316] t7_75 t7_78
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_74 : t7_74.rows.all (refuses 6 t6_0)=true := by simp only [t7_74,BankTree.rows,List.all_append,ok_t7_75,ok_t7_78,Bool.true_and]
noncomputable def t7_66 : BankTree := .fork [w11,w47,w61,w77,w82,w115,w175,w199] t7_67 t7_74
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_66 : t7_66.rows.all (refuses 6 t6_0)=true := by simp only [t7_66,BankTree.rows,List.all_append,ok_t7_67,ok_t7_74,Bool.true_and]
noncomputable def t7_84 : BankTree := .block [[w11,w47,w61,w82,w115,w162,w175,w199],[w11,w47,w61,w82,w115,w169,w199],[w11,w47,w61,w82,w115,w172,w199],[w11,w47,w61,w82,w115,w175,w182,w199],[w11,w47,w61,w82,w115,w175,w192,w199],[w11,w47,w61,w82,w115,w175,w193,w199],[w11,w47,w61,w82,w115,w175,w199,w201],[w11,w47,w61,w82,w115,w175,w199,w205],[w11,w47,w61,w82,w115,w175,w199,w213],[w11,w47,w61,w82,w115,w175,w199,w214],[w11,w47,w61,w82,w115,w175,w199,w222],[w11,w47,w61,w82,w115,w175,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_84 : t7_84.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_85 : BankTree := .block [[w11,w47,w61,w82,w115,w175,w199,w240],[w11,w47,w61,w82,w115,w175,w199,w250],[w11,w47,w61,w82,w115,w175,w199,w264],[w11,w47,w61,w82,w115,w175,w199,w274],[w11,w47,w61,w82,w115,w175,w199,w283],[w11,w47,w61,w82,w115,w175,w199,w303],[w11,w47,w61,w82,w115,w175,w199,w309],[w11,w47,w61,w82,w115,w175,w199,w316],[w11,w47,w61,w82,w115,w192,w199,w213],[w11,w47,w61,w82,w115,w199,w213,w229],[w11,w47,w61,w82,w115,w199,w213,w264],[w11,w47,w61,w82,w115,w199,w213,w303]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_85 : t7_85.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_83 : BankTree := .fork [w11,w47,w61,w82,w115,w175,w199,w240] t7_84 t7_85
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_83 : t7_83.rows.all (refuses 6 t6_0)=true := by simp only [t7_83,BankTree.rows,List.all_append,ok_t7_84,ok_t7_85,Bool.true_and]
noncomputable def t7_87 : BankTree := .block [[w11,w47,w61,w82,w115,w199,w229,w240],[w11,w47,w61,w82,w115,w199,w240],[w11,w47,w61,w82,w115,w199,w303,w316],[w11,w47,w61,w82,w115,w199,w316],[w11,w47,w61,w82,w120,w130,w153,w199],[w11,w47,w61,w82,w122,w130,w153,w199],[w11,w47,w61,w82,w126,w130,w153,w199],[w11,w47,w61,w82,w127,w153,w199],[w11,w47,w61,w82,w130,w134,w153,w199],[w11,w47,w61,w82,w130,w138,w153,w199],[w11,w47,w61,w82,w130,w144,w153,w199],[w11,w47,w61,w82,w130,w145,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_87 : t7_87.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_88 : BankTree := .block [[w11,w47,w61,w82,w130,w146,w153,w199],[w11,w47,w61,w82,w130,w149,w153,w199],[w11,w47,w61,w82,w130,w149,w199],[w11,w47,w61,w82,w130,w153,w162,w199],[w11,w47,w61,w82,w130,w153,w175,w199],[w11,w47,w61,w82,w130,w153,w192,w199],[w11,w47,w61,w82,w130,w153,w199,w201],[w11,w47,w61,w82,w130,w153,w199,w205],[w11,w47,w61,w82,w130,w153,w199,w213],[w11,w47,w61,w82,w130,w153,w199,w222],[w11,w47,w61,w82,w130,w153,w199,w229],[w11,w47,w61,w82,w130,w153,w199,w250],[w11,w47,w61,w82,w130,w153,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_88 : t7_88.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_86 : BankTree := .fork [w11,w47,w61,w82,w130,w146,w153,w199] t7_87 t7_88
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_86 : t7_86.rows.all (refuses 6 t6_0)=true := by simp only [t7_86,BankTree.rows,List.all_append,ok_t7_87,ok_t7_88,Bool.true_and]
noncomputable def t7_82 : BankTree := .fork [w11,w47,w61,w82,w115,w199,w229,w240] t7_83 t7_86
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_82 : t7_82.rows.all (refuses 6 t6_0)=true := by simp only [t7_82,BankTree.rows,List.all_append,ok_t7_83,ok_t7_86,Bool.true_and]
noncomputable def t7_91 : BankTree := .block [[w11,w47,w61,w82,w130,w153,w199,w283],[w11,w47,w61,w82,w130,w153,w199,w303],[w11,w47,w61,w82,w130,w153,w199,w309],[w11,w47,w61,w82,w130,w153,w199,w316],[w11,w47,w61,w82,w130,w153,w199,w321],[w11,w47,w61,w82,w130,w175,w199],[w11,w47,w61,w82,w130,w192,w199],[w11,w47,w61,w82,w130,w199,w229],[w11,w47,w61,w82,w130,w199,w264],[w11,w47,w61,w82,w130,w199,w303],[w11,w47,w61,w82,w130,w199,w316],[w11,w47,w61,w99,w115,w130,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_91 : t7_91.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_92 : BankTree := .block [[w11,w47,w61,w99,w115,w153,w175,w199],[w11,w47,w61,w99,w115,w153,w199,w213],[w11,w47,w61,w99,w115,w175,w199],[w11,w47,w61,w99,w130,w153,w199],[w11,w47,w61,w110,w115,w130,w153,w199],[w11,w47,w61,w110,w115,w153,w175,w199],[w11,w47,w61,w110,w115,w153,w199,w213],[w11,w47,w61,w110,w115,w175,w199],[w11,w47,w61,w110,w130,w153,w199],[w11,w47,w61,w115,w130,w153,w199,w264],[w11,w47,w61,w115,w130,w199,w264],[w11,w47,w61,w115,w153,w175,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_92 : t7_92.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_90 : BankTree := .fork [w11,w47,w61,w99,w115,w153,w175,w199] t7_91 t7_92
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_90 : t7_90.rows.all (refuses 6 t6_0)=true := by simp only [t7_90,BankTree.rows,List.all_append,ok_t7_91,ok_t7_92,Bool.true_and]
noncomputable def t7_94 : BankTree := .block [[w11,w47,w61,w115,w153,w199,w213,w264],[w11,w47,w61,w115,w175,w199,w264],[w11,w47,w61,w115,w199,w213,w264],[w11,w47,w70,w82,w115,w153,w199],[w11,w47,w72,w77,w82,w115,w153,w199],[w11,w47,w72,w82,w110,w115,w153,w199],[w11,w47,w72,w82,w115,w153,w199,w229],[w11,w47,w72,w82,w115,w153,w199,w250],[w11,w47,w72,w82,w115,w199,w229],[w11,w47,w72,w110,w115,w153,w199],[w11,w47,w82,w115,w130,w153,w199,w229],[w11,w47,w82,w115,w130,w199,w229]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_94 : t7_94.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_95 : BankTree := .block [[w11,w47,w82,w115,w153,w175,w199,w229],[w11,w47,w82,w115,w153,w199,w213,w229],[w11,w47,w82,w115,w153,w199,w229,w240],[w11,w47,w82,w115,w175,w199,w229],[w11,w47,w82,w115,w199,w213,w229],[w11,w47,w82,w115,w199,w229,w240],[w11,w61,w72,w82,w99,w115,w153,w199],[w11,w61,w72,w99,w115,w153,w199],[w11,w61,w82,w99,w115,w130,w153,w199],[w11,w61,w82,w99,w115,w153,w199,w213],[w11,w61,w82,w99,w130,w153,w199],[w11,w61,w99,w115,w130,w153,w199],[w11,w61,w99,w115,w153,w199,w213]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_95 : t7_95.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_93 : BankTree := .fork [w11,w47,w82,w115,w153,w175,w199,w229] t7_94 t7_95
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_93 : t7_93.rows.all (refuses 6 t6_0)=true := by simp only [t7_93,BankTree.rows,List.all_append,ok_t7_94,ok_t7_95,Bool.true_and]
noncomputable def t7_89 : BankTree := .fork [w11,w47,w61,w115,w153,w199,w213,w264] t7_90 t7_93
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_89 : t7_89.rows.all (refuses 6 t6_0)=true := by simp only [t7_89,BankTree.rows,List.all_append,ok_t7_90,ok_t7_93,Bool.true_and]
noncomputable def t7_81 : BankTree := .fork [w11,w47,w61,w82,w130,w153,w199,w283] t7_82 t7_89
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_81 : t7_81.rows.all (refuses 6 t6_0)=true := by simp only [t7_81,BankTree.rows,List.all_append,ok_t7_82,ok_t7_89,Bool.true_and]
noncomputable def t7_65 : BankTree := .fork [w11,w47,w61,w82,w115,w162,w175,w199] t7_66 t7_81
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_65 : t7_65.rows.all (refuses 6 t6_0)=true := by simp only [t7_65,BankTree.rows,List.all_append,ok_t7_66,ok_t7_81,Bool.true_and]
noncomputable def t7_100 : BankTree := .block [[w11,w61,w99,w130,w153,w199],[w12,w23,w47,w61,w82,w115,w153,w199],[w13,w23,w47,w61,w82,w115,w153,w199],[w14,w23,w47,w61,w82,w115,w153,w205],[w14,w35,w47,w61,w82,w115,w153,w199],[w16,w23,w47,w61,w82,w115,w153,w199],[w17,w23,w47,w61,w82,w115,w153,w205],[w17,w35,w47,w61,w82,w115,w153,w199],[w18,w23,w47,w61,w82,w115,w153,w199],[w19,w23,w47,w61,w82,w115,w153,w205],[w19,w31,w47,w61,w82,w115,w153,w199],[w19,w35,w47,w61,w82,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_100 : t7_100.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_101 : BankTree := .block [[w19,w47,w61,w82,w115,w122,w153,w199],[w19,w47,w61,w82,w115,w153,w199,w205],[w19,w47,w61,w82,w115,w153,w205],[w23,w31,w47,w61,w82,w115,w153,w199],[w23,w35,w47,w61,w82,w115,w149,w199],[w23,w35,w47,w61,w82,w115,w153,w205],[w23,w35,w47,w61,w82,w115,w175,w199],[w23,w35,w47,w61,w82,w115,w192,w199],[w23,w35,w47,w61,w82,w115,w199,w229],[w23,w35,w47,w61,w82,w115,w199,w264],[w23,w35,w47,w61,w82,w115,w199,w303],[w23,w35,w47,w61,w82,w130,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_101 : t7_101.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_99 : BankTree := .fork [w19,w47,w61,w82,w115,w122,w153,w199] t7_100 t7_101
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_99 : t7_99.rows.all (refuses 6 t6_0)=true := by simp only [t7_99,BankTree.rows,List.all_append,ok_t7_100,ok_t7_101,Bool.true_and]
noncomputable def t7_103 : BankTree := .block [[w23,w35,w47,w61,w99,w115,w153,w199],[w23,w35,w47,w61,w110,w115,w153,w199],[w23,w35,w61,w82,w99,w115,w153,w199],[w23,w35,w61,w99,w115,w153,w199],[w23,w47,w49,w61,w82,w115,w153,w205],[w23,w47,w52,w61,w82,w115,w153,w205],[w23,w47,w54,w61,w82,w115,w153,w205],[w23,w47,w54,w61,w82,w122,w153,w199],[w23,w47,w55,w61,w82,w115,w153,w199],[w23,w47,w59,w61,w82,w115,w153,w205],[w23,w47,w60,w61,w82,w115,w153,w199],[w23,w47,w61,w65,w82,w115,w153,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_103 : t7_103.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_104 : BankTree := .block [[w23,w47,w61,w72,w82,w115,w153,w205],[w23,w47,w61,w77,w82,w115,w153,w205],[w23,w47,w61,w80,w82,w115,w153,w205],[w23,w47,w61,w81,w115,w122,w153,w199],[w23,w47,w61,w82,w85,w115,w153,w199],[w23,w47,w61,w82,w87,w115,w153,w205],[w23,w47,w61,w82,w93,w115,w153,w205],[w23,w47,w61,w82,w99,w115,w153,w205],[w23,w47,w61,w82,w110,w115,w153,w205],[w23,w47,w61,w82,w115,w120,w153,w205],[w23,w47,w61,w82,w115,w122,w149,w199],[w23,w47,w61,w82,w115,w122,w153,w205],[w23,w47,w61,w82,w115,w122,w175,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_104 : t7_104.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_102 : BankTree := .fork [w23,w47,w61,w72,w82,w115,w153,w205] t7_103 t7_104
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_102 : t7_102.rows.all (refuses 6 t6_0)=true := by simp only [t7_102,BankTree.rows,List.all_append,ok_t7_103,ok_t7_104,Bool.true_and]
noncomputable def t7_98 : BankTree := .fork [w23,w35,w47,w61,w99,w115,w153,w199] t7_99 t7_102
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_98 : t7_98.rows.all (refuses 6 t6_0)=true := by simp only [t7_98,BankTree.rows,List.all_append,ok_t7_99,ok_t7_102,Bool.true_and]
noncomputable def t7_107 : BankTree := .block [[w23,w47,w61,w82,w115,w122,w192,w199],[w23,w47,w61,w82,w115,w122,w199,w229],[w23,w47,w61,w82,w115,w122,w199,w264],[w23,w47,w61,w82,w115,w122,w199,w303],[w23,w47,w61,w82,w115,w126,w153,w205],[w23,w47,w61,w82,w115,w130,w153,w205],[w23,w47,w61,w82,w115,w138,w153,w199],[w23,w47,w61,w82,w115,w145,w153,w205],[w23,w47,w61,w82,w115,w149,w153,w205],[w23,w47,w61,w82,w115,w149,w161,w199],[w23,w47,w61,w82,w115,w149,w199,w205],[w23,w47,w61,w82,w115,w149,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_107 : t7_107.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_108 : BankTree := .block [[w23,w47,w61,w82,w115,w153,w161,w199],[w23,w47,w61,w82,w115,w153,w162,w205],[w23,w47,w61,w82,w115,w153,w175,w205],[w23,w47,w61,w82,w115,w153,w192,w205],[w23,w47,w61,w82,w115,w153,w199,w218],[w23,w47,w61,w82,w115,w153,w199,w311],[w23,w47,w61,w82,w115,w153,w201,w205],[w23,w47,w61,w82,w115,w153,w205,w206],[w23,w47,w61,w82,w115,w153,w205,w213],[w23,w47,w61,w82,w115,w153,w205,w218],[w23,w47,w61,w82,w115,w153,w205,w222],[w23,w47,w61,w82,w115,w153,w205,w224]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_108 : t7_108.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_106 : BankTree := .fork [w23,w47,w61,w82,w115,w153,w161,w199] t7_107 t7_108
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_106 : t7_106.rows.all (refuses 6 t6_0)=true := by simp only [t7_106,BankTree.rows,List.all_append,ok_t7_107,ok_t7_108,Bool.true_and]
noncomputable def t7_110 : BankTree := .block [[w23,w47,w61,w82,w115,w153,w205,w229],[w23,w47,w61,w82,w115,w153,w205,w250],[w23,w47,w61,w82,w115,w153,w205,w252],[w23,w47,w61,w82,w115,w153,w205,w264],[w23,w47,w61,w82,w115,w153,w205,w283],[w23,w47,w61,w82,w115,w153,w205,w286],[w23,w47,w61,w82,w115,w153,w205,w303],[w23,w47,w61,w82,w115,w153,w205,w309],[w23,w47,w61,w82,w115,w153,w205,w311],[w23,w47,w61,w82,w115,w175,w199,w205],[w23,w47,w61,w82,w115,w192,w199,w205],[w23,w47,w61,w82,w115,w192,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_110 : t7_110.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_111 : BankTree := .block [[w23,w47,w61,w82,w115,w199,w205,w229],[w23,w47,w61,w82,w115,w199,w205,w264],[w23,w47,w61,w82,w115,w199,w205,w303],[w23,w47,w61,w82,w115,w205,w229],[w23,w47,w61,w82,w115,w205,w264],[w23,w47,w61,w82,w115,w205,w303],[w23,w47,w61,w82,w120,w122,w153,w199],[w23,w47,w61,w82,w122,w126,w153,w199],[w23,w47,w61,w82,w122,w130,w153,w199],[w23,w47,w61,w82,w122,w145,w153,w199],[w23,w47,w61,w82,w122,w153,w199,w303],[w23,w47,w61,w82,w122,w199,w303],[w23,w47,w61,w82,w130,w138,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_111 : t7_111.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_109 : BankTree := .fork [w23,w47,w61,w82,w115,w199,w205,w229] t7_110 t7_111
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_109 : t7_109.rows.all (refuses 6 t6_0)=true := by simp only [t7_109,BankTree.rows,List.all_append,ok_t7_110,ok_t7_111,Bool.true_and]
noncomputable def t7_105 : BankTree := .fork [w23,w47,w61,w82,w115,w153,w205,w229] t7_106 t7_109
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_105 : t7_105.rows.all (refuses 6 t6_0)=true := by simp only [t7_105,BankTree.rows,List.all_append,ok_t7_106,ok_t7_109,Bool.true_and]
noncomputable def t7_97 : BankTree := .fork [w23,w47,w61,w82,w115,w122,w192,w199] t7_98 t7_105
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_97 : t7_97.rows.all (refuses 6 t6_0)=true := by simp only [t7_97,BankTree.rows,List.all_append,ok_t7_98,ok_t7_105,Bool.true_and]
noncomputable def t7_115 : BankTree := .block [[w23,w47,w61,w82,w130,w153,w199,w205],[w23,w47,w61,w99,w115,w122,w153,w199],[w23,w47,w61,w99,w115,w153,w199,w205],[w23,w47,w61,w99,w115,w153,w205],[w23,w47,w61,w110,w115,w122,w153,w199],[w23,w47,w61,w110,w115,w153,w199,w205],[w23,w47,w61,w110,w115,w153,w205],[w23,w47,w61,w115,w122,w153,w199,w264],[w23,w47,w61,w115,w122,w199,w264],[w23,w47,w61,w115,w153,w199,w205,w264],[w23,w47,w61,w115,w153,w205,w264],[w23,w47,w61,w115,w199,w205,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_115 : t7_115.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_116 : BankTree := .block [[w23,w47,w61,w115,w205,w264],[w23,w47,w82,w115,w122,w153,w199,w229],[w23,w47,w82,w115,w122,w199,w229],[w23,w47,w82,w115,w153,w199,w205,w229],[w23,w47,w82,w115,w153,w205,w229],[w23,w47,w82,w115,w199,w205,w229],[w23,w47,w82,w115,w205,w229],[w23,w61,w82,w99,w115,w122,w153,w199],[w23,w61,w82,w99,w115,w153,w199,w205],[w23,w61,w82,w99,w115,w153,w205],[w23,w61,w99,w115,w122,w153,w199],[w23,w61,w99,w115,w153,w199,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_116 : t7_116.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_114 : BankTree := .fork [w23,w47,w61,w115,w205,w264] t7_115 t7_116
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_114 : t7_114.rows.all (refuses 6 t6_0)=true := by simp only [t7_114,BankTree.rows,List.all_append,ok_t7_115,ok_t7_116,Bool.true_and]
noncomputable def t7_118 : BankTree := .block [[w23,w61,w99,w115,w153,w205],[w31,w47,w61,w82,w115,w153,w199],[w35,w47,w49,w61,w82,w115,w153,w199],[w35,w47,w52,w61,w82,w115,w153,w199],[w35,w47,w53,w61,w82,w115,w153,w199],[w35,w47,w54,w61,w82,w115,w153,w199],[w35,w47,w59,w61,w82,w115,w153,w199],[w35,w47,w61,w65,w82,w115,w153,w199],[w35,w47,w61,w72,w82,w115,w153,w199],[w35,w47,w61,w74,w82,w115,w153,w199],[w35,w47,w61,w77,w82,w115,w153,w199],[w35,w47,w61,w80,w82,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_118 : t7_118.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_119 : BankTree := .block [[w35,w47,w61,w82,w87,w115,w153,w199],[w35,w47,w61,w82,w93,w115,w153,w199],[w35,w47,w61,w82,w96,w115,w153,w199],[w35,w47,w61,w82,w99,w115,w153,w199],[w35,w47,w61,w82,w110,w115,w153,w199],[w35,w47,w61,w82,w115,w120,w153,w199],[w35,w47,w61,w82,w115,w122,w153,w199],[w35,w47,w61,w82,w115,w126,w153,w199],[w35,w47,w61,w82,w115,w130,w153,w199],[w35,w47,w61,w82,w115,w138,w153,w199],[w35,w47,w61,w82,w115,w145,w153,w199],[w35,w47,w61,w82,w115,w149,w153,w199],[w35,w47,w61,w82,w115,w149,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_119 : t7_119.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_117 : BankTree := .fork [w35,w47,w61,w82,w87,w115,w153,w199] t7_118 t7_119
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_117 : t7_117.rows.all (refuses 6 t6_0)=true := by simp only [t7_117,BankTree.rows,List.all_append,ok_t7_118,ok_t7_119,Bool.true_and]
noncomputable def t7_113 : BankTree := .fork [w23,w61,w99,w115,w153,w205] t7_114 t7_117
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_113 : t7_113.rows.all (refuses 6 t6_0)=true := by simp only [t7_113,BankTree.rows,List.all_append,ok_t7_114,ok_t7_117,Bool.true_and]
noncomputable def t7_122 : BankTree := .block [[w35,w47,w61,w82,w115,w153,w162,w199],[w35,w47,w61,w82,w115,w153,w175,w199],[w35,w47,w61,w82,w115,w153,w182,w199],[w35,w47,w61,w82,w115,w153,w192,w199],[w35,w47,w61,w82,w115,w153,w199,w201],[w35,w47,w61,w82,w115,w153,w199,w205],[w35,w47,w61,w82,w115,w153,w199,w213],[w35,w47,w61,w82,w115,w153,w199,w218],[w35,w47,w61,w82,w115,w153,w199,w222],[w35,w47,w61,w82,w115,w153,w199,w229],[w35,w47,w61,w82,w115,w153,w199,w250],[w35,w47,w61,w82,w115,w153,w199,w264]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_122 : t7_122.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_123 : BankTree := .block [[w35,w47,w61,w82,w115,w153,w199,w283],[w35,w47,w61,w82,w115,w153,w199,w303],[w35,w47,w61,w82,w115,w153,w199,w309],[w35,w47,w61,w82,w115,w153,w205],[w35,w47,w61,w82,w115,w175,w199],[w35,w47,w61,w82,w115,w192,w199],[w35,w47,w61,w82,w115,w199,w229],[w35,w47,w61,w82,w115,w199,w264],[w35,w47,w61,w82,w115,w199,w303],[w35,w47,w61,w82,w130,w153,w199],[w35,w47,w61,w99,w115,w153,w199],[w35,w47,w61,w110,w115,w153,w199],[w35,w61,w82,w99,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_123 : t7_123.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_121 : BankTree := .fork [w35,w47,w61,w82,w115,w153,w199,w283] t7_122 t7_123
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_121 : t7_121.rows.all (refuses 6 t6_0)=true := by simp only [t7_121,BankTree.rows,List.all_append,ok_t7_122,ok_t7_123,Bool.true_and]
noncomputable def t7_125 : BankTree := .block [[w35,w61,w99,w115,w153,w199],[w47,w61,w72,w82,w115,w122,w153,w199],[w47,w61,w72,w82,w115,w153,w199,w205],[w47,w61,w72,w82,w115,w153,w205],[w47,w61,w82,w115,w122,w130,w153,w199],[w47,w61,w82,w115,w122,w138,w153,w199],[w47,w61,w82,w115,w122,w153,w175,w199],[w47,w61,w82,w115,w122,w153,w199,w213],[w47,w61,w82,w115,w122,w175,w199],[w47,w61,w82,w115,w130,w138,w153,w199],[w47,w61,w82,w115,w130,w153,w199,w205],[w47,w61,w82,w115,w130,w153,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_125 : t7_125.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_126 : BankTree := .block [[w47,w61,w82,w115,w138,w153,w199],[w47,w61,w82,w115,w153,w175,w199,w205],[w47,w61,w82,w115,w153,w175,w205],[w47,w61,w82,w115,w153,w199,w205,w213],[w47,w61,w82,w115,w153,w199,w205,w218],[w47,w61,w82,w115,w153,w199,w213,w218],[w47,w61,w82,w115,w153,w199,w218],[w47,w61,w82,w115,w153,w205,w213],[w47,w61,w82,w115,w153,w205,w218],[w47,w61,w82,w115,w175,w199,w205],[w47,w61,w82,w122,w130,w153,w199],[w47,w61,w82,w130,w138,w153,w199],[w47,w61,w82,w130,w153,w199,w205]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_126 : t7_126.rows.all (refuses 6 t6_0)=true := by decide +kernel
noncomputable def t7_124 : BankTree := .fork [w47,w61,w82,w115,w138,w153,w199] t7_125 t7_126
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_124 : t7_124.rows.all (refuses 6 t6_0)=true := by simp only [t7_124,BankTree.rows,List.all_append,ok_t7_125,ok_t7_126,Bool.true_and]
noncomputable def t7_120 : BankTree := .fork [w35,w61,w99,w115,w153,w199] t7_121 t7_124
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_120 : t7_120.rows.all (refuses 6 t6_0)=true := by simp only [t7_120,BankTree.rows,List.all_append,ok_t7_121,ok_t7_124,Bool.true_and]
noncomputable def t7_112 : BankTree := .fork [w35,w47,w61,w82,w115,w153,w162,w199] t7_113 t7_120
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_112 : t7_112.rows.all (refuses 6 t6_0)=true := by simp only [t7_112,BankTree.rows,List.all_append,ok_t7_113,ok_t7_120,Bool.true_and]
noncomputable def t7_96 : BankTree := .fork [w23,w47,w61,w82,w130,w153,w199,w205] t7_97 t7_112
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_96 : t7_96.rows.all (refuses 6 t6_0)=true := by simp only [t7_96,BankTree.rows,List.all_append,ok_t7_97,ok_t7_112,Bool.true_and]
noncomputable def t7_64 : BankTree := .fork [w11,w61,w99,w130,w153,w199] t7_65 t7_96
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_64 : t7_64.rows.all (refuses 6 t6_0)=true := by simp only [t7_64,BankTree.rows,List.all_append,ok_t7_65,ok_t7_96,Bool.true_and]
noncomputable def t7_0 : BankTree := .fork [w11,w29,w47,w61,w82,w115,w153,w199] t7_1 t7_64
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t7_0 : t7_0.rows.all (refuses 6 t6_0)=true := by simp only [t7_0,BankTree.rows,List.all_append,ok_t7_1,ok_t7_64,Bool.true_and]
theorem safe7 : Safe 7 t7_0 := certify 6 t6_0 t7_0 safe6 ok_t7_0
noncomputable def t8_2 : BankTree := .block [[w0,w11,w23,w47,w61,w82,w115,w153,w199],[w1,w11,w23,w47,w61,w82,w115,w153,w199],[w2,w11,w23,w47,w61,w82,w115,w153,w199],[w3,w11,w23,w47,w61,w82,w115,w153,w199],[w4,w11,w23,w47,w61,w82,w115,w153,w199],[w5,w11,w23,w47,w61,w82,w115,w153,w199],[w6,w11,w23,w47,w61,w82,w115,w153,w199],[w7,w11,w23,w47,w61,w82,w115,w153,w199],[w8,w11,w23,w47,w61,w82,w115,w153,w199],[w9,w11,w23,w47,w61,w82,w115,w153,w199],[w11,w14,w23,w47,w61,w82,w115,w153,w199],[w11,w17,w23,w47,w61,w82,w115,w153,w199],[w11,w19,w23,w47,w61,w82,w115,w153,w199],[w11,w19,w47,w61,w82,w115,w153,w199],[w11,w23,w35,w47,w61,w82,w115,w153,w199],[w11,w23,w47,w49,w61,w82,w115,w153,w199],[w11,w23,w47,w52,w61,w82,w115,w153,w199],[w11,w23,w47,w54,w61,w82,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t8_2 : t8_2.rows.all (refuses 7 t7_0)=true := by decide +kernel
noncomputable def t8_3 : BankTree := .block [[w11,w23,w47,w59,w61,w82,w115,w153,w199],[w11,w23,w47,w61,w65,w82,w115,w153,w199],[w11,w23,w47,w61,w72,w82,w115,w153,w199],[w11,w23,w47,w61,w77,w82,w115,w153,w199],[w11,w23,w47,w61,w80,w82,w115,w153,w199],[w11,w23,w47,w61,w82,w87,w115,w153,w199],[w11,w23,w47,w61,w82,w93,w115,w153,w199],[w11,w23,w47,w61,w82,w99,w115,w153,w199],[w11,w23,w47,w61,w82,w110,w115,w153,w199],[w11,w23,w47,w61,w82,w115,w120,w153,w199],[w11,w23,w47,w61,w82,w115,w122,w153,w199],[w11,w23,w47,w61,w82,w115,w126,w153,w199],[w11,w23,w47,w61,w82,w115,w130,w153,w199],[w11,w23,w47,w61,w82,w115,w145,w153,w199],[w11,w23,w47,w61,w82,w115,w149,w153,w199],[w11,w23,w47,w61,w82,w115,w149,w199],[w11,w23,w47,w61,w82,w115,w153,w162,w199],[w11,w23,w47,w61,w82,w115,w153,w175,w199],[w11,w23,w47,w61,w82,w115,w153,w192,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t8_3 : t8_3.rows.all (refuses 7 t7_0)=true := by decide +kernel
noncomputable def t8_1 : BankTree := .fork [w11,w23,w47,w59,w61,w82,w115,w153,w199] t8_2 t8_3
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t8_1 : t8_1.rows.all (refuses 7 t7_0)=true := by simp only [t8_1,BankTree.rows,List.all_append,ok_t8_2,ok_t8_3,Bool.true_and]
noncomputable def t8_5 : BankTree := .block [[w11,w23,w47,w61,w82,w115,w153,w199,w201],[w11,w23,w47,w61,w82,w115,w153,w199,w205],[w11,w23,w47,w61,w82,w115,w153,w199,w213],[w11,w23,w47,w61,w82,w115,w153,w199,w222],[w11,w23,w47,w61,w82,w115,w153,w199,w229],[w11,w23,w47,w61,w82,w115,w153,w199,w250],[w11,w23,w47,w61,w82,w115,w153,w199,w264],[w11,w23,w47,w61,w82,w115,w153,w199,w283],[w11,w23,w47,w61,w82,w115,w153,w199,w303],[w11,w23,w47,w61,w82,w115,w153,w199,w309],[w11,w23,w47,w61,w82,w115,w153,w205],[w11,w23,w47,w61,w82,w115,w175,w199],[w11,w23,w47,w61,w82,w115,w192,w199],[w11,w23,w47,w61,w82,w115,w199,w229],[w11,w23,w47,w61,w82,w115,w199,w264],[w11,w23,w47,w61,w82,w115,w199,w303],[w11,w23,w47,w61,w82,w130,w153,w199],[w11,w23,w47,w61,w99,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t8_5 : t8_5.rows.all (refuses 7 t7_0)=true := by decide +kernel
noncomputable def t8_6 : BankTree := .block [[w11,w23,w47,w61,w110,w115,w153,w199],[w11,w23,w47,w61,w115,w153,w199,w264],[w11,w23,w47,w61,w115,w199,w264],[w11,w23,w47,w82,w115,w153,w199,w229],[w11,w23,w47,w82,w115,w199,w229],[w11,w23,w61,w82,w99,w115,w153,w199],[w11,w23,w61,w99,w115,w153,w199],[w11,w35,w47,w61,w82,w115,w153,w199],[w11,w47,w61,w72,w82,w115,w153,w199],[w11,w47,w61,w82,w115,w130,w153,w199],[w11,w47,w61,w82,w115,w153,w175,w199],[w11,w47,w61,w82,w115,w153,w199,w213],[w11,w47,w61,w82,w115,w175,w199],[w11,w47,w61,w82,w130,w153,w199],[w23,w35,w47,w61,w82,w115,w153,w199],[w23,w47,w61,w82,w115,w122,w153,w199],[w23,w47,w61,w82,w115,w153,w199,w205],[w23,w47,w61,w82,w115,w153,w205],[w35,w47,w61,w82,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t8_6 : t8_6.rows.all (refuses 7 t7_0)=true := by decide +kernel
noncomputable def t8_4 : BankTree := .fork [w11,w23,w47,w61,w110,w115,w153,w199] t8_5 t8_6
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t8_4 : t8_4.rows.all (refuses 7 t7_0)=true := by simp only [t8_4,BankTree.rows,List.all_append,ok_t8_5,ok_t8_6,Bool.true_and]
noncomputable def t8_0 : BankTree := .fork [w11,w23,w47,w61,w82,w115,w153,w199,w201] t8_1 t8_4
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t8_0 : t8_0.rows.all (refuses 7 t7_0)=true := by simp only [t8_0,BankTree.rows,List.all_append,ok_t8_1,ok_t8_4,Bool.true_and]
theorem safe8 : Safe 8 t8_0 := certify 7 t7_0 t8_0 safe7 ok_t8_0
noncomputable def t9_0 : BankTree := .block [[w11,w23,w47,w61,w82,w115,w153,w199]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ok_t9_0 : t9_0.rows.all (refuses 8 t8_0)=true := by decide +kernel
theorem safe9 : Safe 9 t9_0 := certify 8 t8_0 t9_0 safe8 ok_t9_0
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

theorem result : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 4) => (6070 : ℕ).testBit (4 * u.val + v.val)) 9) := by
  rintro ⟨C, hm, hs, hr⟩
  exact no_small C hm hs hr

end PEqualNP.Outside.L_meta_53738.Minor

theorem PEqualNP.Outside.L_meta_53738 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (291574 : ℕ).testBit (6 * u.val + v.val)) 11) := fun h => PEqualNP.Outside.L_meta_53738.Minor.result (PEqualNP.Outside.L_meta_53738.minor h)
