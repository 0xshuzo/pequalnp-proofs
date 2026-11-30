import PEqualNP.Defs

-- Wire bypass lemmas from the published L_meta_1485.
namespace PEqualNP.Outside.L_meta_76502.Pin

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

end PEqualNP.Outside.L_meta_76502.Pin


namespace PEqualNP.Outside.L_meta_76502.Shrink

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

end PEqualNP.Outside.L_meta_76502.Shrink

namespace PEqualNP.Outside.L_meta_76502.Contraction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open PEqualNP.Outside.L_meta_76502.Pin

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

end PEqualNP.Outside.L_meta_76502.Contraction

namespace PEqualNP.Outside.L_meta_76502.Contraction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open PEqualNP.Outside.L_meta_76502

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

end PEqualNP.Outside.L_meta_76502.Contraction


namespace PEqualNP.Outside.L_meta_76502.Isolated
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open PEqualNP.Outside.L_meta_76502
open Pin

lemma ops {C : Circuit} (hm : Monotone2 C) (k : Nat) (hk : k<C.gates.length) :
    (gateAt C k).op = .and ∨ (gateAt C k).op = .or := by
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (hm _ (gateAt_mem hk)).1

lemma bm {C : Circuit} (hm : Monotone2 C) (n r a : Nat) : Monotone2 (bypass n C r a) := by
  intro g hg
  obtain ⟨g',hg',hop,hlen⟩ := bypass_mem g hg
  rw [hop,hlen]
  exact hm g' hg'

lemma remDistinct {C : Circuit} (hm : Monotone2 C) {r s p q n : Nat}
    (hr : r<C.gates.length) (hs : s<C.gates.length) (hrs : r<s)
    (hp : p<n) (hq : q<n) (pr : p∈(gateAt C r).inputs) (qs : q∈(gateAt C s).inputs) :
    ∃ D : Circuit, Monotone2 D ∧ D.size+2=C.size ∧
      ∀ x : List Bool, x.length=n → x.getD p false=false → x.getD q false=false → D.eval x=C.eval x := by
  obtain ⟨a,ha,hh⟩ := reader_alias _ _ (n+r) p (by omega) (ops hm r hr) (hm _ (gateAt_mem hr)).2 pr
  let E := bypass n C r a
  have hl : E.gates.length = C.gates.length-1 := bypass_length _ _ _ _
  have read : q∈(gateAt E (s-1)).inputs := by
    change q∈(gateAt (bypass n C r a) (s-1)).inputs
    rw [gateAt_bypass (by omega),if_neg (by omega : ¬s-1<r),show s-1+1=s by omega]
    change q ∈ (gateAt C s).inputs.map (aliasWire (n+r) a)
    exact List.mem_map.mpr ⟨q,qs,aliasWire_lt_self (by omega)⟩
  obtain ⟨D,md,cost,eqn⟩ := deleteReader (bm hm n r a) hq (by change s-1<E.gates.length; omega) read
  refine ⟨D,md,?_,?_⟩
  · change D.size+1=E.gates.length at cost
    change D.size+2=C.gates.length
    omega
  · intro x hx xp xq
    rw [eqn x hx xq]
    apply bypass_eval_eq hx (ops hm) hr (Or.inl ha)
    rw [val_gate hx hr]
    exact hh (val C x) (by rw [val_input hx hp,xp])

lemma twoShape {a b : Nat} {ls : List Nat} (h : ls.length≤2) (ne : a≠b)
    (pa : a∈ls) (pb : b∈ls) : ls=[a,b] ∨ ls=[b,a] := by
  match ls with
  | [] => simp at pa
  | [_] => simp_all
  | [i,j] =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at pa pb
    rcases pa with ai|aj <;> rcases pb with bi|bj <;> simp_all
  | _::_::_::_ => simp at h

end PEqualNP.Outside.L_meta_76502.Isolated

namespace PEqualNP.Outside.L_meta_76502.Isolated
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open PEqualNP.Outside.L_meta_76502
open Pin

theorem remCommon {C : Circuit} {n p q r : Nat} (hm : Monotone2 C) (back : ReadsBack n C)
    (hp : p<n) (hq : q<n) (pq : p≠q) (hr : r<C.gates.length)
    (rp : p∈(gateAt C r).inputs) (rq : q∈(gateAt C r).inputs)
    {a b z : List Bool} (ha : a.length=n) (hb : b.length=n) (hz : z.length=n)
    (cmp : ∀ i, i≠p → a.getD i false=true → b.getD i false=true)
    (pa : C.eval a=true) (nb : C.eval b=false) (pz : C.eval z=true)
    (zp : z.getD p false=false) (zq : z.getD q false=false) :
    ∃ D : Circuit, Monotone2 D ∧ D.size+2=C.size ∧
     ∀ x : List Bool, x.length=n → x.getD p false=false → x.getD q false=false → D.eval x=C.eval x := by
  let E := bypass n C r p
  have hl : E.gates.length = C.gates.length-1 := bypass_length _ _ _ _
  have wire (x : List Bool) (hx : x.length=n) (xp : x.getD p false=false) (xq : x.getD q false=false) :
      val C x (n+r) = false := by
    have vp : val C x p = false := (val_input hx hp).trans xp
    have vq : val C x q = false := (val_input hx hq).trans xq
    have ip : p < n+r := by omega
    have iq : q < n+r := by omega
    rw [val_gate hx hr]
    rcases twoShape (hm _ (gateAt_mem hr)).2 pq rp rq with h|h <;>
      rcases ops hm r hr with hh|hh <;>
      rw [h,hh] <;>
      simp only [List.map_cons,List.map_nil,if_pos ip,if_pos iq,vp,vq] <;> rfl
  have same (x : List Bool) (hx : x.length=n) (xp : x.getD p false=false) (xq : x.getD q false=false) :
      E.eval x=C.eval x := by
    apply bypass_eval_eq hx (ops hm) hr (Or.inl (by omega))
    rw [wire x hx xp xq,val_input hx hp,xp]
  have notRoot : C.output ≠ n+r := by
    intro e
    rw [eval_eq_val,e,wire z hz zp zq] at pz
    contradiction
  have reader : ∃ k, k<E.gates.length ∧ p∈(gateAt E k).inputs := by
    by_cases hit : ∃ k, k<C.gates.length ∧ n+r∈(gateAt C k).inputs
    · obtain ⟨k,hk,hkread⟩ := hit
      have after := back k hk (n+r) hkread
      refine ⟨k-1,by omega,?_⟩
      change p∈(gateAt (bypass n C r p) (k-1)).inputs
      rw [gateAt_bypass (by omega),if_neg (by omega : ¬ k-1<r),show k-1+1=k by omega]
      change p ∈ (gateAt C k).inputs.map (aliasWire (n+r) p)
      exact List.mem_map.mpr ⟨n+r,hkread,aliasWire_self _ _⟩
    · have always (x : List Bool) (hx : x.length=n) : E.eval x=C.eval x :=
        bypass_eval_unread hx (ops hm) hr (Or.inl (by omega)) notRoot
          (fun k hk mem => hit ⟨k,hk,mem⟩)
      have out : E.output≠p := by
        intro e
        have eqn := (always z hz).trans pz
        rw [eval_eq_val,e,val_input hz hp,zp] at eqn
        contradiction
      exact Contraction.reader_of_order (bm hm n r p) ha hb cmp out
        ((always a ha).trans pa) ((always b hb).trans nb)
  obtain ⟨k,hk,read⟩ := reader
  obtain ⟨D,md,cost,eqn⟩ := deleteReader (bm hm n r p) hp hk read
  refine ⟨D,md,?_,?_⟩
  · change D.size+1=E.gates.length at cost
    change D.size+2=C.gates.length
    omega
  · intro x hx xp xq
    exact (eqn x hx xp).trans (same x hx xp xq)

end PEqualNP.Outside.L_meta_76502.Isolated

namespace PEqualNP.Outside.L_meta_76502.Isolated
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open PEqualNP.Outside.L_meta_76502
open Pin

def row : Fin 4 → Fin 6 := ![0,2,3,4]
def col : Fin 5 → Fin 6 := ![0,2,3,4,5]
def wireMap (S i : Nat) : Nat := [5,S,6,7,8,S,0,S,1,2,3,4].getD i S
def old (i j : Fin 6) := Nat.testBit 829702313 (6*i.val+j.val)
def core (u : Fin 5) (v : Fin 4) := Nat.testBit 640365 (4*u.val+v.val)

theorem lowCost {k : Nat} {C : Circuit} (hm : Monotone2 C) (back : ReadsBack 12 C)
    (hs : C.size ≤ k+2) (rep : Represents old C) : RepSizeAtMost core k := by
  let a := oneEach (1:Fin 6) (1:Fin 6)
  let b := oneEach (0:Fin 6) (1:Fin 6)
  let t := oneEach (1:Fin 6) (0:Fin 6)
  let z := oneEach (0:Fin 6) (0:Fin 6)
  have pa : C.eval a = true := by dsimp only [a]; rw [rep]; decide
  have nb : C.eval b = false := by dsimp only [b]; rw [rep]; decide
  have nt : C.eval t = false := by dsimp only [t]; rw [rep]; decide
  have pz : C.eval z = true := by dsimp only [z]; rw [rep]; decide
  have cmp (i : Nat) (hi : i≠1) (v : a.getD i false=true) : b.getD i false=true := by
    by_cases h : i<12
    · exact (show ∀ j : Fin 12, j.val≠1 → a.getD j.val false=true → b.getD j.val false=true by decide +kernel) ⟨i,h⟩ hi v
    · rw [List.getD_eq_default _ _ (by
          have al : a.length=12 := by decide
          omega)] at v
      contradiction
  have cmp' (i : Nat) (hi : i≠7) (v : a.getD i false=true) : t.getD i false=true := by
    by_cases h : i<12
    · exact (show ∀ j : Fin 12, j.val≠7 → a.getD j.val false=true → t.getD j.val false=true by decide +kernel) ⟨i,h⟩ hi v
    · rw [List.getD_eq_default _ _ (by
          have al : a.length=12 := by decide
          omega)] at v
      contradiction
  have raw (j : Nat) (hj : j<12) (lo : z.getD j false=false) : C.output≠j := by
    intro eqn
    rw [eval_eq_val,eqn,val_input (show z.length=12 by decide) hj,lo] at pz
    contradiction
  obtain ⟨r,hr,rr⟩ := Contraction.reader_of_order hm (n:=12) (by decide) (by decide) cmp (raw 1 (by decide) (by decide)) pa nb
  obtain ⟨s,hq,rq⟩ := Contraction.reader_of_order hm (n:=12) (by decide) (by decide) cmp' (raw 7 (by decide) (by decide)) pa nt
  have two : ∃ D : Circuit, Monotone2 D ∧ D.size+2=C.size ∧ ∀ x : List Bool, x.length=12 →
      x.getD 1 false=false → x.getD 7 false=false → D.eval x=C.eval x := by
    rcases lt_trichotomy r s with lt|eqn|gt
    · exact remDistinct hm hr hq lt (by decide) (by decide) rr rq
    · subst s
      exact remCommon hm back (by decide) (by decide) (by decide) hr rr rq (a:=a) (b:=b) (z:=z)
        (by decide) (by decide) (by decide) cmp pa nb pz (by decide) (by decide)
    · obtain ⟨D,md,cd,ev⟩ := remDistinct hm hq hr gt (show 7<12 by decide) (show 1<12 by decide) rq rr
      exact ⟨D,md,cd,fun x hx h1 h7 => ev x hx h7 h1⟩
  obtain ⟨D,md,cd,ev⟩ := two
  let S := 9+D.gates.length
  have route (i : Nat) (hi : i<12) : wireMap S i<9 ∨ wireMap S i=S := by
    interval_cases i <;> simp [wireMap]
  refine ⟨Shrink.reduced 12 9 (wireMap S) D,Shrink.mono _ _ _ md,by rw [Shrink.cost]; omega,?_⟩
  intro u v
  let x := oneEach (row v) (col u)
  let y := oneEach u v
  have lx : x.length=12 := by simp [x,oneEach]
  have ly : y.length=9 := by simp [y,oneEach]
  have blank : x.getD 1 false=false ∧ x.getD 7 false=false := (show ∀ v : Fin 4, ∀ u : Fin 5,
      (oneEach (row v) (col u)).getD 1 false=false ∧ (oneEach (row v) (col u)).getD 7 false=false by decide +kernel) v u
  have agree (i : Nat) (hi : i<12) : x.getD i false = y.getD (wireMap S i) false := by
    have num := (show ∀ v : Fin 4, ∀ u : Fin 5, ∀ j : Fin 12,
      (oneEach (row v) (col u)).getD j.val false = (oneEach u v).getD (wireMap 9 j.val) false by decide +kernel) v u ⟨i,hi⟩
    change x.getD i false=y.getD (wireMap 9 i) false at num
    rw [num]
    have big : y.length ≤ S := by dsimp [S]; omega
    have h9 : y.getD 9 false = false := List.getD_eq_default _ _ (show y.length≤9 by omega)
    have hS : y.getD S false = false := List.getD_eq_default _ _ big
    interval_cases i <;> first | rfl | exact h9.trans hS.symm
  change (Shrink.reduced 12 9 (wireMap S) D).eval y = core u v
  rw [Shrink.evaluation (wireMap S) route D (Nat.le_refl _) x y lx ly agree,ev x lx blank.1 blank.2]
  change C.eval (oneEach (row v) (col u))=core u v
  rw [rep]
  exact (show ∀ u : Fin 5, ∀ v : Fin 4, old (row v) (col u)=core u v by decide +kernel) u v
end PEqualNP.Outside.L_meta_76502.Isolated
