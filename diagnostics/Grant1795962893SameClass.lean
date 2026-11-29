import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17267
namespace GridCircuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
def Good (base : ℕ) (gs : List Gate) := ∀ j (hj : j<gs.length),
  (gs[j].op = .and ∨ gs[j].op = .or) ∧ gs[j].inputs.length = 2 ∧ ∀ i ∈ gs[j].inputs, i < base+j
theorem good_iff (n) (C : Circuit) : Good n C.gates ↔ IsAO2 n C := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro g hg; obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg; exact (h j hj).1
    · intro j hj k hk
      have eq : gateAt C j = C.gates[j] := by simp [gateAt,List.getD,hj]
      exact (h j hj).2.2 k (eq ▸ hk)
    · intro g hg; obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg; exact (h j hj).2.1
  · rintro ⟨hm,hb,ha⟩ j hj
    have eq : gateAt C j = C.gates[j] := by simp [gateAt,List.getD,hj]
    exact ⟨hm _ (List.getElem_mem hj),ha _ (List.getElem_mem hj),fun k hk => hb j hj k (eq ▸ hk)⟩

theorem good_append {n} {a b : List Gate} (ha : Good n a) (hb : Good (n+a.length) b) : Good n (a++b) := by
  intro j hj
  by_cases h : j<a.length
  · simpa only [List.getElem_append_left h] using ha j h
  · have hy : j-a.length < b.length := by simp at hj; omega
    have h1 := hb (j-a.length) hy
    rw [show n+a.length+(j-a.length)=n+j by omega] at h1
    simpa only [List.getElem_append_right (by omega : a.length≤j)] using h1

def name {n m} (f : Fin n → Fin m) (base i : ℕ) :=
  if hi : i<n then (f ⟨i,hi⟩).val else base+(i-n)
def renameG {n m} (f : Fin n → Fin m) (base : ℕ) (g : Gate) : Gate :=
  ⟨g.op,g.inputs.map (name f base)⟩
theorem name_lt {n m} (f : Fin n → Fin m) {base j i : ℕ} (hb : m≤base) (hi : i<n+j) :
    name f base i < base+j := by
  unfold name
  split
  next h => have := (f ⟨i,h⟩).isLt; omega
  next => omega

theorem good_rename {n m base gs} (f : Fin n → Fin m) (hb : m≤base) (h : Good n gs) :
    Good base (gs.map (renameG f base)) := by
  intro j hj
  have hj' : j<gs.length := by simpa using hj
  simp only [List.getElem_map,renameG,List.length_map]
  obtain ⟨ho,hl,hi⟩ := h j hj'
  refine ⟨ho,hl,?_⟩
  intro k hk
  obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hk
  exact name_lt f hb (hi i hi')

def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def run (gs : List Gate) (w : List Bool) := gs.foldl step w
theorem len (gs : List Gate) (w : List Bool) : (run gs w).length = w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (step w g)).length = _
    rw [ih]; simp [step]; omega
theorem old (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k<w.length) : (run gs w).getD k false = w.getD k false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (step w g)).getD k false = _
    rw [ih (step w g) (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ hk

theorem lookup {n m} (f : Fin n → Fin m) (W : List Bool) (hw : m ≤ W.length)
    (x : Fin n → Bool) (ag : ∀ p, W.getD (f p).val false = x p) (z : List Bool) (i : Nat) :
    (W++z).getD (name f W.length i) false = (List.ofFn x++z).getD i false := by
  unfold name
  split
  next hi =>
    rw [List.getD_append _ _ _ _ (by have := (f ⟨i,hi⟩).isLt; omega),List.getD_append _ _ _ _ (by simpa)]
    simpa [List.getD,hi] using ag ⟨i,hi⟩
  next hi =>
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : W.length ≤ W.length+(i-n)),
      List.getElem?_append_right (by simp;omega : (List.ofFn x).length ≤ i),List.length_ofFn,Nat.add_sub_cancel_left]

theorem sim {n m} (f : Fin n → Fin m) (W : List Bool) (hw : m≤W.length)
    (x : Fin n → Bool) (ag : ∀ p, W.getD (f p).val false = x p) (gs : List Gate) (z : List Bool) :
    ∃ endBits, run gs (List.ofFn x ++ z) = List.ofFn x ++ endBits ∧
      run (gs.map (renameG f W.length)) (W++z) = W++endBits := by
  induction gs generalizing z with
  | nil => exact ⟨z,rfl,rfl⟩
  | cons g gs ih =>
    let bit := g.op.eval (g.inputs.map fun i => (List.ofFn x ++ z).getD i false)
    obtain ⟨t,h1,h2⟩ := ih (z++[bit])
    refine ⟨t,?_,?_⟩
    · simpa [run,step,bit,List.append_assoc] using h1
    · have hstep : step (W++z) (renameG f W.length g) = W++(z++[bit]) := by
        simp only [step,renameG,List.map_map,Function.comp_def,lookup f W hw x ag,List.append_assoc,bit]
      change run _ (step (W++z) (renameG f W.length g)) = _
      rw [hstep];exact h2

theorem copy_val {n m} (f : Fin n → Fin m) (W : List Bool) (hw : m≤W.length)
    (x : Fin n → Bool) (ag : ∀ p, W.getD (f p).val false = x p) (C : Circuit) :
    (run (C.gates.map (renameG f W.length)) W).getD (name f W.length C.output) false = circuitFun n C x := by
  obtain ⟨z,h1,h2⟩ := sim f W hw x ag C.gates []
  simp only [List.append_nil] at h1 h2
  change _ = (run C.gates (List.ofFn x)).getD C.output false
  rw [h1,h2,lookup _ _ hw x ag]

end GridCircuit
end PEqualNP.Outside.L_meta_17267
namespace PEqualNP.Outside.L_meta_17267.Bypass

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

open PEqualNP.TopForm PEqualNP.MetaComplexity
theorem foldAnywhere {n m : ℕ} (f : Fin n → Fin m) (u v : Fin n) (same : f u=f v)
    (C : Circuit) (ok : IsAO2 n C) (r : ℕ) (hr : r<C.gates.length)
    (raw : (gateAt C r).inputs=[u.val,v.val]) :
    ∃ D : Circuit, IsAO2 m D ∧ D.size<C.size ∧
      ∀ x, circuitFun m D x=circuitFun n C (x ∘ f) := by
  let S := bypass n C r u.val
  have hu : u.val<n+r := by have := u.isLt; omega
  have hv : v.val<n+r := by have := v.isLt; omega
  have hS : IsAO2 n S := isAO2_bypass ok hu
  let D : Circuit := ⟨S.gates.map (GridCircuit.renameG f m),GridCircuit.name f m S.output⟩
  refine ⟨D,(GridCircuit.good_iff m D).mp (GridCircuit.good_rename f le_rfl ((GridCircuit.good_iff n S).mpr hS)),?_,?_⟩
  · simp only [Circuit.size,D,S,List.length_map,bypass_length]
    omega
  · intro x
    let y := List.ofFn (x ∘ f)
    have hy : y.length=n := List.length_ofFn
    have hgate : ∀ k<C.gates.length,(gateAt C k).op=.and ∨ (gateAt C k).op=.or :=
      fun k hk => ok.1 _ (gateAt_mem hk)
    have ug : val C y u.val = x (f u) := by rw [val_input hy u.isLt]; simp [y,List.getD]
    have vg : val C y v.val = x (f v) := by rw [val_input hy v.isLt]; simp [y,List.getD]
    have idm : val C y (n+r) = val C y u.val := by
      rw [val_gate hy hr,raw]
      rcases hgate r hr with hop|hop <;> simp [hop,GateOp.eval,hu,hv,ug,vg,same]
    have bypassed := bypass_eval_eq hy hgate hr (Or.inl hu) idm
    have h := GridCircuit.copy_val f (List.ofFn x) (by simp) (x ∘ f) (fun i => by simp [List.getD]) S
    have dd : circuitFun m D x=circuitFun n S (x ∘ f) := by
      change (GridCircuit.run (S.gates.map (GridCircuit.renameG f m)) (List.ofFn x)).getD (GridCircuit.name f m S.output) false = _
      simpa only [List.length_ofFn] using h
    exact dd.trans bypassed
end PEqualNP.Outside.L_meta_17267.Bypass
namespace PEqualNP.Outside.L_meta_17267.Rows
open Finset PEqualNP.TopForm PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
abbrev Edges (n m : Nat) := Finset (Fin n × Fin m)
def linear {n m} (E : Edges n m) := ∀ a b i j, a≠b → i≠j →
  ¬ ((a,i)∈E ∧ (a,j)∈E ∧ (b,i)∈E ∧ (b,j)∈E)
def budget {n m} (E : Edges n m) (s : Nat) := ∃ A : Finset (Fin n), ∃ B : Finset (Fin m),
  (∀ e∈E, e.1∈A ∨ e.2∈B) ∧ E.card+A.card+B.card ≤ s+1
def active {n m} (E : Edges n m) := E.image Prod.fst
def foldRow {n} (u v i : Fin n) := if i=u then v else i
def foldEdge {n m} (u v : Fin n) (e : Fin n × Fin m) := (foldRow u v e.1,e.2)
def folded {n m} (u v : Fin n) (E : Edges n m) := E.image (foldEdge u v)
def separated {n m} (E : Edges n m) (u v : Fin n) := ∀ a b w, (u,a)∈E → (w,a)∈E →
  (w,b)∈E → (v,b)∈E → False

theorem folded_on {n m} (E : Edges n m) (u v r : Fin n) (i : Fin m) :
    (r,i)∈folded u v E ↔ (r≠u ∧ (r,i)∈E) ∨ (r=v ∧ (u,i)∈E) := by
  constructor
  · intro hit
    obtain ⟨⟨k,j⟩,hk,eq⟩ := Finset.mem_image.mp hit
    have jk : j=i := congrArg Prod.snd eq
    subst j
    have rk : foldRow u v k=r := congrArg Prod.fst eq
    by_cases ku : k=u
    · subst k
      exact Or.inr ⟨(by simpa [foldRow] using rk.symm),hk⟩
    · have kr : k=r := by simpa [foldRow,ku] using rk
      rw [←kr]
      exact Or.inl ⟨ku,hk⟩
  · rintro (⟨ne,h⟩ | ⟨rfl,h⟩)
    · exact Finset.mem_image.mpr ⟨(r,i),h,by simp [foldEdge,foldRow,ne]⟩
    · exact Finset.mem_image.mpr ⟨(u,i),h,by simp [foldEdge,foldRow]⟩

theorem keeps_card {n m} (E : Edges n m) (u v : Fin n) (far : separated E u v) :
    (folded u v E).card=E.card := by
  apply Finset.card_image_iff.mpr
  rintro ⟨a,i⟩ ha ⟨b,j⟩ hb eq
  have ij : i=j := congrArg Prod.snd eq
  subst j
  have rows : foldRow u v a = foldRow u v b := congrArg Prod.fst eq
  by_cases au : a=u <;> by_cases bu : b=u
  all_goals simp [foldRow,au,bu] at rows
  all_goals first | grind [separated] | skip

theorem keeps_linear {n m} (E : Edges n m) (u v : Fin n) (lin : linear E) (far : separated E u v) :
    linear (folded u v E) := by
  intro a b i j ab ij
  simp only [folded_on]
  grind [linear,separated]

theorem pulls {n m} (E : Edges n m) (u v : Fin n) (far : separated E u v) (s t : ℕ)
    (h : budget (folded u v E) s) (drop : s<t) : budget E t := by
  classical
  obtain ⟨A,B,cover,cost⟩ := h
  refine ⟨insert u A,B,?_,?_⟩
  · intro e he
    have hit := cover (foldEdge u v e) (Finset.mem_image_of_mem _ he)
    by_cases eu : e.1=u
    · simp [eu]
    · simpa [foldEdge,foldRow,eu] using hit
  · have upper : (insert u A).card≤A.card+1 := Finset.card_insert_le _ _
    rw [keeps_card E u v far] at cost
    omega

theorem active_fold {n m} (E : Edges n m) (u v : Fin n) (uv : u≠v) (hv : v∈active E) :
    active (folded u v E)=(active E).erase u := by
  classical
  ext r
  have active_on (F : Edges n m) (w : Fin n) : w∈active F ↔ ∃ j, (w,j)∈F := by
    constructor
    · intro h
      obtain ⟨⟨k,j⟩,hin,kval⟩ := Finset.mem_image.mp h
      exact ⟨j,by simpa only [← kval] using hin⟩
    · rintro ⟨j,h⟩
      exact Finset.mem_image.mpr ⟨(w,j),h,rfl⟩
  rw [active_on,Finset.mem_erase,active_on]
  simp only [folded_on]
  have av := (active_on E v).mp hv
  grind

end PEqualNP.Outside.L_meta_17267.Rows
namespace PEqualNP.Outside.L_meta_17267.Rows
open PEqualNP.TopForm PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.CircuitLowerBounds

def flag {n m} (E : Edges n m) (x : Fin (n+m) → Bool) :=
  decide (∃ e∈E,x (Fin.castAdd m e.1)=true ∧ x (Fin.natAdd n e.2)=true)

def mapRow {n m} (u v : Fin n) : Fin (n+m) → Fin (n+m) :=
  Fin.addCases (fun i => Fin.castAdd m (foldRow u v i)) (Fin.natAdd n)

theorem map_flag {n m} (E : Edges n m) (u v : Fin n) (x : Fin (n+m) → Bool) :
    flag E (x ∘ mapRow u v)=flag (folded u v E) x := by
  apply Bool.eq_iff_iff.mpr
  simp only [flag,decide_eq_true_iff]
  constructor
  · rintro ⟨e,he,ha,hb⟩
    exact ⟨foldEdge u v e,Finset.mem_image_of_mem _ he,by simpa [mapRow,foldEdge] using ha,by simpa [mapRow,foldEdge] using hb⟩
  · rintro ⟨e,h,ha,hb⟩
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
    exact ⟨d,hd,by simpa [mapRow,foldEdge] using ha,by simpa [mapRow,foldEdge] using hb⟩

theorem strict_row_descent {n m} (E : Edges n m) (u v : Fin n)
    (C : Circuit) (ok : IsAO2 (n+m) C) (ev : ∀ x,circuitFun (n+m) C x=flag E x)
    (r : ℕ) (hr : r<C.gates.length)
    (raw : (gateAt C r).inputs=[(Fin.castAdd m u).val,(Fin.castAdd m v).val]) :
    ∃ D : Circuit, IsAO2 (n+m) D ∧ D.size<C.size ∧ ∀ x,circuitFun (n+m) D x=flag (folded u v E) x := by
  have same : (mapRow (m:=m) u v) (Fin.castAdd m u)=mapRow u v (Fin.castAdd m v) := by
    by_cases eq : v=u <;> simp [mapRow,foldRow,eq]
  obtain ⟨D,okD,cost,sem⟩ := Bypass.foldAnywhere (mapRow u v) (Fin.castAdd m u) (Fin.castAdd m v)
    same C ok r hr raw
  exact ⟨D,okD,cost,fun x => (sem x).trans ((ev _).trans (map_flag E u v x))⟩

theorem failure_descends {n m} (E : Edges n m) (u v : Fin n)
    (lin : linear E) (far : separated E u v) (uv : u≠v) (hu : u∈active E) (hv : v∈active E)
    (C : Circuit) (ok : IsAO2 (n+m) C) (ev : ∀ x,circuitFun (n+m) C x=flag E x)
    (bad : ¬budget E C.size) (r : ℕ) (hr : r<C.gates.length)
    (raw : (gateAt C r).inputs=[(Fin.castAdd m u).val,(Fin.castAdd m v).val]) :
    (active (folded u v E)).card < (active E).card ∧ linear (folded u v E) ∧
    (folded u v E).card=E.card ∧
    ∃ D : Circuit, IsAO2 (n+m) D ∧ D.size<C.size ∧ (∀ x,circuitFun (n+m) D x=flag (folded u v E) x) ∧
      ¬budget (folded u v E) D.size := by
  obtain ⟨D,hD,less,sem⟩ := strict_row_descent E u v C ok ev r hr raw
  refine ⟨?_,keeps_linear E u v lin far,keeps_card E u v far,D,hD,less,sem,?_⟩
  · rw [active_fold E u v uv hv]
    exact Finset.card_lt_card (Finset.erase_ssubset hu)
  · exact fun h => bad (pulls E u v far D.size C.size h less)

end PEqualNP.Outside.L_meta_17267.Rows
namespace PEqualNP.Outside.L_meta_17267.Paths
open Finset PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity
abbrev Edges (n m : Nat) := Finset (Fin n × Fin m)
def Linear {n m} (E : Edges n m) := ∀ a b i j, a ≠ b → i ≠ j →
  ¬ ((a,i) ∈ E ∧ (a,j) ∈ E ∧ (b,i) ∈ E ∧ (b,j) ∈ E)
def Flags {n m} (E : Edges n m) (x : Fin (n+m) → Bool) :=
  decide (∃ e ∈ E, x (Fin.castAdd m e.1) = true ∧ x (Fin.natAdd n e.2) = true)
def Budget {n m} (E : Edges n m) (s : Nat) := ∃ A : Finset (Fin n), ∃ B : Finset (Fin m),
  (∀ e∈E, e.1∈A ∨ e.2∈B) ∧ E.card+A.card+B.card ≤ s+1
def Ends {n m} (E : Edges n m) : Finset (Fin (n+m)) := E.biUnion fun e =>
  {Fin.castAdd m e.1,Fin.natAdd n e.2}
def NoStar {n m} (E : Edges n m) := ¬∃ A B : Edges n m, ∃ v : Fin (n+m),
  A.Nonempty ∧ A∪B=E ∧ Disjoint (Ends A) (Ends B) ∧
  ∀ e∈A, Fin.castAdd m e.1=v ∨ Fin.natAdd n e.2=v
def PathCover {n m} (E : Edges n m) := ∀ e∈E, ∃ a b i j, a≠b ∧ i≠j ∧
  (a,i)∈E ∧ (a,j)∈E ∧ (b,j)∈E ∧ (e=(a,i) ∨ e=(a,j) ∨ e=(b,j))
theorem sep {n m} (a : Fin n) (b : Fin m) : Fin.castAdd m a ≠ Fin.natAdd n b := by
  intro eq
  have z := congrArg Fin.val eq
  simp only [Fin.val_castAdd, Fin.val_natAdd] at z
  have := a.isLt
  omega
theorem path_noStar {n m} {E : Edges n m} (h : PathCover E) : NoStar E := by
  rintro ⟨A,B,v,⟨e,he⟩,hu,hd,center⟩
  have propagate (r : Fin n × Fin m) (hr : r∈A) (s : Fin n × Fin m) (hs : s∈E) (close : r.1=s.1 ∨ r.2=s.2) : s∈A := by
    rw [←hu, mem_union] at hs
    rcases hs with hs|hs
    · exact hs
    · exfalso
      rcases close with f|f
      · exact (Finset.disjoint_left.mp hd)
          (show Fin.castAdd m r.1∈Ends A from mem_biUnion.mpr ⟨r,hr,by simp⟩)
          (show Fin.castAdd m r.1∈Ends B from mem_biUnion.mpr ⟨s,hs,by simp [f]⟩)
      · exact (Finset.disjoint_left.mp hd)
          (show Fin.natAdd n r.2∈Ends A from mem_biUnion.mpr ⟨r,hr,by simp⟩)
          (show Fin.natAdd n r.2∈Ends B from mem_biUnion.mpr ⟨s,hs,by simp [f]⟩)
  have hE : e∈E := hu ▸ mem_union_left _ he
  obtain ⟨a,b,i,j,ab,ij,ai,aj,bj,loc⟩ := h e hE
  have middle : (a,j)∈A := by
    rcases loc with rfl|rfl|rfl
    · exact propagate _ he _ aj (.inl rfl)
    · exact he
    · exact propagate _ he _ aj (.inr rfl)
  have one := center _ (propagate _ middle _ ai (.inl rfl))
  have two := center _ (propagate _ middle _ bj (.inr rfl))
  rcases one with h1|h1 <;> rcases two with h2|h2
  · exact ab (Fin.castAdd_inj.mp (h1.trans h2.symm))
  · exact sep a j (h1.trans h2.symm)
  · exact sep b i (h2.trans h1.symm)
  · have z := congrArg Fin.val (h1.trans h2.symm)
    change n+i.val=n+j.val at z
    exact ij (Fin.ext (by omega))

theorem touches {n m} (E : Edges n m) (p : Fin n) :
    Fin.castAdd m p∈Ends E ↔ ∃ j,(p,j)∈E := by
  constructor
  · intro h
    obtain ⟨⟨q,j⟩,he,hr⟩ := mem_biUnion.mp h
    simp only [mem_insert,mem_singleton] at hr
    have eq : p=q := Fin.castAdd_inj.mp (hr.resolve_right (sep p j))
    subst q
    exact ⟨j,he⟩
  · rintro ⟨j,h⟩
    exact mem_biUnion.mpr ⟨(p,j),h,by simp⟩
theorem ctouches {n m} (E : Edges n m) (j : Fin m) :
    Fin.natAdd n j∈Ends E ↔ ∃ p,(p,j)∈E := by
  constructor
  · intro h
    obtain ⟨⟨p,k⟩,he,hr⟩ := mem_biUnion.mp h
    simp only [mem_insert,mem_singleton] at hr
    have eq := congrArg Fin.val (hr.resolve_left (sep p j).symm)
    have e : j=k := Fin.ext (by change n+j.val=n+k.val at eq; omega)
    subst k
    exact ⟨p,he⟩
  · rintro ⟨p,h⟩
    exact mem_biUnion.mpr ⟨(p,j),h,by simp⟩

theorem noStar_paths {n m} {E : Edges n m} (ok : NoStar E) : PathCover E := by
  classical
  rintro ⟨a,i⟩ he
  have rowEsc : ∃ j b,(a,j)∈E ∧ (b,j)∈E ∧ b≠a := by
    by_contra! h
    let A := E.filter (fun e => e.1=a)
    let B := E.filter (fun e => e.1≠a)
    apply ok
    refine ⟨A,B,Fin.castAdd m a,⟨(a,i),by simpa [A] using he⟩,?_,?_,?_⟩
    · ext e; simp [A,B]; tauto
    · apply Finset.disjoint_left.mpr
      intro z
      refine Fin.addCases (motive:=fun z => z∈Ends A → z∉Ends B) ?_ ?_ z
      · intro r ha hb
        obtain ⟨c,ac⟩ := (touches A r).1 ha
        obtain ⟨d,bd⟩ := (touches B r).1 hb
        exact (mem_filter.mp bd).2 (mem_filter.mp ac).2
      · intro j ha hb
        obtain ⟨r,ar⟩ := (ctouches A j).1 ha
        obtain ⟨s,bs⟩ := (ctouches B j).1 hb
        obtain ⟨ar,ra⟩ := mem_filter.mp ar
        have rEq : r=a := ra
        subst r
        exact (mem_filter.mp bs).2 (h j s ar (mem_filter.mp bs).1)
    · intro e ha
      exact Or.inl (congrArg (Fin.castAdd m) (mem_filter.mp ha).2)
  have colEsc : ∃ b j,(b,i)∈E ∧ (b,j)∈E ∧ j≠i := by
    by_contra! h
    let A := E.filter (fun e => e.2=i)
    let B := E.filter (fun e => e.2≠i)
    apply ok
    refine ⟨A,B,Fin.natAdd n i,⟨(a,i),by simpa [A] using he⟩,?_,?_,?_⟩
    · ext e; simp [A,B]; tauto
    · apply Finset.disjoint_left.mpr
      intro z
      refine Fin.addCases (motive:=fun z => z∈Ends A → z∉Ends B) ?_ ?_ z
      · intro r ha hb
        obtain ⟨j,ar⟩ := (touches A r).1 ha
        obtain ⟨k,bs⟩ := (touches B r).1 hb
        obtain ⟨ar,ji⟩ := mem_filter.mp ar
        have jEq : j=i := ji
        subst j
        exact (mem_filter.mp bs).2 (h r k ar (mem_filter.mp bs).1)
      · intro j ha hb
        obtain ⟨p,ac⟩ := (ctouches A j).1 ha
        obtain ⟨q,bd⟩ := (ctouches B j).1 hb
        exact (mem_filter.mp bd).2 (mem_filter.mp ac).2
    · intro e ha
      exact Or.inr (congrArg (Fin.natAdd n) (mem_filter.mp ha).2)
  obtain ⟨j,b,aj,bj,ba⟩ := rowEsc
  obtain ⟨c,k,ci,ck,ki⟩ := colEsc
  by_cases ji : j=i
  · subst j
    by_cases ca : c=a
    · subst c
      exact ⟨a,b,k,i,ba.symm,ki,ck,he,bj,Or.inr (Or.inl rfl)⟩
    · exact ⟨c,a,k,i,ca,ki,ck,ci,he,Or.inr (Or.inr rfl)⟩
  · exact ⟨a,b,i,j,ba.symm,Ne.symm ji,he,aj,bj,Or.inl rfl⟩
end PEqualNP.Outside.L_meta_17267.Paths
namespace PEqualNP.Outside.L_meta_17267.Rows
open PEqualNP.TopForm PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.CircuitLowerBounds

theorem keeps_paths {n m} (E : Edges n m) (u v : Fin n)
    (far : separated E u v) (paths : Paths.PathCover E) : Paths.PathCover (folded u v E) := by
  intro edge he
  obtain ⟨e,old,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨a,b,i,j,ab,ij,ai,aj,bj,shape⟩ := paths e old
  have distinct : foldRow u v a ≠ foldRow u v b := by
    intro eq
    by_cases au : a=u <;> by_cases bu : b=u <;> simp [foldRow,au,bu] at eq
    all_goals grind [separated]
  refine ⟨foldRow u v a,foldRow u v b,i,j,distinct,ij,?_,?_,?_,?_⟩
  · exact Finset.mem_image_of_mem (foldEdge u v) ai
  · exact Finset.mem_image_of_mem (foldEdge u v) aj
  · exact Finset.mem_image_of_mem (foldEdge u v) bj
  rcases shape with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem keeps_nostar {n m} (E : Edges n m) (u v : Fin n) (far : separated E u v)
    (h : Paths.NoStar E) : Paths.NoStar (folded u v E) :=
  Paths.path_noStar (keeps_paths E u v far (Paths.noStar_paths h))

theorem same_class_descent {n m} (E : Edges n m) (u v : Fin n)
    (lin : linear E) (nst : Paths.NoStar E) (big : 10<E.card)
    (far : separated E u v) (uv : u≠v) (hu : u∈active E) (hv : v∈active E)
    (C : Circuit) (ok : IsAO2 (n+m) C) (ev : ∀ x,circuitFun (n+m) C x=flag E x)
    (bad : ¬budget E C.size) (r : ℕ) (hr : r<C.gates.length)
    (raw : (gateAt C r).inputs=[(Fin.castAdd m u).val,(Fin.castAdd m v).val]) :
    (active (folded u v E)).card < (active E).card ∧ linear (folded u v E) ∧
    Paths.NoStar (folded u v E) ∧ 10<(folded u v E).card ∧
    ∃ D : Circuit, IsAO2 (n+m) D ∧ D.size<C.size ∧ (∀ x,circuitFun (n+m) D x=flag (folded u v E) x) ∧
      ¬budget (folded u v E) D.size := by
  obtain ⟨less,free,card,d⟩ := failure_descends E u v lin far uv hu hv C ok ev bad r hr raw
  exact ⟨less,free,keeps_nostar E u v far nst,card.symm ▸ big,d⟩
end PEqualNP.Outside.L_meta_17267.Rows
