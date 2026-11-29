import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8935.GateCritical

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
open PEqualNP.MetaComplexity PEqualNP.TopForm PEqualNP.EdgeOwnership PEqualNP.ReadK
theorem exactAO {n : Nat} {C : Circuit} (ao : IsAO2 n C) {j p : Nat}
    (hj : j<C.gates.length) (hp : p<n+j) : IsAO2 n (bypass n C j p) := by
  refine ⟨?_,?_,?_⟩
  · intro g hg
    obtain ⟨g',mem,h,_⟩ := bypass_mem g hg
    rw [h];exact ao.1 g' mem
  · intro k hk w hw
    rw [bypass_length] at hk
    rw [gateAt_bypass hk] at hw
    split at hw
    · exact ao.2.1 k (by omega) w hw
    · rename_i h
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
      have bound := ao.2.1 (k+1) (by omega) u hu
      unfold aliasWire
      split <;> first | omega | split <;> omega
  · intro g hg
    obtain ⟨g',mem,_,h⟩ := bypass_mem g hg
    exact h.trans (ao.2.2 g' mem)
theorem strictOperand {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Circuit) (least : IsLeastAO G C) (j : Nat) (hj : j<C.gates.length)
    (andj : (gateAt C j).op=.and) (p : Nat) (pp : p∈(gateAt C j).inputs) :
    ∃ x : Fin n→Bool, graphFun G ∅ x=false ∧
      (bypass n C j p).eval (List.ofFn x)=true ∧
      val C (List.ofFn x) p=true ∧ gateVal n C j x=false := by
  classical
  have valid := least.1
  have hp := valid.2.1 j hj p pp
  have legal (k : Nat) (hk : k<C.gates.length) :
      (gateAt C k).op=.and ∨ (gateAt C k).op=.or :=
    valid.1 _ (gateAt_mem hk)
  let D := bypass n C j p
  have diff : ∃ x : Fin n→Bool, C.eval (List.ofFn x) ≠ D.eval (List.ofFn x) := by
    by_contra! all
    have same : circuitFun n D = graphFun G ∅ := (funext (fun x => (all x).symm)).trans least.2.1
    have le := least.2.2 D (exactAO valid hj hp) same
    change C.gates.length ≤ (bypass n C j p).gates.length at le
    rw [bypass_length] at le
    omega
  obtain ⟨x,diff⟩ := diff
  have hx : (List.ofFn x).length=n := List.length_ofFn
  have imply : val C (List.ofFn x) (n+j)=true → val C (List.ofFn x) p=true :=
    fun h => ((val_and hx hj andj).mp h p pp).2
  have monot : C.eval (List.ofFn x)=true → D.eval (List.ofFn x)=true :=
    bypass_eval_rel (fun b h => h) opMono_imp hx legal hj (Or.inl hp) imply
  have outOff : C.eval (List.ofFn x)=false := by
    cases e : C.eval (List.ofFn x) with
    | false => rfl
    | true => exact (diff (e.trans (monot e).symm)).elim
  have outOn : D.eval (List.ofFn x)=true := by
    cases e : D.eval (List.ofFn x) with
    | false => exact (diff (outOff.trans e.symm)).elim
    | true => rfl
  have internal : val C (List.ofFn x) (n+j) ≠ val C (List.ofFn x) p :=
    fun e => diff (bypass_eval_eq hx legal hj (Or.inl hp) e).symm
  have fg := congrFun least.2.1 x
  change C.eval (List.ofFn x)=graphFun G ∅ x at fg
  refine ⟨x,fg.symm.trans outOff,outOn,?_⟩
  change val C (List.ofFn x) p=true ∧ val C (List.ofFn x) (n+j)=false
  cases ha : val C (List.ofFn x) (n+j) <;> cases hb : val C (List.ofFn x) p <;> simp_all
theorem three {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Circuit) (least : IsLeastAO G C) (j : Nat) (hj : j<C.gates.length)
    (andj : (gateAt C j).op=.and) (dirty : ¬BelowF G C j) (p q : Nat)
    (pair : (gateAt C j).inputs=[p,q]) :
    ∃ x y z : Fin n→Bool, graphFun G ∅ x=false ∧ graphFun G ∅ y=false ∧ graphFun G ∅ z=false ∧
      val C (List.ofFn x) p=true ∧ val C (List.ofFn x) q=false ∧
      val C (List.ofFn y) p=false ∧ val C (List.ofFn y) q=true ∧
      val C (List.ofFn z) p=true ∧ val C (List.ofFn z) q=true ∧
      (bypass n C j p).eval (List.ofFn x)=true ∧ (bypass n C j q).eval (List.ofFn y)=true := by
  classical
  have mp : p ∈ (gateAt C j).inputs := by simp [pair]
  have mq : q ∈ (gateAt C j).inputs := by simp [pair]
  obtain ⟨x,xf,xd,xp,xg⟩ := strictOperand G C least j hj andj p mp
  obtain ⟨y,yf,yd,yq,yg⟩ := strictOperand G C least j hj andj q mq
  have dz : ∃ z : Fin n→Bool, gateVal n C j z=true ∧ graphFun G ∅ z=false := by
    by_contra! no
    apply dirty; intro z h
    simpa using no z h
  obtain ⟨z,zg,zf⟩ := dz
  have both (v : Fin n→Bool) : gateVal n C j v=true ↔
      val C (List.ofFn v) p=true ∧ val C (List.ofFn v) q=true := by
    change val C (List.ofFn v) (n+j)=true ↔ _
    rw [val_and List.length_ofFn hj andj]
    have lp := least.1.2.1 j hj p mp
    have lq := least.1.2.1 j hj q mq
    simp [pair,lp,lq]
  have xq : val C (List.ofFn x) q=false := by
    cases e : val C (List.ofFn x) q <;> first | rfl | exact Bool.noConfusion (xg.symm.trans ((both x).mpr ⟨xp,e⟩))
  have yp : val C (List.ofFn y) p=false := by
    cases e : val C (List.ofFn y) p <;> first | rfl | exact Bool.noConfusion (yg.symm.trans ((both y).mpr ⟨e,yq⟩))
  exact ⟨x,y,z,xf,yf,zf,xp,xq,yp,yq,((both z).mp zg).1,((both z).mp zg).2,xd,yd⟩
theorem val_ofFn {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : Fin n) :
    val C (List.ofFn x) u.val = x u := by
  rw [val_input (n := n) (by simp) u.isLt]
  simp [List.getD_eq_getElem?_getD]

theorem mono (n : ℕ) (C : Circuit) (hAO : PEqualNP.EdgeOwnership.AndOrOnly C)
    (x y : Fin n → Bool) (hxy : ∀ i : Fin n, x i = true → y i = true) :
    ∀ w : ℕ, val C (List.ofFn x) w = true → val C (List.ofFn y) w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hv
    by_cases hw : w < n
    · have e1 : val C (List.ofFn x) w = x ⟨w, hw⟩ := val_ofFn C x ⟨w, hw⟩
      have e2 : val C (List.ofFn y) w = y ⟨w, hw⟩ := val_ofFn C y ⟨w, hw⟩
      rw [e2]
      rw [e1] at hv
      exact hxy _ hv
    · by_cases hlen : n + C.gates.length ≤ w
      · rw [val_ge (n := n) (by simp) hlen] at hv
        cases hv
      · obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
        have hk : k < C.gates.length := by omega
        rw [val_gate (n := n) (by simp) hk] at hv ⊢
        have h : ∀ i ∈ (gateAt C k).inputs,
            ((if i < n + k then val C (List.ofFn x) i else false) = true →
              (if i < n + k then val C (List.ofFn y) i else false) = true) := by
          intro i _
          by_cases hi : i < n + k
          · rw [if_pos hi, if_pos hi]
            exact ih i hi
          · rw [if_neg hi, if_neg hi]
            exact id
        exact opMono_imp (gateAt C k).op (hAO _ (gateAt_mem hk)) (gateAt C k).inputs
          (fun i => if i < n + k then val C (List.ofFn x) i else false)
          (fun i => if i < n + k then val C (List.ofFn y) i else false) h hv

def joinRows {n : Nat} (x y : Fin n → Bool) : Fin n → Bool := fun i => x i || y i
theorem conflictRows {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Circuit) (least : IsLeastAO G C) (j : Nat) (hj : j<C.gates.length)
    (andj : (gateAt C j).op=.and) (dirty : ¬BelowF G C j) (p q : Nat)
    (pair : (gateAt C j).inputs=[p,q]) :
    ∃ x y z : Fin n→Bool,
      graphFun G ∅ x=false ∧ graphFun G ∅ y=false ∧ graphFun G ∅ z=false ∧
      val C (List.ofFn x) p=true ∧ val C (List.ofFn x) q=false ∧
      val C (List.ofFn y) p=false ∧ val C (List.ofFn y) q=true ∧
      val C (List.ofFn z) p=true ∧ val C (List.ofFn z) q=true ∧
      graphFun G ∅ (joinRows x y)=true ∧ graphFun G ∅ (joinRows x z)=true ∧
      graphFun G ∅ (joinRows y z)=true := by
  classical
  obtain ⟨x,y,z,xf,yf,zf,xp,xq,yp,yq,zp,zq,xd,yd⟩ := three G C least j hj andj dirty p q pair
  have left (a b : Fin n→Bool) (i : Fin n) (h : a i=true) : joinRows a b i=true := by
    simp [joinRows,h]
  have right (a b : Fin n→Bool) (i : Fin n) (h : b i=true) : joinRows a b i=true := by
    simp [joinRows,h]
  have mp : p ∈ (gateAt C j).inputs := by simp [pair]
  have mq : q ∈ (gateAt C j).inputs := by simp [pair]
  have win (a b : Fin n→Bool) (w : Nat) (mem : w ∈ (gateAt C j).inputs)
      (hit : (bypass n C j w).eval (List.ofFn a)=true)
      (hp : val C (List.ofFn (joinRows a b)) p=true)
      (hq : val C (List.ofFn (joinRows a b)) q=true) : graphFun G ∅ (joinRows a b)=true := by
    let u := joinRows a b
    have bound := least.1.2.1 j hj w mem
    have yes : val C (List.ofFn u) (n+j)=true := by
      apply (val_and List.length_ofFn hj andj).mpr
      intro k hk
      refine ⟨least.1.2.1 j hj k hk,?_⟩
      simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl | rfl
      · exact hp
      · exact hq
    have wy : val C (List.ofFn u) w=true :=
      ((val_and List.length_ofFn hj andj).mp yes w mem).2
    have eq := bypass_eval_eq List.length_ofFn (fun k hk => least.1.1 _ (gateAt_mem hk)) hj
      (Or.inl bound) (yes.trans wy.symm)
    have dh := mono n (bypass n C j w) (exactAO least.1 hj bound).1 a u
      (left a b) (bypass n C j w).output hit
    have fg := congrFun least.2.1 u
    change C.eval (List.ofFn u)=graphFun G ∅ u at fg
    exact fg.symm.trans (eq.symm.trans dh)
  refine ⟨x,y,z,xf,yf,zf,xp,xq,yp,yq,zp,zq,?_,?_,?_⟩
  · exact win x y p mp xd (mono n C least.1.1 _ _ (left x y) p xp)
      (mono n C least.1.1 _ _ (right x y) q yq)
  · exact win x z p mp xd (mono n C least.1.1 _ _ (right x z) p zp)
      (mono n C least.1.1 _ _ (right x z) q zq)
  · exact win y z q mq yd (mono n C least.1.1 _ _ (right y z) p zp)
      (mono n C least.1.1 _ _ (right y z) q zq)
end PEqualNP.Outside.L_meta_8935.GateCritical
