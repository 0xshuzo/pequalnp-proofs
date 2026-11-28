import PEqualNP.Defs

-- Wire bypass lemmas from the published L_meta_1485.
namespace PEqualNP.Outside.L_meta_17820.Wire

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


end PEqualNP.Outside.L_meta_17820.Wire
namespace PEqualNP.Outside.L_meta_17820.Mask
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership PEqualNP.TopForm
lemma split_gates (gs : List Gate) (j : ℕ) (hj : j < gs.length) :
    ∃ (pre post : List Gate) (gj : Gate),
      gs = pre ++ gj :: post ∧ pre.length = j ∧ gs[j]'hj = gj := by
  refine ⟨gs.take j, gs.drop (j + 1), gs[j]'hj, ?_, by simp; omega, rfl⟩
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

lemma gateAt_eq (C : Circuit) (k : ℕ) (hk : k < C.gates.length) : gateAt C k = C.gates[k] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hk]

open PEqualNP.EdgeOwnership in
lemma coneFold_length (n : ℕ) (gs : List Gate) (cs : List (List ℕ)) :
    (gs.foldl (coneStep n) cs).length = cs.length + gs.length := by
  induction gs generalizing cs with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [coneStep]
    omega

open PEqualNP.EdgeOwnership in
lemma coneStep_getD_last (n : ℕ) (cs : List (List ℕ)) (g : Gate) :
    (coneStep n cs g).getD cs.length [] =
      (g.inputs.filter (fun w => decide (n ≤ w ∧ w < n + cs.length))).flatMap
        (fun w => (w - n) :: cs.getD (w - n) []) := by
  simp [coneStep, List.getD_eq_getElem?_getD]

open PEqualNP.EdgeOwnership in
lemma coneStep_getD_lt (n : ℕ) (cs : List (List ℕ)) (g : Gate) (m : ℕ) (hm : m < cs.length) :
    (coneStep n cs g).getD m [] = cs.getD m [] := by
  simp [coneStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hm]

open PEqualNP.EdgeOwnership in
lemma coneFold_getD_lt (n : ℕ) (gs : List Gate) (cs : List (List ℕ)) (k : ℕ)
    (hk : k < cs.length) :
    (gs.foldl (coneStep n) cs).getD k [] = cs.getD k [] := by
  induction gs generalizing cs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (coneStep n cs g) (by simp [coneStep]; omega)]
    exact coneStep_getD_lt n cs g k hk

open PEqualNP.EdgeOwnership in
lemma inCone_iff (n : ℕ) (C : Circuit) (i k : ℕ) (hk : k < C.gates.length) :
    InCone n C i k ↔ ∃ w ∈ (gateAt C k).inputs, n ≤ w ∧ w < n + k ∧
      (i = w - n ∨ InCone n C i (w - n)) := by
  obtain ⟨pre, post, gk, hgs, hpre_len, hgk⟩ := split_gates C.gates k hk
  have hga : gateAt C k = gk := by rw [gateAt_eq C k hk]; exact hgk
  rw [hga]
  have hc : cones n C = post.foldl (coneStep n) (coneStep n (pre.foldl (coneStep n) []) gk) := by
    simp only [cones]
    rw [hgs, List.foldl_append, List.foldl_cons]
  have hl0 : (pre.foldl (coneStep n) []).length = k := by
    rw [coneFold_length]; simp [hpre_len]
  have hl1 : (coneStep n (pre.foldl (coneStep n) []) gk).length = k + 1 := by
    simp [coneStep, hl0]
  have h1 : (cones n C).getD k [] =
      (gk.inputs.filter (fun w => decide (n ≤ w ∧ w < n + k))).flatMap
        (fun w => (w - n) :: (pre.foldl (coneStep n) []).getD (w - n) []) := by
    rw [hc, coneFold_getD_lt n post _ k (by omega)]
    have h := coneStep_getD_last n (pre.foldl (coneStep n) []) gk
    rw [hl0] at h
    exact h
  have h2 : ∀ m, m < k → (cones n C).getD m [] = (pre.foldl (coneStep n) []).getD m [] := by
    intro m hm
    rw [hc, coneFold_getD_lt n post _ m (by omega)]
    exact coneStep_getD_lt n _ gk m (by omega)
  unfold InCone
  rw [h1]
  simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_cons]
  constructor
  · rintro ⟨w, ⟨hw, hn, hlt⟩, h⟩
    refine ⟨w, hw, hn, hlt, ?_⟩
    rcases h with h | h
    · exact Or.inl h
    · right
      rw [h2 (w - n) (by omega)]
      exact h
  · rintro ⟨w, hw, hn, hlt, h⟩
    refine ⟨w, ⟨hw, hn, hlt⟩, ?_⟩
    rcases h with h | h
    · exact Or.inl h
    · right
      rw [← h2 (w - n) (by omega)]
      exact h

attribute [local instance] gateOpDecEq

def edit (C : Circuit) (F : ℕ → Gate) : Circuit :=
  ⟨List.ofFn (fun j : Fin C.gates.length => F j.val),C.output⟩
@[simp] theorem length (C : Circuit) (F : ℕ → Gate) : (edit C F).gates.length=C.gates.length := by simp [edit]
@[simp] theorem eqAt (C : Circuit) (F : ℕ → Gate) {j : ℕ} (hj : j<C.gates.length) : gateAt (edit C F) j=F j := by
  simp [edit,gateAt,List.getD_eq_getElem?_getD,hj]
theorem mono {C : Circuit} {F : ℕ → Gate}
    (m : ∀j<C.gates.length,(F j).op∈({GateOp.and,GateOp.or}:Set GateOp) ∧ (F j).inputs.length≤2) :
    Monotone2 (edit C F) := by
  intro g hg
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
  exact m _ j.isLt
theorem back {C : Circuit} {n : ℕ} {F : ℕ → Gate}
    (h : ReadsBack n C) (sub : ∀ j<C.gates.length, ∀ u∈(F j).inputs,u∈(gateAt C j).inputs) :
    ReadsBack n (edit C F) := by
  intro j hj u hu
  rw [length] at hj
  rw [eqAt C F hj] at hu
  exact h j hj u (sub j hj u hu)
theorem co {C : Circuit} (n : ℕ) {F : ℕ → Gate}
    (sub : ∀ j<C.gates.length, ∀ u∈(F j).inputs,u∈(gateAt C j).inputs) :
    ∀ j<C.gates.length, ∀ i, InCone n (edit C F) i j → InCone n C i j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj i h
    obtain ⟨u,hu,lo,hi,rel⟩ := (inCone_iff n (edit C F) i j (by simpa only [length] using hj)).mp h
    rw [eqAt C F hj] at hu
    refine (inCone_iff n C i j hj).mpr ⟨u,sub j hj u hu,lo,hi,?_⟩
    exact rel.imp_right (ih (u-n) (by omega) (by omega) i)
def remaining (n : ℕ) (C : Circuit) (F : ℕ → Gate) : ℕ :=
  ((Finset.range C.gates.length ×ˢ Finset.range C.gates.length).filter fun p =>
    (F p.1).op=.and ∧ (F p.2).op=.and ∧ InCone n C p.1 p.2).card
theorem count {C : Circuit} (n : ℕ) {F : ℕ → Gate}
    (sub : ∀ j<C.gates.length, ∀ u∈(F j).inputs,u∈(gateAt C j).inputs) :
    andPairs n (edit C F) ≤ remaining n C F := by
  unfold andPairs remaining
  rw [length]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp,ha,hb,hc⟩ := Finset.mem_filter.mp hp
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
  have i := Finset.mem_range.mp hi
  have j := Finset.mem_range.mp hj
  rw [eqAt C F i] at ha
  rw [eqAt C F j] at hb
  exact Finset.mem_filter.mpr ⟨hp,ha,hb,co n sub _ j _ hc⟩

def agree (n : ℕ) (C : Circuit) (F : ℕ → Gate) (x : List Bool) (j : ℕ) : Prop :=
  (F j).op.eval ((F j).inputs.map (Wire.val C x)) = Wire.val C x (n+j)
theorem eval {n : ℕ} {C : Circuit} {F : ℕ → Gate} {S : Set ℕ} (x : List Bool) (hx : x.length=n)
    (backward : ReadsBack n (edit C F)) (out : C.output∈S)
    (closure : ∀j<C.gates.length,n+j∈S → ∀u∈(F j).inputs,u∈S)
    (localOK : ∀j<C.gates.length,n+j∈S → agree n C F x j) :
    (edit C F).eval x = C.eval x := by
  have sem (w : ℕ) (hw : w∈S) : Wire.val (edit C F) x w = Wire.val C x w := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      by_cases raw : w<n
      · rw [Wire.val_input hx raw,Wire.val_input hx raw]
      by_cases late : n+C.gates.length≤w
      · rw [Wire.val_ge hx (show n+(edit C F).gates.length≤w by simpa only [length] using late),Wire.val_ge hx late]
      let j := w-n
      have jj : j<C.gates.length := by dsimp [j];omega
      have we : w=n+j := by dsimp [j];omega
      have kept : n+j∈S := we ▸ hw
      have je : j<(edit C F).gates.length := by simpa only [length] using jj
      rw [we,Wire.val_gate hx je,eqAt C F jj]
      calc
        _ = (F j).op.eval ((F j).inputs.map (Wire.val C x)) := by
          apply congrArg (F j).op.eval
          apply List.map_congr_left
          intro u hu
          have h1 : u<n+j := backward j je u (by simpa only [eqAt C F jj] using hu)
          rw [if_pos h1]
          exact ih u (by omega) (closure j jj kept u hu)
        _ = _ := localOK j jj kept
  exact sem C.output out
end PEqualNP.Outside.L_meta_17820.Mask
