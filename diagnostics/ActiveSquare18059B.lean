import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18059
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev V := Fin 42
abbrev Flag := Fin 14
def mask (i : Flag) := 148193411399 ||| (([693637218693,214750724172,43100670213,2201724715076,429513539622,10838245382,214756769811,412337856832,154640061441,1718003696225,1387274437386,3436007392450,3436108316976,1168315262978] : List ℕ).getD i.val 0)
def pinned (i : Flag) (a : V) := (mask i).testBit a.val
def floor (i : Flag) := if i.val<4 then 58 else if i.val<9 then 53 else 49
def inc (a b : V) : Prop := a.val<21 ∧ 21≤b.val ∧ (b.val+21-a.val)%21 ∈ ([0,5,7,17,20] : List ℕ)
instance (a b : V) : Decidable (inc a b) := by unfold inc; infer_instance
def edge (i : Flag) (a b : V) : Prop := pinned i a=false ∧ pinned i b=false ∧ (inc a b ∨ inc b a)
instance (i : Flag) (a b : V) : Decidable (edge i a b) := by unfold edge; infer_instance
def plain (x : V→Bool) : Prop := ∃ a b, inc a b ∧ x a=true ∧ x b=true
def permitted (i : Flag) (x : V→Bool) : Prop := ∀ a, pinned i a=true → x a=false
def observes (i : Flag) (C : Circuit) : Prop := ∀ x, permitted i x → (C.eval (List.ofFn x)=true ↔ plain x)
def evalBoard (i : Flag) (x : V→Bool) : Prop := ∃ a b, edge i a b ∧ x a=true ∧ x b=true
theorem onSlice (i : Flag) (x : V→Bool) (ok : permitted i x) : plain x ↔ evalBoard i x := by
  have live (v : V) (h : x v=true) : pinned i v=false := by
    cases b : pinned i v with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion (h.symm.trans (ok v b)))
  constructor
  · rintro ⟨a,b,inc,xa,xb⟩
    exact ⟨a,b,⟨live a xa,live b xb,Or.inl inc⟩,xa,xb⟩
  · rintro ⟨a,b,⟨_,_,h|h⟩,xa,xb⟩
    · exact ⟨a,b,h,xa,xb⟩
    · exact ⟨b,a,h,xb,xa⟩

def graph (i : Flag) : SimpleGraph V where
  Adj := edge i
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun v h => by rcases h.2.2 with h|h <;> unfold inc at h <;> omega⟩
instance (i : Flag) : DecidableRel (graph i).Adj := fun a b => inferInstanceAs (Decidable (edge i a b))
theorem graphTruth (i : Flag) (x : V→Bool) :
    NestedCover.graphFun (graph i) ∅ x=true ↔ evalBoard i x := by
  simp [NestedCover.graphFun,evalBoard,graph] <;> exact decide_eq_true_iff
namespace Clean

-- The general pair-clean bound and its helpers adapt the checked proof of L-meta-1602.

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

lemma wiresFrom_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    wiresFrom (gs₁ ++ gs₂) w = wiresFrom gs₂ (wiresFrom gs₁ w) := by
  simp [wiresFrom, List.foldl_append]

lemma wiresFrom_ext (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    let v := g.op.eval (g.inputs.map fun i => w.getD i false)
    obtain ⟨t, ht, hl⟩ := ih (w ++ [v])
    refine ⟨v :: t, ?_, by simp [hl]⟩
    have hstep : wiresFrom (g :: gs) w = wiresFrom gs (w ++ [v]) := rfl
    rw [hstep, ht]
    simp

lemma length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_ext gs w
  rw [ht, List.length_append, hl]

lemma getD_wiresFrom_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_ext gs w
  rw [ht, List.getD_append _ _ _ _ h]

lemma getD_wiresFrom_take (gs : List Gate) (w : List Bool) (k i : ℕ) (hk : k ≤ gs.length) :
    (wiresFrom (gs.take k) w).getD i false =
      if i < w.length + k then (wiresFrom gs w).getD i false else false := by
  have hlen : (wiresFrom (gs.take k) w).length = w.length + k := by
    rw [length_wiresFrom, List.length_take, min_eq_left hk]
  split_ifs with hi
  · have hsplit : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
    conv_rhs => rw [hsplit, wiresFrom_append]
    exact (getD_wiresFrom_lt (gs.drop k) (wiresFrom (gs.take k) w) i (by omega)).symm
  · rw [List.getD_eq_default]
    omega

lemma getD_snoc_eq (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp

lemma getD_wiresFrom_gate (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k < gs.length) :
    (wiresFrom gs w).getD (w.length + k) false =
      (gs[k]).op.eval ((gs[k]).inputs.map fun i =>
        if i < w.length + k then (wiresFrom gs w).getD i false else false) := by
  have hsplit : gs = gs.take k ++ gs[k] :: gs.drop (k + 1) := by
    have h1 := (List.take_append_drop k gs).symm
    rw [List.drop_eq_getElem_cons hk] at h1
    exact h1
  have hlen : (wiresFrom (gs.take k) w).length = w.length + k := by
    rw [length_wiresFrom, List.length_take, min_eq_left (Nat.le_of_lt hk)]
  have heq : wiresFrom gs w =
      wiresFrom (gs.drop (k + 1))
        (wiresFrom (gs.take k) w ++
          [(gs[k]).op.eval ((gs[k]).inputs.map fun i => (wiresFrom (gs.take k) w).getD i false)]) := by
    conv_lhs => rw [hsplit, wiresFrom_append]
    rfl
  rw [heq, getD_wiresFrom_lt]
  · conv_lhs => rw [← hlen, getD_snoc_eq]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [getD_wiresFrom_take gs w k i (Nat.le_of_lt hk), heq]
  · rw [List.length_append, hlen]; simp

lemma gateOp_eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (l₁ l₂ : List Bool) (hlen : l₁.length = l₂.length)
    (hle : ∀ i, l₁.getD i false = true → l₂.getD i false = true) :
    op.eval l₁ = true → op.eval l₂ = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, id_eq]
    intro h b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have h1 : l₁.getD i false = true := by
      have hi1 : i < l₁.length := by omega
      rw [List.getD_eq_getElem _ _ hi1]
      exact h _ (List.getElem_mem hi1)
    have h2 := hle i h1
    rwa [List.getD_eq_getElem _ _ hi] at h2
  · simp only [GateOp.eval, List.any_eq_true, id_eq]
    rintro ⟨b, hb, rfl⟩
    obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem hb
    have h1 : l₁.getD i false = true := by
      rw [List.getD_eq_getElem _ _ hi]; exact hbi
    have h2 := hle i h1
    have hi2 : i < l₂.length := by omega
    rw [List.getD_eq_getElem _ _ hi2] at h2
    exact ⟨l₂[i], List.getElem_mem hi2, h2⟩

lemma wiresFrom_mono (gs : List Gate)
    (hmono : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ (w₁ w₂ : List Bool), w₁.length = w₂.length →
      (∀ i, w₁.getD i false = true → w₂.getD i false = true) →
      ∀ i, (wiresFrom gs w₁).getD i false = true → (wiresFrom gs w₂).getD i false = true := by
  induction gs with
  | nil =>
    intro w₁ w₂ _ hle i hi
    exact hle i hi
  | cons g gs ih =>
    intro w₁ w₂ hlen hle i hi
    have hstep1 : wiresFrom (g :: gs) w₁ =
        wiresFrom gs (w₁ ++ [g.op.eval (g.inputs.map fun j => w₁.getD j false)]) := rfl
    have hstep2 : wiresFrom (g :: gs) w₂ =
        wiresFrom gs (w₂ ++ [g.op.eval (g.inputs.map fun j => w₂.getD j false)]) := rfl
    rw [hstep1] at hi
    rw [hstep2]
    apply ih (fun g' hg' => hmono g' (List.mem_cons_of_mem g hg')) _ _ (by simp [hlen]) _ i hi
    intro j hj
    by_cases hlt : j < w₁.length
    · rw [List.getD_append _ _ _ _ hlt] at hj
      rw [List.getD_append _ _ _ _ (by omega)]
      exact hle j hj
    · by_cases heq : j = w₁.length
      · subst heq
        rw [getD_snoc_eq] at hj
        rw [hlen, getD_snoc_eq]
        exact gateOp_eval_mono g.op (hmono g List.mem_cons_self)
          (g.inputs.map fun k => w₁.getD k false) (g.inputs.map fun k => w₂.getD k false)
          (by simp) (by
            intro t ht
            by_cases ht_lt : t < g.inputs.length
            · rw [List.getD_eq_getElem _ _ (by simpa using ht_lt)] at ht
              rw [List.getD_eq_getElem _ _ (by simpa using ht_lt)]
              simp only [List.getElem_map] at ht ⊢
              exact hle _ ht
            · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt ht_lt)] at ht
              exact Bool.noConfusion ht) hj
      · rw [List.getD_eq_default _ _ (by simp; omega)] at hj
        exact Bool.noConfusion hj


def posRead {n : ℕ} (gs : List Gate) (w : ℕ) (x : Fin n → Bool) : Bool :=
  match w with
  | 0 => false
  | i + 1 => (wiresFrom gs (List.ofFn x)).getD i false

def clampWire (lim i : ℕ) : ℕ := if i < lim then i + 1 else 0

def gateAtPos (n : ℕ) (gs : List Gate) (w : ℕ) : Gate :=
  gs.getD (w - (n + 1)) ⟨GateOp.or, []⟩

def firstWire (n : ℕ) (gs : List Gate) (w : ℕ) : ℕ :=
  clampWire (w-1) ((gateAtPos n gs w).inputs.getD 0 (w-1))

def secondWire (n : ℕ) (gs : List Gate) (w : ℕ) : ℕ :=
  clampWire (w-1) ((gateAtPos n gs w).inputs.getD 1 ((gateAtPos n gs w).inputs.getD 0 (w-1)))

def andPos (n : ℕ) (gs : List Gate) (w : ℕ) : Bool :=
  match (gateAtPos n gs w).op with
  | GateOp.and => true
  | _ => false

lemma clamp_lt (w i : ℕ) (hw : 0 < w) : clampWire (w-1) i < w := by
  unfold clampWire
  split <;> omega

lemma pos_clamp {n : ℕ} (gs : List Gate) (lim i : ℕ) (x : Fin n → Bool) :
    posRead gs (clampWire lim i) x =
    (if i < lim then (wiresFrom gs (List.ofFn x)).getD i false else false) := by
  simp only [clampWire]
  split <;> rfl

lemma pos_input {n : ℕ} (gs : List Gate) (i : ℕ) (hi : i < n) (x : Fin n → Bool) :
    posRead gs (i+1) x = x ⟨i,hi⟩ := by
  change (wiresFrom gs (List.ofFn x)).getD i false = x ⟨i,hi⟩
  rw [getD_wiresFrom_lt _ _ _ (by simpa using hi)]
  rw [List.getD_eq_getElem (List.ofFn x) false (by simpa using hi),List.getElem_ofFn]

lemma pos_mono {n : ℕ} (gs : List Gate)
    (ops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (w : ℕ) (x y : Fin n → Bool) (le : ∀ i, x i = true → y i = true) :
    posRead gs w x = true → posRead gs w y = true := by
  cases w with
  | zero => simp [posRead]
  | succ i =>
    apply wiresFrom_mono gs ops _ _ (by simp)
    intro j h
    by_cases hj : j < n
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn] at h ⊢
      exact le _ h
    · rw [List.getD_eq_default _ _ (by simp; omega)] at h
      contradiction

def edgeTrue {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Bool) : Prop :=
  ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true

def singletonBits {n : ℕ} (u : Fin n) : Fin n → Bool := fun z => decide (z = u)
def pairBits {n : ℕ} (u v : Fin n) : Fin n → Bool := fun z => decide (z = u ∨ z = v)

lemma edge_single {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    ¬ edgeTrue G (singletonBits u) := by
  rintro ⟨i,j,h,hi,hj⟩
  simp only [singletonBits, decide_eq_true_eq] at hi hj
  subst i
  subst j
  exact G.loopless.irrefl u h

lemma edge_pair {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    edgeTrue G (pairBits u v) ↔ G.Adj u v := by
  constructor
  · rintro ⟨i,j,h,hi,hj⟩
    simp only [pairBits, decide_eq_true_eq] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (G.loopless.irrefl _ h).elim
    · exact h
    · exact h.symm
    · exact (G.loopless.irrefl _ h).elim
  · intro h
    exact ⟨u,v,h,by simp [pairBits],by simp [pairBits]⟩

lemma binary_eval (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (l : List ℕ) (hl : l.length ≤ 2) (nonempty : op = GateOp.and → l ≠ [])
    (v : ℕ → Bool) (lim : ℕ) (vd : v lim = false) :
    op.eval (l.map v) =
      (if (match op with | GateOp.and => true | _ => false) then
        v (l.getD 0 lim) && v (l.getD 1 (l.getD 0 lim))
       else v (l.getD 0 lim) || v (l.getD 1 (l.getD 0 lim))) := by
  cases l with
  | nil =>
    rcases hop with rfl | rfl
    · exact (nonempty rfl rfl).elim
    · simp [GateOp.eval,vd]
  | cons i t =>
    cases t with
    | nil => rcases hop with rfl | rfl <;> simp [GateOp.eval]
    | cons j t =>
      have ht : t = [] := List.length_eq_zero_iff.mp (by simpa using hl)
      subst t
      rcases hop with rfl | rfl <;> simp [GateOp.eval]

def supports {n : ℕ} (gs : List Gate) (w : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u => posRead gs w (singletonBits u) = true

lemma mem_support {n : ℕ} (gs : List Gate) (w : ℕ) (u : Fin n) :
    u ∈ supports gs w ↔ posRead gs w (singletonBits u) = true := by simp [supports]


def cleanOn {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate) : Prop :=
  ∀ (j : Fin gs.length) (x : Fin n → Bool),
    (x = (fun _ => false) ∨ (∃ u, x = singletonBits u) ∨ (∃ u v, x = pairBits u v)) →
    (gs.get j).op = GateOp.and →
    (wiresFrom gs (List.ofFn x)).getD (n + j.val) false = true → edgeTrue G x

def binaryOps (gs : List Gate) : Prop :=
  ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

lemma gateAt_index {n : ℕ} (gs : List Gate) (j : ℕ) (hj : j < gs.length) :
    gateAtPos n gs (n+j+1) = gs[j] := by
  unfold gateAtPos
  rw [show n+j+1-(n+1) = j by omega,List.getD_eq_getElem _ _ hj]

lemma pos_gate {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate)
    (ops : binaryOps gs) (clean : cleanOn G gs)
    (w : ℕ) (lo : n+1 ≤ w) (hi : w < n+1+gs.length) (x : Fin n → Bool) :
    posRead gs w x =
      (if andPos n gs w then
        posRead gs (firstWire n gs w) x && posRead gs (secondWire n gs w) x
       else posRead gs (firstWire n gs w) x || posRead gs (secondWire n gs w) x) := by
  let j := w-(n+1)
  have hj : j < gs.length := by dsimp [j]; omega
  have hw : w = n+j+1 := by dsimp [j]; omega
  have hg := ops _ (List.getElem_mem hj)
  have nonempty : gs[j].op = GateOp.and → gs[j].inputs ≠ [] := by
    intro ha hempty
    let z : Fin n → Bool := fun _ => false
    have eqg := getD_wiresFrom_gate gs (List.ofFn z) j hj
    simp only [List.length_ofFn, hempty, List.map_nil, ha, GateOp.eval, List.all_nil] at eqg
    obtain ⟨u,v,_,h,_⟩ := clean ⟨j,hj⟩ z (Or.inl rfl) ha eqg
    contradiction
  rw [hw]
  simp only [firstWire, secondWire, andPos, gateAt_index gs j hj, Nat.add_sub_cancel, pos_clamp]
  change (wiresFrom gs (List.ofFn x)).getD (n+j) false = _
  have h := getD_wiresFrom_gate gs (List.ofFn x) j hj
  simp only [List.length_ofFn] at h
  rw [h]
  exact binary_eval gs[j].op hg.1 gs[j].inputs hg.2 nonempty
    (fun i => if i < n+j then (wiresFrom gs (List.ofFn x)).getD i false else false)
    (n+j) (by simp)

lemma pos_clean {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate)
    (clean : cleanOn G gs) (w : ℕ) (lo : n+1 ≤ w) (hi : w < n+1+gs.length)
    (ha : andPos n gs w = true) (x : Fin n → Bool)
    (hx : x = (fun _ => false) ∨ (∃ u, x = singletonBits u) ∨ (∃ u v, x = pairBits u v)) :
    posRead gs w x = true → edgeTrue G x := by
  let j := w-(n+1)
  have hj : j < gs.length := by dsimp [j]; omega
  have hw : w = n+j+1 := by dsimp [j]; omega
  rw [hw] at ha ⊢
  simp only [andPos, gateAt_index gs j hj] at ha
  have hop : gs[j].op = GateOp.and := by
    cases h : gs[j].op <;> simp_all
  exact clean ⟨j,hj⟩ x hx hop

lemma support_base {n : ℕ} (gs : List Gate) (w : ℕ) (hw : w < n+1) :
    (supports (n:=n) gs w).card ≤ 1 := by
  cases w with
  | zero => simp [supports,posRead]
  | succ i =>
    have hi : i < n := by omega
    have hs : supports gs (i+1) = {⟨i,hi⟩} := by
      ext u
      simp [mem_support,pos_input gs i hi,singletonBits,eq_comm]
    simp [hs]

lemma hit_base {n : ℕ} (gs : List Gate) (w : ℕ) (u v : Fin n) (hw : w < n+1) :
    posRead gs w (pairBits u v) = true → u ∈ supports gs w ∨ v ∈ supports gs w := by
  cases w with
  | zero => simp [posRead]
  | succ i =>
    have hi : i<n := by omega
    simp [mem_support,pos_input gs i hi,pairBits,singletonBits]

lemma support_and {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate)
    (clean : cleanOn G gs) (w : ℕ) (lo : n+1 ≤ w) (hi : w < n+1+gs.length)
    (ha : andPos n gs w = true) : supports (n:=n) gs w = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  exact edge_single G u (pos_clean G gs clean w lo hi ha _ (Or.inr (Or.inl ⟨u, rfl⟩)) ((mem_support gs w u).mp hu))

lemma support_or {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate)
    (ops : binaryOps gs) (clean : cleanOn G gs) (w : ℕ) (lo : n+1 ≤ w)
    (hi : w < n+1+gs.length) (ha : andPos n gs w = false) :
    supports (n:=n) gs w = supports gs (firstWire n gs w) ∪ supports gs (secondWire n gs w) := by
  ext u
  simp only [Finset.mem_union,mem_support,pos_gate G gs ops clean w lo hi,ha]
  simp

lemma cross_support {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate)
    (ops : binaryOps gs) (clean : cleanOn G gs) (w : ℕ) (lo : n+1 ≤ w)
    (hi : w < n+1+gs.length) (ha : andPos n gs w = true)
    (u : Fin n) (hu : u ∈ supports gs (firstWire n gs w))
    (v : Fin n) (hv : v ∈ supports gs (secondWire n gs w)) : G.Adj u v := by
  apply (edge_pair G u v).mp
  apply pos_clean G gs clean w lo hi ha _ (Or.inr (Or.inr ⟨u, v, rfl⟩))
  rw [pos_gate G gs ops clean w lo hi,ha]
  simp only [ite_true, Bool.and_eq_true]
  have hm := pos_mono (n:=n) gs (fun g h => (ops g h).1)
  constructor
  · apply hm (firstWire n gs w) (singletonBits u) (pairBits u v) _ ((mem_support _ _ _).mp hu)
    intro i ht
    simp only [singletonBits,decide_eq_true_eq] at ht
    simp [pairBits,ht]
  · apply hm (secondWire n gs w) (singletonBits v) (pairBits u v) _ ((mem_support _ _ _).mp hv)
    intro i ht
    simp only [singletonBits,decide_eq_true_eq] at ht
    simp [pairBits,ht]


lemma root_read {n : ℕ} (gs : List Gate) (out : ℕ) (x : Fin n → Bool) :
    posRead gs (clampWire (n+gs.length) out) x = (Circuit.mk gs out).eval (List.ofFn x) := by
  rw [pos_clamp]
  change (if out < n+gs.length then _ else _) = (wiresFrom gs (List.ofFn x)).getD out false
  split_ifs with h
  · rfl
  · symm
    apply List.getD_eq_default
    simpa only [length_wiresFrom, List.length_ofFn] using Nat.le_of_not_lt h

lemma root_bound (n len out : ℕ) : clampWire (n+len) out < n+1+len := by
  unfold clampWire
  split <;> omega

lemma root_support_empty {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate) (out : ℕ)
    (heval : ∀ x, (Circuit.mk gs out).eval (List.ofFn x) = true ↔ edgeTrue G x) :
    supports (n:=n) gs (clampWire (n+gs.length) out) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u h
  apply edge_single G u
  apply (heval _).mp
  rw [← root_read]
  exact (mem_support _ _ _).mp h

lemma root_hits {n : ℕ} (G : SimpleGraph (Fin n)) (gs : List Gate) (out : ℕ)
    (heval : ∀ x, (Circuit.mk gs out).eval (List.ofFn x) = true ↔ edgeTrue G x) :
    ∀ u v, G.Adj u v → posRead gs (clampWire (n+gs.length) out) (pairBits u v) = true := by
  intro u v h
  rw [root_read,heval]
  exact (edge_pair G u v).mpr h

theorem countUnion {α : Type*} [DecidableEq α] (support : ℕ → Finset α)
    (paid : Finset ℕ) (m : ℕ)
    (step : ∀ w < m, 1 < (support w).card → ∃ cs : Finset ℕ,
      cs ⊆ Finset.range w ∧ support w ⊆ cs.biUnion support ∧
      cs.card ≤ 1 + (if w ∈ paid then 1 else 0))
    (roots : Finset ℕ) (hr : roots ⊆ Finset.range m) :
    (roots.biUnion support).card ≤ roots.card + ((Finset.range m) ∩ paid).card := by
  classical
  induction m generalizing roots with
  | zero =>
    have : roots = ∅ := by simpa using hr
    simp [this]
  | succ m ih =>
    have old := ih (fun w hw => step w (by omega))
    have hpre : roots.erase m ⊆ Finset.range m := by
      intro w hw
      have ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
      have hlt := Finset.mem_range.mp (hr hmem)
      exact Finset.mem_range.mpr (by omega)
    have hcost : ((Finset.range (m + 1)) ∩ paid).card =
        ((Finset.range m) ∩ paid).card + (if m ∈ paid then 1 else 0) := by
      by_cases h : m ∈ paid
      · have he : Finset.range (m + 1) ∩ paid = insert m (Finset.range m ∩ paid) := by
          ext w
          by_cases hw : w = m <;> simp [Finset.range_add_one, hw, h]
        simp [he, h]
      · have he : Finset.range (m + 1) ∩ paid = Finset.range m ∩ paid := by
          ext w
          by_cases hw : w = m <;> simp [Finset.range_add_one, hw, h]
        simp [he, h]
    rw [hcost]
    by_cases hm : m ∈ roots
    · have hrins := Finset.insert_erase hm
      have hroots : (roots.erase m).card + 1 = roots.card :=
        Finset.card_erase_add_one hm
      by_cases hb : 1 < (support m).card
      · obtain ⟨cs, hcpre, hcov, hcard⟩ := step m (by omega) hb
        have hsub : roots.biUnion support ⊆ ((roots.erase m) ∪ cs).biUnion support := by
          intro a ha
          obtain ⟨w, hw, haw⟩ := Finset.mem_biUnion.mp ha
          by_cases heq : w = m
          · subst w
            obtain ⟨v, hv, hav⟩ := Finset.mem_biUnion.mp (hcov haw)
            exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_union_right _ hv, hav⟩
          · exact Finset.mem_biUnion.mpr
              ⟨w, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨heq, hw⟩), haw⟩
        have hh := old ((roots.erase m) ∪ cs) (Finset.union_subset hpre hcpre)
        have hh' := Finset.card_le_card hsub
        have hu := Finset.card_union_le (roots.erase m) cs
        omega
      · have hh := old (roots.erase m) hpre
        have he : roots.biUnion support = support m ∪ (roots.erase m).biUnion support := by
          conv_lhs => rw [← hrins]
          rw [Finset.biUnion_insert]
        rw [he]
        have hu := Finset.card_union_le (support m) ((roots.erase m).biUnion support)
        omega
    · rw [Finset.erase_eq_of_notMem hm] at hpre
      have hh := old roots hpre
      omega

theorem dag_union_bound {α : Type*} [DecidableEq α] (f : ℕ → Finset α) (R B : Finset ℕ)
    (step : ∀ i, 1 < (f i).card → (∃ a < i, f i ⊆ f a) ∨
      (i ∈ B ∧ ∃ a < i, ∃ b < i, f i ⊆ f a ∪ f b)) :
    (R.biUnion f).card ≤ R.card + B.card := by
  classical
  let m := R.sup id + 1
  have hr : R ⊆ Finset.range m := by
    intro w hw
    have h : w ≤ R.sup id := Finset.le_sup (f := id) hw
    exact Finset.mem_range.mpr (by dsimp [m]; omega)
  have haux : (R.biUnion f).card ≤ R.card + (Finset.range m ∩ B).card := by
    apply countUnion f B m _ R hr
    intro i _ hi
    rcases step i hi with ⟨a, ha, hsub⟩ | ⟨hiB, a, ha, b, hb, hsub⟩
    · refine ⟨{a}, ?_, ?_, ?_⟩
      · simpa using ha
      · simpa using hsub
      · simp
    · refine ⟨{a,b}, ?_, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Finset.mem_range.mpr ha
        · rw [Finset.mem_singleton.mp hw]
          exact Finset.mem_range.mpr hb
      · simpa using hsub
      · simp only [hiB, ite_true]
        exact Finset.card_le_two
  have hl := Finset.card_le_card (Finset.inter_subset_right (s₁ := Finset.range m) (s₂ := B))
  omega

theorem gate_partition_count (n len : ℕ) (A : ℕ → Bool) (S : ℕ → Finset (Fin n)) :
    ((Finset.range (n + 1 + len)).filter (fun w => n + 1 ≤ w ∧ A w = true)).card +
    ((Finset.range (n + 1 + len)).filter (fun w => n + 1 ≤ w ∧ A w = false ∧
      1 < (S w).card)).card +
    ((Finset.range (n + 1 + len)).filter (fun w => n + 1 ≤ w ∧ A w = false ∧
      (S w).card ≤ 1)).card ≤ len := by
  classical
  let gates := Finset.range (n + 1 + len)
  let ands := gates.filter (fun w => n + 1 ≤ w ∧ A w = true)
  let large := gates.filter (fun w => n + 1 ≤ w ∧ A w = false ∧ 1 < (S w).card)
  let small := gates.filter (fun w => n + 1 ≤ w ∧ A w = false ∧ (S w).card ≤ 1)
  change ands.card + large.card + small.card ≤ len
  have hdis : Disjoint ands large := by
    apply Finset.disjoint_left.mpr
    intro w h₁ h₂
    have a := (Finset.mem_filter.mp h₁).2.2
    have b := (Finset.mem_filter.mp h₂).2.2.1
    simp_all
  have hdis' : Disjoint (ands ∪ large) small := by
    apply Finset.disjoint_left.mpr
    intro w h₁ h₂
    have b := (Finset.mem_filter.mp h₂).2.2
    rcases Finset.mem_union.mp h₁ with ha | hl
    · have a := (Finset.mem_filter.mp ha).2.2
      simp_all
    · have a := (Finset.mem_filter.mp hl).2.2.2
      exact (Nat.not_lt_of_ge b.2) a
  have hsub : (ands ∪ large) ∪ small ⊆ Finset.Ico (n+1) (n+1+len) := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · rcases Finset.mem_union.mp h with h | h <;>
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp h).2.1,
          Finset.mem_range.mp (Finset.mem_filter.mp h).1⟩
    · exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp h).2.1,
        Finset.mem_range.mp (Finset.mem_filter.mp h).1⟩
  rw [← Finset.card_union_of_disjoint hdis, ← Finset.card_union_of_disjoint hdis']
  simpa using Finset.card_le_card hsub

def coverCert {n : ℕ} (k N : ℕ) (S : ℕ → Finset (Fin n))
    (a b : ℕ → ℕ) (A : ℕ → Bool)
    (ha : ∀ w, k ≤ w → w < N → a w < w)
    (hb : ∀ w, k ≤ w → w < N → b w < w) (w : ℕ) : Finset (Fin n) :=
  if (S w).card ≤ 1 then
    if _hg : k ≤ w ∧ w < N then
      if A w = true then
        if (S (a w)).card ≤ 1 then coverCert k N S a b A ha hb (a w)
        else coverCert k N S a b A ha hb (b w)
      else
        coverCert k N S a b A ha hb (a w) ∪ coverCert k N S a b A ha hb (b w)
    else S w
  else ∅
termination_by w
decreasing_by all_goals first | exact ha _ _hg.1 _hg.2 | exact hb _ _hg.1 _hg.2

theorem cover_half (n k N r : ℕ) (G : SimpleGraph (Fin n))
    (S : ℕ → Finset (Fin n)) (H : ℕ → Fin n → Fin n → Prop)
    (a b : ℕ → ℕ) (A : ℕ → Bool) (hr : r < N) (hrS : S r = ∅)
    (hrH : ∀ u v, G.Adj u v → H r u v)
    (hinput : ∀ w u v, w < k → H w u v → u ∈ S w ∨ v ∈ S w)
    (ha : ∀ w, k ≤ w → w < N → a w < w)
    (hb : ∀ w, k ≤ w → w < N → b w < w)
    (horS : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (horH : ∀ w u v, k ≤ w → w < N → A w = false → H w u v →
      H (a w) u v ∨ H (b w) u v)
    (handS : ∀ w, k ≤ w → w < N → A w = true →
      (S (a w)).card ≤ 1 ∨ (S (b w)).card ≤ 1)
    (handH : ∀ w u v, k ≤ w → w < N → A w = true → H w u v →
      H (a w) u v ∧ H (b w) u v)
    (hdag : ∀ (f : ℕ → Finset (Fin n)) (R B : Finset ℕ),
      (∀ i, 1 < (f i).card → (∃ a < i, f i ⊆ f a) ∨
        (i ∈ B ∧ ∃ a < i, ∃ b < i, f i ⊆ f a ∪ f b)) →
      (R.biUnion f).card ≤ R.card + B.card) :
    ∃ T : Finset (Fin n), (∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T) ∧
      T.card ≤ 1 + ((Finset.range N).filter fun w =>
        k ≤ w ∧ A w = false ∧ (S w).card ≤ 1).card := by
  let f := coverCert k N S a b A ha hb
  let B := (Finset.range N).filter fun w => k ≤ w ∧ A w = false ∧ (S w).card ≤ 1
  have feq (w : ℕ) : f w =
      if (S w).card ≤ 1 then
        if k ≤ w ∧ w < N then
          if A w = true then
            if (S (a w)).card ≤ 1 then f (a w) else f (b w)
          else f (a w) ∪ f (b w)
        else S w
      else ∅ := by
    exact coverCert.eq_1 ..
  have hit : ∀ w, w < N → (S w).card ≤ 1 →
      ∀ u v, H w u v → u ∈ f w ∨ v ∈ f w := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw ht u v hwuv
      rw [feq, ite_eq_left ht]
      by_cases hkw : k ≤ w
      · rw [ite_eq_left ⟨hkw, hw⟩]
        cases hg : A w with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have heq := horS w hkw hw hg
          have hta : (S (a w)).card ≤ 1 := by
            apply (Finset.card_le_card _).trans ht
            rw [heq]
            exact Finset.subset_union_left
          have htb : (S (b w)).card ≤ 1 := by
            apply (Finset.card_le_card _).trans ht
            rw [heq]
            exact Finset.subset_union_right
          have hia := ha w hkw hw
          have hib := hb w hkw hw
          rcases horH w u v hkw hw hg hwuv with h | h
          · have hitA := ih _ hia (hia.trans hw) hta u v h
            simp only [Finset.mem_union]
            tauto
          · have hitB := ih _ hib (hib.trans hw) htb u v h
            simp only [Finset.mem_union]
            tauto
        | true =>
          simp only [ite_true]
          have hz := handH w u v hkw hw hg hwuv
          by_cases htA : (S (a w)).card ≤ 1
          · rw [ite_eq_left htA]
            have hl := ha w hkw hw
            exact ih _ hl (hl.trans hw) htA u v hz.1
          · rw [ite_eq_right htA]
            have hl := hb w hkw hw
            exact ih _ hl (hl.trans hw) ((handS w hkw hw hg).resolve_left htA) u v hz.2
      · rw [ite_eq_right (fun h => hkw h.1)]
        exact hinput w u v (Nat.lt_of_not_ge hkw) hwuv
  refine ⟨f r, fun u v huv => hit r hr (by simp [hrS]) u v (hrH u v huv), ?_⟩
  have hstep (w : ℕ) (hw : 1 < (f w).card) :
      (∃ j < w, f w ⊆ f j) ∨
        (w ∈ B ∧ ∃ i < w, ∃ j < w, f w ⊆ f i ∪ f j) := by
    have ht : (S w).card ≤ 1 := by
      by_contra ht
      rw [feq, ite_eq_right ht] at hw
      simp at hw
    have hg : k ≤ w ∧ w < N := by
      by_contra h
      rw [feq, ite_eq_left ht, ite_eq_right h] at hw
      omega
    have hia := ha w hg.1 hg.2
    have hib := hb w hg.1 hg.2
    cases hop : A w with
    | false =>
      right
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg.2, hg.1, hop, ht⟩,
        a w, hia, b w, hib, ?_⟩
      rw [feq, ite_eq_left ht, ite_eq_left hg, hop]
      simp
    | true =>
      left
      by_cases htA : (S (a w)).card ≤ 1
      · refine ⟨a w, hia, ?_⟩
        rw [feq, ite_eq_left ht, ite_eq_left hg, ite_eq_left hop, ite_eq_left htA]
      · refine ⟨b w, hib, ?_⟩
        rw [feq, ite_eq_left ht, ite_eq_left hg, ite_eq_left hop, ite_eq_right htA]
  simpa [B] using hdag f {r} B hstep

theorem edge_birth (n k N r : ℕ) (S : ℕ → Finset (Fin n))
    (H : ℕ → Fin n → Fin n → Prop) (a b : ℕ → ℕ) (A : ℕ → Bool)
    (x y : Fin n) (hr : r < N) (hxy : H r x y) (hx : x ∉ S r) (hy : y ∉ S r)
    (hinput : ∀ w u v, w < k → H w u v → u ∈ S w ∨ v ∈ S w)
    (ha : ∀ w, k ≤ w → w < N → a w < w)
    (hb : ∀ w, k ≤ w → w < N → b w < w)
    (horS : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (horH : ∀ w u v, k ≤ w → w < N → A w = false → H w u v →
      H (a w) u v ∨ H (b w) u v)
    (handH : ∀ w u v, k ≤ w → w < N → A w = true → H w u v →
      H (a w) u v ∧ H (b w) u v)
    (hdisj : ∀ w, k ≤ w → w < N → A w = true → Disjoint (S (a w)) (S (b w))) :
    ∃ w, k ≤ w ∧ w < N ∧ A w = true ∧
      ((x ∈ S (a w) ∧ y ∈ S (b w)) ∨ (y ∈ S (a w) ∧ x ∈ S (b w))) := by
  induction r using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hkw : k ≤ w
    · have hia := ha w hkw hr
      have hib := hb w hkw hr
      cases hop : A w with
      | false =>
        have hSw := horS w hkw hr hop
        rw [hSw, Finset.mem_union] at hx hy
        rcases horH w x y hkw hr hop hxy with h | h
        · exact ih _ hia (hia.trans hr) h (fun h => hx (.inl h)) (fun h => hy (.inl h))
        · exact ih _ hib (hib.trans hr) h (fun h => hx (.inr h)) (fun h => hy (.inr h))
      | true =>
        have htrue := handH w x y hkw hr hop hxy
        by_cases hsa : x ∈ S (a w) ∨ y ∈ S (a w)
        · by_cases hsb : x ∈ S (b w) ∨ y ∈ S (b w)
          · refine ⟨w, hkw, hr, hop, ?_⟩
            have hd := Finset.disjoint_left.mp (hdisj w hkw hr hop)
            rcases hsa with hax | hay <;> rcases hsb with hbx | hby
            · exact False.elim (hd hax hbx)
            · exact Or.inl ⟨hax, hby⟩
            · exact Or.inr ⟨hay, hbx⟩
            · exact False.elim (hd hay hby)
          · exact ih _ hib (hib.trans hr) htrue.2 (fun h => hsb (.inl h)) (fun h => hsb (.inr h))
        · exact ih _ hia (hia.trans hr) htrue.1 (fun h => hsa (.inl h)) (fun h => hsa (.inr h))
    · rcases hinput w x y (Nat.lt_of_not_ge hkw) hxy with h | h
      · exact False.elim (hx h)
      · exact False.elim (hy h)

theorem edge_finset_gate_bound (n k N : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (J : SimpleGraph (Fin n)) [DecidableRel J.Adj]
    (S : ℕ → Finset (Fin n)) (a b : ℕ → ℕ) (A : ℕ → Bool)
    (hc4 : ∀ a b c d : Fin n, a ≠ c → b ≠ d →
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hsmall : ∀ w < k, (S w).card ≤ 1)
    (hparents : ∀ w, k ≤ w → w < N → a w < w ∧ b w < w)
    (hzero : ∀ w, k ≤ w → w < N → A w = true → S w = ∅)
    (hunion : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (hjoin : ∀ w, k ≤ w → w < N → A w = true →
      ∀ u ∈ S (a w), ∀ v ∈ S (b w), G.Adj u v)
    (hside : ∀ w, k ≤ w → w < N → A w = true →
      (S (a w)).card ≤ 1 ∨ (S (b w)).card ≤ 1)
    (hcover : ∀ u v, J.Adj u v → ∃ w, k ≤ w ∧ w < N ∧ A w = true ∧
      ((u ∈ S (a w) ∧ v ∈ S (b w)) ∨ (v ∈ S (a w) ∧ u ∈ S (b w)))) :
    J.edgeFinset.card ≤
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = true)).card +
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ 1 < (S w).card)).card := by
  classical
  cases isEmpty_or_nonempty (Fin n) with
  | inl h =>
    have := h
    have he : J.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem (fun e => isEmptyElim e)
    simp [he]
  | inr hn =>
    let z := Classical.choice hn
    let AS := (Finset.range N).filter (fun w => k ≤ w ∧ A w = true)
    let OS := (Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ 1 < (S w).card)
    let adj (c : Fin n) (w : ℕ) := ∀ x ∈ S w, G.Adj c x
    let F (c : Fin n) (w : ℕ) := if w < N ∧ adj c w then S w else ∅
    have pick : ∀ w, ∃ (c : Fin n) (j : ℕ), w ∈ AS →
        ∀ u ∈ S (a w), ∀ v ∈ S (b w),
          (u = c ∧ v ∈ F c j) ∨ (v = c ∧ u ∈ F c j) := by
      intro w
      by_cases hw : w ∈ AS
      · obtain ⟨hN, hk, hA⟩ : w < N ∧ k ≤ w ∧ A w = true := by simpa [AS] using hw
        obtain ⟨ha,hb⟩ := hparents w hk hN
        have hJ := hjoin w hk hN hA
        rcases hside w hk hN hA with h | h
        · by_cases hne : (S (a w)).Nonempty
          · obtain ⟨c,hc⟩ := hne
            have hf : F c (b w) = S (b w) := ite_eq_left ⟨by omega, hJ c hc⟩
            exact ⟨c, b w, fun _ u hu v hv => Or.inl ⟨Finset.card_le_one.mp h u hu c hc, hf ▸ hv⟩⟩
          · exact ⟨z, 0, fun _ u hu => (hne ⟨u,hu⟩).elim⟩
        · by_cases hne : (S (b w)).Nonempty
          · obtain ⟨c,hc⟩ := hne
            have hf : F c (a w) = S (a w) := ite_eq_left ⟨by omega, fun x hx => (hJ x hx c hc).symm⟩
            exact ⟨c, a w, fun _ u hu v hv => Or.inr ⟨Finset.card_le_one.mp h v hv c hc, hf ▸ hu⟩⟩
          · exact ⟨z, 0, fun _ _ _ v hv => (hne ⟨v,hv⟩).elim⟩
      · exact ⟨z, 0, fun h => (hw h).elim⟩
    choose cOf jOf spec using pick
    let oc (w : ℕ) := if h : ∃ c, adj c w then h.choose else z
    have owner_eq (w : ℕ) (c : Fin n) (hbig : 1 < (S w).card) (h : adj c w) : oc w = c := by
      have hex : ∃ c, adj c w := ⟨c,h⟩
      have h' : adj (oc w) w := by simpa [oc, hex] using hex.choose_spec
      by_contra hne
      obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hbig
      exact hc4 (oc w) u c v hne huv ⟨h' u hu, (h u hu).symm, h v hv, (h' v hv).symm⟩
    let R (c : Fin n) := (AS.filter (fun w => cOf w = c)).image jOf
    let B (c : Fin n) := OS.filter (fun w => oc w = c)
    have hlocal (c : Fin n) : ((R c).biUnion (F c)).card ≤ (R c).card + (B c).card := by
      apply dag_union_bound
      intro i hi
      by_cases hgood : i < N ∧ adj c i
      · have hf : F c i = S i := ite_eq_left hgood
        rw [hf] at hi
        have hk : k ≤ i := by by_contra! h; have := hsmall i h; omega
        have hA : A i = false := by
          cases he : A i with
          | false => rfl
          | true => simp [hzero i hk hgood.1 he] at hi
        have ⟨ha,hb⟩ := hparents i hk hgood.1
        have hu := hunion i hk hgood.1 hA
        have hfa : F c (a i) = S (a i) := ite_eq_left ⟨by omega,
          fun x hx => hgood.2 x (hu ▸ Finset.mem_union_left _ hx)⟩
        have hfb : F c (b i) = S (b i) := ite_eq_left ⟨by omega,
          fun x hx => hgood.2 x (hu ▸ Finset.mem_union_right _ hx)⟩
        right
        refine ⟨?_, a i, ha, b i, hb, ?_⟩
        · simp [B, OS, hgood.1, hk, hA, hi, owner_eq i c hi hgood.2]
        · rw [hf,hfa,hfb,hu]
      · simp [F,hgood] at hi
    let E (c : Fin n) := ((R c).biUnion (F c)).image (fun x => s(c,x))
    have subset : J.edgeFinset ⊆ Finset.univ.biUnion E := by
      intro e
      induction e using Sym2.inductionOn with
      | _ u v =>
        intro he
        have huv : J.Adj u v := J.mem_edgeFinset.mp he
        obtain ⟨w,hk,hN,hA,how⟩ := hcover u v huv
        have hw : w ∈ AS := by simp [AS,hN,hk,hA]
        have hj : jOf w ∈ R (cOf w) := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw,rfl⟩)
        have member (t : Fin n) (ht : t ∈ F (cOf w) (jOf w)) :
            s(cOf w,t) ∈ Finset.univ.biUnion E :=
          Finset.mem_biUnion.mpr ⟨cOf w, Finset.mem_univ _,
            Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨jOf w,hj,ht⟩)⟩
        rcases how with ⟨hu,hv⟩ | ⟨hv,hu⟩
        · rcases spec w hw u hu v hv with ⟨he,ht⟩ | ⟨he,ht⟩
          · simpa only [he] using member v ht
          · simpa only [he, Sym2.eq_swap] using member u ht
        · rcases spec w hw v hv u hu with ⟨he,ht⟩ | ⟨he,ht⟩
          · simpa only [he, Sym2.eq_swap] using member u ht
          · simpa only [he] using member v ht
    have hrs : (∑ c, (AS.filter (fun w => cOf w = c)).card) = AS.card :=
      (Finset.card_eq_sum_card_fiberwise (f := cOf) (t := Finset.univ) (by simp)).symm
    have hbs : (∑ c, (B c).card) = OS.card :=
      (Finset.card_eq_sum_card_fiberwise (f := oc) (t := Finset.univ) (by simp)).symm
    calc
      J.edgeFinset.card ≤ (Finset.univ.biUnion E).card := Finset.card_le_card subset
      _ ≤ ∑ c, (E c).card := Finset.card_biUnion_le
      _ ≤ ∑ c, ((AS.filter (fun w => cOf w = c)).card + (B c).card) := by
        apply Finset.sum_le_sum
        intro c _
        exact Finset.card_image_le.trans ((hlocal c).trans (Nat.add_le_add_right Finset.card_image_le _))
      _ = _ := by rw [Finset.sum_add_distrib, hrs, hbs]

theorem total_from_model (n k N r L : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (J : SimpleGraph (Fin n)) [DecidableRel J.Adj]
    (S : ℕ → Finset (Fin n)) (H : ℕ → Fin n → Fin n → Prop)
    (a b : ℕ → ℕ) (A : ℕ → Bool)
    (hc4 : ∀ a b c d : Fin n, a ≠ c → b ≠ d →
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hr : r < N) (hrS : S r = ∅) (hrH : ∀ u v, J.Adj u v → H r u v)
    (hsmall : ∀ w < k, (S w).card ≤ 1)
    (hinput : ∀ w u v, w < k → H w u v → u ∈ S w ∨ v ∈ S w)
    (ha : ∀ w, k ≤ w → w < N → a w < w)
    (hb : ∀ w, k ≤ w → w < N → b w < w)
    (horS : ∀ w, k ≤ w → w < N → A w = false → S w = S (a w) ∪ S (b w))
    (horH : ∀ w u v, k ≤ w → w < N → A w = false → H w u v →
      H (a w) u v ∨ H (b w) u v)
    (handH : ∀ w u v, k ≤ w → w < N → A w = true → H w u v →
      H (a w) u v ∧ H (b w) u v)
    (hzero : ∀ w, k ≤ w → w < N → A w = true → S w = ∅)
    (hjoin : ∀ w, k ≤ w → w < N → A w = true →
      ∀ u ∈ S (a w), ∀ v ∈ S (b w), G.Adj u v)
    (hpartition :
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = true)).card +
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ 1 < (S w).card)).card +
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ (S w).card ≤ 1)).card ≤ L) :
    ∃ T : Finset (Fin n), (∀ u v, J.Adj u v → u ∈ T ∨ v ∈ T) ∧
      J.edgeFinset.card + T.card ≤ L + 1 := by
  classical
  have hd (w : ℕ) (hk : k ≤ w) (hN : w < N) (hA : A w = true) : Disjoint (S (a w)) (S (b w)) := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    exact G.loopless.irrefl t (hjoin w hk hN hA t ht t ht')
  have hside (w : ℕ) (hk : k ≤ w) (hN : w < N) (hA : A w = true) :
      (S (a w)).card ≤ 1 ∨ (S (b w)).card ≤ 1 := by
    by_contra! hf
    obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hf.1
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hf.2
    have hJ := hjoin w hk hN hA
    exact hc4 u x v y huv hxy ⟨hJ u hu x hx, (hJ v hv x hx).symm, hJ v hv y hy, (hJ u hu y hy).symm⟩
  have births (u v) (huv : J.Adj u v) := edge_birth n k N r S H a b A u v hr
    (hrH u v huv) (by simp [hrS]) (by simp [hrS]) hinput ha hb horS horH handH hd
  have edgeCount := edge_finset_gate_bound n k N G J S a b A hc4 hsmall
    (fun w hk hN => ⟨ha w hk hN, hb w hk hN⟩) hzero horS hjoin hside births
  obtain ⟨T,hT,hcard⟩ := cover_half n k N r J S H a b A hr hrS hrH hinput ha hb
    horS horH hside handH (fun f R B step => dag_union_bound f R B step)
  exact ⟨T,hT,by omega⟩

theorem pairCleanBound : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (J : SimpleGraph (Fin n)) [DecidableRel J.Adj], (∀ a b c d : Fin n, a ≠ c → b ≠ d → ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) → (∀ u : Fin n, (Circuit.mk gates out).eval (List.ofFn (singletonBits u)) = false) → (∀ u v : Fin n, J.Adj u v → (Circuit.mk gates out).eval (List.ofFn (pairBits u v)) = true) → (∀ (i : Fin gates.length) (x : Fin n → Bool), (x = (fun _ => false) ∨ (∃ u : Fin n, x = fun z => decide (z = u)) ∨ (∃ u v : Fin n, x = fun z => decide (z = u ∨ z = v))) → (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.and → (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gates, 0⟩ (List.ofFn x)).getD (n + (i : ℕ)) false = true → ∃ u v : Fin n, G.Adj u v ∧ x u = true ∧ x v = true) → ∃ T : Finset (Fin n), (∀ u v : Fin n, J.Adj u v → u ∈ T ∨ v ∈ T) ∧ J.edgeFinset.card + T.card ≤ gates.length + 1 := by
  intro n G inst J instJ hc4 gs out ops silent hits clean
  have noS : supports (n:=n) gs (clampWire (n+gs.length) out) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hv := (mem_support gs _ u).mp hu
    exact Bool.false_ne_true (by simpa only [root_read, silent] using hv)
  have allH : ∀ u v, J.Adj u v → posRead gs (clampWire (n+gs.length) out) (pairBits u v)=true := by
    intro u v h
    rw [root_read]
    exact hits u v h
  apply total_from_model n (n+1) (n+1+gs.length) (clampWire (n+gs.length) out) gs.length G J
    (supports gs) (fun w u v => posRead gs w (pairBits u v) = true)
    (firstWire n gs) (secondWire n gs) (andPos n gs) hc4 (root_bound n gs.length out)
    noS allH (support_base gs) (hit_base gs)
  · intro w lo _
    exact clamp_lt w _ (by omega)
  · intro w lo _
    exact clamp_lt w _ (by omega)
  · exact support_or G gs ops clean
  · intro w u v lo hi ha h
    simpa only [pos_gate G gs ops clean w lo hi,ha,Bool.false_eq_true,ite_false,Bool.or_eq_true]
      using h
  · intro w u v lo hi ha h
    simpa only [pos_gate G gs ops clean w lo hi,ha,ite_true,Bool.and_eq_true] using h
  · exact support_and G gs clean
  · exact cross_support G gs ops clean
  · exact gate_partition_count n gs.length (andPos n gs) (supports gs)


theorem cleanBound : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (J : SimpleGraph (Fin m)) [DecidableRel J.Adj], (∀ p q r s : Fin m, p ≠ r → q ≠ s → ¬ (H.Adj p q ∧ H.Adj q r ∧ H.Adj r s ∧ H.Adj s p)) → ∀ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D → (∀ u : Fin m, PEqualNP.MetaComplexity.circuitFun m D (singletonBits u)=false) → (∀ u v : Fin m, J.Adj u v → PEqualNP.MetaComplexity.circuitFun m D (pairBits u v)=true) → (∀ k : ℕ, k < D.gates.length → (PEqualNP.MetaComplexity.NestedCover.gateAt D k).op = PEqualNP.CircuitLowerBounds.GateOp.and → ∀ e w : Fin m, ¬ H.Adj e w → PEqualNP.EdgeOwnership.gateVal m D k (PEqualNP.EdgeOwnership.pairInput e w) = false) → ∃ S : Finset (Fin m), (∀ y z : Fin m, J.Adj y z → y ∈ S ∨ z ∈ S) ∧ J.edgeFinset.card + S.card ≤ D.size + 1 := by
  intro m H _ J _ h4 D hM silent hits hclean
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨∅, fun y => y.elim0, ?_⟩
    have he : J.edgeFinset = ∅ :=
      Finset.eq_empty_of_forall_notMem (fun e _ => Sym2.inductionOn e (fun a _ => a.elim0))
    simp [he]
  · have hmono : ∀ g ∈ D.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
        g.op = PEqualNP.CircuitLowerBounds.GateOp.or := by
      intro g hg
      have := (hM g hg).1
      simpa using this
    refine PEqualNP.Outside.L_meta_18059.Clean.pairCleanBound m H J h4 D.gates D.output
      (fun g hg => ⟨hmono g hg, (hM g hg).2⟩) silent hits
      (fun i x hx hop hv => ?_)
    · have hop' : (PEqualNP.MetaComplexity.NestedCover.gateAt D i).op =
          PEqualNP.CircuitLowerBounds.GateOp.and := by
        unfold PEqualNP.MetaComplexity.NestedCover.gateAt
        rw [List.getD_eq_getElem _ _ i.2]
        exact hop
      have hval : ∀ e w : Fin m, ¬ H.Adj e w →
          (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨D.gates, 0⟩
            (List.ofFn (PEqualNP.EdgeOwnership.pairInput e w))).getD (m + (i : ℕ)) false = true →
          False := by
        intro e w hew h
        have h2 := hclean i i.2 hop' e w hew
        have h3 : PEqualNP.EdgeOwnership.gateVal m D i (PEqualNP.EdgeOwnership.pairInput e w)
            = true := h
        rw [h2] at h3
        exact Bool.false_ne_true h3
      rcases hx with rfl | ⟨u, rfl⟩ | ⟨u, v, rfl⟩
      · exfalso
        refine hval ⟨0, hm⟩ ⟨0, hm⟩ (H.irrefl) ?_
        refine PEqualNP.Outside.L_meta_18059.Clean.wiresFrom_mono D.gates hmono _ _ (by simp) ?_ _ hv
        intro j h
        by_cases hj : j < m
        · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn] at h
          exact absurd h Bool.false_ne_true
        · rw [List.getD_eq_default _ _ (by simp; omega)] at h
          exact absurd h Bool.false_ne_true
      · exfalso
        refine hval u u (H.irrefl) ?_
        have hxe : (fun z : Fin m => decide (z = u)) = PEqualNP.EdgeOwnership.pairInput u u := by
          funext z
          simp [PEqualNP.EdgeOwnership.pairInput]
        rw [← hxe]
        exact hv
      · by_cases hadj : H.Adj u v
        · exact ⟨u, v, hadj, by simp, by simp⟩
        · exact (hval u v hadj hv).elim

end Clean
open PEqualNP.EdgeOwnership
def clampX (i : Flag) (x : V→Bool) (v : V) : Bool := if pinned i v then false else x v
def remap (i : Flag) (N w : ℕ) : ℕ :=
  if h : w < 42 then if pinned i ⟨w,h⟩ then 42+N else w else w
def transGate (i : Flag) (N : ℕ) (g : Gate) : Gate := ⟨g.op,g.inputs.map (remap i N)⟩
def masked (i : Flag) (C : Circuit) : Circuit := ⟨C.gates.map (transGate i C.size),remap i C.size C.output⟩
def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def run (gs : List Gate) (w : List Bool) := gs.foldl step w
theorem runlen (gs : List Gate) (w : List Bool) : (run gs w).length = w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (step w g)).length = _
    rw [ih]; simp [step]; omega
lemma ofFn_getD {n : ℕ} (x : Fin n → Bool) (i : ℕ) (h : i < n) :
    (List.ofFn x).getD i false = x ⟨i, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  first
  | rw [List.getElem_ofFn]
  | simp

theorem rawLookup (i : Flag) (x : V→Bool) (z : List Bool) (N w : ℕ) (hz : z.length≤N) :
    (List.ofFn x ++ z).getD (remap i N w) false = (List.ofFn (clampX i x) ++ z).getD w false := by
  unfold remap
  split
  next hw =>
    rw [List.getD_append (List.ofFn (clampX i x)) z false w (by simpa only [List.length_ofFn])]
    cases h : pinned i ⟨w,hw⟩ with
    | false =>
      simp only [h,Bool.false_eq_true,if_false]
      rw [List.getD_append (List.ofFn x) z false w (by simpa only [List.length_ofFn])]
      simp only [ofFn_getD _ _ hw,clampX,h,if_false,if_true,Bool.false_eq_true]
    | true =>
      simp only [h,if_true]
      rw [List.getD_eq_default _ _ (by simp; omega)]
      simp only [ofFn_getD _ _ hw,clampX,h,if_false,if_true,Bool.false_eq_true]
  next hw =>
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp;omega : (List.ofFn x).length ≤ w),
      List.getElem?_append_right (by simp;omega : (List.ofFn (clampX i x)).length ≤ w),List.length_ofFn]
theorem matchRun (i : Flag) (x : V→Bool) (N : ℕ) (gs : List Gate) (z : List Bool)
    (hz : z.length+gs.length≤N) :
    ∃ t, run gs (List.ofFn (clampX i x) ++ z) = List.ofFn (clampX i x) ++ t ∧
      run (gs.map (transGate i N)) (List.ofFn x ++ z) = List.ofFn x ++ t := by
  induction gs generalizing z with
  | nil => exact ⟨z,rfl,rfl⟩
  | cons g gs ih =>
    let bit := g.op.eval (g.inputs.map fun j => (List.ofFn (clampX i x)++z).getD j false)
    have hsize : (z++[bit]).length+gs.length≤N := by simp at hz ⊢; omega
    obtain ⟨t,h1,h2⟩ := ih (z++[bit]) hsize
    refine ⟨t,?_,?_⟩
    · simpa [run,step,bit,List.append_assoc] using h1
    · have hstep : step (List.ofFn x++z) (transGate i N g) = List.ofFn x++(z++[bit]) := by
        have hh : z.length≤N := by omega
        simp only [step,transGate,List.map_map,Function.comp_def,rawLookup i x z N _ hh,List.append_assoc,bit]
      change run _ (step _ (transGate i N g)) = _
      rw [hstep]; exact h2

theorem totalEval (i : Flag) (x : V→Bool) (C : Circuit) :
    (masked i C).eval (List.ofFn x) = C.eval (List.ofFn (clampX i x)) := by
  obtain ⟨t,h1,h2⟩ := matchRun i x C.size C.gates [] (by simp [Circuit.size])
  simp only [List.append_nil] at h1 h2
  have ht := congrArg List.length h1
  simp only [runlen,List.length_ofFn,List.length_append] at ht
  change (run (C.gates.map (transGate i C.size)) (List.ofFn x)).getD (remap i C.size C.output) false = (run _ _).getD C.output false
  rw [h1,h2,rawLookup _ _ _ _ _ (by change t.length≤C.gates.length;omega)]

theorem maskedMono (i : Flag) (C : Circuit) (h : Monotone2 C) : Monotone2 (masked i C) := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  simpa [transGate] using h a ha

theorem clampPermitted (i : Flag) (x : V→Bool) : permitted i (clampX i x) :=
  fun a h => by simp [clampX,h]
theorem clampBoard (i : Flag) (x : V→Bool) : evalBoard i (clampX i x) ↔ evalBoard i x := by
  constructor <;> rintro ⟨a,b,ab,ha,hb⟩ <;> refine ⟨a,b,ab,?_,?_⟩
  all_goals first | simpa [clampX,ab.1] using ha | simpa [clampX,ab.2.1] using hb
theorem maskedCorrect (i : Flag) (C : Circuit) (h : observes i C) (x : V→Bool) :
    circuitFun 42 (masked i C) x=true ↔ evalBoard i x := by
  change (masked i C).eval _=true ↔ _
  rw [totalEval]
  exact (h _ (clampPermitted i x)).trans ((onSlice i _ (clampPermitted i x)).trans (clampBoard i x))
theorem masked_size (i : Flag) (C : Circuit) : (masked i C).size=C.size := by simp [masked,Circuit.size]
def price (i : Flag) : ℕ := if i.val<4 then 14 else 13
def mats : Array (Array (V × V)) := #[#[(4,21),(5,22),(16,23),(20,25),(9,26),(10,27),(11,28),(3,29),(13,30),(14,34),(15,35),(19,36),(17,38),(12,40)],#[(17,22),(16,23),(20,25),(5,26),(10,27),(7,28),(9,29),(4,30),(11,32),(13,34),(15,35),(12,38),(19,39),(14,40)],#[(4,21),(5,22),(16,23),(20,25),(9,26),(7,28),(3,29),(10,30),(12,32),(13,34),(19,36),(17,38),(14,40),(15,41)],#[(4,21),(17,22),(3,23),(20,25),(5,26),(7,27),(11,28),(10,30),(15,32),(14,34),(9,35),(19,36),(12,38),(13,39)],#[(4,21),(17,22),(16,23),(20,25),(9,26),(7,27),(11,28),(3,29),(10,30),(12,32),(14,35),(19,36),(13,39)],#[(14,21),(5,22),(3,23),(20,27),(11,28),(9,29),(10,30),(4,32),(13,34),(7,35),(16,36),(12,38),(19,39)],#[(16,21),(5,22),(20,25),(9,26),(7,27),(11,28),(12,29),(10,30),(15,32),(13,34),(17,38),(19,39),(3,41)],#[(4,21),(16,23),(20,25),(5,26),(10,27),(7,28),(3,29),(9,30),(11,32),(17,34),(15,35),(19,36),(12,40)],#[(4,21),(16,23),(20,25),(5,26),(7,27),(11,28),(3,29),(9,30),(15,32),(14,35),(19,36),(17,38),(13,39)],#[(4,21),(15,22),(16,23),(20,25),(19,26),(10,27),(7,28),(12,29),(13,30),(11,32),(14,34),(17,38),(3,41)],#[(14,21),(5,22),(16,23),(20,25),(19,26),(7,27),(11,28),(12,29),(4,30),(17,34),(15,35),(10,36),(13,39)],#[(14,21),(5,22),(3,23),(19,26),(20,27),(11,28),(9,29),(4,30),(12,32),(17,34),(15,35),(16,36),(13,39)],#[(14,21),(15,22),(3,23),(20,25),(19,26),(11,28),(9,29),(10,30),(12,32),(17,34),(7,35),(16,36),(13,39)],#[(14,21),(5,22),(16,23),(20,25),(10,27),(7,28),(9,29),(4,30),(12,32),(17,34),(15,35),(19,39),(3,41)]]
def pair (i : Flag) (j : Fin (price i)) : V × V := ((mats[i.val]!)[j.val]?).getD (0,0)
set_option maxHeartbeats 3000000 in
private theorem matchChecks0 : (∀ j : Fin (price 0), (graph 0).Adj (pair 0 j).1 (pair 0 j).2) ∧ (∀ j k : Fin (price 0), j≠k → (pair 0 j).1≠(pair 0 k).1 ∧ (pair 0 j).1≠(pair 0 k).2 ∧ (pair 0 j).2≠(pair 0 k).1 ∧ (pair 0 j).2≠(pair 0 k).2) ∧ (graph 0).edgeFinset.card+price 0=floor 0+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks1 : (∀ j : Fin (price 1), (graph 1).Adj (pair 1 j).1 (pair 1 j).2) ∧ (∀ j k : Fin (price 1), j≠k → (pair 1 j).1≠(pair 1 k).1 ∧ (pair 1 j).1≠(pair 1 k).2 ∧ (pair 1 j).2≠(pair 1 k).1 ∧ (pair 1 j).2≠(pair 1 k).2) ∧ (graph 1).edgeFinset.card+price 1=floor 1+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks2 : (∀ j : Fin (price 2), (graph 2).Adj (pair 2 j).1 (pair 2 j).2) ∧ (∀ j k : Fin (price 2), j≠k → (pair 2 j).1≠(pair 2 k).1 ∧ (pair 2 j).1≠(pair 2 k).2 ∧ (pair 2 j).2≠(pair 2 k).1 ∧ (pair 2 j).2≠(pair 2 k).2) ∧ (graph 2).edgeFinset.card+price 2=floor 2+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks3 : (∀ j : Fin (price 3), (graph 3).Adj (pair 3 j).1 (pair 3 j).2) ∧ (∀ j k : Fin (price 3), j≠k → (pair 3 j).1≠(pair 3 k).1 ∧ (pair 3 j).1≠(pair 3 k).2 ∧ (pair 3 j).2≠(pair 3 k).1 ∧ (pair 3 j).2≠(pair 3 k).2) ∧ (graph 3).edgeFinset.card+price 3=floor 3+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks4 : (∀ j : Fin (price 4), (graph 4).Adj (pair 4 j).1 (pair 4 j).2) ∧ (∀ j k : Fin (price 4), j≠k → (pair 4 j).1≠(pair 4 k).1 ∧ (pair 4 j).1≠(pair 4 k).2 ∧ (pair 4 j).2≠(pair 4 k).1 ∧ (pair 4 j).2≠(pair 4 k).2) ∧ (graph 4).edgeFinset.card+price 4=floor 4+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks5 : (∀ j : Fin (price 5), (graph 5).Adj (pair 5 j).1 (pair 5 j).2) ∧ (∀ j k : Fin (price 5), j≠k → (pair 5 j).1≠(pair 5 k).1 ∧ (pair 5 j).1≠(pair 5 k).2 ∧ (pair 5 j).2≠(pair 5 k).1 ∧ (pair 5 j).2≠(pair 5 k).2) ∧ (graph 5).edgeFinset.card+price 5=floor 5+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks6 : (∀ j : Fin (price 6), (graph 6).Adj (pair 6 j).1 (pair 6 j).2) ∧ (∀ j k : Fin (price 6), j≠k → (pair 6 j).1≠(pair 6 k).1 ∧ (pair 6 j).1≠(pair 6 k).2 ∧ (pair 6 j).2≠(pair 6 k).1 ∧ (pair 6 j).2≠(pair 6 k).2) ∧ (graph 6).edgeFinset.card+price 6=floor 6+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks7 : (∀ j : Fin (price 7), (graph 7).Adj (pair 7 j).1 (pair 7 j).2) ∧ (∀ j k : Fin (price 7), j≠k → (pair 7 j).1≠(pair 7 k).1 ∧ (pair 7 j).1≠(pair 7 k).2 ∧ (pair 7 j).2≠(pair 7 k).1 ∧ (pair 7 j).2≠(pair 7 k).2) ∧ (graph 7).edgeFinset.card+price 7=floor 7+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks8 : (∀ j : Fin (price 8), (graph 8).Adj (pair 8 j).1 (pair 8 j).2) ∧ (∀ j k : Fin (price 8), j≠k → (pair 8 j).1≠(pair 8 k).1 ∧ (pair 8 j).1≠(pair 8 k).2 ∧ (pair 8 j).2≠(pair 8 k).1 ∧ (pair 8 j).2≠(pair 8 k).2) ∧ (graph 8).edgeFinset.card+price 8=floor 8+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks9 : (∀ j : Fin (price 9), (graph 9).Adj (pair 9 j).1 (pair 9 j).2) ∧ (∀ j k : Fin (price 9), j≠k → (pair 9 j).1≠(pair 9 k).1 ∧ (pair 9 j).1≠(pair 9 k).2 ∧ (pair 9 j).2≠(pair 9 k).1 ∧ (pair 9 j).2≠(pair 9 k).2) ∧ (graph 9).edgeFinset.card+price 9=floor 9+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks10 : (∀ j : Fin (price 10), (graph 10).Adj (pair 10 j).1 (pair 10 j).2) ∧ (∀ j k : Fin (price 10), j≠k → (pair 10 j).1≠(pair 10 k).1 ∧ (pair 10 j).1≠(pair 10 k).2 ∧ (pair 10 j).2≠(pair 10 k).1 ∧ (pair 10 j).2≠(pair 10 k).2) ∧ (graph 10).edgeFinset.card+price 10=floor 10+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks11 : (∀ j : Fin (price 11), (graph 11).Adj (pair 11 j).1 (pair 11 j).2) ∧ (∀ j k : Fin (price 11), j≠k → (pair 11 j).1≠(pair 11 k).1 ∧ (pair 11 j).1≠(pair 11 k).2 ∧ (pair 11 j).2≠(pair 11 k).1 ∧ (pair 11 j).2≠(pair 11 k).2) ∧ (graph 11).edgeFinset.card+price 11=floor 11+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks12 : (∀ j : Fin (price 12), (graph 12).Adj (pair 12 j).1 (pair 12 j).2) ∧ (∀ j k : Fin (price 12), j≠k → (pair 12 j).1≠(pair 12 k).1 ∧ (pair 12 j).1≠(pair 12 k).2 ∧ (pair 12 j).2≠(pair 12 k).1 ∧ (pair 12 j).2≠(pair 12 k).2) ∧ (graph 12).edgeFinset.card+price 12=floor 12+1 := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem matchChecks13 : (∀ j : Fin (price 13), (graph 13).Adj (pair 13 j).1 (pair 13 j).2) ∧ (∀ j k : Fin (price 13), j≠k → (pair 13 j).1≠(pair 13 k).1 ∧ (pair 13 j).1≠(pair 13 k).2 ∧ (pair 13 j).2≠(pair 13 k).1 ∧ (pair 13 j).2≠(pair 13 k).2) ∧ (graph 13).edgeFinset.card+price 13=floor 13+1 := by decide +kernel
theorem matchChecks : ∀ i : Fin 14, (∀ j : Fin (price i), (graph i).Adj (pair i j).1 (pair i j).2) ∧ (∀ j k : Fin (price i), j≠k → (pair i j).1≠(pair i k).1 ∧ (pair i j).1≠(pair i k).2 ∧ (pair i j).2≠(pair i k).1 ∧ (pair i j).2≠(pair i k).2) ∧ (graph i).edgeFinset.card+price i=floor i+1 := by
  intro i
  fin_cases i
  · exact matchChecks0
  · exact matchChecks1
  · exact matchChecks2
  · exact matchChecks3
  · exact matchChecks4
  · exact matchChecks5
  · exact matchChecks6
  · exact matchChecks7
  · exact matchChecks8
  · exact matchChecks9
  · exact matchChecks10
  · exact matchChecks11
  · exact matchChecks12
  · exact matchChecks13
theorem matchingFloor (idx : Flag) (T : Finset V) (h : ∀ u v, (graph idx).Adj u v → u∈T ∨ v∈T) : price idx≤T.card := by
  let pick (i : Fin (price idx)) : V := if (pair idx i).1∈T then (pair idx i).1 else (pair idx i).2
  have edge : ∀ i, (graph idx).Adj (pair idx i).1 (pair idx i).2 := (matchChecks idx).1
  have mem (i) : pick i ∈ T := by
    have p := h _ _ (edge i)
    dsimp [pick]
    split <;> aesop
  have distinct : ∀ i j, i≠j → (pair idx i).1≠(pair idx j).1 ∧ (pair idx i).1≠(pair idx j).2 ∧ (pair idx i).2≠(pair idx j).1 ∧ (pair idx i).2≠(pair idx j).2 := (matchChecks idx).2.1
  have inj : Function.Injective pick := by
    intro i j e
    by_contra hne
    obtain ⟨h0,h1,h2,h3⟩ := distinct i j hne
    dsimp [pick] at e
    split_ifs at e <;> contradiction
  have sub : Finset.univ.image pick ⊆ T := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact mem i
  simpa only [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] using Finset.card_le_card sub

theorem evalSingle (i : Flag) (u : V) : ¬evalBoard i (Clean.singletonBits u) := by
  rintro ⟨a,b,ab,ha,hb⟩
  have ea : a=u := of_decide_eq_true ha
  have eb : b=u := of_decide_eq_true hb
  subst a; subst b
  exact (graph i).loopless.irrefl _ ab
theorem evalPair (i : Flag) (a b : V) (ab : (graph i).Adj a b) : evalBoard i (Clean.pairBits a b) := by
  exact ⟨a,b,ab,by simp [Clean.pairBits],by simp [Clean.pairBits]⟩
def active (C : Circuit) (u v : V) : Prop :=
  ∃ k : Nat, k < C.gates.length ∧ (NestedCover.gateAt C k).op=.and ∧
    gateVal 42 C k (pairInput u v)=true

theorem active_symm {C : Circuit} {u v : V} (h : active C u v) : active C v u := by
  obtain ⟨k,hk,ho,hv⟩ := h
  refine ⟨k,hk,ho,?_⟩
  have eq : pairInput v u = pairInput u v := by
    funext i
    simp only [pairInput,or_comm]
  rwa [eq]

def activeGraph (C : Circuit) : SimpleGraph V where
  Adj u v := u≠v ∧ active C u v
  symm := ⟨fun _ _ h => ⟨h.1.symm,active_symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem activeSquareFull (i : Flag) (C : Circuit) (mono : Monotone2 C) (small : C.size<floor i)
    (correct : ∀x, circuitFun 42 C x=true ↔ evalBoard i x) : (∃v : V, active C v v) ∨
    ∃ p q r s : V, p≠r ∧ q≠s ∧
       (activeGraph C).Adj p q ∧ (activeGraph C).Adj q r ∧
       (activeGraph C).Adj r s ∧ (activeGraph C).Adj s p := by
  classical
  by_cases sing : ∃v : V, active C v v
  · exact Or.inl sing
  right
  by_contra none
  have noSq (p q r s : V) (hpr : p≠r) (hqs : q≠s) :
      ¬ ((activeGraph C).Adj p q ∧ (activeGraph C).Adj q r ∧
         (activeGraph C).Adj r s ∧ (activeGraph C).Adj s p) :=
    fun h => none ⟨p,q,r,s,hpr,hqs,h⟩
  have silent : ∀u : V, circuitFun 42 C (Clean.singletonBits u)=false := by
    intro u
    exact Bool.eq_false_iff.mpr (fun hh => evalSingle i u ((correct _).mp hh))
  have hits : ∀u v : V, (graph i).Adj u v → circuitFun 42 C (Clean.pairBits u v)=true := by
    intro u v hh
    exact (correct _).mpr (evalPair i u v hh)
  have sane (k : Nat) (hk : k<C.gates.length) (ho : (NestedCover.gateAt C k).op=.and)
      (u v : V) (hv : ¬(activeGraph C).Adj u v) : gateVal 42 C k (pairInput u v)=false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have h : active C u v := ⟨k,hk,ho,ht⟩
    by_cases eq : u=v
    · subst v
      exact sing ⟨u,h⟩
    · exact hv ⟨eq,h⟩
  obtain ⟨T,hT,hbound⟩ := Clean.cleanBound 42 (activeGraph C) (graph i) noSq C mono silent hits sane
  have hc := matchingFloor i T hT
  have he := (matchChecks i).2.2
  omega

theorem activeSquareOnPromise (i : Flag) (C : Circuit) (hm : Monotone2 C) (hc : observes i C)
    (hs : C.size<floor i) :
    let D := masked i C
    (∃ v : V, active D v v) ∨ ∃ p q r s : V, p≠r ∧ q≠s ∧
      (activeGraph D).Adj p q ∧ (activeGraph D).Adj q r ∧
      (activeGraph D).Adj r s ∧ (activeGraph D).Adj s p :=
  activeSquareFull i (masked i C) (maskedMono i C hm) (by rwa [masked_size]) (maskedCorrect i C hc)
end PEqualNP.Outside.L_meta_18059
