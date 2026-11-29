import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17661.Fixt
open PEqualNP.CircuitLowerBounds PEqualNP.HeptadCover PEqualNP.GenericRejection
abbrev I := Fin 13
abbrev V := Fin 26
abbrev lines := singerLines3
def low (v : V) : I := ⟨v.val%13,Nat.mod_lt _ (by decide)⟩
def rel (p l : V) : Prop := p.val<13 ∧ 13≤l.val ∧ low p∈lines (low l)
def G : SimpleGraph V := SimpleGraph.fromRel rel
instance graphDec : DecidableRel G.Adj := by unfold G rel; infer_instance
def pointOf (u v : V) : I := low (min u v)
def lineOf (u v : V) : I := low (max u v)
def bits (u v : V) : V → Bool := fun i => decide (i=u ∨ i=v)
def selQ : Fin 31 → Finset I := ![{0,1,2,5},
{3,4,7,9},
{6,8,10,12},
{0,3,8,11},
{0,4,6,9},
{1,9,10,11},
{2,4,5,8},
{2,3,10,12},
{5,6,7,11},
{1,4,5,12},
{0,1,6,7},
{0,9,11,12},
{0,3,5,10},
{1,2,7,8},
{2,4,6,11},
{0,5,8,9},
{4,7,10,12},
{1,3,6,7},
{0,1,8,10},
{0,2,3,4},
{1,2,9,12},
{3,5,7,12},
{1,3,8,11},
{1,4,5,11},
{1,4,7,9},
{2,5,7,10},
{3,6,8,9},
{4,10,11,12},
{0,2,7,10},
{0,6,7,8},
{3,4,5,9}]
def sel : V → V → Fin 31 := ![![0, 0, 0, 3, 4, 0, 4, 10, 3, 4, 12, 3, 11, 0, 3, 4, 0, 0, 11, 3, 0, 0, 3, 0, 4, 0],
![0, 0, 0, 17, 9, 0, 10, 10, 13, 5, 5, 5, 9, 0, 0, 10, 0, 5, 0, 9, 0, 0, 10, 9, 0, 5],
![0, 0, 0, 7, 6, 0, 14, 13, 6, 20, 7, 14, 7, 6, 0, 0, 0, 7, 7, 0, 0, 0, 13, 6, 6, 0],
![3, 17, 7, 1, 1, 12, 17, 1, 3, 1, 7, 3, 7, 0, 3, 0, 0, 7, 1, 3, 0, 7, 3, 1, 12, 1],
![4, 9, 6, 1, 1, 6, 4, 1, 6, 1, 16, 14, 9, 6, 0, 4, 0, 0, 1, 9, 4, 0, 14, 1, 4, 1],
![0, 0, 0, 12, 6, 0, 8, 8, 6, 15, 12, 8, 9, 6, 8, 0, 0, 0, 0, 9, 0, 0, 0, 6, 6, 8],
![4, 10, 14, 17, 4, 8, 2, 8, 2, 4, 2, 8, 2, 2, 8, 2, 0, 2, 0, 0, 4, 10, 10, 0, 4, 8],
![10, 10, 13, 1, 1, 8, 8, 1, 13, 1, 16, 8, 16, 8, 8, 10, 13, 0, 1, 0, 0, 10, 10, 1, 0, 1],
![3, 13, 6, 3, 6, 6, 2, 13, 2, 15, 2, 3, 2, 2, 3, 2, 13, 2, 0, 3, 0, 0, 3, 6, 6, 0],
![4, 5, 20, 1, 1, 15, 4, 1, 15, 1, 5, 5, 11, 0, 11, 4, 5, 5, 1, 0, 4, 0, 0, 1, 4, 1],
![12, 5, 7, 7, 16, 12, 2, 16, 2, 5, 2, 5, 2, 2, 0, 2, 5, 2, 7, 12, 0, 7, 0, 0, 12, 5],
![3, 5, 14, 3, 14, 8, 8, 8, 3, 5, 5, 3, 11, 8, 3, 0, 5, 5, 11, 3, 11, 0, 3, 0, 0, 5],
![11, 9, 7, 7, 9, 9, 2, 16, 2, 11, 2, 11, 2, 2, 11, 2, 0, 2, 7, 9, 9, 7, 0, 9, 0, 0],
![0, 0, 6, 0, 6, 6, 2, 8, 2, 0, 2, 8, 2, 2, 8, 2, 25, 2, 16, 27, 14, 25, 14, 6, 6, 8],
![3, 0, 0, 3, 0, 8, 8, 8, 3, 11, 0, 3, 11, 8, 3, 29, 15, 26, 11, 3, 11, 21, 3, 21, 15, 8],
![4, 10, 0, 0, 4, 0, 2, 10, 2, 4, 2, 0, 2, 2, 29, 2, 18, 2, 16, 18, 4, 10, 10, 24, 4, 24],
![0, 0, 0, 0, 0, 0, 0, 13, 13, 5, 5, 5, 0, 25, 15, 18, 0, 5, 28, 18, 0, 0, 13, 13, 15, 5],
![0, 5, 7, 7, 0, 0, 2, 0, 2, 5, 2, 5, 2, 2, 26, 2, 5, 2, 7, 22, 20, 7, 22, 20, 26, 5],
![11, 0, 7, 1, 1, 0, 0, 1, 0, 1, 7, 11, 7, 16, 11, 16, 28, 7, 1, 27, 11, 7, 19, 1, 19, 1],
![3, 9, 0, 3, 9, 9, 0, 0, 3, 0, 12, 3, 9, 27, 3, 18, 18, 22, 27, 3, 9, 12, 3, 9, 12, 23],
![0, 0, 0, 0, 4, 0, 4, 0, 0, 4, 0, 11, 9, 14, 11, 4, 0, 20, 11, 9, 0, 0, 14, 9, 4, 23],
![0, 0, 0, 7, 0, 0, 10, 10, 0, 0, 7, 0, 7, 25, 21, 10, 0, 7, 7, 12, 0, 0, 10, 21, 12, 17],
![3, 10, 13, 3, 14, 0, 10, 10, 3, 0, 0, 3, 0, 14, 3, 10, 13, 22, 19, 3, 14, 10, 3, 13, 19, 17],
![0, 9, 6, 1, 1, 6, 0, 1, 6, 1, 0, 0, 9, 6, 21, 24, 13, 20, 1, 9, 9, 21, 13, 1, 6, 1],
![4, 0, 6, 12, 4, 6, 4, 0, 6, 4, 12, 0, 0, 6, 15, 4, 15, 26, 19, 12, 4, 12, 19, 6, 4, 30],
![0, 5, 0, 1, 1, 8, 8, 1, 0, 1, 5, 5, 0, 8, 8, 24, 5, 5, 1, 23, 23, 17, 17, 1, 30, 1]]
def on (q : Finset I) : V → Bool := Fin.append (fun p => decide (p∈q)) (fun l => decide (l∈missLines lines q))
theorem on_row (q : Finset I) : List.ofFn (on q) = incidenceInput q (missLines lines q) := by
  unfold on incidenceInput; rw [List.ofFn_fin_append]
theorem rowsValid (k : Fin 31) : selQ k∈quadrangles lines := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
  · exact (show ∀ i : Fin 31, (selQ i).card=4 by decide +kernel) k
  · exact (show ∀ (i : Fin 31) (l : I), (selQ i∩lines l).card≤2 by decide +kernel) k
theorem pairCovered : ∀ u v : V, ¬G.Adj u v →
    on (selQ (sel u v)) u=true ∧ on (selQ (sel u v)) v=true := by decide +kernel
theorem pairEdge : ∀ u v : V, G.Adj u v → pointOf u v∈lines (lineOf u v) ∧
    List.ofFn (bits u v)=incidenceInput {pointOf u v} {lineOf u v} := by decide +kernel
theorem ecard : G.edgeFinset.card=52 := by decide +kernel
theorem cross : ∀ a b : V, a≠b → (Finset.univ.filter (fun w => G.Adj a w ∧ G.Adj b w)).card≤1 := by decide +kernel
theorem four (a b c d : V) (ac : a≠c) (bd : b≠d) : ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) := by
  rintro ⟨e,f,g,h⟩
  have sub : ({b,d} : Finset V) ⊆ Finset.univ.filter (fun w => G.Adj a w ∧ G.Adj c w) := by
    intro w hw
    rcases (show w=b ∨ w=d by simpa only [Finset.mem_insert,Finset.mem_singleton] using hw) with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,f.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm,g⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_pair bd] at count
  have := cross a c ac
  omega
def left (i : I) : V := Fin.castAdd 13 i
def right (i : I) : V := Fin.natAdd 13 i
theorem matching : ∀ i : I, G.Adj (left i) (right i) := by decide
theorem labels : ∀ i : I, low (left i)=i ∧ low (right i)=i := by decide
theorem coverFloor (T : Finset V) (h : ∀ u v, G.Adj u v → u∈T ∨ v∈T) : 13≤T.card := by
  classical
  have sub : (Finset.univ : Finset I) ⊆ T.image low := by
    intro i _
    rcases h _ _ (matching i) with x|y
    · exact Finset.mem_image.mpr ⟨_,x,(labels i).1⟩
    · exact Finset.mem_image.mpr ⟨_,y,(labels i).2⟩
  have s := Finset.card_le_card sub
  exact (show 13≤(T.image low).card by simpa using s).trans (Finset.card_image_le)
end PEqualNP.Outside.L_meta_17661.Fixt


namespace PEqualNP.Outside.L_meta_17661.Counting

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

theorem edge_finset_gate_bound (n k N : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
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
    (hcover : ∀ u v, G.Adj u v → ∃ w, k ≤ w ∧ w < N ∧ A w = true ∧
      ((u ∈ S (a w) ∧ v ∈ S (b w)) ∨ (v ∈ S (a w) ∧ u ∈ S (b w)))) :
    G.edgeFinset.card ≤
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = true)).card +
      ((Finset.range N).filter (fun w => k ≤ w ∧ A w = false ∧ 1 < (S w).card)).card := by
  classical
  cases isEmpty_or_nonempty (Fin n) with
  | inl h =>
    have := h
    have he : G.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem (fun e => isEmptyElim e)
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
    have subset : G.edgeFinset ⊆ Finset.univ.biUnion E := by
      intro e
      induction e using Sym2.inductionOn with
      | _ u v =>
        intro he
        have huv : G.Adj u v := G.mem_edgeFinset.mp he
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
      G.edgeFinset.card ≤ (Finset.univ.biUnion E).card := Finset.card_le_card subset
      _ ≤ ∑ c, (E c).card := Finset.card_biUnion_le
      _ ≤ ∑ c, ((AS.filter (fun w => cOf w = c)).card + (B c).card) := by
        apply Finset.sum_le_sum
        intro c _
        exact Finset.card_image_le.trans ((hlocal c).trans (Nat.add_le_add_right Finset.card_image_le _))
      _ = _ := by rw [Finset.sum_add_distrib, hrs, hbs]

theorem total_from_model (n k N r L : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : ℕ → Finset (Fin n)) (H : ℕ → Fin n → Fin n → Prop)
    (a b : ℕ → ℕ) (A : ℕ → Bool)
    (hc4 : ∀ a b c d : Fin n, a ≠ c → b ≠ d →
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hr : r < N) (hrS : S r = ∅) (hrH : ∀ u v, G.Adj u v → H r u v)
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
    ∃ T : Finset (Fin n), (∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T) ∧
      G.edgeFinset.card + T.card ≤ L + 1 := by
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
  have births (u v) (huv : G.Adj u v) := edge_birth n k N r S H a b A u v hr
    (hrH u v huv) (by simp [hrS]) (by simp [hrS]) hinput ha hb horS horH handH hd
  have edgeCount := edge_finset_gate_bound n k N G S a b A hc4 hsmall
    (fun w hk hN => ⟨ha w hk hN, hb w hk hN⟩) hzero horS hjoin hside births
  obtain ⟨T,hT,hcard⟩ := cover_half n k N r G S H a b A hr hrS hrH hinput ha hb
    horS horH hside handH (fun f R B step => dag_union_bound f R B step)
  exact ⟨T,hT,by omega⟩

theorem subdomainBudget (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (gs : List Gate) (out : Nat)
    (hc4 : ∀ a b c d, a≠c → b≠d → ¬(G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (ops : binaryOps gs)
    (s0 : ∀ u : Fin n, (Circuit.mk gs out).eval (List.ofFn (singletonBits u))=false)
    (e1 : ∀ u v : Fin n, G.Adj u v → (Circuit.mk gs out).eval (List.ofFn (pairBits u v))=true)
    (clean : cleanOn G gs) :
    ∃ T : Finset (Fin n), (∀ u v, G.Adj u v → u∈T ∨ v∈T) ∧ G.edgeFinset.card+T.card≤gs.length+1 := by
  have h0 : supports (n:=n) gs (clampWire (n+gs.length) out)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hit := (mem_support _ _ _).1 hu
    rw [root_read,s0] at hit
    contradiction
  have h1 : ∀ u v, G.Adj u v → posRead gs (clampWire (n+gs.length) out) (pairBits u v)=true :=
    fun u v e => (root_read gs out _).trans (e1 u v e)
  apply total_from_model n (n+1) (n+1+gs.length) (clampWire (n+gs.length) out) gs.length G
    (supports gs) (fun w u v => posRead gs w (pairBits u v)=true)
    (firstWire n gs) (secondWire n gs) (andPos n gs) hc4 (root_bound n gs.length out)
    h0 h1 (support_base gs) (hit_base gs)
  · intro w lo _; exact clamp_lt w _ (by omega)
  · intro w lo _; exact clamp_lt w _ (by omega)
  · exact support_or G gs ops clean
  · intro w u v lo hi ha h
    simpa only [pos_gate G gs ops clean w lo hi,ha,Bool.false_eq_true,ite_false,Bool.or_eq_true] using h
  · intro w u v lo hi ha h
    simpa only [pos_gate G gs ops clean w lo hi,ha,ite_true,Bool.and_eq_true] using h
  · exact support_and G gs clean
  · exact cross_support G gs ops clean
  · exact gate_partition_count n gs.length (andPos n gs) (supports gs)

end PEqualNP.Outside.L_meta_17661.Counting

namespace PEqualNP.Outside.L_meta_17661.Counting
open PEqualNP.CircuitLowerBounds
open Fixt

theorem ofPairClean (gs : List Gate) (o : Nat) (ops : binaryOps gs)
    (s0 : ∀ u : V, (Circuit.mk gs o).eval (List.ofFn (singletonBits u))=false)
    (e1 : ∀ u v : V, G.Adj u v → (Circuit.mk gs o).eval (List.ofFn (pairBits u v))=true)
    (n2 : ∀ (j : Fin gs.length), (gs.get j).op=.and → ∀ u v : V, ¬G.Adj u v →
       (wiresFrom gs (List.ofFn (pairBits u v))).getD (26+j.val) false=false) :
    64≤gs.length := by
  have clean : cleanOn G gs := by
    intro j x small op on
    have ruled (u v : V) (non : ¬G.Adj u v) (le : ∀ i, x i=true → pairBits u v i=true) : False := by
      have lift := pos_mono gs (fun g hg => (ops g hg).1) (26+j.val+1) x (pairBits u v) le on
      change (wiresFrom gs _).getD (26+j.val) false=true at lift
      rw [n2 j op u v non] at lift
      contradiction
    rcases small with rfl|⟨u,rfl⟩|⟨u,v,rfl⟩
    · exact (ruled 0 0 (G.loopless.irrefl _) (by simp)).elim
    · exact (ruled u u (G.loopless.irrefl _) (fun i hi => by simpa [pairBits,singletonBits] using hi)).elim
    · by_cases e : G.Adj u v
      · exact (edge_pair G u v).2 e
      · exact (ruled u v e (fun _ h => h)).elim
  obtain ⟨T,cover,total⟩ := subdomainBudget G gs o four ops s0 e1 clean
  rw [ecard] at total
  have := coverFloor T cover
  omega

def meet (C D : Circuit) : Circuit := ⟨C.gates++[⟨.and,[C.output,D.output]⟩],26+C.gates.length⟩
def hitsQ (C : Circuit) := (PEqualNP.HeptadCover.quadrangles lines).filter
  (fun q => C.eval (PEqualNP.GenericRejection.incidenceInput q (PEqualNP.HeptadCover.missLines lines q))=true)

theorem meet_row (C D : Circuit) (same : C.gates=D.gates) (x : List Bool) (hl : x.length=26) :
    (meet C D).eval x=(C.eval x && D.eval x) := by
  let w := wiresFrom C.gates x
  have eq : wiresFrom D.gates x=w := by rw [←same]
  have len : w.length=26+C.gates.length := (length_wiresFrom _ _).trans (by rw [hl])
  change (wiresFrom (C.gates++[_]) x).getD _ false=(w.getD C.output false && (wiresFrom D.gates x).getD D.output false)
  rw [wiresFrom_append,eq]
  change (w ++ [GateOp.and.eval ([C.output,D.output].map (fun i => w.getD i false))]).getD
    (26+C.gates.length) false = (w.getD C.output false && w.getD D.output false)
  rw [←len,getD_snoc_eq]
  simp [GateOp.eval]

theorem paidClean (C D : Circuit) (same : C.gates=D.gates) (ops : binaryOps C.gates)
    (pC : PEqualNP.GenericRejection.RightOnIncidentPairs lines C)
    (pD : PEqualNP.GenericRejection.RightOnIncidentPairs lines D)
    (dis : Disjoint (hitsQ C) (hitsQ D))
    (clean : ∀ j : Fin C.gates.length, (C.gates.get j).op=.and →
      ∀ u v : V, ¬G.Adj u v →
        (wiresFrom C.gates (List.ofFn (pairBits u v))).getD (26+j.val) false=false) :
    63≤C.gates.length := by
  let F := meet C D
  have fops : binaryOps F.gates := by
    intro g hg
    change g∈C.gates++[_] at hg
    rcases List.mem_append.mp hg with inC|one
    · exact ops g inC
    · have e := List.mem_singleton.mp one
      subst g
      exact ⟨Or.inl rfl,by change 2≤2; omega⟩
  have qfalse (q) (hq : q∈PEqualNP.HeptadCover.quadrangles lines) :
      F.eval (PEqualNP.GenericRejection.incidenceInput q (PEqualNP.HeptadCover.missLines lines q))=false := by
    rw [meet_row C D same _ (by simp [PEqualNP.GenericRejection.incidenceInput])]
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨hc,hd⟩ := Bool.and_eq_true_iff.mp hh
    exact Finset.disjoint_left.mp dis (Finset.mem_filter.mpr ⟨hq,hc⟩) (Finset.mem_filter.mpr ⟨hq,hd⟩)
  have pairfalse (u v : V) (non : ¬G.Adj u v) : F.eval (List.ofFn (pairBits u v))=false := by
    let q := selQ (sel u v)
    have sub := pairCovered u v non
    have zero := qfalse q (rowsValid _)
    rw [←on_row q] at zero
    apply Bool.eq_false_iff.mpr
    intro h
    rw [←root_read F.gates F.output] at h zero
    have hit := pos_mono F.gates (fun g hg => (fops g hg).1) _ (pairBits u v) (on q) (by
      intro i hi
      rcases (show i=u ∨ i=v from of_decide_eq_true hi) with rfl|rfl
      · exact sub.1
      · exact sub.2) h
    rw [zero] at hit
    contradiction
  have se : ∀ u : V, F.eval (List.ofFn (singletonBits u))=false := by
    intro u
    have dup : pairBits u u = singletonBits u := by
      funext i
      simp [pairBits,singletonBits]
    rw [←dup]
    exact pairfalse u u (G.loopless.irrefl _)
  have yes (u v : V) (e : G.Adj u v) : F.eval (List.ofFn (pairBits u v))=true := by
    obtain ⟨inc,row⟩ := pairEdge u v e
    change F.eval (List.ofFn (bits u v))=true
    rw [row,meet_row C D same _ (by simp [PEqualNP.GenericRejection.incidenceInput]),pC _ _ inc,pD _ _ inc]; rfl
  have allclean (j : Fin F.gates.length) (op : (F.gates.get j).op=.and) (u v : V) (non : ¬G.Adj u v) :
      (wiresFrom F.gates (List.ofFn (pairBits u v))).getD (26+j.val) false=false := by
    let x := List.ofFn (pairBits u v)
    have bound := j.isLt
    change j.val < (C.gates++[_]).length at bound
    simp only [List.length_append,List.length_cons,List.length_nil] at bound
    by_cases old : j.val<C.gates.length
    · have oe : (C.gates.get ⟨j.val,old⟩).op=.and := by
        change ((C.gates++[_])[j.val]'j.isLt).op=.and at op
        rw [List.get_eq_getElem]
        have e : ((C.gates++[⟨GateOp.and,[C.output,D.output]⟩])[j.val]'j.isLt)=C.gates[j.val] :=
          List.getElem_append_left old
        exact (congrArg Gate.op e).symm.trans op
      have prev := clean ⟨j.val,old⟩ oe u v non
      change (wiresFrom (C.gates++[_]) x).getD (26+j.val) false=false
      rw [wiresFrom_append]
      change ((wiresFrom C.gates x)++[_]).getD (26+j.val) false=false
      rw [List.getD_append _ _ _ _ (by rw [length_wiresFrom]; simp [x]; omega)]
      exact prev
    · have last : j.val=C.gates.length := by omega
      rw [last]
      exact pairfalse u v non
  have floor := ofPairClean F.gates F.output fops se yes allclean
  change 64≤(C.gates++[_]).length at floor
  simp only [List.length_append,List.length_cons,List.length_nil] at floor
  omega

end PEqualNP.Outside.L_meta_17661.Counting

namespace PEqualNP.Outside.L_meta_17661.Patch
open PEqualNP.CircuitLowerBounds PEqualNP.HeptadCover PEqualNP.GenericRejection
abbrev I := Fin 13
abbrev Flag := { e : I × I // e.1 ∈ singerLines3 e.2 }
abbrev Row := {q : Finset I // IsQuadrangle singerLines3 q}
def positive (e : Flag) := incidenceInput {e.val.1} {e.val.2}
def negative (q : Row) := incidenceInput q.val (missLines singerLines3 q.val)
def marks : Finset ℕ := Finset.Ico 13 26
def initialDeg : List ℕ := (List.range 26).map (fun i => if i ∈ marks then 1 else 0)
def value (g : Gate) (A : List Bool) := g.op.eval (g.inputs.map (fun i => A.getD i false))
def clipped : Option Flag → Gate
  | none => ⟨.or, []⟩
  | some e => ⟨.and, [e.val.1.val, 13+e.val.2.val]⟩
def legal (g : Gate) := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

theorem clip_legal (o : Option Flag) : legal (clipped o) := by
  cases o <;> simp [clipped, legal]

theorem clip_prefix (o : Option Flag) (A t : List Bool) (h : A.length=26) :
    value (clipped o) (A ++ t) = value (clipped o) A := by
  cases o with
  | none => rfl
  | some e =>
    have hi : e.val.1.val < A.length := by rw [h]; have := e.val.1.isLt; omega
    have hj : 13+e.val.2.val < A.length := by rw [h]; have := e.val.2.isLt; omega
    simp only [clipped, value, List.map_cons, List.map_nil,
      List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hj]

theorem clip_positive (o : Option Flag) (f : Flag) :
    value (clipped o) (positive f) = decide (o = some f) := by
  revert f o
  decide +kernel

private theorem rawOfFn {n : ℕ} (f : Fin n → Bool) (i : Fin n) : (List.ofFn f).getD i.val false = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt), List.getElem_ofFn]

theorem clip_negative (o : Option Flag) (q : Row) :
    value (clipped o) (negative q) = false := by
  cases o with
  | none => rfl
  | some e =>
    obtain ⟨⟨p,l⟩,hp⟩ := e
    have hi : p.val < (List.ofFn (fun i : I => decide (i ∈ q.val))).length := by simpa using p.isLt
    have hj : (List.ofFn (fun i : I => decide (i ∈ q.val))).length ≤ 13+l.val := by simp
    have eq : 13+l.val - (List.ofFn (fun i : I => decide (i ∈ q.val))).length = l.val := by simp
    simp only [clipped, value, negative, incidenceInput, List.map_cons, List.map_nil,
      List.getD_append _ _ _ _ hi, List.getD_append_right _ _ _ _ hj, eq, GateOp.eval]
    by_cases h : p ∈ q.val
    · have off : l ∉ missLines singerLines3 q.val := by
        intro hl
        have hd := (Finset.mem_filter.mp hl).2
        exact Finset.disjoint_left.mp hd hp h
      rw [rawOfFn _ p, rawOfFn _ l]
      simp [h,off]
    · rw [rawOfFn _ p]
      simp [h]

def leB (a b : Bool) : Prop := a=true → b=true

private theorem rel_read {r : α → α → Prop} {xs ys : List α} (h : List.Forall₂ r xs ys)
    (z : α) (hz : r z z) (i : ℕ) : r (xs.getD i z) (ys.getD i z) := by
  induction h generalizing i with
  | nil => simp [hz]
  | cons h _ ih => cases i with
    | zero => exact h
    | succ i => exact ih i

private theorem rel_snoc {r : α → α → Prop} {xs ys : List α} (h : List.Forall₂ r xs ys)
    {a b : α} (hab : r a b) : List.Forall₂ r (xs++[a]) (ys++[b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h _ ih => exact .cons h ih

private theorem legal_mono {g : Gate} (hg : legal g) {a b : List Bool}
    (h : List.Forall₂ leB a b) : leB (value g a) (value g b) := by
  have hr (i : ℕ) := rel_read h false (fun z => z) i
  rcases hg.1 with e | e
  · simp only [leB, value, e, GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
    intro ha c hc
    obtain ⟨i,hi,rfl⟩ := hc
    exact hr i (ha _ ⟨i,hi,rfl⟩)
  · simp only [leB, value, e, GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
    rintro ⟨c,⟨i,hi,rfl⟩,hc⟩
    exact ⟨_,⟨i,hi,rfl⟩,hr i hc⟩

open PEqualNP.Outside.L_meta_17661.Counting (wiresFrom wiresFrom_append wiresFrom_ext length_wiresFrom
  getD_wiresFrom_lt pairBits binaryOps paidClean hitsQ)
open PEqualNP.Outside.L_meta_17661.Fixt (V G)

def testPair (u v : V) := List.ofFn (pairBits u v)
def adverse (x : List Bool) : Prop := (∃ q : Row, x=negative q) ∨ ∃ u v : V, ¬G.Adj u v ∧ x=testPair u v
def seq (xs : List Gate) (x : List Bool) := wiresFrom xs x
def leak (pre : List Gate) (g : Gate) : Prop :=
  ∃ u v : V, ¬G.Adj u v ∧ value g (seq pre (testPair u v))=true
def one (pre : List Gate) (g : Gate) := ∀ e f : Flag,
  value g (seq pre (positive e))=true → value g (seq pre (positive f))=true → e=f
def substituteOr (pre : List Gate) (g : Gate) := ∃ ins : List Nat, ins.length≤2 ∧
  (∀ e : Flag, value ⟨.or,ins⟩ (seq pre (positive e))=value g (seq pre (positive e))) ∧
  ∀ x, adverse x → leB (value ⟨.or,ins⟩ (seq pre x)) (value g (seq pre x))
def eligible (gs : List Gate) := ∀ pre g tail, gs = pre ++ g::tail →
  g.op=GateOp.and → leak pre g → one pre g ∨ substituteOr pre g
def sound (gs : List Gate) := ∀ (j : Fin gs.length), (gs.get j).op=.and →
  ∀ u v : V, ¬G.Adj u v → (seq gs (testPair u v)).getD (26+j.val) false=false

theorem seq_snoc (xs : List Gate) (g : Gate) (x : List Bool) :
  seq (xs++[g]) x=seq xs x++[value g (seq xs x)] := by rw [seq,wiresFrom_append]; rfl

private theorem pair_flag : ∀ (p l : I) (u v : V), p∈singerLines3 l → ¬G.Adj u v →
  ¬ (pairBits u v (Fin.castAdd 13 p)=true ∧ pairBits u v (Fin.natAdd 13 l)=true) := by decide +kernel

theorem clip_adverse (o : Option Flag) {x} (h : adverse x) :
    value (clipped o) x=false := by
  rcases h with ⟨q,rfl⟩|⟨u,v,uv,rfl⟩
  · exact clip_negative o q
  · cases o with
    | none => rfl
    | some e =>
      obtain ⟨⟨p,l⟩,pl⟩ := e
      let a : V := Fin.castAdd 13 p
      let b : V := Fin.natAdd 13 l
      change GateOp.and.eval [(List.ofFn (pairBits u v)).getD a.val false,(List.ofFn (pairBits u v)).getD b.val false]=false
      rw [rawOfFn,rawOfFn]
      apply Bool.eq_false_iff.mpr
      intro h
      apply pair_flag p l u v pl uv
      simpa [GateOp.eval,a,b] using h

theorem adv_len {x} (h : adverse x) : x.length=26 := by
  rcases h with ⟨q,rfl⟩|⟨u,v,_,rfl⟩
  · simp [negative,incidenceInput]
  · simp [testPair]

theorem sound_snoc {zs : List Gate} (s : sound zs) {g : Gate} (localRule : g.op=.and → ¬leak zs g) :
    sound (zs++[g]) := by
  intro j op u v non
  let x := testPair u v
  change (seq (zs++[g]) x).getD (26+j.val) false=false
  rw [seq_snoc]
  have len : (seq zs x).length=26+zs.length := by simp [seq,length_wiresFrom,x,testPair]
  have jb := j.isLt
  simp only [List.length_append,List.length_cons,List.length_nil] at jb
  by_cases old : j.val<zs.length
  · rw [List.getD_append _ _ _ _ (by omega)]
    apply s ⟨j.val,old⟩ _ u v non
    change ((zs++[g])[j.val]'j.isLt).op=.and at op
    rw [List.get_eq_getElem]
    have e : ((zs++[g])[j.val]'j.isLt)=zs[j.val] := List.getElem_append_left old
    exact (congrArg Gate.op e).symm.trans op
  · have last : j.val=zs.length := by omega
    have gate : g.op=.and := by
      change ((zs++[g])[j.val]'j.isLt).op=.and at op
      simpa [List.getElem_append_right (Nat.le_of_not_lt old),last] using op
    rw [last,←len,Counting.getD_snoc_eq]
    exact Bool.eq_false_iff.mpr (fun hit => localRule gate ⟨u,v,non,hit⟩)

structure Fit (gs zs : List Gate) : Prop where
  len : zs.length=gs.length
  legalZ : ∀ g∈zs, legal g
  clean : sound zs
  pos : ∀ e : Flag, seq zs (positive e)=seq gs (positive e)
  neg : ∀ x, adverse x → List.Forall₂ leB (seq zs x) (seq gs x)

theorem repairPair (gs : List Gate) (hg : ∀ g∈gs, legal g) (sp : eligible gs) :
    ∃ zs, Fit gs zs := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨[],rfl,by simp,?_,fun _ => rfl,?_⟩
    · intro j; exact j.elim0
    · intro x hx
      clear hx
      change List.Forall₂ leB x x
      induction x with
      | nil => exact .nil
      | cons a t ih => exact .cons (fun h => h) ih
  | append_singleton gs g ih =>
    have old : eligible gs := fun p f tail eq => sp p f (tail++[g]) (by simp [eq,List.append_assoc])
    obtain ⟨zs,fit⟩ := ih (fun f hf => hg f (List.mem_append_left _ hf)) old
    have lg := hg g (by simp)
    have stepFit (w : Gate) (lgw : legal w) (safeW : w.op=.and → ¬leak zs w)
        (posW : ∀ e, value w (seq zs (positive e))=value g (seq gs (positive e)))
        (negW : ∀ x, adverse x → leB (value w (seq zs x)) (value g (seq gs x))) :
        Fit (gs++[g]) (zs++[w]) := by
      refine ⟨by simp [fit.len],?_,sound_snoc fit.clean safeW,?_,?_⟩
      · intro f hf
        rcases List.mem_append.mp hf with h|h
        · exact fit.legalZ f h
        · simpa only [List.mem_singleton.mp h] using lgw
      · intro e
        rw [seq_snoc,seq_snoc,posW,fit.pos]
      · intro x hx
        rw [seq_snoc,seq_snoc]
        exact rel_snoc (fit.neg x hx) (negW x hx)
    by_cases bad : g.op=.and ∧ leak gs g
    · rcases sp gs g [] rfl bad.1 bad.2 with uniq | alt
      · have name : ∃ o : Option Flag, ∀ e, value g (seq gs (positive e))=decide (o=some e) := by
          by_cases has : ∃ e, value g (seq gs (positive e))=true
          · obtain ⟨f,hf⟩ := has
            refine ⟨some f,?_⟩
            intro e
            by_cases eq : e=f
            · subst e; simp [hf]
            · have no := Bool.eq_false_iff.mpr (fun h => eq (uniq e f h hf))
              simp [no,Ne.symm eq]
          · refine ⟨none,?_⟩
            intro e; simpa using Bool.eq_false_iff.mpr (fun h => has ⟨e,h⟩)
        obtain ⟨o,on⟩ := name
        have base (x : List Bool) (hl : x.length=26) :
            value (clipped o) (seq zs x)=value (clipped o) x := by
          obtain ⟨t,ht,_⟩ := wiresFrom_ext zs x
          change value (clipped o) (wiresFrom zs x)=_
          rw [ht,clip_prefix o x t hl]
        refine ⟨_,stepFit (clipped o) (clip_legal o) ?_ ?_ ?_⟩
        · rintro _ ⟨u,v,non,h⟩
          have nx : adverse (testPair u v) := Or.inr ⟨u,v,non,rfl⟩
          rw [base _ (adv_len nx),clip_adverse _ nx] at h
          contradiction
        · intro e
          rw [base _ (by simp [positive,incidenceInput]),clip_positive,on]
        · intro x hx h
          rw [base _ (adv_len hx),clip_adverse _ hx] at h
          contradiction
      · obtain ⟨ins,len,good,down⟩ := alt
        let z : Gate := ⟨.or,ins⟩
        have legalOr : legal z := ⟨Or.inr rfl,len⟩
        refine ⟨_,stepFit z legalOr (by intro impossible; cases impossible) ?_ ?_⟩
        · intro e; rw [fit.pos]; exact good e
        · intro x hx hit; exact down x hx (legal_mono legalOr (fit.neg x hx) hit)
    · refine ⟨_,stepFit g lg ?_ (fun e => congrArg (value g) (fit.pos e)) (fun x hx => legal_mono lg (fit.neg x hx))⟩
      rintro op ⟨u,v,non,hit⟩
      exact bad ⟨op,u,v,non,legal_mono lg (fit.neg _ (Or.inr ⟨u,v,non,rfl⟩)) hit⟩

theorem sparsePaid (C D : Circuit) (same : C.gates=D.gates) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (pC : RightOnIncidentPairs singerLines3 C) (pD : RightOnIncidentPairs singerLines3 D)
    (dis : Disjoint (hitsQ C) (hitsQ D)) (sp : eligible C.gates) : 63≤C.gates.length := by
  have ao : ∀ g∈C.gates, legal g := fun g hg =>
    ⟨by rcases (hm g hg).1 with a|o; exact Or.inl a; exact Or.inr o,(hm g hg).2⟩
  obtain ⟨zs,fit⟩ := repairPair C.gates ao sp
  let A : Circuit := ⟨zs,C.output⟩
  let B : Circuit := ⟨zs,D.output⟩
  have pos (o : Nat) (e : Flag) : (Circuit.mk zs o).eval (positive e)=(Circuit.mk C.gates o).eval (positive e) :=
    congrArg (fun v : List Bool => v.getD o false) (fit.pos e)
  have neg (o : Nat) (q : Row) : leB ((Circuit.mk zs o).eval (negative q)) ((Circuit.mk C.gates o).eval (negative q)) :=
    rel_read (fit.neg _ (Or.inl ⟨q,rfl⟩)) false (fun h => h) o
  have pa : RightOnIncidentPairs singerLines3 A := fun l p h =>
    (pos C.output ⟨(p,l),h⟩).trans (pC l p h)
  have pb : RightOnIncidentPairs singerLines3 B := by
    intro l p h
    have eq := pos D.output ⟨(p,l),h⟩
    rw [same] at eq
    exact eq.trans (pD l p h)
  have sep : Disjoint (hitsQ A) (hitsQ B) := by
    apply Finset.disjoint_left.mpr
    intro q ap bp
    obtain ⟨hq,ac⟩ := Finset.mem_filter.mp ap
    have quad : IsQuadrangle singerLines3 q :=
      ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1).2,(Finset.mem_filter.mp hq).2⟩
    have h1 := neg C.output ⟨q,quad⟩ ac
    have h2 := neg D.output ⟨q,quad⟩ (Finset.mem_filter.mp bp).2
    rw [same] at h2
    exact Finset.disjoint_left.mp dis (Finset.mem_filter.mpr ⟨hq,h1⟩) (Finset.mem_filter.mpr ⟨hq,h2⟩)
  have low := paidClean A B rfl fit.legalZ pa pb sep fit.clean
  exact le_trans low (le_of_eq fit.len)

theorem forcedDirty (C D : Circuit) (same : C.gates=D.gates) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (pC : RightOnIncidentPairs singerLines3 C) (pD : RightOnIncidentPairs singerLines3 D)
    (dis : Disjoint (hitsQ C) (hitsQ D)) (small : C.gates.length<63) :
    ∃ pre g tail, C.gates=pre++g::tail ∧ g.op=.and ∧ leak pre g ∧ ¬substituteOr pre g ∧
      ∃ e f : Flag, e≠f ∧ value g (seq pre (positive e))=true ∧ value g (seq pre (positive f))=true := by
  classical
  by_contra no
  have sp : eligible C.gates := by
    intro pre g tail h op dirty
    by_cases alt : substituteOr pre g
    · exact Or.inr alt
    · left
      intro e f he hf
      by_contra distinct
      exact no ⟨pre,g,tail,h,op,dirty,alt,e,f,distinct,he,hf⟩
  exact (Nat.not_le_of_gt small) (sparsePaid C D same hm pC pD dis sp)

end PEqualNP.Outside.L_meta_17661.Patch
