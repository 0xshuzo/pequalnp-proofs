import PEqualNP.Defs
import Mathlib
namespace Plane18488Ordered
open PEqualNP.CircuitLowerBounds

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (wf gs x).getD o false := rfl

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

theorem wf_keep (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) i (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wf_prefix (pre post : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length + pre.length) :
    (wf (pre ++ post) w).getD i false = (wf pre w).getD i false := by
  have : wf (pre ++ post) w = wf post (wf pre w) := by simp [wf, List.foldl_append]
  rw [this]
  exact wf_keep post _ i (by rw [wf_len]; exact hi)

theorem getD_snoc_lt (L : List Bool) (a : Bool) (w : ℕ) (h : w < L.length) :
    (L ++ [a]).getD w false = L.getD w false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (L : List Bool) (a : Bool) : (L ++ [a]).getD L.length false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_snoc_gt (L : List Bool) (a : Bool) (w : ℕ) (h : L.length < w) :
    (L ++ [a]).getD w false = false := by
  rw [List.getD_eq_default]; simp; omega

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List ℕ)
    (U V : List Bool) (h : ∀ i, U.getD i false = true → V.getD i false = true) :
    op.eval (ins.map fun i => U.getD i false) = true →
    op.eval (ins.map fun i => V.getD i false) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id]
    exact fun hall i hi => h i (hall i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id]
    exact fun ⟨i, hi, hv⟩ => ⟨i, hi, h i hv⟩

theorem ofFn_mono (n : ℕ) (x y : Fin n → Bool) (hxy : ∀ v : Fin n, x v = true → y v = true)
    (w : ℕ) : (List.ofFn x).getD w false = true → (List.ofFn y).getD w false = true := by
  by_cases hw : w < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some]
    exact hxy ⟨w, hw⟩
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp


theorem mono2 (gs : List Gate)
    (hleg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ U V : List Bool, U.length = V.length →
      (∀ i, U.getD i false = true → V.getD i false = true) →
      ∀ i, (wf gs U).getD i false = true → (wf gs V).getD i false = true := by
  induction gs with
  | nil => intro U V _ h i; exact h i
  | cons g gs ih =>
    intro U V hlen h i
    have hg := (hleg g (by simp)).1
    have := ih (fun g' hg' => hleg g' (by simp [hg']))
      (U ++ [g.op.eval (g.inputs.map fun i => U.getD i false)])
      (V ++ [g.op.eval (g.inputs.map fun i => V.getD i false)]) (by simp [hlen]) (by
        intro t
        rcases Nat.lt_trichotomy t U.length with ht | ht | ht
        · rw [getD_snoc_lt _ _ _ ht, getD_snoc_lt _ _ _ (by omega)]; exact h t
        · subst ht
          rw [getD_snoc_eq]
          have e2 := getD_snoc_eq V (g.op.eval (g.inputs.map fun i => V.getD i false))
          rw [← hlen] at e2
          rw [e2]
          exact eval_mono g.op hg g.inputs U V h
        · rw [getD_snoc_gt _ _ _ ht]; intro hf; exact absurd hf (by simp)) i
    simpa [wf] using this

theorem cmono (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) (n : ℕ)
    (x y : Fin n → Bool) (hxy : x ≤ y) :
    C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true := by
  intro h
  have h' : (wf C.gates (List.ofFn x)).getD C.output false = true := h
  exact mono2 C.gates (fun g hg => ⟨by
      rcases (hC g hg).1 with h | h
      · exact Or.inl h
      · exact Or.inr h, (hC g hg).2⟩) (List.ofFn x) (List.ofFn y) (by simp)
    (fun i => ofFn_mono n x y (fun v hv => by
      have := hxy v
      rw [Bool.le_iff_imp] at this
      exact this hv) i) C.output h'

theorem ordered (n : ℕ) (D : Circuit) (h : PEqualNP.TopForm.IsAO2 n D) (w : ℕ) :
    Monotone (fun x : Fin n → Bool => (D.wires (List.ofFn x)).getD w false) := by
  let C : Circuit := ⟨D.gates,w⟩
  have hm : PEqualNP.MetaComplexity.Monotone2 C := by
    intro g hg
    exact ⟨h.1 g hg,by have eq := h.2.2 g hg; omega⟩
  intro x y hxy
  apply Bool.le_iff_imp.mpr
  exact cmono C hm n x y hxy

end Plane18488Ordered

namespace P18488.Count
open PEqualNP.CircuitLowerBounds

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (wf gs x).getD o false := rfl

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

theorem wf_keep (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) i (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wf_prefix (pre post : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length + pre.length) :
    (wf (pre ++ post) w).getD i false = (wf pre w).getD i false := by
  have : wf (pre ++ post) w = wf post (wf pre w) := by simp [wf, List.foldl_append]
  rw [this]
  exact wf_keep post _ i (by rw [wf_len]; exact hi)

theorem getD_snoc_lt (L : List Bool) (a : Bool) (w : ℕ) (h : w < L.length) :
    (L ++ [a]).getD w false = L.getD w false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (L : List Bool) (a : Bool) : (L ++ [a]).getD L.length false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_snoc_gt (L : List Bool) (a : Bool) (w : ℕ) (h : L.length < w) :
    (L ++ [a]).getD w false = false := by
  rw [List.getD_eq_default]; simp; omega


theorem wire_take (gates : List Gate) (X : List Bool) (k i : ℕ) (hi : i < X.length + k)
    (hk : k ≤ gates.length) :
    (wf gates X).getD i false = (wf (gates.take k) X).getD i false := by
  conv_lhs => rw [← List.take_append_drop k gates]
  exact wf_prefix _ _ _ _ (by rw [List.length_take, Nat.min_eq_left hk]; exact hi)

theorem gate_val (gates : List Gate) (X : List Bool) (k : ℕ) (hk : k < gates.length) :
    (wf gates X).getD (X.length + k) false
      = gates[k].op.eval (gates[k].inputs.map fun i => (wf (gates.take k) X).getD i false) := by
  rw [wire_take gates X (k + 1) _ (by omega) hk, List.take_succ_eq_append_getElem hk, wf_snoc]
  have := getD_snoc_eq (wf (gates.take k) X)
    (gates[k].op.eval (gates[k].inputs.map fun i => (wf (gates.take k) X).getD i false))
  rw [wf_len, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)] at this
  exact this

/-- The value of wire `w` on input `x`. -/
def val (gates : List Gate) {n : ℕ} (w : ℕ) (x : Fin n → Bool) : Bool :=
  (wf gates (List.ofFn x)).getD w false

theorem iv_eq (gates : List Gate) {n : ℕ} (x : Fin n → Bool) (k : ℕ) (hk : k ≤ gates.length)
    (i : ℕ) : (wf (gates.take k) (List.ofFn x)).getD i false = true ↔
      i < n + k ∧ val gates i x = true := by
  by_cases hi : i < n + k
  · rw [val, wire_take gates (List.ofFn x) k i (by simpa using hi) hk]
    simp [hi]
  · rw [List.getD_eq_default _ _ (by rw [wf_len, List.length_take, Nat.min_eq_left hk]; simp; omega)]
    simp [hi]

theorem val_and (gates : List Gate) {n : ℕ} (x : Fin n → Bool) (k : ℕ) (hk : k < gates.length)
    (hop : gates[k].op = GateOp.and) :
    val gates (n + k) x = true ↔ ∀ i ∈ gates[k].inputs, i < n + k ∧ val gates i x = true := by
  have := gate_val gates (List.ofFn x) k hk
  rw [List.length_ofFn] at this
  rw [val, this, hop]
  simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id]
  constructor
  · intro h i hi; exact (iv_eq gates x k (Nat.le_of_lt hk) i).1 (h i hi)
  · intro h i hi; exact (iv_eq gates x k (Nat.le_of_lt hk) i).2 (h i hi)

theorem val_or (gates : List Gate) {n : ℕ} (x : Fin n → Bool) (k : ℕ) (hk : k < gates.length)
    (hop : gates[k].op = GateOp.or) :
    val gates (n + k) x = true ↔ ∃ i ∈ gates[k].inputs, i < n + k ∧ val gates i x = true := by
  have := gate_val gates (List.ofFn x) k hk
  rw [List.length_ofFn] at this
  rw [val, this, hop]
  simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id]
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨i, hi, (iv_eq gates x k (Nat.le_of_lt hk) i).1 h⟩
  · rintro ⟨i, hi, h⟩; exact ⟨i, hi, (iv_eq gates x k (Nat.le_of_lt hk) i).2 h⟩

theorem val_input (gates : List Gate) {n : ℕ} (x : Fin n → Bool) (w : ℕ) (hw : w < n) :
    val gates w x = x ⟨w, hw⟩ := by
  rw [val, wf_keep gates _ w (by simpa using hw)]
  simp [List.getD_eq_getElem?_getD, hw]

theorem two_list (l : List ℕ) (hl : l.length ≤ 2) (a b : ℕ) (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) : l = [a, b] ∨ l = [b, a] := by
  match l, hl with
  | [], _ => simp at ha
  | [u], _ =>
    simp only [List.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  | [u, v], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hab

end P18488.Count
namespace P18488
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev V := Fin 21
abbrev W := Fin 42
def inc (p l : V) := (l.val+21-p.val)%21 ∈ ([0,5,7,17,20]:List Nat)
instance (p l : V) : Decidable (inc p l) := by unfold inc;infer_instance
def fire (x : W→Bool) := ∃p:V,∃l:V,inc p l ∧ x (Fin.castAdd 21 p)=true ∧ x (Fin.natAdd 21 l)=true
instance (x : W→Bool) : Decidable (fire x) := by unfold fire;infer_instance
def spec (C : Circuit) := ∀ x : W→Bool,C.eval (List.ofFn x)=true ↔ fire x
theorem specAll {C : Circuit} (h : spec C) (x : W→Bool) : C.eval (List.ofFn x)=true ↔ fire x := h x

attribute [local instance] PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
def countedOR (C : Circuit) : Finset Nat :=
  (Finset.range C.gates.length).filter fun i => (C.gates[i]?).any (fun g => decide (g.op=.or))
theorem ncardOR (D : Circuit) :
    {i : ℕ | ∃ g : Gate, D.gates[i]?=some g ∧ g.op=.or}.ncard = (countedOR D).card := by
  have e : {i : ℕ | ∃ g : Gate, D.gates[i]?=some g ∧ g.op=.or} = ↑(countedOR D) := by
    ext i
    by_cases h : i<D.gates.length
    · simp [countedOR,h,List.getElem?_eq_getElem h]
    · simp [countedOR,h,List.getElem?_eq_none (Nat.le_of_not_gt h)]
  rw [e,Set.ncard_coe_finset]

def allOR (C : Circuit) := (Finset.univ : Finset (Fin C.gates.length)).filter (fun g => (C.gates.get g).op=.or)
theorem allOR_card (C : Circuit) : (allOR C).card=(countedOR C).card := by
  have e : (allOR C).image Fin.val=countedOR C := by
    ext i
    simp only [Finset.mem_image,allOR,countedOR,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_range]
    constructor
    · rintro ⟨g,op,rfl⟩
      exact ⟨g.isLt,by simpa [List.getElem?_eq_getElem g.isLt] using op⟩
    · rintro ⟨hi,op⟩
      exact ⟨⟨i,hi⟩,by simpa [List.getElem?_eq_getElem hi] using op,rfl⟩
  rw [←e, Finset.card_image_of_injective _ Fin.val_injective]


open P18488.Count
def gateOr (C : Circuit) (i : Fin C.gates.length) (x : W→Bool) :=
  ∀ a∈(C.gates.get i).inputs, a<42+i.val ∧ val C.gates a x=true
def risen (C : Circuit) (x y : W→Bool) (i : Fin C.gates.length) : Prop :=
  (C.gates.get i).op=.or ∧ ¬gateOr C i x ∧ gateOr C i y
lemma valMono {C : Circuit} (hm : Monotone2 C) (w : Nat) {x y : W→Bool} (le : x≤y) :
    val C.gates w x=true → val C.gates w y=true :=
  Plane18488Ordered.cmono (⟨C.gates,w⟩ : Circuit) (by intro g h;exact hm g h) 42 x y le
lemma riseMono {C : Circuit} (hm : Monotone2 C) {x y : W→Bool} (le : x≤y) (i : Fin C.gates.length) :
    gateOr C i x → gateOr C i y := by
  intro h a ha; exact ⟨(h a ha).1,valMono hm a le (h a ha).2⟩
lemma fresh {C : Circuit} (hm : Monotone2 C) (X B M U : W→Bool)
    (xU : X≤U) (bU : B≤U) (meet : ∀p:W,X p=true → B p=true → M p=true) :
    ∀ w, val C.gates w X=true → val C.gates w B=true → val C.gates w M=false →
    ∃ i : Fin C.gates.length, risen C B U i := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro x b m
    by_cases input : w<42
    · rw [val_input C.gates X w input] at x
      rw [val_input C.gates B w input] at b
      rw [val_input C.gates M w input] at m
      exact (Bool.false_ne_true (m.symm.trans (meet _ x b))).elim
    by_cases bounded : w<42+C.gates.length
    · let k := w-42
      have eq : w=42+k := by dsimp [k];omega
      have hk : k<C.gates.length := by omega
      have leg := hm C.gates[k] (List.getElem_mem hk)
      rcases (show C.gates[k].op=.and ∨ C.gates[k].op=.or by simpa using leg.1) with op|op
      · rw [eq,val_and C.gates _ k hk op] at x b
        have no : ¬∀ i∈C.gates[k].inputs,i<42+k ∧ val C.gates i M=true := by
          intro h; exact Bool.false_ne_true (m.symm.trans (by rw [eq]; exact (val_and C.gates _ k hk op).mpr h))
        push_neg at no
        obtain ⟨a,ha,bad⟩ := no
        obtain ⟨lt,xa⟩ := x a ha
        exact ih a (by omega) xa (b a ha).2 (by simpa using bad lt)
      · rw [eq,val_or C.gates _ k hk op] at x b
        obtain ⟨a,ha,la,xa⟩ := x
        obtain ⟨c,hc,lc,bc⟩ := b
        have off (t) (hmemb:t∈C.gates[k].inputs) (lt:t<42+k) : val C.gates t M=false := by
          apply Bool.eq_false_iff.mpr; intro oo
          exact Bool.false_ne_true (m.symm.trans (by rw [eq]; exact (val_or C.gates _ k hk op).mpr ⟨t,hmemb,lt,oo⟩))
        by_cases ab : val C.gates a B=true
        · exact ih a (by omega) xa ab (off a ha la)
        have ne : a≠c := by intro ac;subst c;exact ab bc
        have inputs : C.gates[k].inputs=[a,c] ∨ C.gates[k].inputs=[c,a] :=
          two_list _ leg.2 a c ha hc ne
        refine ⟨⟨k,hk⟩,op,fun z => ab (z a ha).2,?_⟩
        intro i hi
        change i∈C.gates[k].inputs at hi
        rcases inputs with s|s <;> rw [s] at hi <;>
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
        · rcases hi with rfl|rfl
          · exact ⟨la,valMono hm _ xU xa⟩
          · exact ⟨lc,valMono hm _ bU bc⟩
        · rcases hi with rfl|rfl
          · exact ⟨lc,valMono hm _ bU bc⟩
          · exact ⟨la,valMono hm _ xU xa⟩
    · have zero : val C.gates w X=false := by
        unfold val;rw [List.getD_eq_default _ _ (by rw [wf_len,List.length_ofFn];omega)]
      exact (Bool.false_ne_true (zero.symm.trans x)).elim

def rotate (v i : W) : W :=
  let j := i.val%21
  let t := if v.val<21 then ((j+41-v.val%21)%21) else ((41+v.val%21-j)%21)
  Fin.ofNat 42 ((if (v.val<21 ∧ 21≤i.val) ∨ (21≤v.val ∧ i.val<21) then 21 else 0) + t)
theorem ontoRotate : ∀ v a : W,∃ i,rotate v i=a := by decide +kernel
theorem anchorRotate : ∀ v i : W, rotate v i=20 ↔ i=v := by decide +kernel
def wedge (a b : W) : Prop :=
  (a.val<21 ∧ 21≤b.val ∧ (b.val+21-a.val)%21∈([0,5,7,17,20]:List Nat)) ∨
  (b.val<21 ∧ 21≤a.val ∧ (a.val+21-b.val)%21∈([0,5,7,17,20]:List Nat))
instance (a b : W) : Decidable (wedge a b) := by unfold wedge;infer_instance
set_option maxHeartbeats 0 in
theorem edgeRotate : ∀ v a b : W, wedge (rotate v a) (rotate v b) ↔ wedge a b := by decide +kernel
set_option maxHeartbeats 0 in
theorem edgeCoords : ∀ a b : W, wedge a b ↔
  (∃ p l : V,inc p l ∧ a=Fin.castAdd 21 p ∧ b=Fin.natAdd 21 l) ∨
  (∃ p l : V,inc p l ∧ b=Fin.castAdd 21 p ∧ a=Fin.natAdd 21 l) := by
  unfold wedge inc
  decide +kernel
theorem edgeFire (x : W→Bool) : fire x ↔ ∃ a b, wedge a b ∧ x a=true ∧ x b=true := by
  constructor
  · rintro ⟨p,l,h,a,b⟩
    exact ⟨_,_,(edgeCoords _ _).mpr (Or.inl ⟨p,l,h,rfl,rfl⟩),a,b⟩
  · rintro ⟨a,b,h,x0,x1⟩
    rcases (edgeCoords _ _).mp h with ⟨p,l,t,rfl,rfl⟩ | ⟨p,l,t,rfl,rfl⟩
    · exact ⟨p,l,t,x0,x1⟩
    · exact ⟨p,l,t,x1,x0⟩
theorem fireRotate (v : W) (x : W→Bool) : fire (fun i => x (rotate v i)) ↔ fire x := by
  rw [edgeFire,edgeFire]
  constructor
  · rintro ⟨a,b,h,x0,x1⟩
    exact ⟨_,_,(edgeRotate v a b).mpr h,x0,x1⟩
  · rintro ⟨a,b,h,x0,x1⟩
    obtain ⟨u,rfl⟩ := ontoRotate v a
    obtain ⟨w,rfl⟩ := ontoRotate v b
    exact ⟨u,w,(edgeRotate v u w).mp h,x0,x1⟩
end P18488
