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
lemma signedFresh {C : Circuit} (hm : Monotone2 C) (X B M U : W→Bool)
    (xU : X≤U) (bU : B≤U) (meet : ∀p:W,X p=true → B p=true → M p=true) :
    ∀ w, val C.gates w X=true → val C.gates w B=true → val C.gates w M=false →
    ∃ i : Fin C.gates.length, risen C B U i ∧ val C.gates (42+i.val) X=true ∧ val C.gates (42+i.val) M=false := by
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
      · have origX : val C.gates (42+k) X=true := by simpa only [eq] using x
        have origM : val C.gates (42+k) M=false := by simpa only [eq] using m
        rw [eq,val_or C.gates _ k hk op] at x b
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
        refine ⟨⟨k,hk⟩,⟨op,fun z => ab (z a ha).2,?_⟩,origX,origM⟩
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


noncomputable def riseSet (C : Circuit) (B U : W→Bool) : Finset (Fin C.gates.length) := by
  classical
  exact Finset.univ.filter (risen C B U)
theorem twoRises {C : Circuit} (hm : Monotone2 C) (hs : spec C) (X B M U : W→Bool)
    (xU : X≤U) (bU : B≤U) (meet : ∀p:W,X p=true → B p=true → M p=true)
    (yesX : fire X) (yesB : fire B) (noM : ¬fire M) (j : Fin C.gates.length)
    (first : risen C B U j) (same : val C.gates (42+j.val) X=val C.gates (42+j.val) M) :
    2 ≤ (riseSet C B U).card := by
  classical
  obtain ⟨k,r,hx,hm'⟩ := signedFresh hm X B M U xU bU meet C.output
    ((hs X).mpr yesX) ((hs B).mpr yesB) (Bool.eq_false_iff.mpr (fun h => noM ((hs M).mp h)))
  have ne : j ≠ k := by
    rintro rfl
    rw [hx,hm'] at same
    contradiction
  exact Finset.one_lt_card.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,first⟩,
    k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩,ne⟩
end P18488
namespace Boundary18488
abbrev W := Fin 42
def inc (p l : W) := p.val<21 ∧ 21≤l.val ∧ (l.val+21-p.val)%21 ∈ ([0,5,7,17,20]:List ℕ)
def edge (a b : W) := inc a b ∨ inc b a
instance (a b : W) : Decidable (edge a b) := by unfold edge inc; infer_instance
def fire (S : Finset W) := ∃ a∈S,∃ b∈S,edge a b
def trig (A B S : Finset W) := A⊆S ∨ B⊆S
theorem swap (a b : W) : edge a b ↔ edge b a := or_comm
theorem irr : ∀ a, ¬edge a a := by decide +kernel
set_option maxHeartbeats 0 in
theorem degrees : ∀ a : W,∃ b c : W,b≠c ∧ edge a b ∧ edge a c := by decide +kernel
set_option maxHeartbeats 0 in
theorem separate : ∀ a b : W, a≠b → ∃ c : W, edge a c ∧ ¬edge b c := by decide +kernel
lemma noSingle (a : W) : ¬fire {a} := by
  rintro ⟨b,hb,c,hc,e⟩
  have ba := Finset.mem_singleton.mp hb
  have ca := Finset.mem_singleton.mp hc
  exact irr a (by simpa only [ba,ca] using e)
lemma two (a b : W) (e : edge a b) : fire (insert a {b}) :=
  ⟨a,Finset.mem_insert_self ..,b,Finset.mem_insert_of_mem (Finset.mem_singleton_self b),e⟩
lemma noTwo (a b : W) (e : ¬edge a b) : ¬fire (insert a {b}) := by
  rintro ⟨x,hx,y,hy,h⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact irr _ h
  · exact e h
  · exact e ((swap _ _).mp h)
  · exact irr _ h
lemma monoFire {S T : Finset W} (le : S⊆T) : fire S → fire T :=
  fun ⟨a,ha,b,hb,e⟩ => ⟨a,le ha,b,le hb,e⟩
lemma monoTrig {A B S T : Finset W} (le : S⊆T) : trig A B S → trig A B T :=
  fun h => h.elim (fun q => Or.inl (q.trans le)) (fun q => Or.inr (q.trans le))

theorem arm {A B : Finset W} {a : W} (ha : a∈A) (na : a∉B)
    (change : ∀ S : Finset W, ¬fire S → fire (insert a S) →
      ¬trig A B S ∧ trig A B (insert a S)) : A={a} := by
  obtain ⟨b,c,ne,eb,ec⟩ := degrees a
  have fit (w : W) (e : edge a w) : A⊆insert a {w} := by
    obtain ⟨old,new⟩ := change {w} (noSingle w) (two a w e)
    rcases new with h|h
    · exact h
    · apply False.elim
      apply old
      right
      intro y hy
      rcases Finset.mem_insert.mp (h hy) with eq|mem
      · exact (na (eq ▸ hy)).elim
      · exact mem
  apply Finset.Subset.antisymm
  · intro t ht
    obtain h|h := Finset.mem_insert.mp (fit b eb ht)
    · exact Finset.mem_singleton.mpr h
    obtain z|z := Finset.mem_insert.mp (fit c ec ht)
    · exact Finset.mem_singleton.mpr z
    exact (ne ((Finset.mem_singleton.mp h).symm.trans (Finset.mem_singleton.mp z))).elim
  · simpa using ha

theorem gap {A B : Finset W} (ab : ¬A⊆B) (ba : ¬B⊆A) :
    ∃ v∈A∪B, ∃ S : Finset W, ¬fire S ∧ fire (insert v S) ∧
      (trig A B (insert v S) ↔ trig A B S) := by
  classical
  by_contra bad
  have ch (v) (hv : v∈A∪B) (S : Finset W) (old : ¬fire S) (new : fire (insert v S)) :
      ¬trig A B S ∧ trig A B (insert v S) := by
    have nne : ¬(trig A B (insert v S) ↔ trig A B S) :=
      fun same => bad ⟨v,hv,S,old,new,same⟩
    have forward := monoTrig (A:=A) (B:=B) (Finset.subset_insert v S)
    constructor
    · intro y
      exact nne ⟨fun _ => y,forward⟩
    · by_contra n
      exact nne ⟨fun z => (n z).elim,forward⟩
  obtain ⟨a,aa,an⟩ := Finset.not_subset.mp ab
  obtain ⟨b,bb,bn⟩ := Finset.not_subset.mp ba
  have eqA : A={a} := arm aa an (ch a (Finset.mem_union_left _ aa))
  have eqB : B={b} := by
    apply arm bb bn
    intro S old new
    simpa only [trig,or_comm] using ch b (Finset.mem_union_right _ bb) S old new
  have ne : a≠b := fun h => an (h ▸ bb)
  obtain ⟨c,ac,bc⟩ := separate a b ne
  let T : Finset W := insert b {c}
  have no : ¬fire T := noTwo b c bc
  have yes : fire (insert a T) := monoFire (by
    intro v hv
    rcases Finset.mem_insert.mp hv with hv|hv
    · exact Finset.mem_insert.mpr (Or.inl hv)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)) (two a c ac)
  have h := (ch a (Finset.mem_union_left _ aa) T no yes).1
  exact h (Or.inr (by rw [eqB]; simpa [T]))
end Boundary18488
namespace P18488
open Count PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def asgn (S : Finset W) (x : W) := decide (x∈S)
def word (C : Circuit) (w : ℕ) (S : Finset W) : Prop := val C.gates w (asgn S)=true
def Pure (C : Circuit) (w : ℕ) : Prop :=
  (∀ S, ¬word C w S) ∨ ∃ A : Finset W, ∀ S, word C w S ↔ A⊆S

theorem inputPure (C : Circuit) (w : ℕ) (h : w<42) : Pure C w := by
  right
  refine ⟨{(⟨w,h⟩ : W)},?_⟩
  intro S
  simp [word,asgn,val_input C.gates _ w h]
def live (i k : ℕ) := i < 42+k
def armOn (C : Circuit) (k i : ℕ) (S : Finset W) := live i k ∧ word C i S
def shape (F : Finset W → Prop) : Prop := (∀ S, ¬F S) ∨ ∃ A : Finset W, ∀ S,F S ↔ A⊆S
theorem armShape (C : Circuit) (k : ℕ) (early : ∀ i, i<42+k → Pure C i) (i : ℕ) :
    shape (armOn C k i) := by
  by_cases h : live i k
  · simpa only [shape,armOn,h,true_and,Pure] using early i h
  · left
    exact fun S v => h v.1

theorem sameShape {F G : Finset W → Prop} (eq : ∀S,F S ↔ G S) (h : shape G) : shape F := by
  rcases h with off | ⟨A,w⟩
  · exact Or.inl (fun S t => off S ((eq S).mp t))
  · exact Or.inr ⟨A,fun S => (eq S).trans (w S)⟩
theorem andShape {F G : Finset W → Prop} (h : shape F) (k : shape G) : shape (fun S => F S ∧ G S) := by
  rcases h with off | ⟨A,pa⟩
  · exact Or.inl (fun S z => off S z.1)
  rcases k with off | ⟨B,pb⟩
  · exact Or.inl (fun S z => off S z.2)
  refine Or.inr ⟨A∪B,?_⟩
  intro S
  simp only [pa S,pb S,Finset.union_subset_iff]
theorem andMany (C : Circuit) (k : ℕ) (early : ∀ i,i<42+k → Pure C i) (l : List Nat) :
    shape (fun S => ∀u∈l,armOn C k u S) := by
  induction l with
  | nil => exact Or.inr ⟨∅,by simp⟩
  | cons a l ih =>
    apply sameShape (G:=fun S => armOn C k a S ∧ ∀u∈l,armOn C k u S) (by simp)
    exact andShape (armShape C k early a) ih

structure FirstJoin (C : Circuit) where
  j : Fin C.gates.length
  u : ℕ
  v : ℕ
  op : (C.gates.get j).op=.or
  ins : (C.gates.get j).inputs=[u,v]
  A : Finset W
  B : Finset W
  leftArm : ∀ S, armOn C j.val u S ↔ A⊆S
  rightArm : ∀ S, armOn C j.val v S ↔ B⊆S
  ab : ¬ A⊆B
  ba : ¬ B⊆A
theorem extractJoin (C : Circuit) (hm : Monotone2 C) {w : ℕ} (imp : ¬Pure C w)
    (limit : w<42+C.gates.length) : Nonempty (FirstJoin C) := by
  classical
  let valid (i : Nat) := ¬Pure C i ∧ i<42+C.gates.length
  have has : ∃ i, valid i := ⟨w,imp,limit⟩
  let n := Nat.find has
  have mn : valid n := Nat.find_spec has
  have before (i) (lt : i<n) : Pure C i := by
    by_contra no
    exact (Nat.not_lt_of_ge (Nat.find_min' has ⟨no,by have := mn.2; omega⟩)) lt
  have cut : 42≤n := by
    by_contra! h
    exact mn.1 (inputPure C n h)
  let k := n-42
  have en : n=42+k := by dsimp [k];omega
  have hk : k<C.gates.length := by have := mn.2;omega
  have early (i : ℕ) (hi : i<42+k) : Pure C i := before i (by omega)
  have no : ¬shape (word C (42+k)) := by simpa only [←en,shape,Pure] using mn.1
  have leg := hm C.gates[k] (List.getElem_mem hk)
  rcases (show C.gates[k].op=.and ∨ C.gates[k].op=.or by simpa using leg.1) with ha | ho
  · exfalso
    apply no
    apply sameShape (G:=fun S => ∀ i∈C.gates[k].inputs,armOn C k i S)
    · exact fun S => val_and C.gates (asgn S) k hk ha
    · exact andMany C k early _
  · have operation (S) : word C (42+k) S ↔ ∃ i∈C.gates[k].inputs,armOn C k i S := val_or C.gates (asgn S) k hk ho
    have ln : C.gates[k].inputs.length≤2 := leg.2
    match e : C.gates[k].inputs with
    | [] =>
      exfalso
      apply no; left; intro S; simp [operation S,e]
    | [a] =>
      exfalso
      apply no
      exact sameShape (G:=armOn C k a) (by intro S; simp [operation S,e]) (armShape C k early a)
    | a::b::c::tl => simp only [e,List.length_cons] at ln;omega
    | [a,b] =>
      have fig (S) : word C (42+k) S ↔ armOn C k a S ∨ armOn C k b S := by
        rw [operation S,e]; simp
      rcases armShape C k early a with off | ⟨A,ea⟩
      · exfalso;apply no
        exact sameShape (G:=armOn C k b) (by intro S; simp [fig S,off S]) (armShape C k early b)
      rcases armShape C k early b with off | ⟨B,eb⟩
      · exfalso;apply no
        exact sameShape (G:=armOn C k a) (by intro S; simp [fig S,off S]) (Or.inr ⟨A,ea⟩)
      have form (S) : word C (42+k) S ↔ A⊆S ∨ B⊆S := by rw [fig,ea,eb]
      have strictA : ¬A⊆B := by
        intro ab;apply no;right
        exact ⟨A,fun S => (form S).trans ⟨fun h => h.elim id (fun bS => ab.trans bS),Or.inl⟩⟩
      have strictB : ¬B⊆A := by
        intro ba;apply no;right
        exact ⟨B,fun S => (form S).trans ⟨fun h => h.elim (fun aS => ba.trans aS) id,Or.inr⟩⟩
      exact ⟨⟨⟨k,hk⟩,a,b,ho,e,A,B,ea,eb,strictA,strictB⟩⟩
end P18488
namespace P18488
open Count PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxHeartbeats 0 in
theorem orientedAddress : ∀ a b : W, Boundary18488.inc a b ↔
    ∃ p l : V, inc p l ∧ a=Fin.castAdd 21 p ∧ b=Fin.natAdd 21 l := by
  unfold Boundary18488.inc inc
  decide +kernel
lemma planeSet (S : Finset W) : fire (asgn S) ↔ Boundary18488.fire S := by
  constructor
  · rintro ⟨p,l,h,ha,hb⟩
    exact ⟨Fin.castAdd 21 p,by simpa [asgn] using ha,Fin.natAdd 21 l,by simpa [asgn] using hb,
      Or.inl ((orientedAddress _ _).mpr ⟨p,l,h,rfl,rfl⟩)⟩
  · rintro ⟨a,ha,b,hb,h|h⟩
    · obtain ⟨p,l,h,rfl,rfl⟩ := (orientedAddress a b).mp h
      exact ⟨p,l,h,by simpa [asgn] using ha,by simpa [asgn] using hb⟩
    · obtain ⟨p,l,h,rfl,rfl⟩ := (orientedAddress b a).mp h
      exact ⟨p,l,h,by simpa [asgn] using hb,by simpa [asgn] using ha⟩
lemma outputWord (C : Circuit) (hs : spec C) (S : Finset W) :
    word C C.output S ↔ Boundary18488.fire S :=
  (hs _).trans (planeSet S)
lemma outputImpure (C : Circuit) (hs : spec C) : ¬Pure C C.output := by
  let L : Finset W := {0,21}
  let R : Finset W := {1,22}
  have posL : Boundary18488.fire L := ⟨0,by decide,21,by decide,by decide⟩
  have posR : Boundary18488.fire R := ⟨1,by decide,22,by decide,by decide⟩
  have onL := (outputWord C hs L).mpr posL
  have onR := (outputWord C hs R).mpr posR
  rintro (off|⟨A,pa⟩)
  · exact off L onL
  · have v : A⊆L∩R := Finset.subset_inter ((pa L).mp onL) ((pa R).mp onR)
    have dis : L∩R=∅ := by decide
    rw [dis] at v
    obtain ⟨a,ha,_⟩ := (outputWord C hs ∅).mp ((pa ∅).mpr v)
    exact Finset.notMem_empty a ha
lemma liveOutput {C : Circuit} (hs : spec C) : C.output<42+C.gates.length := by
  by_contra! hn
  have z := (hs (fun _ => true)).mpr (show fire (fun _ => true) from ⟨0,0,by decide,rfl,rfl⟩)
  change (Count.wf C.gates (List.ofFn (fun _ : W => true))).getD C.output false = true at z
  rw [List.getD_eq_default _ _ (by rw [Count.wf_len,List.length_ofFn]; exact hn)] at z
  contradiction
def without (v : W) : Finset W := Finset.univ.erase v
set_option maxHeartbeats 0 in
theorem staysPositive : ∀ v : W,fire (asgn (without v)) := by decide +kernel
theorem twoPaid (C : Circuit) (hm : Monotone2 C) (hs : spec C) :
    ∃ v : W,2 ≤ (riseSet C (asgn (without v)) (asgn Finset.univ)).card := by
  obtain ⟨j⟩ := extractJoin C hm (outputImpure C hs) (liveOutput hs)
  obtain ⟨v,hv,S,neg,pos,stuck⟩ := Boundary18488.gap j.ab j.ba
  have read (T : Finset W) : word C (42+j.j.val) T ↔ Boundary18488.trig j.A j.B T := by
    rw [word,val_or C.gates _ j.j.val j.j.isLt j.op]
    change (∃ i∈(C.gates.get j.j).inputs,armOn C j.j.val i T) ↔ _
    rw [j.ins]
    constructor
    · rintro ⟨i,hi,wi⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl
      · exact Or.inl ((j.leftArm T).mp wi)
      · exact Or.inr ((j.rightArm T).mp wi)
    · rintro (h|h)
      · exact ⟨j.u,by simp,(j.leftArm T).mpr h⟩
      · exact ⟨j.v,by simp,(j.rightArm T).mpr h⟩
  have equal : val C.gates (42+j.j.val) (asgn (insert v S)) = val C.gates (42+j.j.val) (asgn S) :=
    Bool.eq_iff_iff.mpr ((read _).trans (stuck.trans (read _).symm))
  have first : risen C (asgn (without v)) (asgn Finset.univ) j.j := by
    refine ⟨j.op,?_,?_⟩
    · intro h
      rcases Finset.mem_union.mp hv with hx|hx
      · have m : j.u ∈ (C.gates.get j.j).inputs := by simp [j.ins]
        have bad := (j.leftArm (without v)).mp (h _ m) hx
        simpa [without] using bad
      · have m : j.v ∈ (C.gates.get j.j).inputs := by simp [j.ins]
        have bad := (j.rightArm (without v)).mp (h _ m) hx
        simpa [without] using bad
    · intro i hi
      rw [j.ins] at hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with eq|eq
      · subst i; exact (j.leftArm _).mpr (Finset.subset_univ _)
      · subst i; exact (j.rightArm _).mpr (Finset.subset_univ _)
  refine ⟨v,twoRises hm hs (asgn (insert v S)) (asgn (without v)) (asgn S) (asgn Finset.univ) ?_ ?_ ?_ ((planeSet _).mpr pos) (staysPositive v)
    (fun h => neg ((planeSet _).mp h)) j.j first equal⟩
  · intro i; simp [asgn]
  · intro i; simp [asgn]
  · intro i hi hv'
    simp only [asgn,decide_eq_true_eq,Finset.mem_insert] at hi ⊢
    have ne : i ≠ v := (Finset.mem_erase.mp (show i ∈ without v by simpa [asgn] using hv')).1
    exact hi.resolve_left ne
end P18488
