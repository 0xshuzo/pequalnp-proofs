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
end P18488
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
