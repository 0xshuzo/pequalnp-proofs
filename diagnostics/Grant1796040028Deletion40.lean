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

abbrev Step := Fin 35
def rawOldMasks : List Nat := [274726919, 341835783, 275219742727, 2474242998279, 2474377216007, 2474914086919, 3024669900807, 3024678289415, 3025752031239, 4125263659015, 4125263659023, 4125280436239, 4127427919887, 4127427919903, 4127461474335, 4131756441631, 4131756441663, 4140346376255, 4140346376319, 4157526245503, 4157526245631, 4191885983999, 4191885984255, 4260605460991, 4260605461503, 4398044414975, 4398044415999, 4398044418047, 4398044422143, 4398044430335, 4398044446719, 4398044479487, 4398044545023, 4398044676095, 4398044938239]
def rawNewMasks : List Nat := [341835783, 275219742727, 2474242998279, 2474377216007, 2474914086919, 3024669900807, 3024678289415, 3025752031239, 4125263659015, 4125263659023, 4125280436239, 4127427919887, 4127427919903, 4127461474335, 4131756441631, 4131756441663, 4140346376255, 4140346376319, 4157526245503, 4157526245631, 4191885983999, 4191885984255, 4260605460991, 4260605461503, 4398044414975, 4398044415999, 4398044418047, 4398044422143, 4398044430335, 4398044446719, 4398044479487, 4398044545023, 4398044676095, 4398044938239, 4398045462527]
def rawFlags : List Nat := [67108865, 274877906945, 2199023255553, 134217730, 536870914, 549755813890, 8388612, 1073741828, 1099511627780, 8388616, 16777224, 2147483656, 2097168, 33554448, 4294967312, 4194336, 8589934624, 8388672, 17179869248, 16777344, 34359738496, 33554688, 68719476992, 67109376, 137438953984, 134218752, 268437504, 536875008, 1073750016, 2113536, 4227072, 2162688, 4325376, 8650752, 17301504]
def rawCoreMask : Nat := 274726919
def rawBits (m:Nat) (i:W) := m.testBit i.val
def rawOld (j:Step) := rawBits (rawOldMasks.getD j.val 0)
def rawNew (j:Step) := rawBits (rawNewMasks.getD j.val 0)
def rawEdge (j:Step) := rawBits (rawFlags.getD j.val 0)
def rawMeetRow (j:Step) (p:W) := rawEdge j p && rawOld j p
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rawWitnessRows :
    (∀j:Step,fire (rawOld j) ∧ fire (rawEdge j) ∧ ¬fire (rawMeetRow j) ∧
       (∀v:W,rawEdge j v≤rawNew j v) ∧ (∀v:W,rawOld j v≤rawNew j v)) ∧
    (∀ i j:Step, i<j → ∀v:W,rawNew i v≤rawOld j v) := by decide +kernel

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
class Angle where
  v : W
variable [r : Angle]
def excl (v i : W) : Bool := decide (i ≠ v)
noncomputable def below (C : Circuit) (v : W) : Finset (Fin C.gates.length) := by
  classical
  exact (allOR C).filter (fun k => gateOr C k (excl v))
def bits (m : Nat) (i : W) := rawBits m (rotate r.v i)
def old (j : Step) := bits (rawOldMasks.getD j.val 0)
def new (j : Step) := bits (rawNewMasks.getD j.val 0)
def edge (j : Step) := bits (rawFlags.getD j.val 0)
def meetRow (j : Step) (i : W) := edge j i && old j i
abbrev coreMask := rawCoreMask
theorem witnessRows :
    (∀j:Step,fire (old j) ∧ fire (edge j) ∧ ¬fire (meetRow j) ∧
       (∀v:W,edge j v≤new j v) ∧ (∀v:W,old j v≤new j v)) ∧
    (∀ i j:Step, i<j → ∀v:W,new i v≤old j v) := by
  constructor
  · intro j
    obtain ⟨a,b,c,d,e⟩ := rawWitnessRows.1 j
    exact ⟨(fireRotate r.v (rawOld j)).mpr a,(fireRotate r.v (rawEdge j)).mpr b,
      fun z => c ((fireRotate r.v (rawMeetRow j)).mp z),fun i => d (rotate r.v i),fun i => e (rotate r.v i)⟩
  · exact fun i j lt k => rawWitnessRows.2 i j lt (rotate r.v k)
theorem capRows (j : Step) : new j ≤ excl r.v := by
  intro i
  by_cases eq : i=r.v
  · have atEnd := (anchorRotate r.v i).mpr eq
    have t : ∀ j : Step,rawNew j 20=false := by decide +kernel
    change rawNew j (rotate r.v i) ≤ _
    rw [atEnd,t j]; simp
  · simp [excl,eq]
noncomputable def present (C : Circuit) : Finset (Fin C.gates.length) := by
  classical
  exact (allOR C).filter (fun i => gateOr C i (bits coreMask))
theorem coreLe (j : Step) (i : W) : bits coreMask i≤old j i := by
  have f : ∀j:Step,∀v:W,rawBits rawCoreMask v≤rawOld j v := by decide +kernel
  exact f j (rotate r.v i)

theorem corePlus35 (C : Circuit) (hm : Monotone2 C) (hg : spec C) :
    35+(present C).card≤(below C r.v).card := by
  classical
  have pick (s : Step) : ∃i:Fin C.gates.length,risen C (old s) (new s) i := by
    obtain ⟨ho,he,off,eu,ou⟩ := witnessRows.1 s
    exact fresh hm (edge s) (old s) (meetRow s) (new s) eu ou
      (by intro p ex ox; simp [meetRow,ex,ox]) C.output
      ((specAll hg _).mpr he) ((specAll hg _).mpr ho)
      (Bool.eq_false_iff.mpr (fun h => off ((specAll hg _).mp h)))
  choose idx hi' using pick
  have apart (a b : Step) (lt:a<b) : idx a ≠idx b := by
    intro eq
    have active := riseMono hm (witnessRows.2 a b lt) (idx a) (hi' a).2.2
    rw [eq] at active
    exact (hi' b).2.1 active
  have inj : Function.Injective idx := by
    intro a b eq
    rcases lt_trichotomy a b with h|h|h
    · exact (apart a b h eq).elim
    · exact h
    · exact (apart b a h eq.symm).elim
  have sub : Finset.univ.image idx ⊆ below C r.v := by
    intro i h
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hi' s).1⟩,riseMono hm (capRows s) _ (hi' s).2.2⟩
  have dis : Disjoint (Finset.univ.image idx) (present C) := by
    apply Finset.disjoint_left.mpr
    intro i hi hp
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hi
    simp only [present, Finset.mem_filter] at hp
    exact (hi' s).2.1 (riseMono hm (coreLe s) (idx s) hp.2)
  have subCore : present C ⊆ below C r.v := by
    intro i hp
    simp only [present, Finset.mem_filter] at hp
    have lim : bits coreMask ≤ excl r.v := fun i => (coreLe (0 : Step) i).trans ((witnessRows.1 (0 : Step)).2.2.2.2 i |>.trans (capRows (0 : Step) i))
    exact Finset.mem_filter.mpr ⟨hp.1,riseMono hm lim _ hp.2⟩
  have sub' : Finset.univ.image idx ∪ present C ⊆ below C r.v :=
    Finset.union_subset sub subCore
  have h := Finset.card_le_card sub'
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at h
  exact h
end P18488

namespace P18488
variable [r : Angle]
open Count PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev V11 := BitVec 11
abbrev R11 := Fin 11
def rowMasks : List ℕ := [2097153, 268435457, 2097154, 4194306, 268435460, 4194308, 7, 2097156, 268435458, 4194305, 274726912]
def testRow (r : R11) : W → Bool := bits (rowMasks.getD r.val 0)
def table (f : R11 → Bool) : V11 :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
lemma bitTable (f : R11 → Bool) (r : R11) : (table f).getLsbD r.val = f r := by
  simp only [table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [r.isLt]
def col (C : Circuit) (k : ℕ) : V11 := table (fun r => val C.gates k (testRow r))
def tap (C : Circuit) (j k : ℕ) : V11 := if k < 42+j then col C k else 0
lemma tapBit (C : Circuit) (j k : ℕ) (r : R11) :
    (tap C j k).getLsbD r.val = true ↔ k < 42+j ∧ val C.gates k (testRow r)=true := by
  by_cases h : k<42+j
  · change (if k < 42+j then table (fun s => val C.gates k (testRow s)) else 0).getLsbD r.val = true ↔ _
    rw [if_pos h,bitTable]
    simp only [h,true_and]
  · simp [tap,h]
lemma colBit (C : Circuit) (k : ℕ) (r : R11) : (col C k).getLsbD r.val = val C.gates k (testRow r) :=
  bitTable _ _
theorem dominated (z : R11) (w : W) : testRow z w ≤ bits coreMask w := by
  have f : ∀ (z : R11) (w : W), rawBits (rowMasks.getD z.val 0) w ≤ rawBits rawCoreMask w := by decide +kernel
  exact f z (rotate r.v w)
lemma unavailable {C : Circuit} (hm : Monotone2 C) (j i : ℕ)
    (h : ¬(i < 42+j ∧ val C.gates i (bits coreMask) = true)) : tap C j i = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  have neg : (tap C j i).getLsbD r ≠ true := by
    intro a
    obtain ⟨lt,hi⟩ := (tapBit C j i ⟨r,hr⟩).mp a
    exact h ⟨lt,valMono hm _ (dominated ⟨r,hr⟩) hi⟩
  simpa using Bool.eq_false_iff.mpr neg
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem targetRows (z : R11) : (63 : V11).getLsbD z.val = true ↔ fire (testRow z) := by
  have f : ∀z:R11,(63:V11).getLsbD z.val=true ↔ fire (rawBits (rowMasks.getD z.val 0)) := by decide +kernel
  exact (f z).trans (fireRotate r.v _).symm
theorem outCol {C : Circuit} (hs : spec C) : col C C.output = 63 := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  rw [colBit C C.output (⟨r,hr⟩ : R11)]
  apply Bool.eq_iff_iff.mpr
  exact (specAll hs _).trans (targetRows ⟨r,hr⟩).symm
def rawCols : List V11 := [579,332,240,1157,1298,1576]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rawData (i : W) : table (fun z => testRow z i) ∈ (0 : V11)::rawCols := by
  have f : ∀i:W,table (fun z : R11 => rawBits (rowMasks.getD z.val 0) i) ∈ (0 : V11)::rawCols := by decide +kernel
  exact f (rotate r.v i)
theorem rawCol (C : Circuit) (i : ℕ) (hi : i < 42) : col C i ∈ (0 : V11)::rawCols := by
  unfold col
  simp only [val_input _ _ _ hi]
  exact rawData ⟨i,hi⟩
end P18488
namespace P18488.CoreCode
abbrev V := BitVec 11
def allRows : V := 2047
def part (x a : V) : V := if x &&& a = x then a else allRows
def rawList : List V := [579,332,240,1157,1298,1576]

def meet (x : V) (bank : List V) : V := bank.foldr (fun w z => part x w &&& z) allRows
def good (bank : List V) (v : V) : Prop := meet v bank = v

def four (a b c d e f g h : V) : Prop :=
  let l0 := rawList
  let l1 := (a ||| b) :: l0
  let l2 := (c ||| d) :: l1
  let l3 := (e ||| f) :: l2
  let l4 := (g ||| h) :: l3
  good l0 a ∧ good l0 b ∧ good l1 c ∧ good l1 d ∧ good l2 e ∧ good l2 f ∧
  good l3 g ∧ good l3 h ∧ good l4 63


def sub (x y : V) : Prop := x &&& y = x
lemma reflS (x : V) : sub x x := by unfold sub; bv_decide
lemma transS {a b c : V} (h : sub a b) (k : sub b c) : sub a c := by unfold sub at *; bv_decide
lemma andS (a b : V) : sub (a &&& b) a ∧ sub (a &&& b) b := by unfold sub; bv_decide
lemma toAnd {a b c : V} (h : sub a b) (k : sub a c) : sub a (b &&& c) := by unfold sub at *; bv_decide
lemma antisymmS {a b : V} (h : sub a b) (k : sub b a) : a = b := by unfold sub at *; bv_decide
lemma subTop (x : V) : sub x allRows := by unfold sub allRows; bv_decide
lemma intoMeet (x : V) (B : List V) : sub x (meet x B) := by
  induction B with
  | nil => exact subTop x
  | cons a B ih =>
    apply toAnd _ ih
    by_cases h : sub x a
    · rw [show part x a = a from if_pos h]; exact h
    · rw [show part x a = allRows from if_neg h]; exact subTop x
lemma meetSub (x : V) (B : List V) {a : V} (h : a ∈ B) (k : sub x a) : sub (meet x B) a := by
  induction B with
  | nil => cases h
  | cons b B ih =>
    rcases List.mem_cons.mp h with eq|later
    · subst b
      have choose : part x a = a := if_pos k
      change sub (part x a &&& meet x B) a
      rw [choose]
      exact (andS _ _).1
    · exact transS (andS _ _).2 (ih later)

def Gen (B : List V) (x : V) : Prop :=
  ∀ y, (∀ a ∈ B, sub x a → sub y a) → sub y x
lemma goodGen {B : List V} {x : V} (h : Gen B x) : good B x :=
  antisymmS (h _ (fun a ha k => meetSub _ _ ha k)) (intoMeet _ _)
lemma atom {B : List V} {x : V} (h : x ∈ B) : Gen B x := fun _ p => p x h (reflS _)
lemma genTop (B : List V) : Gen B allRows := fun y _ => subTop y
lemma genAnd {B : List V} {a b : V} (h : Gen B a) (k : Gen B b) : Gen B (a &&& b) := by
  intro u p
  exact toAnd (h _ (fun v hv s => p v hv (transS (andS _ _).1 s)))
    (k _ (fun v hv s => p v hv (transS (andS _ _).2 s)))
lemma grow {B : List V} {x : V} (h : Gen B x) (w : V) : Gen (w::B) x :=
  fun u p => h u (fun a ha => p a (List.mem_cons_of_mem w ha))
lemma zeroRaw : Gen rawList 0 := by
  have a : Gen rawList 579 := atom (by decide)
  have b : Gen rawList 332 := atom (by decide)
  have c : Gen rawList 1157 := atom (by decide)
  exact genAnd (genAnd a b) c

inductive Plan (t : V) : ℕ → List V → Prop
  | done {B} : Gen B t → Plan t 0 B
  | more {k B a b} : Gen B a → Gen B b → Plan t k ((a ||| b)::B) → Plan t (k+1) B

theorem pad {t : V} {B : List V} {k : ℕ} (p : Plan t k B) : Plan t (k+1) B := by
  induction p with
  | done h => exact .more (genTop _) (genTop _) (.done (grow h _))
  | more h k _ ih => exact .more h k ih

theorem widen {t : V} {B : List V} {k : ℕ} (p : Plan t k B) : ∀ m, k ≤ m → Plan t m B := by
  intro m h
  induction h with
  | refl => exact p
  | step _ ih => exact pad ih

lemma extractFour (p : Plan 63 4 rawList) : ∃ a b c d e f g h, four a b c d e f g h := by
  cases p with
  | more ha hb p =>
    cases p with
    | more hc hd p =>
      cases p with
      | more he hf p =>
        cases p with
        | more hg hh p =>
          cases p with
          | done endP =>
            exact ⟨_,_,_,_,_,_,_,_,goodGen ha,goodGen hb,goodGen hc,goodGen hd,
              goodGen he,goodGen hf,goodGen hg,goodGen hh,goodGen endP⟩
end P18488.CoreCode

namespace P18488
variable [r : Angle]
open Count CoreCode PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma canRead (C : Circuit) (j i : ℕ) (B : List V11) (z : Gen B 0)
    (ok : ∀ i<42+j, Gen B (col C i)) : Gen B (tap C j i) := by
  by_cases h : i < 42+j
  · simpa [tap,h] using ok i h
  · simpa [tap,h] using z

def readAnd (C : Circuit) (j : ℕ) : List ℕ → V11
  | [] => 2047
  | a::t => tap C j a &&& readAnd C j t
def readOr (C : Circuit) (j : ℕ) : List ℕ → V11
  | [] => 0
  | a::t => tap C j a ||| readOr C j t
lemma readAndBit (C : Circuit) (j : ℕ) (r : R11) (l : List ℕ) :
    (readAnd C j l).getLsbD r.val = true ↔ ∀ a∈l, a<42+j ∧ val C.gates a (testRow r)=true := by
  induction l with
  | nil =>
    have h : ∀ r : R11, (2047 : V11).getLsbD r.val = true := by decide
    constructor
    · intro _ a no; cases no
    · intro _; exact h r
  | cons a l ih =>
    simp only [readAnd,BitVec.getLsbD_and,Bool.and_eq_true,tapBit,ih,List.forall_mem_cons]
lemma readOrBit (C : Circuit) (j : ℕ) (r : R11) (l : List ℕ) :
    (readOr C j l).getLsbD r.val = true ↔ ∃ a∈l, a<42+j ∧ val C.gates a (testRow r)=true := by
  induction l with
  | nil => simp [readOr]
  | cons a l ih =>
    simp only [readOr,BitVec.getLsbD_or,Bool.or_eq_true,tapBit,ih,List.exists_mem_cons_iff]
lemma evalReadAnd (C : Circuit) (j : ℕ) (hj : j<C.gates.length) (h : C.gates[j].op=GateOp.and) :
    col C (42+j) = readAnd C j C.gates[j].inputs := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  rw [colBit C _ (⟨r,hr⟩ : R11)]
  exact Bool.eq_iff_iff.mpr ((val_and C.gates _ _ hj h).trans (readAndBit C _ ⟨r,hr⟩ _).symm)
lemma evalReadOr (C : Circuit) (j : ℕ) (hj : j<C.gates.length) (h : C.gates[j].op=GateOp.or) :
    col C (42+j) = readOr C j C.gates[j].inputs := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  rw [colBit C _ (⟨r,hr⟩ : R11)]
  exact Bool.eq_iff_iff.mpr ((val_or C.gates _ _ hj h).trans (readOrBit C _ ⟨r,hr⟩ _).symm)
lemma forms (l : List ℕ) (h : l.length ≤ 2) :
    l = [] ∨ (∃ a, l=[a]) ∨ ∃ a b, l=[a,b] := by
  match l, h with
  | [],_ => exact Or.inl rfl
  | [a],_ => exact Or.inr (Or.inl ⟨_,rfl⟩)
  | [a,b],_ => exact Or.inr (Or.inr ⟨_,_,rfl⟩)
  | a::b::c::cs,bad => simp at bad

noncomputable def due (C : Circuit) (j : ℕ) := (present C).filter (fun i : Fin C.gates.length => j ≤ i.val)
lemma dueDown (C : Circuit) (j : ℕ) : due C (j+1) ⊆ due C j := by
  intro i hi
  obtain ⟨hi,lt⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi,by omega⟩
lemma dueLess {C : Circuit} {j : ℕ} {h : j < C.gates.length} (paid : (⟨j,h⟩ : Fin C.gates.length) ∈ present C) :
    (due C (j+1)).card < (due C j).card := by
  apply Finset.card_lt_card
  refine ssubset_iff_subset_ne.mpr ⟨dueDown _ _,?_⟩
  intro eq
  have hm : (⟨j,h⟩ : Fin C.gates.length) ∈ due C j := Finset.mem_filter.mpr ⟨paid,le_rfl⟩
  rw [←eq] at hm
  exact (Nat.not_succ_le_self j) ((Finset.mem_filter.mp hm).2 : j+1 ≤ j)

lemma orZeroRight (x : V11) : x ||| 0 = x := by bv_decide
lemma orZeroLeft (x : V11) : 0 ||| x = x := by bv_decide
theorem circuitPlan (C : Circuit) (hm : Monotone2 C) (out : C.output < 42+C.gates.length)
    (j : ℕ) (hj : j ≤ C.gates.length) (B : List V11) (z : Gen B 0)
    (stock : ∀ i<42+j, Gen B (col C i)) : Plan (col C C.output) (due C j).card B := by
  classical
  by_cases ended : C.gates.length = j
  · exact widen (.done (stock _ (by omega))) _ (Nat.zero_le _)
  have lt : j < C.gates.length := by omega
  obtain ⟨op,arity⟩ := hm _ (List.getElem_mem lt)
  have rd' : ∀ i, Gen B (tap C j i) := fun i => canRead C j i B z stock
  have useFree (available : Gen B (col C (42+j))) : Plan (col C C.output) (due C j).card B := by
    have next := circuitPlan C hm out (j+1) (by omega) B z (fun i hi => by
      by_cases old : i < 42+j
      · exact stock i old
      · have e : i = 42+j := by omega
        rw [e]; exact available)
    exact widen next _ (Finset.card_le_card (dueDown _ _))
  rcases op with op|op
  · apply useFree
    rw [evalReadAnd C _ lt op]
    generalize C.gates[j].inputs = ls
    induction ls with
    | nil => exact genTop B
    | cons a l ih => exact genAnd (rd' _) ih
  · have eq := evalReadOr C _ lt op
    rcases forms _ arity with empty | ⟨a,single⟩ | ⟨a,b,pair⟩
    · rw [empty] at eq
      apply useFree; simpa [eq,readOr] using z
    · rw [single] at eq
      apply useFree; simpa [eq,readOr] using rd' a
    rw [pair] at eq
    simp only [readOr,orZeroRight] at eq
    by_cases lost : ¬(a<42+j ∧ val C.gates a (bits coreMask)=true)
    · rw [unavailable hm j a lost,orZeroLeft] at eq
      apply useFree; rw [eq]; exact rd' b
    by_cases lost' : ¬(b<42+j ∧ val C.gates b (bits coreMask)=true)
    · rw [unavailable hm j b lost',orZeroRight] at eq
      apply useFree; rw [eq]; exact rd' a
    have active : (⟨j,lt⟩ : Fin C.gates.length) ∈ present C := by
      simp only [present,allOR,Finset.mem_filter,Finset.mem_univ,true_and]
      refine ⟨op,?_⟩
      intro i hi
      change i ∈ C.gates[j].inputs at hi
      rw [pair] at hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl
      · exact Classical.not_not.mp lost
      · exact Classical.not_not.mp lost'
    let w := tap C j a ||| tap C j b
    have next := circuitPlan C hm out (j+1) (by omega) (w::B) (grow z _) (fun i hi => by
      by_cases old : i<42+j
      · exact grow (stock _ old) _
      · have e : i=42+j := by omega
        rw [e,eq]
        exact atom List.mem_cons_self)
    exact widen (.more (rd' a) (rd' b) next) _ (dueLess active)
termination_by C.gates.length-j

theorem corePlan {C : Circuit} (hm : Monotone2 C) (hs : spec C)
    (out : C.output < 42+C.gates.length) :
    Plan 63 (present C).card rawList := by
  rw [←outCol hs]
  have real := circuitPlan C hm out 0 (Nat.zero_le _) rawList zeroRaw (fun i hi => by
    have m := rawCol C i (by omega)
    rcases List.mem_cons.mp m with eq | member
    · rw [eq]; exact zeroRaw
    · exact atom member)
  simpa [due] using real

end P18488

namespace P18488.CoreCode
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noFour (a b c d e f g h : V) : ¬four a b c d e f g h := by
  simp only [four,good,meet,rawList,List.foldr_cons,List.foldr_nil,part,allRows]
  bv_decide
end P18488.CoreCode

namespace P18488
variable [r : Angle]
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity CoreCode
theorem forty (C : Circuit) (hm : Monotone2 C) (hs : spec C) :
    40 ≤ (below C r.v).card := by
  have growth := corePlus35 C hm hs
  have test : fire (fun _ => true) := ⟨0,0,by decide,rfl,rfl⟩
  have out : C.output < 42+C.gates.length := by
    by_contra! hn
    have z := (hs _).mpr test
    change (Count.wf C.gates (List.ofFn (fun _ : W => true))).getD C.output false = true at z
    rw [List.getD_eq_default _ _ (by rw [Count.wf_len,List.length_ofFn]; exact hn)] at z
    contradiction
  have small : 5≤(present C).card := by
    by_contra h
    have real := widen (corePlan hm hs out) 4 (by omega)
    obtain ⟨a,b,c,d,e,f,g,k,eq⟩ := extractFour real
    exact noFour a b c d e f g k eq
  omega
end P18488

namespace P18488
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem anyForty (C : Circuit) (hm : Monotone2 C) (hs : spec C) (v : W) : 40 ≤ (below C v).card := by
  letI : Angle := ⟨v⟩
  exact forty C hm hs
end P18488
