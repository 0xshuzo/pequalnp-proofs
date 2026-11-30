import PEqualNP.Defs
namespace PlaneOrdered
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

end PlaneOrdered

namespace P19004.Count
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

end P19004.Count
namespace P19004
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev V := Fin 13
abbrev W := Fin 26
def inc (p l : V) := (p.val+l.val)%13 ∈ ([0,1,3,9]:List Nat)
instance (p l : V) : Decidable (inc p l) := by unfold inc;infer_instance
def vec (X Y : Finset V) (i : W) : Bool :=
  if i.val<13 then decide (Fin.ofNat 13 i.val∈X) else decide (Fin.ofNat 13 i.val∈Y)
def spec (C : Circuit) := ∀ X Y : Finset V,C.eval (List.ofFn (vec X Y))=true ↔ ∃ p∈X,∃ l∈Y,inc p l
def P (x : W → Bool) := Finset.univ.filter fun p : V => x (Fin.castAdd 13 p)=true
def L (x : W → Bool) := Finset.univ.filter fun l : V => x (Fin.natAdd 13 l)=true
lemma recover (x : W→Bool) : vec (P x) (L x)=x := by
  funext i
  refine Fin.addCases (m:=13) (n:=13) (motive:=fun i => vec (P x) (L x) i=x i) ?_ ?_ i
  · intro p
    have f : ∀ t : V,(Fin.castAdd 13 t).val<13 ∧ Fin.ofNat 13 (Fin.castAdd 13 t).val=t := by decide +kernel
    simp [vec,(f p).1,(f p).2,P]
  · intro l
    have f : ∀ t : V,¬(Fin.natAdd 13 t).val<13 ∧ Fin.ofNat 13 (Fin.natAdd 13 t).val=t := by decide +kernel
    simp only [vec,if_neg (f l).1,(f l).2,L,Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq]
    simp
def fire (x : W→Bool) := ∃p:V,∃l:V,inc p l ∧ x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true
instance (x : W→Bool) : Decidable (fire x) := by unfold fire; infer_instance
theorem specAll {C : Circuit} (h : spec C) (x : W→Bool) : C.eval (List.ofFn x)=true ↔ fire x := by
  have z := h (P x) (L x)
  rw [recover] at z
  simp only [P,L,Finset.mem_filter,Finset.mem_univ,true_and] at z
  constructor
  · intro v; obtain ⟨p,hp,l,hl,hi⟩ := z.mp v; exact ⟨p,l,hi,hp,hl⟩
  · rintro ⟨p,l,hi,hp,hl⟩; exact z.mpr ⟨p,hp,l,hl,hi⟩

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


open P19004.Count
def gateOr (C : Circuit) (i : Fin C.gates.length) (x : W→Bool) :=
  ∀ a∈(C.gates.get i).inputs, a<26+i.val ∧ val C.gates a x=true
def risen (C : Circuit) (x y : W→Bool) (i : Fin C.gates.length) : Prop :=
  (C.gates.get i).op=.or ∧ ¬gateOr C i x ∧ gateOr C i y
lemma valMono {C : Circuit} (hm : Monotone2 C) (w : Nat) {x y : W→Bool} (le : x≤y) :
    val C.gates w x=true → val C.gates w y=true :=
  PlaneOrdered.cmono (⟨C.gates,w⟩ : Circuit) (by intro g h;exact hm g h) 26 x y le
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
    by_cases input : w<26
    · rw [val_input C.gates X w input] at x
      rw [val_input C.gates B w input] at b
      rw [val_input C.gates M w input] at m
      exact (Bool.false_ne_true (m.symm.trans (meet _ x b))).elim
    by_cases bounded : w<26+C.gates.length
    · let k := w-26
      have eq : w=26+k := by dsimp [k];omega
      have hk : k<C.gates.length := by omega
      have leg := hm C.gates[k] (List.getElem_mem hk)
      rcases (show C.gates[k].op=.and ∨ C.gates[k].op=.or by simpa using leg.1) with op|op
      · rw [eq,val_and C.gates _ k hk op] at x b
        have no : ¬∀ i∈C.gates[k].inputs,i<26+k ∧ val C.gates i M=true := by
          intro h; exact Bool.false_ne_true (m.symm.trans (by rw [eq]; exact (val_and C.gates _ k hk op).mpr h))
        push_neg at no
        obtain ⟨a,ha,bad⟩ := no
        obtain ⟨lt,xa⟩ := x a ha
        exact ih a (by omega) xa (b a ha).2 (by simpa using bad lt)
      · rw [eq,val_or C.gates _ k hk op] at x b
        obtain ⟨a,ha,la,xa⟩ := x
        obtain ⟨c,hc,lc,bc⟩ := b
        have off (t) (hmemb:t∈C.gates[k].inputs) (lt:t<26+k) : val C.gates t M=false := by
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

abbrev Step := Fin 20
end P19004

namespace P19004.PivotEngine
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

theorem val_big (gates : List Gate) {n : ℕ} (x : Fin n → Bool) (w : ℕ)
    (hw : n + gates.length ≤ w) : val gates w x = false := by
  rw [val, List.getD_eq_default _ _ (by rw [wf_len]; simpa using hw)]

/-- Collapsing one colour loses at most one colour. -/
theorem merge_card {n : ℕ} (A : Finset (Fin n)) (c : Fin n → Fin n) (x y : Fin n) :
    (A.image c).card ≤ (A.image fun p => if c p = y then x else c p).card + 1 := by
  classical
  have h1 : ((A.image c).erase y) ⊆ A.image fun p => if c p = y then x else c p := by
    intro v hv
    rw [Finset.mem_erase] at hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv.2
    exact Finset.mem_image.2 ⟨p, hp, by simp [hv.1]⟩
  have h2 := Finset.card_le_card h1
  have h3 := Finset.pred_card_le_card_erase (s := A.image c) (a := y)
  omega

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

theorem main (n : ℕ) (M A : Finset (Fin n)) (tau : Fin n → Fin n → Bool)
    (gates : List Gate)
    (hleg : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hAM : A ⊆ M) (htau : ∀ p ∈ A, ∀ v ∈ M, tau p v = true ↔ v = p)
    (I : Finset (Fin gates.length))
    (hI : ∀ g : Fin gates.length, ((gates.get g).op = GateOp.or ∧
        val gates (n + (g : ℕ)) (fun v : Fin n => decide (v ∉ M)) = false ∧
        ∃ p ∈ A, ∃ p' ∈ A, p ≠ p' ∧ val gates (n + (g : ℕ)) (tau p) = true ∧ val gates (n + (g : ℕ)) (tau p') = true) → g ∈ I) :
    ∀ k, k ≤ gates.length → ∃ c : Fin n → Fin n,
      A.card ≤ (A.image c).card + (I.filter fun g => g.val < k).card ∧
      ∀ w < n + k, val gates w (fun v : Fin n => decide (v ∉ M)) = false →
        ∀ p ∈ A, ∀ p' ∈ A, val gates w (tau p) = true → val gates w (tau p') = true →
          c p = c p' := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨id, by simp, ?_⟩
    intro w hw hz p hp p' hp' h1 h2
    have hw' : w < n := by omega
    rw [val_input gates _ w hw'] at hz h1 h2
    have hM : (⟨w, hw'⟩ : Fin n) ∈ M := by simpa using hz
    have e1 := (htau p hp _ hM).1 h1
    have e2 := (htau p' hp' _ hM).1 h2
    exact e1.symm.trans e2
  | succ k ih =>
    intro hk
    have hk' : k < gates.length := hk
    obtain ⟨c, hcard, hc⟩ := ih (Nat.le_of_lt hk')
    have hmono : (I.filter fun g => g.val < k).card ≤ (I.filter fun g => g.val < k + 1).card :=
      Finset.card_le_card (fun g hg => by
        rw [Finset.mem_filter] at hg ⊢; exact ⟨hg.1, by omega⟩)
    -- the old colouring works whenever the new wire needs nothing new
    have keep : (val gates (n + k) (fun v : Fin n => decide (v ∉ M)) = false →
        ∀ p ∈ A, ∀ p' ∈ A, val gates (n + k) (tau p) = true → val gates (n + k) (tau p') = true →
          c p = c p') →
        ∃ c : Fin n → Fin n,
          A.card ≤ (A.image c).card + (I.filter fun g => g.val < k + 1).card ∧
          ∀ w < n + (k + 1), val gates w (fun v : Fin n => decide (v ∉ M)) = false →
            ∀ p ∈ A, ∀ p' ∈ A, val gates w (tau p) = true → val gates w (tau p') = true →
              c p = c p' := by
      intro hnew
      refine ⟨c, by omega, ?_⟩
      intro w hw hz p hp p' hp' h1 h2
      by_cases hwk : w = n + k
      · subst hwk; exact hnew hz p hp p' hp' h1 h2
      · exact hc w (by omega) hz p hp p' hp' h1 h2
    have hlegk := hleg gates[k] (List.getElem_mem hk')
    rcases hlegk.1 with hop | hop
    · -- an AND gate false off M has an input false off M
      apply keep
      intro hz p hp p' hp' h1 h2
      have hz' : ¬ ∀ i ∈ gates[k].inputs, i < n + k ∧
          val gates i (fun v : Fin n => decide (v ∉ M)) = true := by
        intro h; rw [(val_and gates _ k hk' hop).2 h] at hz; exact absurd hz (by simp)
      push_neg at hz'
      obtain ⟨i, hi, hiz⟩ := hz'
      have a1 := (val_and gates (tau p) k hk' hop).1 h1 i hi
      have a2 := (val_and gates (tau p') k hk' hop).1 h2 i hi
      have hzi : val gates i (fun v : Fin n => decide (v ∉ M)) = false := by
        simpa using hiz a1.1
      exact hc i a1.1 hzi p hp p' hp' a1.2 a2.2
    · -- an OR gate
      by_cases hkI : (⟨k, hk'⟩ : Fin gates.length) ∈ I
      · -- a gate of `I`: merge two colours if needed
        by_cases hsame : val gates (n + k) (fun v : Fin n => decide (v ∉ M)) = false →
            ∀ p ∈ A, ∀ p' ∈ A, val gates (n + k) (tau p) = true →
              val gates (n + k) (tau p') = true → c p = c p'
        · exact keep hsame
        · push_neg at hsame
          obtain ⟨hz, a, ha, b, hb, hva, hvb, hne⟩ := hsame
          obtain ⟨ia, hia, hia1, hia2⟩ := (val_or gates (tau a) k hk' hop).1 hva
          obtain ⟨ib, hib, hib1, hib2⟩ := (val_or gates (tau b) k hk' hop).1 hvb
          have hzall : ∀ i ∈ gates[k].inputs, i < n + k →
              val gates i (fun v : Fin n => decide (v ∉ M)) = false := by
            intro i hi hlt
            by_contra hcon
            have : val gates i (fun v : Fin n => decide (v ∉ M)) = true := by simpa using hcon
            rw [(val_or gates _ k hk' hop).2 ⟨i, hi, hlt, this⟩] at hz
            exact absurd hz (by simp)
          have hiab : ia ≠ ib := by
            intro h; subst h
            exact hne (hc ia hia1 (hzall ia hia hia1) a ha b hb hia2 hib2)
          have hcount : (I.filter fun g => g.val < k).card + 1 ≤
              (I.filter fun g => g.val < k + 1).card := by
            have hsub : insert (⟨k, hk'⟩ : Fin gates.length) (I.filter fun g => g.val < k) ⊆
                I.filter fun g => g.val < k + 1 := by
              intro g hg
              rw [Finset.mem_insert] at hg
              rcases hg with rfl | hg
              · exact Finset.mem_filter.2 ⟨hkI, by simp⟩
              · rw [Finset.mem_filter] at hg ⊢; exact ⟨hg.1, by omega⟩
            have := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp)] at this
            exact this
          refine ⟨fun p => if c p = c b then c a else c p, ?_, ?_⟩
          · have := merge_card A c (c a) (c b)
            omega
          · intro w hw hzw p hp p' hp' h1 h2
            by_cases hwk : w = n + k
            · subst hwk
              have col : ∀ q ∈ A, val gates (n + k) (tau q) = true → c q = c a ∨ c q = c b := by
                intro q hq hvq
                obtain ⟨iq, hiq, hiq1, hiq2⟩ := (val_or gates (tau q) k hk' hop).1 hvq
                rcases two_list _ hlegk.2 ia ib hia hib hiab with hl | hl
                · rw [hl] at hiq
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hiq
                  rcases hiq with rfl | rfl
                  · exact Or.inl (hc _ hiq1 (hzall _ hia hiq1) q hq a ha hiq2 hia2)
                  · exact Or.inr (hc _ hiq1 (hzall _ hib hiq1) q hq b hb hiq2 hib2)
                · rw [hl] at hiq
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hiq
                  rcases hiq with rfl | rfl
                  · exact Or.inr (hc _ hiq1 (hzall _ hib hiq1) q hq b hb hiq2 hib2)
                  · exact Or.inl (hc _ hiq1 (hzall _ hia hiq1) q hq a ha hiq2 hia2)
              have fin : ∀ q ∈ A, val gates (n + k) (tau q) = true →
                  (if c q = c b then c a else c q) = c a := by
                intro q hq hvq
                rcases col q hq hvq with h | h
                · rw [h]; split_ifs <;> rfl
                · rw [if_pos h]
              show (if c p = c b then c a else c p) = (if c p' = c b then c a else c p')
              rw [fin p hp h1, fin p' hp' h2]
            · have := hc w (by omega) hzw p hp p' hp' h1 h2
              show (if c p = c b then c a else c p) = (if c p' = c b then c a else c p')
              rw [this]
      · -- not in `I`: the gate does not join two different points
        apply keep
        intro hz p hp p' hp' h1 h2
        obtain ⟨ia, hia, hia1, hia2⟩ := (val_or gates (tau p) k hk' hop).1 h1
        obtain ⟨ib, hib, hib1, hib2⟩ := (val_or gates (tau p') k hk' hop).1 h2
        have hzall : ∀ i ∈ gates[k].inputs, i < n + k →
            val gates i (fun v : Fin n => decide (v ∉ M)) = false := by
          intro i hi hlt
          by_contra hcon
          have : val gates i (fun v : Fin n => decide (v ∉ M)) = true := by simpa using hcon
          rw [(val_or gates _ k hk' hop).2 ⟨i, hi, hlt, this⟩] at hz
          exact absurd hz (by simp)
        by_cases hiab : ia = ib
        · subst hiab
          exact hc ia hia1 (hzall ia hia hia1) p hp p' hp' hia2 hib2
        · by_contra hcne
          have hpp : p ≠ p' := fun h => hcne (by rw [h])
          apply hkI
          apply hI ⟨k, hk'⟩
          refine ⟨hop, hz, ?_⟩
          exact ⟨p, hp, p', hp', hpp, h1, h2⟩

end P19004.PivotEngine

open P19004.PivotEngine in
theorem P19004.localPivots : ∀ (n : ℕ) (M A : Finset (Fin n)) (tau : Fin n → Fin n → Bool)
    (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ),
    (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) →
    A ⊆ M →
    (∀ p ∈ A, ∀ v ∈ M, tau p v = true ↔ v = p) →
    PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn (fun v : Fin n => decide (v ∉ M))) = false →
    (∀ p ∈ A, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn (tau p)) = true) →
    ∀ I : Finset (Fin gates.length),
      (∀ g : Fin gates.length, ((gates.get g).op = PEqualNP.CircuitLowerBounds.GateOp.or ∧
        PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, n + (g : ℕ)⟩ (List.ofFn (fun v : Fin n => decide (v ∉ M))) = false ∧
        ∃ p ∈ A, ∃ p' ∈ A, p ≠ p' ∧ PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, n + (g : ℕ)⟩ (List.ofFn (tau p)) = true ∧ PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, n + (g : ℕ)⟩ (List.ofFn (tau p')) = true) → g ∈ I) →
      A.card ≤ 1 + I.card := by
  classical
  intro n M A tau gates o hleg hAM htau hout htrue I hI
  obtain ⟨c, hcard, hc⟩ := main n M A tau gates hleg hAM htau I hI gates.length le_rfl
  have hJ : (I.filter fun g => g.val < gates.length).card ≤ I.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rcases A.eq_empty_or_nonempty with hA | ⟨p0, hp0⟩
  · subst hA; simp
  · have ho : o < n + gates.length := by
      by_contra hcon
      have := htrue p0 hp0
      rw [eval_eq] at this
      have h2 := val_big gates (tau p0) o (by omega)
      rw [val] at h2
      rw [h2] at this
      exact absurd this (by simp)
    have hconst : ∀ p ∈ A, c p = c p0 := fun p hp =>
      hc o ho hout p hp p0 hp0 (htrue p hp) (htrue p0 hp0)
    have himg : (A.image c).card ≤ 1 := by
      apply Finset.card_le_one.2
      intro x hx y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
      rw [hconst p hp, hconst q hq]
    omega

namespace P19004
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Count
def pts : Finset W := Finset.univ.filter (fun i => i.val<13)
def pencil (p : V) : Finset W := Finset.univ.filter (fun i => 13 ≤ i.val ∧ inc p (Fin.ofNat 13 i.val))
def omitRow (M : Finset W) (v : W) : Bool := decide (v∉M)
def singleLine (a : W) (v : W) : Bool := decide (a=v)
def allLinePoint (a : W) (v : W) : Bool := decide (a=v ∨ 13≤v.val)
def Bank (C : Circuit) (p : V) : Prop :=
  ∃ w, val C.gates w (omitRow (pts∪pencil p))=false ∧
    ∀ a∈pencil p, val C.gates w (singleLine a)=true

noncomputable def picks (C : Circuit) (M A : Finset W) (t : W → W → Bool) :
    Finset (Fin C.gates.length) := by
  classical
  exact (allOR C).filter fun k => val C.gates (26+k.val) (omitRow M)=false ∧
    ∃ a∈A, ∃ b∈A, a≠b ∧ val C.gates (26+k.val) (t a)=true ∧ val C.gates (26+k.val) (t b)=true

theorem pickCost {C : Circuit} (hm : Monotone2 C) {M A : Finset W} {t : W → W → Bool}
    (sub : A⊆M) (shape : ∀ p∈A, ∀ v∈M, t p v=true ↔ v=p)
    {w : ℕ} (off : val C.gates w (omitRow M)=false) (on : ∀ p∈A, val C.gates w (t p)=true) :
    A.card ≤ 1+(picks C M A t).card := by
  classical
  apply P19004.localPivots 26 M A t C.gates w hm sub shape off on _ 
  intro g h
  simp only [picks,allOR,Finset.mem_filter,Finset.mem_univ,true_and]
  exact h

noncomputable def localB (C : Circuit) (p : V) := picks C (pts∪pencil p) (pencil p) singleLine
noncomputable def outerB (C : Circuit) := picks C pts pts allLinePoint

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bankData :
  (∀ p : V, (pencil p).card=4) ∧ pts.card=13 ∧ ¬fire (omitRow pts) ∧
  (∀ a∈pts, fire (allLinePoint a)) ∧
  (∀ a∈pts, ∀ v∈pts, allLinePoint a v=true ↔ v=a) ∧
  (∀ p : V,∀ a∈pencil p,∀ v:W, singleLine a v ≤ omitRow pts v) ∧
  (∀ p q : V,p≠q → ∀ a∈pencil q,∀ b∈pencil q,a≠b →
    (∀ v:W,singleLine a v≤omitRow (pts∪pencil p) v) ∨
    (∀ v:W,singleLine b v≤omitRow (pts∪pencil p) v)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

lemma localCost {C : Circuit} (hm : Monotone2 C) {p : V} (bank : Bank C p) :
    3 ≤ (localB C p).card := by
  obtain ⟨w,off,on⟩ := bank
  have h := pickCost hm ((show pencil p ⊆ pts∪pencil p from Finset.subset_union_right))
    (t := singleLine) (fun a _ v _ => by simp [singleLine,eq_comm]) off on
  rw [bankData.1 p] at h
  change 3 ≤ (picks C (pts∪pencil p) (pencil p) singleLine).card
  omega
lemma outerCost {C : Circuit} (hm : Monotone2 C) (hs : spec C) : 12≤(outerB C).card := by
  have h := pickCost hm (M := pts) (A := pts) (t := allLinePoint) (fun _ h => h) 
    bankData.2.2.2.2.1 (w := C.output)
    (Bool.eq_false_iff.mpr (fun y => bankData.2.2.1 ((specAll hs _).mp y)))
    (fun a ha => (specAll hs _).mpr (bankData.2.2.2.1 a ha))
  rw [bankData.2.1] at h
  change 12≤(picks C pts pts allLinePoint).card
  omega
lemma bucketsApart {C : Circuit} (hm : Monotone2 C) {p q : V} (neq : p≠q) :
    Disjoint (localB C p) (localB C q) := by
  classical
  apply Finset.disjoint_left.mpr
  intro i hp hq
  obtain ⟨_,off,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,_,a,ha,b,hb,ab,va,vb⟩ := Finset.mem_filter.mp hq
  rcases bankData.2.2.2.2.2.2 p q neq a ha b hb ab with h|h
  · have := valMono hm _ h va
    exact Bool.false_ne_true (off.symm.trans this)
  · have := valMono hm _ h vb
    exact Bool.false_ne_true (off.symm.trans this)
lemma outerApart {C : Circuit} (hm : Monotone2 C) (p : V) :
    Disjoint (outerB C) (localB C p) := by
  classical
  apply Finset.disjoint_left.mpr
  intro i ho hp
  obtain ⟨_,off,_⟩ := Finset.mem_filter.mp ho
  obtain ⟨_,_,a,ha,b,hb,ab,va,vb⟩ := Finset.mem_filter.mp hp
  have := valMono hm _ (bankData.2.2.2.2.2.1 p a ha) va
  exact Bool.false_ne_true (off.symm.trans this)

theorem manyPencils (C : Circuit) (hm : Monotone2 C) (hs : spec C)
    (T : Finset V) (banks : ∀p∈T,Bank C p) :
    12 + 3*T.card ≤ {i : ℕ | ∃ g : Gate, C.gates[i]?=some g ∧ g.op=.or}.ncard := by
  classical
  have subs : outerB C ∪ T.biUnion (localB C) ⊆ allOR C := by
    intro k hk
    rcases Finset.mem_union.mp hk with u|v
    · exact (Finset.mem_filter.mp u).1
    · obtain ⟨p,hp,h⟩ := Finset.mem_biUnion.mp v
      exact (Finset.mem_filter.mp h).1
  have dis : Disjoint (outerB C) (T.biUnion (localB C)) := by
    apply Finset.disjoint_left.mpr
    intro i ho hh
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hh
    exact Finset.disjoint_left.mp (outerApart hm p) ho hp
  have diff : (↑T : Set V).PairwiseDisjoint (localB C) := fun _ _ _ _ h => bucketsApart hm h
  have ht := Finset.card_le_card subs
  rw [Finset.card_union_of_disjoint dis,Finset.card_biUnion diff] at ht
  have cost := Finset.sum_le_sum (fun p hp => localCost hm (banks p hp))
  have sumConst : (∑ _p ∈ T, 3 : ℕ)=3*T.card := by simp [Nat.mul_comm]
  rw [sumConst] at cost
  have last := outerCost hm hs
  rw [ncardOR,←allOR_card]
  omega

theorem fullStarCase (C : Circuit) (hm : Monotone2 C) (hs : spec C)
    (banks : ∀p,Bank C p) :
    51 ≤ {i : ℕ | ∃ g : Gate, C.gates[i]?=some g ∧ g.op=.or}.ncard := by
  simpa using manyPencils C hm hs Finset.univ (fun p _ => banks p)
theorem independentBudget (C : Circuit) (hm : Monotone2 C) (hs : spec C)
    (T : Finset V) : 12 + (∑ p ∈ T, (localB C p).card) ≤ {i : ℕ | ∃ g : Gate, C.gates[i]?=some g ∧ g.op=.or}.ncard := by
  classical
  have subs : outerB C ∪ T.biUnion (localB C) ⊆ allOR C := by
    intro k hk
    rcases Finset.mem_union.mp hk with u|v
    · exact (Finset.mem_filter.mp u).1
    · obtain ⟨p,hp,h⟩ := Finset.mem_biUnion.mp v
      exact (Finset.mem_filter.mp h).1
  have dis : Disjoint (outerB C) (T.biUnion (localB C)) := by
    apply Finset.disjoint_left.mpr
    intro i ho hh
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hh
    exact Finset.disjoint_left.mp (outerApart hm p) ho hp
  have diff : (↑T : Set V).PairwiseDisjoint (localB C) := fun _ _ _ _ h => bucketsApart hm h
  have ht := Finset.card_le_card subs
  rw [Finset.card_union_of_disjoint dis,Finset.card_biUnion diff] at ht
  have last := outerCost hm hs
  rw [ncardOR,←allOR_card]
  omega
end P19004

namespace P19004
open Count PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def sliceM (p : V) : Finset W := pts.erase (Fin.castAdd 13 p) ∪ pencil p
def flagAt (p : V) (a : W) (v : W) : Bool := decide (v=Fin.castAdd 13 p ∨ v=a)
noncomputable def flagged (C : Circuit) (p : V) := picks C (sliceM p) (pencil p) (flagAt p)
noncomputable def dirty (C : Circuit) (p : V) := flagged C p \ localB C p
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma sliceData : ∀ p : V,
    pencil p ⊆ sliceM p ∧ ¬fire (omitRow (sliceM p)) ∧
    (∀ a∈pencil p,fire (flagAt p a)) ∧
    (∀ a∈pencil p,∀ v∈sliceM p,flagAt p a v=true ↔ v=a) ∧
    (∀ v:W,omitRow (pts∪pencil p) v≤omitRow (sliceM p) v) ∧
    (∀ a:W, 13≤a.val → a∉pencil p → ∀v:W,singleLine a v≤omitRow (sliceM p) v) := by
  intro p
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> revert p <;> decide +kernel
lemma flagCost {C : Circuit} (hm : Monotone2 C) (hs : spec C) (p : V) : 3≤(flagged C p).card := by
  obtain ⟨subM,off,on,shape,base,others⟩ := sliceData p
  have num := pickCost hm subM shape (w := C.output)
    (Bool.eq_false_iff.mpr (fun h => off ((specAll hs _).mp h))) (fun a ha => (specAll hs _).mpr (on a ha))
  rw [bankData.1 p] at num
  change 3≤(picks C (sliceM p) (pencil p) (flagAt p)).card
  omega

lemma dirtyMeaning {C : Circuit} (hm : Monotone2 C) {p : V} {i : Fin C.gates.length}
    (hi : i∈dirty C p) :
    (C.gates.get i).op=.or ∧ val C.gates (26+i.val) (omitRow (sliceM p))=false ∧
    (∃ a∈pencil p, ∃ b∈pencil p, a≠b ∧ val C.gates (26+i.val) (flagAt p a)=true ∧ val C.gates (26+i.val) (flagAt p b)=true) ∧
    ∀ a b : W, 13≤a.val → 13≤b.val →
      val C.gates (26+i.val) (singleLine a)=true → val C.gates (26+i.val) (singleLine b)=true → a=b := by
  classical
  obtain ⟨hflag,notClean⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨isor,hOff,hs⟩ := Finset.mem_filter.mp hflag
  refine ⟨(Finset.mem_filter.mp isor).2,hOff,hs,?_⟩
  intro a b ha hb va vb
  obtain ⟨_,_,_,_,le,miss⟩ := sliceData p
  have offBase : val C.gates (26+i.val) (omitRow (pts∪pencil p))=false :=
    Bool.eq_false_iff.mpr (fun yes => Bool.false_ne_true (hOff.symm.trans (valMono hm _ le yes)))
  have inside (j : W) (pure : 13≤j.val) (high : val C.gates (26+i.val) (singleLine j)=true) : j∈pencil p := by
    by_contra no
    exact Bool.false_ne_true (hOff.symm.trans (valMono hm _ (miss j pure no) high))
  by_contra ab
  exact notClean (Finset.mem_filter.mpr ⟨isor,offBase,a,inside a ha va,b,inside b hb vb,ab,va,vb⟩)

theorem deficit (C : Circuit) (hm : Monotone2 C) (hs : spec C) :
    51 ≤ {i : ℕ | ∃ g : Gate, C.gates[i]?=some g ∧ g.op=.or}.ncard + ∑ p : V, (dirty C p).card := by
  classical
  have each (p : V) : 3 ≤ (localB C p).card+(dirty C p).card := by
    have cover : flagged C p ⊆ localB C p ∪ dirty C p := by
      intro i hi
      by_cases h : i∈localB C p
      · exact Finset.mem_union.mpr (Or.inl h)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hi,h⟩))
    exact (flagCost hm hs p).trans ((Finset.card_le_card cover).trans Finset.card_union_le)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun p _ => each p)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hv := independentBudget C hm hs (Finset.univ : Finset V)
  omega
end P19004
