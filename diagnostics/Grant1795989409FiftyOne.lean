import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17685.Mono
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

end PEqualNP.Outside.L_meta_17685.Mono
namespace PEqualNP.Outside.L_meta_17685
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.HeptadCover PEqualNP.GenericRejection
abbrev V := Fin 26
abbrev I := Fin 13
abbrev Cell := I × I
def pair (r : Cell) : V → Bool := Fin.append (fun p => decide (p ∈ ({r.1} : Finset I))) (fun l => decide (l ∈ ({r.2} : Finset I)))
def hook (v : V) (r : Cell) : Cell :=
  if v.val < 13 then (Fin.ofNat 13 v.val,r.2) else (r.1,Fin.ofNat 13 (v.val-13))
def off (v : V) : Finset Cell := Finset.univ.filter fun r =>
  r.1 ∉ singerLines3 r.2 ∧ (hook v r).1 ∈ singerLines3 (hook v r).2
def eraseBit (v : V) (x : V → Bool) : V → Bool := fun i => if i=v then false else x i
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem thirtySix (v : V) : (off v).card = 36 := by
  fin_cases v <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem erased_order (v : V) : ∀ r : Cell, ∀ i : V,
    eraseBit v (pair (hook v r)) i ≤ pair r i := by
  fin_cases v <;> decide +kernel
end PEqualNP.Outside.L_meta_17685
namespace PEqualNP.Outside.L_meta_17685
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.HeptadCover PEqualNP.GenericRejection
/-- Run gates on a wire list: the fold inside `Circuit.wires`. -/
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

/-- The allowed gates: AND, OR, NOT reading at most two wires. -/
def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

/-- The support of a gate: the union of the supports of the wires it reads. -/
def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

/-- The supports of all wires, starting from the supports `L` of the wires present. -/
def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

/-- The supports of the input wires: input `i` has support `{i}`. -/
def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

/-- Wire lists `w`, `w'` (for the inputs `x`, `y`) agree on every wire whose support `x` and
`y` agree on. -/
def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

/-- Any set `W` of wires has a joint support of size at most `t + |W|`. -/
def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this


def E (f : (V → Bool) → Bool) : Finset Cell :=
  Finset.univ.filter fun r => r.1 ∉ singerLines3 r.2 ∧ f (pair r)=true

theorem allUsed (f : (V → Bool) → Bool)
    (pos : ∀ p l : I, p ∈ singerLines3 l → f (pair (p,l))=true)
    (mon : ∀ x y : V → Bool, x ≤ y → f x = true → f y = true)
    (small : (E f).card ≤ 35) (v : V) :
    ∃ x : V → Bool, f (eraseBit v x) ≠ f x := by
  classical
  by_contra! no
  have sub : off v ⊆ E f := by
    intro r hr
    obtain ⟨non,yes⟩ := (Finset.mem_filter.mp hr).2
    have value := pos _ _ yes
    have low : f (eraseBit v (pair (hook v r))) = true := (no _).trans value
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,non,mon _ _ (erased_order v r) low⟩
  have bound := Finset.card_le_card sub
  rw [thirtySix] at bound
  omega

theorem earlyIndex {C : Circuit} {a : Nat} (hm : Monotone2 C)
    (ha : a < 26+C.size)
    (pos : RightOnIncidentPairs singerLines3 (⟨C.gates,a⟩ : Circuit))
    (small : ({r : Cell | r.1 ∉ singerLines3 r.2 ∧ PEqualNP.LowMerge.wireVal C (incidenceInput {r.1} {r.2}) a = true} : Finset Cell).card ≤ 35) :
    50 ≤ a := by
  let n := a+1-26
  let pre := C.gates.take n
  let f := fun x : V → Bool => (wiresFrom pre (List.ofFn x)).getD a false
  have hread (x : V → Bool) : (C.wires (List.ofFn x)).getD a false = f x := by
    change (Mono.wf C.gates _).getD a false = (Mono.wf (C.gates.take n) _).getD a false
    conv_lhs => rw [← List.take_append_drop n C.gates]
    apply Mono.wf_prefix
    rw [List.length_ofFn,List.length_take]
    change a < 26 + min n C.gates.length
    change a < 26 + C.gates.length at ha
    dsimp [n]
    omega
  have pairVal (r : Cell) : PEqualNP.LowMerge.wireVal C (incidenceInput {r.1} {r.2}) a = f (pair r) := by
    simpa only [pair,List.ofFn_fin_append,incidenceInput,PEqualNP.LowMerge.wireVal] using hread (pair r)
  have good : ∀ p l : I, p ∈ singerLines3 l → f (pair (p,l))=true := by
    intro p l h
    rw [← pairVal]
    exact pos l p h
  have monoF : ∀ x y : V → Bool, x ≤ y → f x=true → f y=true := by
    intro x y ord
    rw [← hread,← hread]
    exact Mono.cmono (⟨C.gates,a⟩ : Circuit) hm 26 x y ord
  have hs : (E f).card ≤ 35 := by
    simpa only [E, pairVal] using small
  let S := (suppsFrom pre (inputSupps 26)).getD a ∅
  have hall : ∀ i : V, i ∈ S := by
    intro i
    by_contra miss
    obtain ⟨x,diff⟩ := allUsed f good monoF hs i
    apply diff
    apply (agree_wiresFrom (eraseBit i x) x pre _ _ _ (agree_inputs _ _)).2.2 a
    intro j hj
    have ne : j ≠ i := fun eq => miss (eq ▸ hj)
    simp [eraseBit,ne]
  have he : S.card = 26 := by rw [Finset.eq_univ_of_forall hall]; simp
  have oks : ∀ g ∈ pre, Ok g := by
    intro g hg
    have data := hm g (List.mem_of_mem_take hg)
    exact ⟨by rcases data.1 with h | h <;> simp_all [Set.mem_insert_iff,Set.mem_singleton_iff],data.2⟩
  have cost := cnt_suppsFrom pre 0 (inputSupps 26) oks cnt_inputs {a}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, Nat.zero_add] at cost
  change S.card ≤ pre.length+1 at cost
  rw [he] at cost
  have hs' : pre.length ≤ n := by simp [pre,List.length_take]
  dsimp [n] at hs'
  omega

end PEqualNP.Outside.L_meta_17685

namespace PEqualNP.Outside.L_meta_17685.Corner
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    change wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) = _
    rw [ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

def run : List Gate → ℕ → (ℕ → Bool) → ℕ → Bool
  | [], _, x => x
  | g :: gs, t, x => run gs (t + 1) (Function.update x t (g.op.eval (g.inputs.map x)))

theorem run_eq (gs : List Gate) : ∀ w : List Bool, ∀ i,
    (wiresFrom gs w).getD i false = run gs w.length (fun j => w.getD j false) i := by
  induction gs with
  | nil => intro w i; rfl
  | cons g gs ih =>
    intro w i
    change (wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).getD i false = _
    rw [ih, List.length_append, List.length_singleton, run]
    congr 2; funext j
    rw [getD_snoc, Function.update_apply]

theorem oneEach_len {n m : ℕ} (u : Fin n) (v : Fin m) : (oneEach u v).length = n + m := by
  simp [oneEach]

theorem oneEach_getD {n m : ℕ} (u : Fin n) (v : Fin m) (i : ℕ) :
    (oneEach u v).getD i false = decide (i = u.val ∨ i = n + v.val) := by
  have hu := u.isLt; have hv := v.isLt
  unfold oneEach
  by_cases h1 : i < n
  · rw [List.getD_append _ _ _ _ (by simp [h1])]
    simp [List.getD_eq_getElem?_getD, h1, Fin.ext_iff]
    omega
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_ofFn]
    by_cases h2 : i < n + m
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, show i - n < m by omega,
        ↓reduceDIte, Option.getD_some, Fin.ext_iff, decide_eq_decide]
      omega
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      simp only [false_eq_decide_iff]; omega

def GateAon (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def GateMono (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

def effective (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

theorem gate_effective (g : Gate) (x : ℕ → Bool) :
    g.op.eval (g.inputs.map x) = g.op.eval ((effective g).map x) := by
  rcases g with ⟨op, is⟩
  cases op <;> cases is <;> rfl

def Dep (F : (ℕ → Bool) → Bool) (N : Finset ℕ) : Prop :=
  ∀ x y : ℕ → Bool, (∀ i ∈ N, x i = y i) → F x = F y

/-! ### Part 2: Read-once formulas & backward circuit analysis -/

inductive Form where
  | var : ℕ → Form
  | not : Form → Form
  | and : Form → Form → Form
  | or  : Form → Form → Form

def Form.eval (x : ℕ → Bool) : Form → Bool
  | .var w   => x w
  | .not f   => !(f.eval x)
  | .and l r => l.eval x && r.eval x
  | .or  l r => l.eval x || r.eval x

def Form.vars : Form → Finset ℕ
  | .var w   => {w}
  | .not f   => f.vars
  | .and l r => l.vars ∪ r.vars
  | .or  l r => l.vars ∪ r.vars

def Form.nots : Form → ℕ
  | .var _   => 0
  | .not f   => f.nots + 1
  | .and l r => l.nots + r.nots
  | .or  l r => l.nots + r.nots

def Form.bins : Form → ℕ
  | .var _   => 0
  | .not f   => f.bins
  | .and l r => l.bins + r.bins + 1
  | .or  l r => l.bins + r.bins + 1

def Form.ReadOnce : Form → Prop
  | .var _   => True
  | .not f   => f.ReadOnce
  | .and l r => l.ReadOnce ∧ r.ReadOnce ∧ Disjoint l.vars r.vars
  | .or  l r => l.ReadOnce ∧ r.ReadOnce ∧ Disjoint l.vars r.vars

theorem Form.vars_card_of_readOnce : ∀ {f : Form}, f.ReadOnce → f.vars.card = f.bins + 1 := by
  intro f
  induction f with
  | var _ => intro _; simp [Form.vars, Form.bins]
  | not f ih => intro h; exact ih h
  | and l r ihl ihr =>
      rintro ⟨hl, hr, hd⟩
      simp only [Form.vars, Form.bins, Finset.card_union_of_disjoint hd]
      have h1 := ihl hl; have h2 := ihr hr; omega
  | or l r ihl ihr =>
      rintro ⟨hl, hr, hd⟩
      simp only [Form.vars, Form.bins, Finset.card_union_of_disjoint hd]
      have h1 := ihl hl; have h2 := ihr hr; omega

theorem Form.eval_congr (f : Form) : ∀ (x y : ℕ → Bool),
    (∀ i ∈ f.vars, x i = y i) → f.eval x = f.eval y := by
  induction f with
  | var w => intro x y h; exact h w (by simp [Form.vars])
  | not f ih => intro x y h; simp [Form.eval, ih x y h]
  | and l r ihl ihr =>
      intro x y h; simp only [Form.eval]
      rw [ihl x y (fun i hi => h i (Finset.mem_union_left _ hi)),
          ihr x y (fun i hi => h i (Finset.mem_union_right _ hi))]
  | or l r ihl ihr =>
      intro x y h; simp only [Form.eval]
      rw [ihl x y (fun i hi => h i (Finset.mem_union_left _ hi)),
          ihr x y (fun i hi => h i (Finset.mem_union_right _ hi))]

def Form.subst (f : Form) (t : ℕ) (sub : Form) : Form :=
  match f with
  | .var w   => if w = t then sub else .var w
  | .not f'  => .not (f'.subst t sub)
  | .and l r => .and (l.subst t sub) (r.subst t sub)
  | .or  l r => .or  (l.subst t sub) (r.subst t sub)

theorem Form.eval_subst (t : ℕ) (sub : Form) (f : Form) (x : ℕ → Bool) :
    (f.subst t sub).eval x = f.eval (Function.update x t (sub.eval x)) := by
  induction f with
  | var w => by_cases h : w = t <;> simp [Form.subst, Form.eval, Function.update, h]
  | not f ih => simp [Form.subst, Form.eval, ih]
  | and l r ihl ihr => simp [Form.subst, Form.eval, ihl, ihr]
  | or l r ihl ihr => simp [Form.subst, Form.eval, ihl, ihr]

theorem Form.subst_id_of_notMem (t : ℕ) (sub : Form) {f : Form} (h : t ∉ f.vars) : f.subst t sub = f := by
  induction f with
  | var w =>
      have : w ≠ t := fun e => h (by simp [Form.vars, e])
      simp [Form.subst, this]
  | not f ih => simp [Form.subst, ih h]
  | and l r ihl ihr =>
      simp only [Form.vars, Finset.mem_union, not_or] at h
      simp [Form.subst, ihl h.1, ihr h.2]
  | or l r ihl ihr =>
      simp only [Form.vars, Finset.mem_union, not_or] at h
      simp [Form.subst, ihl h.1, ihr h.2]

theorem Form.subst_props (t : ℕ) (sub : Form) (hsub : sub.ReadOnce) :
    ∀ {f : Form}, f.ReadOnce → t ∈ f.vars → Disjoint (f.vars.erase t) sub.vars →
      (f.subst t sub).ReadOnce ∧
      (f.subst t sub).vars = f.vars.erase t ∪ sub.vars ∧
      (f.subst t sub).nots = f.nots + sub.nots := by
  intro f
  induction f with
  | var w =>
    intro _ ht _
    have hwt : w = t := by simp [Form.vars] at ht; exact ht.symm
    subst hwt
    simp [Form.subst, Form.vars, Form.nots, hsub]
  | not f ih =>
    intro hro ht hdis
    obtain ⟨r1, r2, r3⟩ := ih hro ht hdis
    exact ⟨r1, r2, by simp [Form.subst, Form.nots, r3]; omega⟩
  | and l r ihl ihr =>
    intro ⟨hl, hr, hlr⟩ ht hdis
    simp only [Form.vars, Finset.mem_union] at ht
    rcases ht with htl | htr
    · have htr_not : t ∉ r.vars := fun h => Finset.disjoint_left.1 hlr htl h
      have hsubr : r.subst t sub = r := Form.subst_id_of_notMem t sub htr_not
      have hdis_l : Disjoint (l.vars.erase t) sub.vars :=
        hdis.mono_left (Finset.erase_subset_erase t Finset.subset_union_left)
      have hdis_rs : Disjoint r.vars sub.vars := by
        refine hdis.mono_left (fun x hx => Finset.mem_erase.2 ⟨fun (e : x = t) => htr_not (e ▸ hx), Finset.mem_union_right _ hx⟩)
      obtain ⟨ro1, v1, n1⟩ := ihl hl htl hdis_l
      refine ⟨⟨ro1, by rw [hsubr]; exact hr, ?_⟩, ?_, ?_⟩
      · rw [v1, hsubr]
        exact Finset.disjoint_union_left.2 ⟨hlr.mono_left (Finset.erase_subset _ _), hdis_rs.symm⟩
      · simp only [Form.subst, Form.vars, v1, hsubr]
        ext x; simp only [Finset.mem_union, Finset.mem_erase]
        by_cases hxt : x = t
        · subst hxt; simp [htr_not]
        · tauto
      · simp [Form.subst, Form.nots, hsubr, n1]; omega
    · have htl_not : t ∉ l.vars := fun h => Finset.disjoint_left.1 hlr h htr
      have hsubl : l.subst t sub = l := Form.subst_id_of_notMem t sub htl_not
      have hdis_r : Disjoint (r.vars.erase t) sub.vars :=
        hdis.mono_left (Finset.erase_subset_erase t Finset.subset_union_right)
      have hdis_ls : Disjoint l.vars sub.vars := by
        refine hdis.mono_left (fun x hx => Finset.mem_erase.2 ⟨fun (e : x = t) => htl_not (e ▸ hx), Finset.mem_union_left _ hx⟩)
      obtain ⟨ro2, v2, n2⟩ := ihr hr htr hdis_r
      refine ⟨⟨by rw [hsubl]; exact hl, ro2, ?_⟩, ?_, ?_⟩
      · rw [v2, hsubl]
        exact Finset.disjoint_union_right.2 ⟨hlr.mono_right (Finset.erase_subset _ _), hdis_ls⟩
      · simp only [Form.subst, Form.vars, v2, hsubl]
        ext x; simp only [Finset.mem_union, Finset.mem_erase]
        by_cases hxt : x = t
        · subst hxt; simp [htl_not]
        · tauto
      · simp [Form.subst, Form.nots, hsubl, n2]; omega
  | or l r ihl ihr =>
    intro ⟨hl, hr, hlr⟩ ht hdis
    simp only [Form.vars, Finset.mem_union] at ht
    rcases ht with htl | htr
    · have htr_not : t ∉ r.vars := fun h => Finset.disjoint_left.1 hlr htl h
      have hsubr : r.subst t sub = r := Form.subst_id_of_notMem t sub htr_not
      have hdis_l : Disjoint (l.vars.erase t) sub.vars :=
        hdis.mono_left (Finset.erase_subset_erase t Finset.subset_union_left)
      have hdis_rs : Disjoint r.vars sub.vars := by
        refine hdis.mono_left (fun x hx => Finset.mem_erase.2 ⟨fun (e : x = t) => htr_not (e ▸ hx), Finset.mem_union_right _ hx⟩)
      obtain ⟨ro1, v1, n1⟩ := ihl hl htl hdis_l
      refine ⟨⟨ro1, by rw [hsubr]; exact hr, ?_⟩, ?_, ?_⟩
      · rw [v1, hsubr]
        exact Finset.disjoint_union_left.2 ⟨hlr.mono_left (Finset.erase_subset _ _), hdis_rs.symm⟩
      · simp only [Form.subst, Form.vars, v1, hsubr]
        ext x; simp only [Finset.mem_union, Finset.mem_erase]
        by_cases hxt : x = t
        · subst hxt; simp [htr_not]
        · tauto
      · simp [Form.subst, Form.nots, hsubr, n1]; omega
    · have htl_not : t ∉ l.vars := fun h => Finset.disjoint_left.1 hlr h htr
      have hsubl : l.subst t sub = l := Form.subst_id_of_notMem t sub htl_not
      have hdis_r : Disjoint (r.vars.erase t) sub.vars :=
        hdis.mono_left (Finset.erase_subset_erase t Finset.subset_union_right)
      have hdis_ls : Disjoint l.vars sub.vars := by
        refine hdis.mono_left (fun x hx => Finset.mem_erase.2 ⟨fun (e : x = t) => htl_not (e ▸ hx), Finset.mem_union_left _ hx⟩)
      obtain ⟨ro2, v2, n2⟩ := ihr hr htr hdis_r
      refine ⟨⟨by rw [hsubl]; exact hl, ro2, ?_⟩, ?_, ?_⟩
      · rw [v2, hsubl]
        exact Finset.disjoint_union_right.2 ⟨hlr.mono_right (Finset.erase_subset _ _), hdis_ls⟩
      · simp only [Form.subst, Form.vars, v2, hsubl]
        ext x; simp only [Finset.mem_union, Finset.mem_erase]
        by_cases hxt : x = t
        · subst hxt; simp [htl_not]
        · tauto
      · simp [Form.subst, Form.nots, hsubl, n2]; omega

/-- Monotone backward analysis: `N.card ≤ 1 + gs.length`, and equality yields a read-once plain `Form`. -/
theorem back_mono (o : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, GateMono g) :
    ∀ t, ∃ N : Finset ℕ, N.card ≤ 1 + gs.length ∧ Dep (fun x => run gs t x o) N ∧
      (N.card = 1 + gs.length → ∃ f : Form, f.ReadOnce ∧ f.nots = 0 ∧ f.vars = N ∧
        ∀ x, run gs t x o = f.eval x) := by
  induction gs with
  | nil =>
    intro t
    exact ⟨{o}, by simp, fun x y h => h o (by simp),
      fun _ => ⟨.var o, trivial, rfl, rfl, fun _ => rfl⟩⟩
  | cons g gs ih =>
    intro t
    have hg0 := hg g (by simp)
    obtain ⟨N, hc, hd, hf⟩ := ih (fun g' h => hg g' (List.mem_cons_of_mem _ h)) (t + 1)
    by_cases ht : t ∈ N
    · refine ⟨N.erase t ∪ g.inputs.toFinset, ?_, ?_, ?_⟩
      · have h1 := Finset.card_union_le (N.erase t) g.inputs.toFinset
        have h2 := Finset.card_erase_of_mem ht
        have h3 := List.toFinset_card_le g.inputs
        have h4 : 0 < N.card := Finset.card_pos.2 ⟨_, ht⟩
        have h5 := hg0.2
        rw [List.length_cons]; omega
      · intro x y h
        refine hd _ _ fun i hi => ?_
        by_cases hit : i = t
        · subst hit; simp only [Function.update_self]
          congr 1; apply List.map_congr_left
          intro a ha; exact h a (Finset.mem_union_right _ (List.mem_toFinset.2 ha))
        · simp only [Function.update_of_ne hit]
          exact h i (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hit, hi⟩))
      · intro heq
        rw [List.length_cons] at heq
        have h1 := Finset.card_union_add_card_inter (N.erase t) g.inputs.toFinset
        have h2 := Finset.card_erase_of_mem ht
        have h3 := List.toFinset_card_le g.inputs
        have h4 : 0 < N.card := Finset.card_pos.2 ⟨_, ht⟩
        have h5 := hg0.2
        have hN : N.card = 1 + gs.length := by omega
        have hI : (N.erase t ∩ g.inputs.toFinset).card = 0 := by omega
        have hT : g.inputs.toFinset.card = 2 := by omega
        have hL : g.inputs.length = 2 := by omega
        obtain ⟨p, q, hpq⟩ := List.length_eq_two.1 hL
        rw [hpq] at hT hI
        have hne : p ≠ q := by rintro rfl; simp at hT
        have hdis : Disjoint (N.erase t) ({p, q} : Finset ℕ) := by
          rw [Finset.disjoint_iff_inter_eq_empty]
          simpa using Finset.card_eq_zero.1 hI
        obtain ⟨f, fro, fn0, fvs, fev⟩ := hf hN
        have hop := hg0.1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
        rcases hop with hop | hop
        · let sub : Form := .and (.var p) (.var q)
          have hsub_ro : sub.ReadOnce := ⟨trivial, trivial, Finset.disjoint_singleton.2 hne⟩
          have hsub_v : sub.vars = ({p, q} : Finset ℕ) := by ext; simp [sub, Form.vars]
          obtain ⟨ro', v', n'⟩ := Form.subst_props t sub hsub_ro fro (fvs ▸ ht) (by rw [fvs, hsub_v]; exact hdis)
          refine ⟨f.subst t sub, ro', by simp [n', fn0, sub, Form.nots], ?_, fun x => ?_⟩
          · rw [v', fvs, hsub_v, hpq]; ext; simp
          · rw [Form.eval_subst, ← fev]; simp [run, hop, hpq, GateOp.eval, sub, Form.eval]
        · let sub : Form := .or (.var p) (.var q)
          have hsub_ro : sub.ReadOnce := ⟨trivial, trivial, Finset.disjoint_singleton.2 hne⟩
          have hsub_v : sub.vars = ({p, q} : Finset ℕ) := by ext; simp [sub, Form.vars]
          obtain ⟨ro', v', n'⟩ := Form.subst_props t sub hsub_ro fro (fvs ▸ ht) (by rw [fvs, hsub_v]; exact hdis)
          refine ⟨f.subst t sub, ro', by simp [n', fn0, sub, Form.nots], ?_, fun x => ?_⟩
          · rw [v', fvs, hsub_v, hpq]; ext; simp
          · rw [Form.eval_subst, ← fev]; simp [run, hop, hpq, GateOp.eval, sub, Form.eval]
    · refine ⟨N, by rw [List.length_cons]; omega, ?_, fun heq => by rw [List.length_cons] at heq; omega⟩
      intro x y h
      refine hd _ _ fun i hi => ?_
      have hit : i ≠ t := fun e => ht (e ▸ hi)
      simp only [Function.update_of_ne hit]; exact h i hi

/-- Full `FanInTwo` backward analysis: either `gs` is equivalent to a plain `Monotone2` gate list
of no larger size, OR `|N| ≤ gs.length` with equality yielding a read-once 1-NOT `Form`! -/
abbrev V := Fin 4
abbrev B := BitVec 8
def raw : V → B := ![49,194,84,168]
abbrev State := Finset V × B
def bank : List State := [(∅,0),({0},0),({0},49),({1},0),({1},194),({0,1},0),({0,1},49),({0,1},194),({0,1},243),({2},0),({2},84),({0,2},0),({0,2},16),({0,2},49),({0,2},84),({0,2},117),({1,2},0),({1,2},64),({1,2},84),({1,2},194),({1,2},214),({0,1,2},0),({0,1,2},16),({0,1,2},49),({0,1,2},64),({0,1,2},80),({0,1,2},84),({0,1,2},113),({0,1,2},117),({0,1,2},194),({0,1,2},210),({0,1,2},214),({0,1,2},243),({0,1,2},247),({3},0),({3},168),({0,3},0),({0,3},32),({0,3},49),({0,3},168),({0,3},185),({1,3},0),({1,3},128),({1,3},168),({1,3},194),({1,3},234),({0,1,3},0),({0,1,3},32),({0,1,3},49),({0,1,3},128),({0,1,3},160),({0,1,3},168),({0,1,3},177),({0,1,3},185),({0,1,3},194),({0,1,3},226),({0,1,3},234),({0,1,3},243),({0,1,3},251),({2,3},0),({2,3},84),({2,3},168),({2,3},252),({0,2,3},0),({0,2,3},16),({0,2,3},32),({0,2,3},48),({0,2,3},49),({0,2,3},84),({0,2,3},116),({0,2,3},117),({0,2,3},168),({0,2,3},184),({0,2,3},185),({0,2,3},252),({0,2,3},253),({1,2,3},0),({1,2,3},64),({1,2,3},84),({1,2,3},128),({1,2,3},168),({1,2,3},192),({1,2,3},194),({1,2,3},212),({1,2,3},214),({1,2,3},232),({1,2,3},234),({1,2,3},252),({1,2,3},254),({0,1,2,3},0),({0,1,2,3},16),({0,1,2,3},32),({0,1,2,3},48),({0,1,2,3},49),({0,1,2,3},64),({0,1,2,3},80),({0,1,2,3},84),({0,1,2,3},96),({0,1,2,3},113),({0,1,2,3},116),({0,1,2,3},117),({0,1,2,3},128),({0,1,2,3},144),({0,1,2,3},160),({0,1,2,3},168),({0,1,2,3},177),({0,1,2,3},184),({0,1,2,3},185),({0,1,2,3},192),({0,1,2,3},194),({0,1,2,3},210),({0,1,2,3},212),({0,1,2,3},214),({0,1,2,3},226),({0,1,2,3},232),({0,1,2,3},234),({0,1,2,3},240),({0,1,2,3},241),({0,1,2,3},242),({0,1,2,3},243),({0,1,2,3},244),({0,1,2,3},245),({0,1,2,3},246),({0,1,2,3},247),({0,1,2,3},248),({0,1,2,3},249),({0,1,2,3},250),({0,1,2,3},251),({0,1,2,3},252),({0,1,2,3},253),({0,1,2,3},254),({0,1,2,3},255)]

set_option maxRecDepth 3000 in
theorem start : ((∅,0):State)∈bank ∧ ∀i:V,(({i},raw i):State)∈bank := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem combine : ∀ a∈bank,∀ b∈bank,Disjoint a.1 b.1 →
    (a.1∪b.1,a.2 &&& b.2)∈bank ∧ (a.1∪b.1,a.2 ||| b.2)∈bank := by decide +kernel
theorem reject : ∀ a∈bank,a.2 ≠ 112 := by decide +kernel
def support (z : V→Nat) (f : Form) := Finset.univ.filter (fun i => z i ∈ f.vars)
noncomputable def input (z : V→Nat) (w : Nat) : B :=
  if h : ∃ i, z i=w then raw (Classical.choose h) else 0
noncomputable def word (z : V→Nat) : Form → B
  | .var w => input z w
  | .not _ => 0
  | .and f g => word z f &&& word z g
  | .or f g => word z f ||| word z g
theorem parts (z : V→Nat) (f g : Form) (hd : Disjoint f.vars g.vars) :
    Disjoint (support z f) (support z g) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  exact (Finset.disjoint_left.mp hd) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
theorem merge (z : V→Nat) (f g : Form) :
    support z (.and f g) = support z f ∪ support z g := by ext i;simp [support,Form.vars]
theorem reads (z : V→Nat) (hz : Function.Injective z) (f : Form) (ro : f.ReadOnce) (hn : f.nots=0) :
    (support z f,word z f)∈bank := by
  classical
  induction f with
  | var w =>
    by_cases h : ∃i,z i=w
    · let j := Classical.choose h
      have key : z j=w := Classical.choose_spec h
      have hs : support z (.var w)={j} := by
        ext i
        simp only [support,Form.vars,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        rw [←key]
        exact hz.eq_iff
      rw [hs]; exact (show (({j},input z w):State)∈bank from by simp only [input,dif_pos h];exact start.2 j)
    · have hs : support z (.var w)=∅ := by
        ext i
        simp only [support,Form.vars,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Finset.notMem_empty,iff_false]
        exact fun e=>h ⟨_,e⟩
      rw [hs]; change ((∅,input z w):State)∈bank; rw [input,dif_neg h]; exact start.1
  | not f ih => simp [Form.nots] at hn
  | and f g ih jh =>
    obtain ⟨hf,hg,hd⟩ := ro
    change f.nots+g.nots=0 at hn
    rw [merge]; exact (combine _ (ih hf (by omega)) _ (jh hg (by omega)) (parts z f g hd)).1
  | or f g ih jh =>
    obtain ⟨hf,hg,hd⟩ := ro
    change f.nots+g.nots=0 at hn
    change (support z (.and f g), word z f ||| word z g)∈bank
    rw [merge]
    exact (combine _ (ih hf (by omega)) _ (jh hg (by omega)) (parts z f g hd)).2
theorem noCorner (z : V→Nat) (hz : Function.Injective z) (f : Form) (ro : f.ReadOnce) (hn : f.nots=0) :
    word z f ≠112 := reject _ (reads z hz f ro hn)
theorem word_get (z : V→Nat) (f : Form) (hn : f.nots=0) (t : Nat) :
    (word z f).getLsbD t = f.eval (fun w=>(input z w).getLsbD t) := by
  induction f with
  | var w => rfl
  | not f ih => simp [Form.nots] at hn
  | and f g ih jh =>
    change f.nots+g.nots=0 at hn
    simp [word,Form.eval,ih (by omega),jh (by omega)]
  | or f g ih jh =>
    change f.nots+g.nots=0 at hn
    simp [word,Form.eval,ih (by omega),jh (by omega)]

def F (C : Circuit) (n : Nat) (x : Nat → Bool) := run C.gates n x C.output
def Sensitive (K : Finset Nat) (C : Circuit) (n : Nat) :=
  ∀ i∈K,∃ x y : Nat→Bool, F C n x ≠ F C n y ∧ ∀w,w≠i → x w=y w
theorem physicalPrice (C : Circuit) (hm : Monotone2 C) (n : Nat) (K : Finset Nat)
    (sensitive : Sensitive K C n) (z : V→Nat) (hz : Function.Injective z)
    (corner : ∀ t : Fin 8, F C n (fun w=>(input z w).getLsbD t.val) = (112:B).getLsbD t.val) :
    K.card ≤ C.size := by
  obtain ⟨N,hn,hd,eq⟩ := back_mono C.output C.gates hm n
  have sub : K⊆N := by
    intro i hi
    obtain ⟨x,y,diff,agree⟩ := sensitive i hi
    by_contra h
    exact diff (hd x y (fun w hw=>agree w (fun e=>h (e ▸ hw))))
  have bound := Finset.card_le_card sub
  by_contra! fail
  change C.gates.length<K.card at fail
  obtain ⟨f,hf,nn,_,sim⟩ := eq (by omega)
  apply noCorner z hz f hf nn
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [word_get z f nn i,←sim]
  exact corner ⟨i,hi⟩
end PEqualNP.Outside.L_meta_17685.Corner

namespace PEqualNP.Outside.L_meta_17685
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.HeptadCover PEqualNP.GenericRejection

abbrev J := Fin 3
def point (t : I) (i : J) : I := t + ![0,1,4] i
def line (t : I) (j : J) : I := t + ![1,4,0] j
def diagonal (t : I) (i : J) : I × I := (point t i,line t i)
def val (C : Circuit) (a : Nat) (p l : I) : Bool :=
  PEqualNP.LowMerge.wireVal C (incidenceInput {p} {l}) a
def leaks (C : Circuit) (a : Nat) : Finset (I × I) :=
  Finset.univ.filter fun r => r.1 ∉ singerLines3 r.2 ∧ val C a r.1 r.2 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shape : ∀ t : I, ∀ i j : J, point t i ∈ singerLines3 (line t j) ↔ i≠j := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem separate : ∀ t u : I, ∀ i j : J, diagonal t i = diagonal u j → t=u := by decide +kernel

theorem cleanCrown (C : Circuit) (a : Nat)
    (small : (leaks C a).card≤12)
    (good : RightOnIncidentPairs singerLines3 (⟨C.gates,a⟩ : Circuit)) :
    ∃ t : I, ∀ i j : J, val C a (point t i) (line t j) = decide (i≠j) := by
  classical
  have clean : ∃ t : I, ∀ i : J, diagonal t i ∉ leaks C a := by
    by_contra! bad
    choose idx hi using bad
    let f (t : I) := diagonal t (idx t)
    have inj : Function.Injective f := fun t u eq => separate t u _ _ eq
    have bound := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=leaks C a) f
      (fun i _ => hi i) inj.injOn
    simp only [Finset.card_univ,Fintype.card_fin] at bound
    omega
  obtain ⟨t,ht⟩ := clean
  refine ⟨t,fun i j => ?_⟩
  by_cases eq : i=j
  · subst j
    simp only [ne_eq,not_true_eq_false,decide_false]
    cases hv : val C a (point t i) (line t i) with
    | false => rfl
    | true =>
      exact False.elim (ht i (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,fun h => ((shape t i i).mp h) rfl,hv⟩))
  · simp only [decide_eq_true eq]
    exact good _ _ ((shape t i j).mpr eq)
end PEqualNP.Outside.L_meta_17685
namespace PEqualNP.Outside.L_meta_17685
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.HeptadCover PEqualNP.GenericRejection
def z (t : I) (i : Fin 4) : Nat :=
  ![(point t 0).val,(point t 1).val,13+(line t 2).val,13+(line t 1).val] i
def obs (t : I) (b : Fin 8) (w : Nat) : Bool :=
  decide (∃ i : Fin 4, z t i = w ∧ (Corner.raw i).getLsbD b.val = true)
def hit (b : Fin 8) : J × J := ![(0,0),(1,1),(2,2),(1,1),(0,2),(0,1),(1,2),(1,1)] b
def cell (t : I) (b : Fin 8) := (point t (hit b).1,line t (hit b).2)
set_option maxRecDepth 8192 in
theorem zinj : ∀ t : I, ∀ i j : Fin 4, z t i = z t j → i=j := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem probe_order : ∀ t : I, ∀ b : Fin 8, ∀ w : V,
  obs t b w.val ≤ pair (cell t b) w := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem probe_hits : ∀ t : I, ∀ b : Fin 8, 4≤b.val → ∀ w : V,
  obs t b w.val = pair (cell t b) w := by decide +kernel
theorem probe_bits : ∀ b : Fin 8, decide ((hit b).1≠(hit b).2) = (112:Corner.B).getLsbD b.val := by decide +kernel
theorem bits_low : ∀ b : Fin 8, b.val<4 → (112:Corner.B).getLsbD b.val=false := by decide +kernel
theorem inLookup (t : I) (b : Fin 8) (w : Nat) :
    (Corner.input (z t) w).getLsbD b.val=obs t b w := by
  classical
  by_cases ex : ∃ i,z t i=w
  · obtain ⟨i, rfl⟩ := ex
    have e : ∃ j,z t j=z t i := ⟨i,rfl⟩
    have eq := zinj t _ i (Classical.choose_spec e)
    have only : (∃ j : Fin 4, z t j=z t i ∧ (Corner.raw j).getLsbD b.val=true) ↔ (Corner.raw i).getLsbD b.val=true :=
      ⟨fun ⟨j,hj,hb⟩ => (zinj t j i hj) ▸ hb, fun hb => ⟨i,rfl,hb⟩⟩
    simp [Corner.input,e,eq,obs,only]
  · simp [Corner.input,ex,obs,show ∀ j,z t j≠w from fun j hj => ex ⟨j,hj⟩]

theorem padded (x : V → Bool) (w : Nat) : (List.ofFn x).getD w false = if h:w<26 then x ⟨w,h⟩ else false := by
  by_cases h:w<26 <;> simp [List.getD_eq_getElem?_getD,h]
theorem fiftyOne (C : Circuit) (a : Nat) (hm : Monotone2 C) (ha : a<26+C.size)
    (good : RightOnIncidentPairs singerLines3 (⟨C.gates,a⟩ : Circuit)) (small : (leaks C a).card≤12) : 51≤a := by
  classical
  let n := a+1-26
  let T : Circuit := ⟨C.gates.take n,a⟩
  let f (x : V → Bool) := (T.wires (List.ofFn x)).getD a false
  have tm : Monotone2 T := fun g hg => hm g (List.mem_of_mem_take hg)
  have same (x : V → Bool) : (C.wires (List.ofFn x)).getD a false = f x := by
    change (Mono.wf C.gates _).getD a false = (Mono.wf (C.gates.take n) _).getD a false
    conv_lhs => rw [← List.take_append_drop n C.gates]
    apply Mono.wf_prefix
    rw [List.length_ofFn,List.length_take]
    change a < 26 + min n C.gates.length
    change a < 26 + C.gates.length at ha
    dsimp [n]; omega
  have physical (x : V → Bool) : f x = Corner.F T 26 (fun j => (List.ofFn x).getD j false) := by
    simpa only [List.length_ofFn] using Corner.run_eq T.gates (List.ofFn x) T.output
  have pv (r : Cell) : val C a r.1 r.2 = f (pair r) := by
    simpa only [val,pair,List.ofFn_fin_append,incidenceInput,PEqualNP.LowMerge.wireVal] using same (pair r)
  have mono : ∀ x y : V → Bool, x ≤ y → f x=true → f y=true := Mono.cmono T tm 26
  have hs : (E f).card ≤ 35 := by
    have h : E f = leaks C a := by simp only [E,leaks,pv]
    rw [h]; omega
  have sens : Corner.Sensitive (Finset.range 26) T 26 := by
    intro i hi
    let v : V := ⟨i,Finset.mem_range.mp hi⟩
    have pos (p l : I) (hp : p∈singerLines3 l) : f (pair (p,l))=true := (pv (p,l)).symm.trans (good l p hp)
    obtain ⟨x,diff⟩ := allUsed f pos mono hs v
    refine ⟨fun w => (List.ofFn (eraseBit v x)).getD w false, fun w => (List.ofFn x).getD w false, ?_, ?_⟩
    · exact (fun eq => diff ((physical _).trans (eq.trans (physical _).symm)))
    · intro w ne
      rw [padded,padded]
      split
      · simp only [eraseBit,if_neg (fun (e : (⟨w,by assumption⟩ : V)=v) => ne (congrArg Fin.val e))]
      · rfl
  obtain ⟨t,h⟩ := cleanCrown C a small good
  have hv (b : Fin 8) : f (pair (cell t b)) = (112:Corner.B).getLsbD b.val := by
    rw [←pv]
    exact (h _ _).trans (probe_bits b)
  have nine (b : Fin 8) : f (fun w => obs t b w.val) = (112:Corner.B).getLsbD b.val := by
    by_cases hb : 4≤b.val
    · exact (congrArg f (funext (probe_hits t b hb))).trans (hv b)
    · rw [bits_low b (by omega)]
      cases he : f (fun w => obs t b w.val) with
      | false => rfl
      | true =>
        have bad := mono _ _ (probe_order t b) he
        rw [hv,bits_low b (by omega)] at bad
        contradiction
  have fit (b : Fin 8) : Corner.F T 26 (fun w => (Corner.input (z t) w).getLsbD b.val) = (112:Corner.B).getLsbD b.val := by
    rw [←nine b,physical]
    congr 1
    funext w
    rw [inLookup,padded]
    split
    · rfl
    · rename_i hi
      have none : ∀ i,z t i ≠ w := by
        intro i
        have bound : ∀ u : I, ∀ j : Fin 4,z u j < 26 := by decide +kernel
        have := bound t i
        omega
      simp [obs,none]
  have paid := Corner.physicalPrice T tm 26 _ sens (z t) (zinj t) fit
  simp only [Finset.card_range] at paid
  change 26≤(C.gates.take n).length at paid
  have maxlen : (C.gates.take n).length ≤ n := by simp [List.length_take]
  dsimp [n] at maxlen
  omega
end PEqualNP.Outside.L_meta_17685
