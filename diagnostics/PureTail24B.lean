import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18950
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

end PlaneOrdered
namespace Plane
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev V := Fin 13
abbrev Board := Finset V × Finset V
def Inc (p l : V) := (p.val+l.val)%13 ∈ ([0,1,3,9] : List Nat)
def independent (z : Board) := ∀ p ∈ z.1, ∀ l ∈ z.2, ¬Inc p l
def hit (z : Board) := ∃ p ∈ z.1, ∃ l ∈ z.2, Inc p l
def vec (z : Board) (i : Fin 26) : Bool :=
  if i.val<13 then decide (Fin.ofNat 13 i.val ∈ z.1) else decide (Fin.ofNat 13 i.val ∈ z.2)
def tap (C : Circuit) (i : Nat) (z : Board) := (C.wires (List.ofFn (vec z))).getD i false
theorem isInd {z : Board} : independent z ↔ ¬hit z := by
  constructor
  · rintro h ⟨p,hp,l,hl,ed⟩
    exact h p hp l hl ed
  · intro h p hp l hl ed
    exact h ⟨p,hp,l,hl,ed⟩
theorem tapMono {C : Circuit} (hc : Monotone2 C) (i : Nat) {z w : Board} (h : z ≤ w) :
    tap C i z=true → tap C i w=true := by
  apply PlaneOrdered.cmono (⟨C.gates,i⟩ : Circuit) hc 26
  intro j
  by_cases hj : j.val<13
  · simp only [vec,hj,if_true,Bool.le_iff_imp,decide_eq_true_eq]
    exact fun hx => h.1 hx
  · simp only [vec,hj,if_false,Bool.le_iff_imp,decide_eq_true_eq]
    exact fun hx => h.2 hx
def positives (C : Circuit) (i j : Nat) := ∀ p l : V, Inc p l →
  tap C i ({p},{l})=true ∧ tap C j ({p},{l})=true
def negatives (C : Circuit) (i j : Nat) := ∀ z, Maximal independent z →
  tap C i z=false ∨ tap C j z=false
def exactPair (C : Circuit) (i j : Nat) := ∀ z, (tap C i z=true ∧ tap C j z=true) ↔ hit z
def dirty (C : Circuit) (i : Nat) := ∃ z, independent z ∧ tap C i z=true
def splitAt (C : Circuit) (i j : Nat) := ∃ z, Maximal independent z ∧ tap C i z=true ∧ tap C j z=false
theorem pair_exact {C : Circuit} {i j} (hc : Monotone2 C) :
    (positives C i j ∧ negatives C i j) ↔ exactPair C i j := by
  constructor
  · rintro ⟨hp,hn⟩ z
    constructor
    · rintro ⟨hi,hj⟩
      by_contra he
      obtain ⟨w,hw,hm⟩ := Finite.exists_le_maximal (p:=independent) (isInd.mpr he)
      have a := tapMono hc i hw hi
      have b := tapMono hc j hw hj
      rcases hn w hm with h | h <;> simp_all
    · rintro ⟨p,hp',l,hl',e⟩
      have hz : (({p},{l}) : Board) ≤ z := ⟨Finset.singleton_subset_iff.mpr hp', Finset.singleton_subset_iff.mpr hl'⟩
      exact ⟨tapMono hc i hz (hp p l e).1,tapMono hc j hz (hp p l e).2⟩
  · intro e
    constructor
    · intro p l h
      exact (e _).mpr ⟨p,by simp,l,by simp,h⟩
    · intro z hm
      cases a : tap C i z
      · exact Or.inl rfl
      · right
        cases b : tap C j z
        · rfl
        · exact (isInd.mp hm.1 ((e z).mp ⟨a,b⟩)).elim
theorem split_dirty {C : Circuit} {i j} (hc : Monotone2 C) (ex : exactPair C i j) :
    splitAt C i j ↔ dirty C i := by
  constructor
  · rintro ⟨z,hz,h,_⟩
    exact ⟨z,hz.1,h⟩
  · rintro ⟨z,hz,h⟩
    obtain ⟨w,hw,hm⟩ := Finite.exists_le_maximal (p:=independent) hz
    have a := tapMono hc i hw h
    refine ⟨w,hm,a,?_⟩
    cases b : tap C j w
    · rfl
    · exact (isInd.mp hm.1 ((ex w).mp ⟨a,b⟩)).elim
theorem upperFace {C : Circuit} {i j : Nat} (ex : exactPair C i j) (hc : Monotone2 C)
    {z : Board} (hz : Maximal independent z) (hi : tap C i z=true) {w : Board} (hw : z ≤ w) :
    tap C j w=true ↔ z ≠ w := by
  have ai := tapMono hc i hw hi
  constructor
  · intro aj heq
    subst w
    exact isInd.mp hz.1 ((ex z).mp ⟨hi,aj⟩)
  · intro h
    suffices how : hit w from ((ex w).mpr how).2
    by_contra hn
    exact h (le_antisymm hw (hz.2 (isInd.mpr hn) hw))
theorem tapInRange {C : Circuit} {i : Nat} {z : Board} (h : tap C i z=true) : i<26+C.size := by
  by_contra! he
  have le : (C.wires (List.ofFn (vec z))).length ≤ i := by
    change (PlaneOrdered.wf C.gates (List.ofFn (vec z))).length ≤ i
    rw [PlaneOrdered.wf_len,List.length_ofFn]
    exact he
  have bad := List.getD_eq_default (C.wires (List.ofFn (vec z))) false le
  unfold tap at h
  rw [bad] at h
  contradiction
end Plane
end PEqualNP.Outside.L_meta_18950

namespace PEqualNP.Outside.L_meta_18950.Plane
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- An accepted face of either physical tap forces exactness of the other tap on the full cofactor.
instance incidenceDecision (p l : V) : Decidable (Inc p l) := by unfold Inc; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem forbidSquare : ∀ p q a b : V, p≠q → a≠b → Inc p a → Inc q a → Inc p b → ¬ Inc q b := by
  decide +kernel

theorem diagonalCover (r : V) (S P L : Finset V) (h : ∀ p∈S, p∈P ∨ r-p∈L) :
    S.card ≤ P.card+L.card := by
  have sub : (S \ P).image (fun p => r-p) ⊆ L := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    exact (h p (Finset.mem_sdiff.mp hp).1).resolve_left (Finset.mem_sdiff.mp hp).2
  have inj : Function.Injective (fun p : V => r-p) := by
    intro p q eq
    simpa using congrArg (fun z : V => r-z) eq
  have ar := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at ar
  have ab := Finset.card_sdiff_add_card_inter S P
  have ip : S ∩ P ⊆ P := fun _ h => (Finset.mem_inter.mp h).2
  have cd := Finset.card_le_card ip
  omega


theorem smallRectangle {R S : Finset V} (rect : ∀p∈R, ∀l∈S,Inc p l) :
    R.card≤1 ∨ S.card≤1 := by
  by_contra! h
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp h.1
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp h.2
  exact forbidSquare p q a b pq ab (rect p hp a ha) (rect q hq a ha) (rect p hp b hb) (rect q hq b hb)

theorem solePoint {R : Finset V} (small : R.card≤1) : ∃ a : V, ∀p∈R,p=a := by
  by_cases ne : R.Nonempty
  · obtain ⟨a,ha⟩ := ne
    refine ⟨a,fun p hp => ?_⟩
    by_contra no
    have z := Finset.one_lt_card.mpr ⟨p,hp,a,ha,no⟩
    omega
  · exact ⟨0,fun p hp => (ne ⟨p,hp⟩).elim⟩

theorem diagZero : ∀p : V, Inc p (0-p) := by decide +kernel

theorem removeOne {R S P L : Finset V} (ra : R.card≤1)
    (cover : ∀p l, Inc p l → (p∈R ∧ l∈S) ∨ p∈P ∨ l∈L) : 12 ≤ P.card+L.card := by
  obtain ⟨a,h⟩ := solePoint ra
  let K := (Finset.univ : Finset V).erase a
  have count : K.card = 12 := by simp [K,Finset.card_erase_of_mem]
  have cc := diagonalCover 0 K P L (fun p hp => (cover p (0-p) (diagZero p)).resolve_left (by
    rintro ⟨pr,_⟩
    exact (Finset.mem_erase.mp hp).1 (h p pr)))
  omega

theorem joinedStarCover {R S P L : Finset V} (rect : ∀p∈R, ∀l∈S, Inc p l)
    (cover : ∀p l, Inc p l → (p∈R ∧ l∈S) ∨ p∈P ∨ l∈L) : 12 ≤ P.card+L.card := by
  rcases smallRectangle rect with pr|lr
  · exact removeOne pr cover
  · have f : 12≤L.card+P.card := removeOne (R:=S) (S:=R) lr (fun l p ed => by
      have r := cover p l (by simpa only [Inc,Nat.add_comm] using ed)
      rcases r with ⟨hp,hl⟩|hp|hl
      · exact Or.inl ⟨hl,hp⟩
      · exact Or.inr (Or.inr hp)
      · exact Or.inr (Or.inl hl))
    omega

theorem uncoveredDiagonal {R S P L : Finset V} {r : V} (hitDiag : ∀p, Inc p (r-p))
    (hole : ∀p∈R, r-p∉S) (cover : ∀p l, Inc p l → (p∈R ∧ l∈S) ∨ p∈P ∨ l∈L) :
    13≤P.card+L.card := by
  have c := diagonalCover r Finset.univ P L (fun p _ =>
    (cover p (r-p) (hitDiag p)).resolve_left (fun h => hole p h.1 h.2))
  simpa using c
end PEqualNP.Outside.L_meta_18950.Plane

namespace Tail18950
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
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


def output {n : Nat} (gs : List Gate) (a : Nat) (x : Fin n → Bool) :=
  (wiresFrom gs (List.ofFn x)).getD a false

theorem pairSupport {n : Nat} {gs : List Gate} {a b : Nat} (ok : ∀g∈gs, Ok g)
    (Q : Finset (Fin n)) (each : ∀i∈Q, ∃ x y : Fin n → Bool,
      (∀j, j≠i → x j=y j) ∧ (output gs a x && output gs b x) ≠ (output gs a y && output gs b y)) :
    Q.card ≤ gs.length+2 := by
  classical
  let supp := suppsFrom gs (inputSupps n)
  let W : Finset Nat := {a,b}
  have inc : Q ⊆ W.biUnion (fun k => supp.getD k ∅) := by
    intro i hi
    by_contra no
    obtain ⟨x,y,away,ne⟩ := each i hi
    have equal (k : Nat) (hk : k∈W) : output gs k x=output gs k y := by
      apply (agree_wiresFrom x y gs _ _ _ (agree_inputs _ _)).2.2 k
      intro j hj
      exact away j (fun eq => no (Finset.mem_biUnion.mpr ⟨k,hk,eq ▸ hj⟩))
    exact ne (by rw [equal a (by simp [W]),equal b (by simp [W])])
  have c := cnt_suppsFrom gs 0 (inputSupps n) ok cnt_inputs W
  have sel := Finset.card_le_card inc
  have wc : W.card ≤ 2 := by
    calc
      W.card ≤ ({b} : Finset Nat).card+1 := Finset.card_insert_le (a:=a) (s:={b})
      _ = 2 := by simp
  change (W.biUnion (fun k => supp.getD k ∅)).card ≤ 0+gs.length+W.card at c
  omega

abbrev V := Fin 13
def I (p l : V) := (p.val+l.val)%13 ∈ ([0,1,3,9] : List Nat)
instance incidenceDec (p l : V) : Decidable (I p l) := by unfold I; infer_instance
def sensed (P : Finset V) : Finset V := Finset.univ.filter fun l => ∃ p∈P,I p l
set_option maxHeartbeats 0 in
theorem fullNeighbors : sensed Finset.univ=Finset.univ := by decide +kernel
set_option maxHeartbeats 0 in
theorem holeNeighbors : ∀l : V, sensed (Finset.univ.filter fun p => ¬I p l)=Finset.univ.erase l := by decide +kernel
end Tail18950

namespace PEqualNP.Outside.L_meta_18950.Plane
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Flag := V × V
def flags : Finset Flag := Finset.univ.filter fun f => Inc f.1 f.2
def pencilP (p : V) := flags.filter fun f => f.1=p
def pencilL (l : V) := flags.filter fun f => f.2=l
set_option maxHeartbeats 0 in
theorem planeCounts : flags.card=52 ∧ ∀v, (pencilP v).card=4 ∧ (pencilL v).card=4 := by decide +kernel
def opposite (l : V) := Finset.univ.filter fun p => Inc p l
def reward (S : Finset V) := flags.filter fun f => f.1∈S ∧ S⊆opposite f.2

theorem rewardLe (S : Finset V) : (reward S).card≤4 := by
  by_cases one : S.card≤1
  · obtain ⟨p,hp⟩ := solePoint one
    have inc : reward S ⊆ pencilP p := by
      intro f hf
      have r := Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨r.1,hp _ r.2.1⟩
    exact (Finset.card_le_card inc).trans_eq ((planeCounts.2 p).1)
  · by_cases ne : (reward S).Nonempty
    · obtain ⟨f,hf⟩ := ne
      obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge one)
      have ed {g : Flag} (h : g∈reward S) {v : V} (hv : v∈S) : Inc v g.2 :=
        (Finset.mem_filter.mp ((Finset.mem_filter.mp h).2.2 hv)).2
      have inc : reward S ⊆ pencilL f.2 := by
        intro g hg
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).1,?_⟩
        by_contra neq
        exact forbidSquare p q g.2 f.2 pq neq (ed hg hp) (ed hg hq) (ed hf hp) (ed hf hq)
      exact (Finset.card_le_card inc).trans_eq ((planeCounts.2 f.2).2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
      decide

def obligations : Finset (Bool × Flag) := (Finset.univ : Finset Bool) ×ˢ flags
def earns (v : Bool × Finset V) : Finset (Bool × Flag) :=
  (reward v.2).image (fun f => (v.1,f))
theorem cutCapacity {n : Nat} (ports : Fin n → Bool × Finset V) (Q : Finset (Fin n))
    (full : obligations ⊆ Q.biUnion (fun i => earns (ports i))) : 26≤Q.card := by
  have count : obligations.card=104 := by simp [obligations,planeCounts.1]
  have any (i : Fin n) : (earns (ports i)).card ≤ 4 :=
    (Finset.card_image_le).trans (rewardLe _)
  have bound : 104 ≤ Q.card*4 := calc
    104 = obligations.card := count.symm
    _ ≤ (Q.biUnion (fun i => earns (ports i))).card := Finset.card_le_card full
    _ ≤ ∑ i ∈ Q,(earns (ports i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Q,(4 : Nat) := Finset.sum_le_sum (fun i _ => any i)
    _ = Q.card*4 := by simp
  omega
end PEqualNP.Outside.L_meta_18950.Plane

namespace PEqualNP.Outside.L_meta_18950.Plane
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def orSet (S A : Finset V) : Bool := decide (∃ v∈S,v∈A)
def leftTest (f : Flag) : Finset V := (opposite f.2)ᶜ
def rightTest (f : Flag) : Finset V := insert f.1 (leftTest f)
def probe (side : Bool) (f : Flag) (P : Finset V) : Board :=
  if side then ({f.2},P) else (P,{f.2})
theorem incSymm {p l : V} (h : Inc p l) : Inc l p := by simpa only [Inc,Nat.add_comm] using h

theorem changesTest {f : Flag} (hf : f∈flags) (side : Bool) :
    ¬hit (probe side f (leftTest f)) ∧ hit (probe side f (rightTest f)) := by
  have ed : Inc f.1 f.2 := (Finset.mem_filter.mp hf).2
  have avoid {v} (hv : v∈leftTest f) : ¬Inc v f.2 := by
    intro bad
    exact Finset.mem_compl.mp hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩)
  cases side
  · constructor
    · rintro ⟨p,hp,l,hl,h⟩
      have same : l=f.2 := Finset.mem_singleton.mp hl
      exact avoid hp (same ▸ h)
    · exact ⟨f.1,Finset.mem_insert_self _ _,f.2,Finset.mem_singleton_self _,ed⟩
  · constructor
    · rintro ⟨p,hp,l,hl,h⟩
      have same : p=f.2 := Finset.mem_singleton.mp hp
      exact avoid hl (incSymm (same ▸ h))
    · exact ⟨f.2,Finset.mem_singleton_self _,f.1,Finset.mem_insert_self _ _,incSymm ed⟩

theorem earnsTest {S : Finset V} {f : Flag} (hf : f∈flags)
    (changed : orSet S (leftTest f) ≠ orSet S (rightTest f)) : f∈reward S := by
  have monot : orSet S (leftTest f)=true → orSet S (rightTest f)=true := by
    simp only [orSet,decide_eq_true_eq]
    rintro ⟨v,hv,h⟩
    exact ⟨v,hv,Finset.mem_insert_of_mem h⟩
  have low : ¬∃v∈S,v∈leftTest f := by
    intro h
    have a : orSet S (leftTest f)=true := decide_eq_true h
    exact changed (a.trans (monot a).symm)
  have high : orSet S (rightTest f)=true := by
    cases b : orSet S (rightTest f)
    · have a : orSet S (leftTest f)=false := decide_eq_false low
      exact (changed (a.trans b.symm)).elim
    · rfl
  obtain ⟨p,ps,pr⟩ := of_decide_eq_true high
  have pe : p=f.1 := (Finset.mem_insert.mp pr).resolve_right (fun pl => low ⟨p,ps,pl⟩)
  refine Finset.mem_filter.mpr ⟨hf,pe ▸ ps,?_⟩
  intro v hv
  by_contra bad
  exact low ⟨v,hv,Finset.mem_compl.mpr bad⟩

def presented (v : Bool × Finset V) (z : Board) :=
  if v.1 then orSet v.2 z.2 else orSet v.2 z.1

theorem accounted {side : Bool} {f : Flag} {v : Bool × Finset V} (hf : f∈flags)
    (changeRead : presented v (probe side f (leftTest f)) ≠ presented v (probe side f (rightTest f))) :
    (side,f)∈earns v := by
  obtain ⟨s,S⟩ := v
  cases s <;> cases side <;> simp only [presented,probe,Bool.false_eq_true,if_false,if_true,not_true_eq_false] at changeRead
  all_goals first | contradiction | exact Finset.mem_image.mpr ⟨f,earnsTest hf changeRead,rfl⟩

theorem physicalTail24 {n : Nat} (ports : Fin n → Bool × Finset V) (gs : List Gate) (a b : Nat)
    (ok : ∀g∈gs,Tail18950.Ok g)
    (correct : ∀ z : Board, (Tail18950.output gs a (fun j => presented (ports j) z) &&
          Tail18950.output gs b (fun j => presented (ports j) z))=true ↔ hit z) : 24≤gs.length := by
  classical
  let W : Finset Nat := {a,b}
  let supp := Tail18950.suppsFrom gs (Tail18950.inputSupps n)
  let Q := W.biUnion (fun i => supp.getD i ∅)
  have cov : obligations ⊆ Q.biUnion (fun j => earns (ports j)) := by
    rintro ⟨side,f⟩ hm
    have hf : f∈flags := (Finset.mem_product.mp hm).2
    let u := probe side f (leftTest f)
    let v := probe side f (rightTest f)
    let x := fun j => presented (ports j) u
    let y := fun j => presented (ports j) v
    have pos := (correct v).2 (changesTest hf side).2
    have neg := (changesTest hf side).1
    by_contra no
    have equal (k : Nat) (hk : k∈W) : Tail18950.output gs k x=Tail18950.output gs k y := by
      apply (Tail18950.agree_wiresFrom x y gs _ _ _ (Tail18950.agree_inputs _ _)).2.2 k
      intro j hj
      by_contra diff
      have jq : j∈Q := Finset.mem_biUnion.mpr ⟨k,hk,hj⟩
      exact no (Finset.mem_biUnion.mpr ⟨j,jq,accounted hf diff⟩)
    apply neg
    apply (correct u).1
    change (Tail18950.output gs a x && Tail18950.output gs b x)=true
    rw [equal a (by simp [W]),equal b (by simp [W])]
    exact pos
  have amount := cutCapacity ports Q cov
  have c := Tail18950.cnt_suppsFrom gs 0 (Tail18950.inputSupps n) ok Tail18950.cnt_inputs W
  change Q.card ≤ 0+gs.length+W.card at c
  have wc : W.card≤2 := calc
    W.card ≤ ({b} : Finset Nat).card+1 := Finset.card_insert_le (a:=a) (s:={b})
    _ = 2 := by simp
  omega
end PEqualNP.Outside.L_meta_18950.Plane
