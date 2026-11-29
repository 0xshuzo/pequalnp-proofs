import PEqualNP.Outside.L_meta_9752



namespace WordAtlas9829
abbrev V := Fin 24
abbrev I := Fin 26
abbrev W := I × I
def readI (x : V → Bool) (v : I) : Bool := if h : v.val < 24 then x ⟨v.val,h⟩ else decide (v.val = 24)
def joinW (x : V → Bool) (e : W) : Bool := readI x e.1 && readI x e.2
def code (e : W) := min e.1.val e.2.val * 26 + max e.1.val e.2.val
def digits (k : Nat) : W := (Fin.ofNat 26 (k/26), Fin.ofNat 26 (k%26))
theorem splitCode : ∀ a b : I, digits (code (a,b)) = (a,b) ∨ digits (code (a,b)) = (b,a) := by decide +kernel
theorem rebuild (e : W) (x : V → Bool) : joinW x (digits (code e)) = joinW x e := by
  obtain ⟨a,b⟩ := e
  rcases splitCode a b with h|h <;> rw [h] <;> simp [joinW,Bool.and_comm]
def packed : List W → Nat
  | [] => 0
  | t::ts => if t.1.val = 25 ∨ t.2.val = 25 then packed ts else (1 <<< code t) ||| packed ts
theorem occurs (ts : List W) (k : Nat) :
    (packed ts).testBit k = true ↔ ∃ t∈ts, (t.1.val ≠ 25 ∧ t.2.val ≠ 25) ∧ code t=k := by
  induction ts with
  | nil => simp [packed]
  | cons a ts ih =>
    by_cases dead : a.1.val = 25 ∨ a.2.val = 25
    · rw [packed,if_pos dead,ih]
      constructor
      · rintro ⟨t,ht,h,e⟩; exact ⟨t,List.mem_cons_of_mem _ ht,h,e⟩
      · rintro ⟨t,ht,h,e⟩
        rcases List.mem_cons.mp ht with rfl|ht
        · exact False.elim (dead.elim h.1 h.2)
        · exact ⟨t,ht,h,e⟩
    · simp only [packed,if_neg dead,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
      constructor
      · rintro (eq|⟨t,ht,h,e⟩)
        · exact ⟨a,by simp,not_or.mp dead,eq⟩
        · exact ⟨t,List.mem_cons_of_mem _ ht,h,e⟩
      · rintro ⟨t,ht,h,e⟩
        rcases List.mem_cons.mp ht with rfl|ht
        · exact Or.inl e
        · exact Or.inr ⟨t,ht,h,e⟩
def poly (ws : List W) (x : V → Bool) := ws.any (joinW x)
theorem liveOf (x : V → Bool) (t : W) (h : joinW x t = true) : t.1.val ≠ 25 ∧ t.2.val ≠ 25 := by
  have bad (i : I) (e : i.val = 25) : readI x i = false := by simp [readI,e]
  constructor
  · intro e; simp [joinW,bad _ e] at h
  · intro e; simp [joinW,bad _ e] at h
theorem oneDir {ws vs : List W} (h : packed ws = packed vs) (x : V → Bool) :
    poly ws x = true → poly vs x = true := by
  intro p
  obtain ⟨t,mem,ht⟩ := List.any_eq_true.mp p
  have present := (occurs ws (code t)).mpr ⟨t,mem,liveOf x t ht,rfl⟩
  rw [h] at present
  obtain ⟨s,ins,_,eqn⟩ := (occurs vs (code t)).mp present
  apply List.any_eq_true.mpr
  refine ⟨s,ins,?_⟩
  rw [← rebuild s x, eqn, rebuild t x, ht]
theorem equalPoly {ws vs : List W} (h : packed ws = packed vs) (x : V → Bool) : poly ws x = poly vs x :=
  Bool.eq_iff_iff.mpr ⟨oneDir h x,oneDir h.symm x⟩
end WordAtlas9829
namespace WordAtlas9829
def promote (i : V) : I := ⟨i.val,by omega⟩
def fetch (x : V → Bool) (i : V) : readI x (promote i) = x i := by simp [readI,promote,i.isLt]
def constant (b : Bool) : I := if b then 24 else 25
theorem getConst (x : V → Bool) (b : Bool) : readI x (constant b) = b := by cases b <;> rfl
def plug (p : V) (b : Bool) (i : I) : I := if i.val = p.val then constant b else i
theorem plugRead (x : V → Bool) (p : V) (b : Bool) (i : I) :
    readI x (plug p b i) = readI (Function.update x p b) i := by
  by_cases h : i.val = p.val
  · have small : i.val < 24 := h ▸ p.isLt
    have idn : (⟨i.val,small⟩ : V) = p := Fin.ext h
    rw [plug,if_pos h,getConst]
    simp [readI,small,idn]
  · rw [plug,if_neg h]
    unfold readI
    split
    · rename_i sm
      have hne : (⟨i.val,sm⟩ : V) ≠ p := fun e => h (congrArg Fin.val e)
      rw [Function.update_of_ne hne]
    · rfl
def perm (s : V → V) (i : I) : I := if h : i.val < 24 then promote (s ⟨i.val,h⟩) else i
theorem permRead (x : V → Bool) (s : V → V) (i : I) :
    readI x (perm s i) = readI (x ∘ s) i := by
  by_cases h : i.val < 24
  · rw [perm,dif_pos h,fetch]; simp [readI,h]
  · simp [readI,perm,h]
def mapped (s : I → I) (ws : List W) := ws.map (fun e => (s e.1,s e.2))
theorem mappedEval (ws : List W) (s : I → I) (x y : V → Bool)
    (h : ∀ i, readI x (s i) = readI y i) : poly (mapped s ws) x = poly ws y := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (readI x (s a.1) && readI x (s a.2) || poly (mapped s ws) x) =
      (readI y a.1 && readI y a.2 || poly ws y)
    rw [h,h,ih]
def fromEdges (es : List (V × V)) : List W := es.map fun e => (promote e.1,promote e.2)
theorem fromEval (es : List (V × V)) (x : V → Bool) :
    poly (fromEdges es) x = es.any (fun e => x e.1 && x e.2) := by
  induction es with
  | nil => rfl
  | cons a ws ih =>
    change (readI x (promote a.1) && readI x (promote a.2) || poly (fromEdges ws) x) = _
    rw [fetch,fetch,ih]; rfl
end WordAtlas9829

namespace PEqualNP.MetaComplexity.Helpers

open PEqualNP.CircuitLowerBounds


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


theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]


def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp

end PEqualNP.MetaComplexity.Helpers




namespace PEqualNP.MetaComplexity.Helpers

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp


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


def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L


def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}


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


theorem dep_lower (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : n ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  omega

end PEqualNP.MetaComplexity.Helpers




namespace PEqualNP.MetaComplexity.Helpers

open PEqualNP.CircuitLowerBounds


def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]


def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]


inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)


def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]


def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega


theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj


def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2


def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp


theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp


theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end PEqualNP.MetaComplexity.Helpers




namespace PEqualNP.MetaComplexity.Helpers

open PEqualNP.CircuitLowerBounds



theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Stat.const false) = Stat.const b :=
  getD_snoc_len _ _ _ _ (by simp)


theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Stat.const b ∈ ins) : ∃ c, (simplify op m ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]


theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false) = Stat.const c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
  rw [hnone]; simp


def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Stat.const false) = Stat.const c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Stat.const false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩



theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega


theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj




theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Stat.const false) ≠ Stat.const c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Stat.const false) = Stat.const b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Stat.const false)
      = Stat.const b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1


theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      ((elim n gs (initStats n b, [])).1.getD C.output (Stat.const false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) ≠ Stat.const c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) with
  | const c => exact absurd hst (hout b c)
  | wire j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this




def par (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)

theorem par_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    par (n + 1) (Fin.snoc y b) = xor (par n y) b := by
  unfold par
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  generalize (∑ i : Fin n, if y i = true then 1 else 0) = S
  have h := Nat.mod_two_eq_zero_or_one S
  cases b <;> rcases h with h | h <;> simp [Nat.add_mod, h]


theorem par_lower : ∀ (n : ℕ) (c : Bool) (s : ℕ),
    HasCircuitSize (n + 1) (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) c) s →
      2 * n ≤ s := by
  intro n
  induction n with
  | zero => intro c s _; omega
  | succ n ih =>
    intro c s h
    have hdep : ∃ x : Fin (n + 1 + 1) → Bool,
        (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c)
          (Function.update x (Fin.last (n + 1)) (!x (Fin.last (n + 1))))
        ≠ (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) x := by
      refine ⟨Fin.snoc (fun _ => false) false, ?_⟩
      simp only [Fin.snoc_last, Fin.update_snoc_last, par_snoc]
      simp
    have hnc : ∀ b : Bool, ∃ y y' : Fin (n + 1) → Bool,
        (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) (Fin.snoc y b)
        ≠ (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) (Fin.snoc y' b) := by
      intro b
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      simp only [par_snoc]
      simp
    obtain ⟨b, s', hs, h'⟩ := gate_elim_two (n + 1) _ s hdep hnc h
    have e : (fun y : Fin (n + 1) → Bool =>
          (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) (Fin.snoc y b))
        = fun y : Fin (n + 1) → Bool => xor (par (n + 1) y) (xor b c) := by
      funext y
      show xor (par (n + 1 + 1) (Fin.snoc y b)) c = _
      rw [par_snoc]
      cases par (n + 1) y <;> cases b <;> cases c <;> rfl
    rw [e] at h'
    have := ih _ _ h'
    omega


theorem parity_lower : ∀ (n s : ℕ),
    HasCircuitSize n (fun x : Fin n → Bool =>
      decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)) s →
    2 * (n - 1) ≤ s := by
  intro n s h
  cases n with
  | zero => omega
  | succ n =>
    have e : (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false)
        = fun x : Fin (n + 1) → Bool =>
          decide ((Finset.univ.filter fun i : Fin (n + 1) => x i = true).card % 2 = 1) := by
      funext x
      simp [par]
    have h' : HasCircuitSize (n + 1)
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) s := by
      rw [e]; exact h
    have := par_lower n false s h'
    omega

end PEqualNP.MetaComplexity.Helpers




namespace PEqualNP.MetaComplexity.Helpers

open PEqualNP.CircuitLowerBounds




def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])


def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g

theorem CleanGate.nok {m : ℕ} {g : Gate} (h : CleanGate m g) : NOk g := by
  rcases h with ⟨h1, j, _, h2⟩ | ⟨h1 | h1, j, k, _, _, h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inr rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h

theorem CleanGate.lt {m : ℕ} {g : Gate} (h : CleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  intro a ha
  rcases h with ⟨_, j, hj, h2⟩ | ⟨_, j, k, hj, hk, h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha; exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk

theorem clean_nok (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, s.Valid m) :
    ∀ g ∈ (simplify op m ins).1, CleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl, _, ?_, rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg

theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h


theorem clean_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro w acc _ _ h; exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv' : Inv n y (wiresFrom [g] w) (elimStep n acc g) :=
      inv_elim n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp' : (acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)[p]? = some g' := hp
    by_cases hlt : p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0, hmem⟩ := toList_getElem? _ _ _ hp'
      have hpl : p = acc.2.length := by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem


def HasClean (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (o : ℕ), CleanL n gs ∧ gs.length ≤ s ∧
    ∀ x : Fin n → Bool, (wiresFrom gs (List.ofFn x)).getD o false = f x


def idStats (n : ℕ) : List Stat := List.ofFn (fun i : Fin n => Stat.wire i)

theorem inv_id (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (idStats n, []) := by
  refine ⟨by simp [idStats], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [idStats, hlt, Stat.Valid, Stat.val, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [idStats]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩


theorem clean_of (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) : HasClean n f s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  have hok : ∀ g ∈ C.gates, Ok g := ok
  set acc := elim n C.gates (idStats n, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ hok (inv_id n y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y)) = f y := by
    intro y
    rw [((hinv y).2 C.output).2, ← hev y]; rfl
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    refine ⟨acc.2, j, ?_, ?_, ?_⟩
    · exact clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) C.gates _ _ hok
        (inv_id n _) (by intro p g hp; simp at hp)
    · have := elim_len n C.gates (idStats n, [])
      rw [← hacc] at this
      simp only [List.length_nil, zero_add] at this
      omega
    · intro y
      have := hval y
      rw [hst] at this
      exact this



theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp


def statAt (n : ℕ) (i : Fin (n + 1)) (b : Bool) : List Stat :=
  List.ofFn (Fin.insertNth i (Stat.const b) (fun k : Fin n => Stat.wire k) : Fin (n + 1) → Stat)

theorem statAt_length (n : ℕ) (i : Fin (n + 1)) (b : Bool) : (statAt n i b).length = n + 1 := by
  simp [statAt]

theorem statAt_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) :
    (statAt n i b).getD i (Stat.const false) = Stat.const b := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_same]

theorem statAt_above (n : ℕ) (i : Fin (n + 1)) (b : Bool) (k : Fin n) :
    (statAt n i b).getD (i.succAbove k) (Stat.const false) = Stat.wire k := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_succAbove]

theorem inv_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool))
      (statAt n i b, []) := by
  refine ⟨by simp [statAt], ?_⟩
  have key : ∀ j : Fin (n + 1),
      ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false := by
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · rw [statAt_at, getD_ofFn, Fin.insertNth_apply_same]
      exact ⟨trivial, rfl⟩
    · rw [statAt_above, getD_ofFn, Fin.insertNth_apply_succAbove]
      refine ⟨?_, ?_⟩
      · show (k : ℕ) < n + 0
        have := k.isLt
        omega
      · show (List.ofFn y).getD k false = y k
        exact getD_ofFn n y false k
  intro j
  by_cases hlt : j < n + 1
  · exact key ⟨j, hlt⟩
  · show ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false
    rw [List.getD_eq_default _ _ (by rw [statAt_length]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩


def stF (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Stat :=
  (elim n gs (statAt n i b, [])).1.getD a (Stat.const false)

theorem stF_self (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) :
    stF n gs i b i = Stat.const b := by
  show (elim n gs (statAt n i b, [])).1.getD i (Stat.const false) = _
  rw [elim_getD n i _ gs _ (by
    show (i : ℕ) < (statAt n i b).length
    rw [statAt_length]; exact i.isLt)]
  exact statAt_at n i b



theorem split_at {α : Type} : ∀ (l : List α) (p : ℕ) (g : α), l[p]? = some g →
    ∃ pre post, l = pre ++ g :: post ∧ pre.length = p := by
  intro l
  induction l with
  | nil => intro p g h; simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[], l, rfl, rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre, post, rfl, rfl⟩ := ih p g h
      exact ⟨x :: pre, post, rfl, rfl⟩

theorem elim_split_getD (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a ≤ acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elimStep n (elim n pre acc) g).1.getD a d := by
  rw [elim_append, elim_cons, elim_getD n a d post _ (by
    show a < ((elim n pre acc).1 ++ [_]).length
    rw [List.length_append, elim_fst_len, List.length_singleton]; omega)]

theorem elim_split_getD_lt (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a < acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elim n pre acc).1.getD a d := by
  rw [elim_split_getD n pre g post acc a d (le_of_lt h)]
  show ((elim n pre acc).1 ++ [_]).getD a d = _
  exact getD_snoc_ne _ _ _ _ (by rw [elim_fst_len]; omega)


theorem const_of_read (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hg : NOk g) (a : ℕ) (ha : a ∈ g.inputs)
    (hlt : a < acc.1.length + p)
    (hc : (elim n gs acc).1.getD a (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elim n gs acc).1.getD (acc.1.length + p) (Stat.const false) = Stat.const c := by
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  rw [elim_split_getD_lt n pre g post acc a _ hlt] at hc
  obtain ⟨c, hc'⟩ := elimStep_const n (elim n pre acc) g hg a ha hc
  refine ⟨c, ?_⟩
  rw [elim_split_getD n pre g post acc _ _ (le_refl _)]
  rw [elim_fst_len] at hc'
  exact hc'


theorem elim_count (n : ℕ) (acc : List Stat × List Gate) : ∀ gs : List Gate,
    (∀ g ∈ gs, NOk g) → ∀ S : Finset ℕ,
    (∀ p ∈ S, ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, a < acc.1.length + p ∧
        ∃ c, (elim n gs acc).1.getD a (Stat.const false) = Stat.const c) →
      (elim n gs acc).2.length + S.card ≤ acc.2.length + gs.length := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ S hS
    have hE : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨g, hg, _⟩ := hS p hp
      simp at hg
    subst hE
    simp [elim]
  | append_singleton gs g ih =>
    intro hok S hS
    have hstep : elim n (gs ++ [g]) acc = elimStep n (elim n gs acc) g := by
      rw [elim_append]; rfl
    have hpre : ∀ (a : ℕ) (d : Stat), a < acc.1.length + gs.length →
        (elim n (gs ++ [g]) acc).1.getD a d = (elim n gs acc).1.getD a d :=
      fun a d h => elim_split_getD_lt n gs g [] acc a d h
    have hok' : ∀ g' ∈ gs, NOk g' := fun g' h => hok g' (List.mem_append_left _ h)
    have ih' := ih hok' (S.erase gs.length) (by
      intro p hp
      obtain ⟨hne, hpS⟩ := Finset.mem_erase.1 hp
      obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS p hpS
      have hpl : p < gs.length := by
        obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.1 hg'
        rw [List.length_append, List.length_singleton] at h1
        omega
      rw [List.getElem?_append_left hpl] at hg'
      rw [hpre a _ (by omega)] at hc
      exact ⟨g', hg', a, ha, hlt, c, hc⟩)
    rw [hstep, List.length_append, List.length_singleton]
    by_cases hin : gs.length ∈ S
    · obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS _ hin
      have hgg : g' = g := by
        rw [List.getElem?_concat_length] at hg'
        exact (Option.some.inj hg').symm
      subst hgg
      rw [hpre a _ hlt] at hc
      have h2 := elimStep_none n (elim n gs acc) g' (hok g' (by simp)) a ha c hc
      have hcard := Finset.card_erase_of_mem hin
      have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨_, hin⟩
      omega
    · have h2 : (elimStep n (elim n gs acc) g).2.length ≤ (elim n gs acc).2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + (elim n gs acc).2.length)
          (g.inputs.map fun i => (elim n gs acc).1.getD i (Stat.const false))).1
        omega
      rw [Finset.erase_eq_of_notMem hin] at ih'
      omega




theorem supp_B (m : ℕ) (i : Fin m) (B : ℕ → Prop) (hi : B i) : ∀ gs : List Gate,
    (∀ p g, gs[p]? = some g → ¬ B (m + p) → ∀ a ∈ g.inputs, ¬ B a) →
    ∀ j, ¬ B j → i ∉ (suppsFrom gs (inputSupps m)).getD j ∅ := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ j hj
    show i ∉ (inputSupps m).getD j ∅
    by_cases hlt : j < m
    · rw [inputSupps_getD m j hlt, Finset.mem_singleton]
      intro e
      apply hj
      have e' : (i : ℕ) = j := congrArg Fin.val e
      rw [← e']; exact hi
    · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp
  | append_singleton gs g ih =>
    intro h j hj
    have ih' := ih (fun p g' hp => h p g' (by
      obtain ⟨hpl, _⟩ := List.getElem?_eq_some_iff.1 hp
      rw [List.getElem?_append_left hpl]; exact hp))
    have hs : suppsFrom (gs ++ [g]) (inputSupps m) = suppsFrom gs (inputSupps m)
        ++ [gateSupp (suppsFrom gs (inputSupps m)) g] := by
      rw [suppsFrom_append]; rfl
    have hl : (suppsFrom gs (inputSupps m)).length = m + gs.length := by
      rw [length_suppsFrom]; simp [inputSupps]
    rw [hs]
    by_cases hjl : j = m + gs.length
    · subst hjl
      rw [getD_snoc_len _ _ _ _ hl]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp _ g _).1 hmem
      exact ih' a (h gs.length g List.getElem?_concat_length hj a ha) hia
    · rw [getD_snoc_ne _ _ _ _ (by rw [hl]; exact hjl)]
      exact ih' j hj


theorem exists_reader (m : ℕ) (i : Fin m) (B : ℕ → Prop) (hi : B i) (gs : List Gate) (o : ℕ)
    (ho : ¬ B o) (hdep : i ∈ (suppsFrom gs (inputSupps m)).getD o ∅) :
    ∃ p g, gs[p]? = some g ∧ ¬ B (m + p) ∧ ∃ a ∈ g.inputs, B a := by
  by_contra hno
  exact supp_B m i B hi gs
    (fun p g hp hB a ha hBa => hno ⟨p, g, hp, hB, a, ha, hBa⟩) o ho hdep


theorem agree_except (k : ℕ) (gs : List Gate) : ∀ w w' : List Bool,
    (∀ g ∈ gs, k ∉ g.inputs) → w.length = w'.length →
    (∀ j, j ≠ k → w.getD j false = w'.getD j false) →
    ∀ j, j ≠ k → (wiresFrom gs w).getD j false = (wiresFrom gs w').getD j false := by
  induction gs with
  | nil => intro w w' _ _ h; exact h
  | cons g gs ih =>
    intro w w' hno hl h
    have hno' := hno g List.mem_cons_self
    have e : (g.inputs.map fun i => w.getD i false) = g.inputs.map fun i => w'.getD i false :=
      List.map_congr_left (fun a ha => h a (fun e => hno' (e ▸ ha)))
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
      (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg')) (by simp [hl])
    intro j hj
    by_cases hjl : j = w.length
    · rw [hjl, getD_snoc_eq, hl, getD_snoc_eq, e]
    · rw [getD_snoc_ne _ _ _ _ hjl, getD_snoc_ne _ _ _ _ (by omega)]
      exact h j hj




def RC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (p : ℕ) : Prop :=
  ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, ∃ c, stF n gs i b a = Stat.const c

theorem three_count (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p1 p2 p3 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) :
    (elim n gs (statAt n i b, [])).2.length + 3 ≤ gs.length := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have hcount := elim_count n (statAt n i b, []) gs (clean_nok _ gs hcl) {p1, p2, p3} (by
    intro p hp
    have hR : RC n gs i b p := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    obtain ⟨g, hg, a, ha, c, hc⟩ := hR
    refine ⟨g, hg, a, ha, ?_, c, hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  have hcard : ({p1, p2, p3} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.2 ⟨p1, p2, p3, h12, h13, h23, rfl⟩
  rw [hcard] at hcount
  simpa using hcount


theorem three_core (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (o : ℕ)
    (hsupp : ∀ i : Fin (n + 1), i ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ (i : Fin (n + 1)) (b c : Bool), stF n gs i b o ≠ Stat.const c)
    (g0 : Gate) (h0 : gs[0]? = some g0) (i : Fin (n + 1)) (hi0 : (i : ℕ) ∈ g0.inputs)
    (halt : (∀ c, ∃ b, stF n gs i b (n + 1) = Stat.const c) ∨
      ∃ p' g', p' ≠ 0 ∧ gs[p']? = some g' ∧ (i : ℕ) ∈ g'.inputs) :
    ∃ b, (elim n gs (statAt n i b, [])).2.length + 3 ≤ gs.length := by
  have hnok := clean_nok _ gs hcl
  have hxi : ∀ b, stF n gs i b i = Stat.const b := stF_self n gs i
  have hrd : ∀ (b : Bool) (p : ℕ) (g : Gate) (a : ℕ), gs[p]? = some g → a ∈ g.inputs →
      stF n gs i b a = Stat.const (fixBit g) → ∃ c, stF n gs i b (n + 1 + p) = Stat.const c := by
    intro b p g a hp ha hc
    have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
    have := const_of_read n gs (statAt n i b, []) p g hp (hnok g (List.mem_of_getElem? hp)) a ha
      (by rw [hL]; exact (hcl p g hp).lt a ha) hc
    rw [hL] at this
    exact this
  have hg0c : ∃ c0, stF n gs i (fixBit g0) (n + 1) = Stat.const c0 :=
    hrd (fixBit g0) 0 g0 i h0 hi0 (hxi _)
  have hox : o ≠ i := fun e => hout i false false (by rw [e]; exact hxi false)
  have ho0 : o ≠ n + 1 := by
    intro e
    obtain ⟨c0, h⟩ := hg0c
    exact hout i (fixBit g0) c0 (by rw [e]; exact h)
  have R0 : ∀ b, RC n gs i b 0 := fun b => ⟨g0, h0, i, hi0, b, hxi b⟩
  obtain ⟨p, g2, hp, hBp, a, ha, hBa⟩ := exists_reader (n + 1) i
    (fun a => a = i ∨ a = n + 1) (Or.inl rfl) gs o
    (fun h => h.elim hox ho0) (hsupp i)
  have hp0 : p ≠ 0 := fun e => hBp (Or.inr (by omega))
  have ha2 : ∃ c, stF n gs i (fixBit g0) a = Stat.const c := by
    rcases hBa with h | h
    · exact ⟨fixBit g0, by rw [h]; exact hxi _⟩
    · rw [h]; exact hg0c
  have third : ∀ (b c2 : Bool), stF n gs i b (n + 1 + p) = Stat.const c2 →
      ∃ p3 g3, gs[p3]? = some g3 ∧ p3 ≠ 0 ∧ p3 ≠ p ∧
        ∃ a3 ∈ g3.inputs, a3 = (i : ℕ) ∨ a3 = n + 1 ∨ a3 = n + 1 + p := by
    intro b c2 hc2
    obtain ⟨p3, g3, hp3, hB3, a3, ha3, hBa3⟩ := exists_reader (n + 1) i
      (fun a => a = i ∨ a = n + 1 ∨ a = n + 1 + p) (Or.inl rfl) gs o
      (fun h => by
        rcases h with h | h | h
        · exact hox h
        · exact ho0 h
        · exact hout i b c2 (by rw [h]; exact hc2)) (hsupp i)
    exact ⟨p3, g3, hp3, fun e => hB3 (Or.inr (Or.inl (by omega))),
      fun e => hB3 (Or.inr (Or.inr (by omega))), a3, ha3, hBa3⟩
  by_cases hc2 : ∃ c, stF n gs i (fixBit g0) (n + 1 + p) = Stat.const c
  · obtain ⟨c2, hc2⟩ := hc2
    obtain ⟨p3, g3, hp3, h30, h3p, a3, ha3, hBa3⟩ := third (fixBit g0) c2 hc2
    refine ⟨fixBit g0, three_count n gs hcl i (fixBit g0) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
      (Ne.symm h3p) (R0 _) ⟨g2, hp, a, ha, ha2⟩ ⟨g3, hp3, a3, ha3, ?_⟩⟩
    rcases hBa3 with h | h | h
    · exact ⟨fixBit g0, by rw [h]; exact hxi _⟩
    · rw [h]; exact hg0c
    · exact ⟨c2, by rw [h]; exact hc2⟩
  · by_cases hx : (i : ℕ) ∈ g2.inputs
    · obtain ⟨c2, hc2'⟩ := hrd (fixBit g2) p g2 i hp hx (hxi _)
      obtain ⟨p3, g3, hp3, h30, h3p, a3, ha3, hBa3⟩ := third (fixBit g2) c2 hc2'
      rcases hBa3 with h | h | h
      · exact ⟨fixBit g2, three_count n gs hcl i (fixBit g2) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, i, hx, _, hxi _⟩
          ⟨g3, hp3, a3, ha3, fixBit g2, by rw [h]; exact hxi _⟩⟩
      · exact ⟨fixBit g0, three_count n gs hcl i (fixBit g0) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, a, ha, ha2⟩
          ⟨g3, hp3, a3, ha3, by rw [h]; exact hg0c⟩⟩
      · exact ⟨fixBit g2, three_count n gs hcl i (fixBit g2) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, i, hx, _, hxi _⟩
          ⟨g3, hp3, a3, ha3, c2, by rw [h]; exact hc2'⟩⟩
    · have ha' : a = n + 1 := by
        rcases hBa with h | h
        · exact absurd (h ▸ ha) hx
        · exact h
      rw [ha'] at ha
      rcases halt with hG | ⟨p', g', hp'0, hp', hx'⟩
      · obtain ⟨b, hb⟩ := hG (fixBit g2)
        obtain ⟨c2, hc2'⟩ := hrd b p g2 (n + 1) hp ha hb
        obtain ⟨p3, g3, hp3, h30, h3p, a3, ha3, hBa3⟩ := third b c2 hc2'
        refine ⟨b, three_count n gs hcl i b 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, n + 1, ha, _, hb⟩ ⟨g3, hp3, a3, ha3, ?_⟩⟩
        rcases hBa3 with h | h | h
        · exact ⟨b, by rw [h]; exact hxi _⟩
        · exact ⟨fixBit g2, by rw [h]; exact hb⟩
        · exact ⟨c2, by rw [h]; exact hc2'⟩
      · have hpp : p ≠ p' := by
          intro e
          rw [← e, hp] at hp'
          exact hx (Option.some.inj hp' ▸ hx')
        exact ⟨fixBit g0, three_count n gs hcl i (fixBit g0) 0 p p' (Ne.symm hp0)
          (Ne.symm hp'0) hpp (R0 _) ⟨g2, hp, n + 1, ha, hg0c⟩
          ⟨g', hp', i, hx', _, hxi _⟩⟩


theorem stat_first (n : ℕ) (gs : List Gate) (g0 : Gate) (h0 : gs[0]? = some g0)
    (i : Fin (n + 1)) (b : Bool) :
    stF n gs i b (n + 1) = (simplify g0.op n
      (g0.inputs.map fun a => (statAt n i b).getD a (Stat.const false))).2 := by
  obtain ⟨pre, post, rfl, hpre⟩ := split_at gs 0 g0 h0
  have hnil : pre = [] := List.eq_nil_of_length_eq_zero hpre
  subst hnil
  show (elim n ([] ++ g0 :: post) (statAt n i b, [])).1.getD (n + 1) (Stat.const false) = _
  rw [elim_split_getD n [] g0 post _ (n + 1) _ (by
    show n + 1 ≤ (statAt n i b).length + 0
    rw [statAt_length])]
  exact getD_snoc_len (statAt n i b) _ _ _ (statAt_length n i b)


theorem first_any (n : ℕ) (gs : List Gate) (g0 : Gate) (h0 : gs[0]? = some g0)
    (i : Fin (n + 1))
    (hshape : (g0.op = GateOp.not ∧ g0.inputs = [(i : ℕ)]) ∨
      ((g0.op = GateOp.and ∨ g0.op = GateOp.or) ∧ g0.inputs = [(i : ℕ), (i : ℕ)])) :
    ∀ c, ∃ b, stF n gs i b (n + 1) = Stat.const c := by
  intro c
  rcases hshape with ⟨hop, hin⟩ | ⟨hop | hop, hin⟩
  · refine ⟨!c, ?_⟩
    rw [stat_first n gs g0 h0, hop, hin]
    simp only [List.map_cons, List.map_nil, statAt_at]
    simp [simplify, simpNot]
  · refine ⟨c, ?_⟩
    rw [stat_first n gs g0 h0, hop, hin]
    simp only [List.map_cons, List.map_nil, statAt_at]
    simp [simplify, simpAnd]
  · refine ⟨c, ?_⟩
    rw [stat_first n gs g0 h0, hop, hin]
    simp only [List.map_cons, List.map_nil, statAt_at]
    simp [simplify, simpOr]


theorem single_reader (n : ℕ) (gs : List Gate) (o : ℕ) (g0 : Gate) (h0 : gs[0]? = some g0)
    (i k : Fin (n + 1)) (hik : k ≠ i) (hop : g0.op = GateOp.and ∨ g0.op = GateOp.or)
    (hin : g0.inputs = [(i : ℕ), (k : ℕ)]) (hoi : o ≠ i)
    (hno : ∀ p' g', gs[p']? = some g' → p' ≠ 0 → (i : ℕ) ∉ g'.inputs)
    (hdep : ∀ u : Fin (n + 1) → Bool,
      (wiresFrom gs (List.ofFn (Function.update u i (!u i)))).getD o false
        ≠ (wiresFrom gs (List.ofFn u)).getD o false) : False := by
  obtain ⟨pre, post, rfl, hpre⟩ := split_at gs 0 g0 h0
  have hnil : pre = [] := List.eq_nil_of_length_eq_zero hpre
  subst hnil
  have hno' : ∀ g ∈ post, (i : ℕ) ∉ g.inputs := by
    intro g hg
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hg
    exact hno (q + 1) g (by simpa using hq) (by omega)
  let u : Fin (n + 1) → Bool := fun j => if j = k then fixBit g0 else false
  have huk : u k = fixBit g0 := by simp [u]
  have hu'k : Function.update u i (!u i) k = fixBit g0 := by
    rw [Function.update_of_ne hik]; exact huk
  apply hdep u
  show (wiresFrom post (List.ofFn (Function.update u i (!u i)) ++
      [g0.op.eval (g0.inputs.map fun a => (List.ofFn (Function.update u i (!u i))).getD a false)])).getD
        o false
    = (wiresFrom post (List.ofFn u ++
      [g0.op.eval (g0.inputs.map fun a => (List.ofFn u).getD a false)])).getD o false
  apply agree_except i post _ _ hno' (by simp) ?_ o hoi
  intro j hj
  by_cases hjl : j = n + 1
  · rw [hjl, getD_snoc_len _ _ _ _ (by simp), getD_snoc_len _ _ _ _ (by simp), hin]
    simp only [List.map_cons, List.map_nil, getD_ofFn, huk, hu'k]
    rcases hop with hop | hop
    · have hf : fixBit g0 = false := by simp [fixBit, hop]
      rw [hop, hf]; simp [GateOp.eval]
    · have hf : fixBit g0 = true := by simp [fixBit, hop]
      rw [hop, hf]; simp [GateOp.eval]
  · rw [getD_snoc_ne _ _ _ _ (by simpa using hjl), getD_snoc_ne _ _ _ _ (by simpa using hjl)]
    by_cases hlt : j < n + 1
    · have e1 : (List.ofFn (Function.update u i (!u i))).getD j false
          = Function.update u i (!u i) ⟨j, hlt⟩ := getD_ofFn (n + 1) _ false ⟨j, hlt⟩
      have e2 : (List.ofFn u).getD j false = u ⟨j, hlt⟩ := getD_ofFn (n + 1) _ false ⟨j, hlt⟩
      rw [e1, e2]
      exact Function.update_of_ne (fun e => hj (congrArg Fin.val e)) _ _
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]


theorem three_saved (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (o : ℕ)
    (hdep : ∀ (i : Fin (n + 1)) (u : Fin (n + 1) → Bool),
      (wiresFrom gs (List.ofFn (Function.update u i (!u i)))).getD o false
        ≠ (wiresFrom gs (List.ofFn u)).getD o false)
    (hout : ∀ (i : Fin (n + 1)) (b c : Bool), stF n gs i b o ≠ Stat.const c) :
    ∃ (i : Fin (n + 1)) (b : Bool),
      (elim n gs (statAt n i b, [])).2.length + 3 ≤ gs.length := by
  have hsupp : ∀ i : Fin (n + 1), i ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅ := by
    intro i
    by_contra hns
    refine hdep i (fun _ => false) ?_
    exact (agree_wiresFrom (Function.update (fun _ => false) i (!false)) (fun _ => false) gs _ _ _
      (agree_inputs _ _)).2.2 o (by
        intro k hk
        have : k ≠ i := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
  have hoi : ∀ i : Fin (n + 1), o ≠ i :=
    fun i e => hout i false false (by rw [e]; exact stF_self n gs i false)
  have hg0 : ∃ g0, gs[0]? = some g0 := by
    cases gs with
    | nil =>
      exfalso
      obtain ⟨p, g, hp, _⟩ := exists_reader (n + 1) 0 (fun a => a = ((0 : Fin (n + 1)) : ℕ)) rfl
        [] o (hoi 0) (hsupp 0)
      simp at hp
    | cons g _ => exact ⟨g, rfl⟩
  obtain ⟨g0, h0⟩ := hg0
  rcases hcl 0 g0 h0 with ⟨hop, j, hj, hin⟩ | ⟨hop, j, k, hj, hk, hin⟩
  · obtain ⟨b, hb⟩ := three_core n gs hcl o hsupp hout g0 h0 ⟨j, hj⟩
      (by rw [hin]; exact List.mem_cons_self)
      (Or.inl (first_any n gs g0 h0 ⟨j, hj⟩ (Or.inl ⟨hop, hin⟩)))
    exact ⟨⟨j, hj⟩, b, hb⟩
  · by_cases hjk : j = k
    · subst hjk
      obtain ⟨b, hb⟩ := three_core n gs hcl o hsupp hout g0 h0 ⟨j, hj⟩
        (by rw [hin]; exact List.mem_cons_self)
        (Or.inl (first_any n gs g0 h0 ⟨j, hj⟩ (Or.inr ⟨hop, hin⟩)))
      exact ⟨⟨j, hj⟩, b, hb⟩
    · by_cases hr : ∃ p' g', p' ≠ 0 ∧ gs[p']? = some g' ∧ j ∈ g'.inputs
      · obtain ⟨b, hb⟩ := three_core n gs hcl o hsupp hout g0 h0 ⟨j, hj⟩
          (by rw [hin]; exact List.mem_cons_self) (Or.inr hr)
        exact ⟨⟨j, hj⟩, b, hb⟩
      · exfalso
        exact single_reader n gs o g0 h0 ⟨j, hj⟩ ⟨k, hk⟩
          (fun e => hjk (congrArg Fin.val e).symm) hop hin (hoi ⟨j, hj⟩)
          (fun p' g' hp' hp0 hx => hr ⟨p', g', hp0, hp', hx⟩) (hdep ⟨j, hj⟩)



theorem par_insertNth (n : ℕ) (i : Fin (n + 1)) (y : Fin n → Bool) (b : Bool) :
    par (n + 1) (Fin.insertNth i b y : Fin (n + 1) → Bool) = xor (par n y) b := by
  unfold par
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  generalize (∑ k : Fin n, if y k = true then 1 else 0) = S
  have h := Nat.mod_two_eq_zero_or_one S
  cases b <;> rcases h with h | h <;> simp [Nat.add_mod, h]

theorem par_flip (n : ℕ) (i : Fin (n + 1)) (u : Fin (n + 1) → Bool) :
    par (n + 1) (Function.update u i (!u i)) = !par (n + 1) u := by
  have key : ∀ (x : Bool) (p : Fin n → Bool),
      par (n + 1) (Function.update (Fin.insertNth i x p : Fin (n + 1) → Bool) i (!x))
        = !par (n + 1) (Fin.insertNth i x p : Fin (n + 1) → Bool) := by
    intro x p
    rw [Fin.update_insertNth, par_insertNth, par_insertNth]
    cases par n p <;> cases x <;> rfl
  have := key (u i) (Fin.removeNth i u)
  rw [Fin.insertNth_self_removeNth] at this
  exact this


theorem clean_step (n : ℕ) (c : Bool) (s : ℕ)
    (h : HasClean (n + 1 + 1) (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) s) :
    ∃ (c' : Bool) (s' : ℕ), s' + 3 ≤ s ∧
      HasClean (n + 1) (fun y : Fin (n + 1) → Bool => xor (par (n + 1) y) c') s' := by
  obtain ⟨gs, o, hcl, hsz, hev⟩ := h
  have hev' : ∀ x : Fin (n + 1 + 1) → Bool,
      (wiresFrom gs (List.ofFn x)).getD o false = xor (par (n + 1 + 1) x) c := hev
  have hok : ∀ g ∈ gs, Ok g := fun g hg => (clean_nok _ gs hcl g hg).1
  have hinv : ∀ (i : Fin (n + 1 + 1)) (b : Bool) (y : Fin (n + 1) → Bool),
      Inv (n + 1) (List.ofFn y)
        (wiresFrom gs (List.ofFn (Fin.insertNth i b y : Fin (n + 1 + 1) → Bool)))
        (elim (n + 1) gs (statAt (n + 1) i b, [])) :=
    fun i b y => inv_elim (n + 1) _ (by simp) gs _ _ hok (inv_at (n + 1) i b y)
  have hval : ∀ (i : Fin (n + 1 + 1)) (b : Bool) (y : Fin (n + 1) → Bool),
      (stF (n + 1) gs i b o).val (wiresFrom (elim (n + 1) gs (statAt (n + 1) i b, [])).2
        (List.ofFn y)) = xor (par (n + 1) y) (xor b c) := by
    intro i b y
    have := ((hinv i b y).2 o).2
    rw [hev', par_insertNth, Bool.xor_assoc] at this
    exact this
  have hout : ∀ (i : Fin (n + 1 + 1)) (b c' : Bool), stF (n + 1) gs i b o ≠ Stat.const c' := by
    intro i b c' hst
    have h1 := hval i b (Fin.snoc (fun _ => false) false)
    have h2 := hval i b (Fin.snoc (fun _ => false) true)
    rw [hst] at h1 h2
    have e := h1.symm.trans h2
    rw [par_snoc, par_snoc] at e
    revert e
    cases par n (fun _ => false) <;> cases b <;> cases c <;> simp
  have hdep : ∀ (i : Fin (n + 1 + 1)) (u : Fin (n + 1 + 1) → Bool),
      (wiresFrom gs (List.ofFn (Function.update u i (!u i)))).getD o false
        ≠ (wiresFrom gs (List.ofFn u)).getD o false := by
    intro i u
    rw [hev', hev', par_flip]
    cases par (n + 1 + 1) u <;> cases c <;> simp
  obtain ⟨i, b, hb⟩ := three_saved (n + 1) gs hcl o hdep hout
  cases hst : stF (n + 1) gs i b o with
  | const c' => exact absurd hst (hout i b c')
  | wire j =>
    refine ⟨xor b c, (elim (n + 1) gs (statAt (n + 1) i b, [])).2.length, by omega,
      (elim (n + 1) gs (statAt (n + 1) i b, [])).2, j, ?_, le_refl _, ?_⟩
    · exact clean_elim (n + 1) (List.ofFn fun _ : Fin (n + 1) => false) (by simp) gs _ _ hok
        (inv_at (n + 1) i b _) (by intro p g hp; simp at hp)
    · intro y
      have := hval i b y
      rw [hst] at this
      exact this


theorem par_lower3 : ∀ (n : ℕ) (c : Bool) (s : ℕ),
    HasClean (n + 1) (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) c) s → 3 * n ≤ s := by
  intro n
  induction n with
  | zero => intro c s _; omega
  | succ n ih =>
    intro c s h
    obtain ⟨c', s', hs, h'⟩ := clean_step n c s h
    have := ih c' s' h'
    omega


theorem parity_lower3 : ∀ (n s : ℕ),
    HasCircuitSize n (fun x : Fin n → Bool =>
      decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)) s →
    3 * (n - 1) ≤ s := by
  intro n s h
  cases n with
  | zero => omega
  | succ n =>
    have e : (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false)
        = fun x : Fin (n + 1) → Bool =>
          decide ((Finset.univ.filter fun i : Fin (n + 1) => x i = true).card % 2 = 1) := by
      funext x
      simp [par]
    have h' : HasCircuitSize (n + 1)
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) s := by
      rw [e]; exact h
    have hnc : ∃ y y' : Fin (n + 1) → Bool,
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) y
          ≠ (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) y' := by
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      simp only [par_snoc]
      simp
    have := par_lower3 n false s (clean_of (n + 1) _ s hnc h')
    omega

end PEqualNP.MetaComplexity.Helpers




namespace PEqualNP.MetaComplexity.Helpers

open PEqualNP.CircuitLowerBounds




def vl {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) : Bool :=
  (wiresFrom gs (List.ofFn u)).getD j false

theorem vl_input {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) (h : j < k) :
    vl gs u j = u ⟨j, h⟩ := by
  unfold vl
  rw [getD_wiresFrom gs _ j (by simpa using h)]
  exact getD_ofFn k u false ⟨j, h⟩

theorem vl_gate {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) :
    vl gs u (k + p) = g.op.eval (g.inputs.map (vl gs u)) := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hwl : (wiresFrom pre (List.ofFn u)).length = k + pre.length := by
    rw [length_wiresFrom]; simp
  have e : wiresFrom (pre ++ g :: post) (List.ofFn u)
      = wiresFrom post (wiresFrom pre (List.ofFn u) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have full : ∀ j, j < k + pre.length →
      (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false
        = (wiresFrom pre (List.ofFn u)).getD j false := by
    intro j hj
    rw [e, getD_wiresFrom _ _ j (by simp [hwl]; omega), getD_snoc_ne _ _ _ _ (by omega)]
  have top : (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
      = g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false) := by
    rw [e, getD_wiresFrom _ _ _ (by simp [hwl]), getD_snoc_len _ _ _ _ hwl]
  show (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
    = g.op.eval (g.inputs.map fun j => (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false)
  rw [top]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact (full a (hlt a ha)).symm

theorem vl_congr {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u u' : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) (h : ∀ a ∈ g.inputs, vl gs u a = vl gs u' a) :
    vl gs u (k + p) = vl gs u' (k + p) := by
  rw [vl_gate gs hcl u p g hp, vl_gate gs hcl u' p g hp]
  congr 1
  exact List.map_congr_left h


theorem vl_abs {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (w : ℕ)
    (hw : w ∈ g.inputs) (hv : vl gs u w = fixBit g) : vl gs u (k + p) = fixBit g := by
  rw [vl_gate gs hcl u p g hp]
  rcases hop with h | h
  · have hf : fixBit g = false := by simp [fixBit, h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).all id = false
    rw [List.all_eq_false]
    exact ⟨vl gs u w, List.mem_map.2 ⟨w, hw, rfl⟩, by simp [hv]⟩
  · have hf : fixBit g = true := by simp [fixBit, h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).any id = true
    rw [List.any_eq_true]
    exact ⟨vl gs u w, List.mem_map.2 ⟨w, hw, rfl⟩, by simp [hv]⟩


theorem agree_B {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u u' : Fin k → Bool)
    (B : ℕ → Prop) (L : ℕ) (hin : ∀ j, j < k → ¬ B j → vl gs u j = vl gs u' j)
    (hstep : ∀ p g, gs[p]? = some g → k + p < L → ¬ B (k + p) → (∃ a ∈ g.inputs, B a) →
      (∀ j, j < k + p → ¬ B j → vl gs u j = vl gs u' j) → vl gs u (k + p) = vl gs u' (k + p)) :
    ∀ j, j < L → ¬ B j → vl gs u j = vl gs u' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjL hB
    by_cases hjk : j < k
    · exact hin j hjk hB
    · obtain ⟨p, rfl⟩ : ∃ p, j = k + p := ⟨j - k, by omega⟩
      cases hp : gs[p]? with
      | none =>
        have hlen : gs.length ≤ p := List.getElem?_eq_none_iff.1 hp
        have h1 : ∀ v : Fin k → Bool, vl gs v (k + p) = false := by
          intro v
          unfold vl
          exact List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)
        rw [h1, h1]
      | some g =>
        by_cases hr : ∃ a ∈ g.inputs, B a
        · exact hstep p g hp hjL hB hr (fun j' hj' hB' => ih j' hj' (by omega) hB')
        · exact vl_congr gs hcl u u' p g hp (fun a ha =>
            ih a ((hcl p g hp).lt a ha) (by have := (hcl p g hp).lt a ha; omega)
              (fun hBa => hr ⟨a, ha, hBa⟩))


theorem takes {k : ℕ} (gs : List Gate)
    (hM1 : ∀ p g, gs[p]? = some g → ∀ c, ¬ ∀ u : Fin k → Bool, vl gs u (k + p) = c)
    (w : ℕ) (hw : w < k + gs.length) (c : Bool) : ∃ u : Fin k → Bool, vl gs u w = c := by
  by_cases hwk : w < k
  · exact ⟨fun _ => c, by rw [vl_input gs _ w hwk]⟩
  · obtain ⟨p, rfl⟩ : ∃ p, w = k + p := ⟨w - k, by omega⟩
    have hpl : p < gs.length := by omega
    by_contra hno
    apply hM1 p gs[p] (List.getElem?_eq_getElem hpl) (!c)
    intro u
    have h := fun h => hno ⟨u, h⟩
    revert h
    cases vl gs u (k + p) <;> cases c <;> simp

theorem gate_eq {gs : List Gate} {p q : ℕ} {g g' : Gate} (h : gs[p]? = some g)
    (h' : gs[q]? = some g') (e : p = q) : g = g' := by
  subst e
  rw [h] at h'
  exact Option.some.inj h'

theorem two_inputs {m : ℕ} {g : Gate} (hg : CleanGate m g) (a b w : ℕ) (ha : a ∈ g.inputs)
    (hb : b ∈ g.inputs) (hab : a ≠ b) (hw : w ∈ g.inputs) : w = a ∨ w = b := by
  rcases hg with ⟨_, j, _, hin⟩ | ⟨_, j, k, _, _, hin⟩ <;> rw [hin] at ha hb hw <;>
    simp at ha hb hw <;> omega



theorem drop_core (k : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (hcl : CleanL k (pre ++ g :: post)) (o : ℕ) (S : Stat)
    (hS : ∀ y : Fin k → Bool, S.Valid (k + (elim k pre (idStats k, [])).2.length) ∧
      S.val (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y))
        = vl (pre ++ g :: post) y (k + pre.length))
    (hnc : ∃ y y' : Fin k → Bool, vl (pre ++ g :: post) y o ≠ vl (pre ++ g :: post) y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ (pre ++ g :: post).length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl (pre ++ g :: post) y o := by
  have hok : ∀ g' ∈ pre ++ g :: post, Ok g' := fun g' hg' => (clean_nok _ _ hcl g' hg').1
  have hokpre : ∀ g' ∈ pre, Ok g' := fun g' h => hok g' (List.mem_append_left _ h)
  have hokpost : ∀ g' ∈ post, Ok g' :=
    fun g' h => hok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have inv1 : ∀ y : Fin k → Bool, Inv k (List.ofFn y) (wiresFrom pre (List.ofFn y))
      (elim k pre (idStats k, [])) :=
    fun y => inv_elim k _ (by simp) pre _ _ hokpre (inv_id k y)
  have hwl : ∀ y : Fin k → Bool, (wiresFrom pre (List.ofFn y)).length = k + pre.length := by
    intro y; rw [length_wiresFrom]; simp
  have hfull : ∀ y : Fin k → Bool, wiresFrom (pre ++ g :: post) (List.ofFn y)
      = wiresFrom post (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)]) := by
    intro y; rw [wiresFrom_append]; rfl
  have hgv : ∀ y : Fin k → Bool, vl (pre ++ g :: post) y (k + pre.length)
      = g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false) := by
    intro y
    show (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD (k + pre.length) false = _
    rw [hfull, getD_wiresFrom _ _ _ (by simp [hwl y]), getD_snoc_len _ _ _ _ (hwl y)]
  have inv2 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)])
      ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2) := by
    intro y
    obtain ⟨hl, hi⟩ := inv1 y
    refine ⟨by simp [hl], ?_⟩
    intro a
    show (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).Valid
        (k + (elim k pre (idStats k, [])).2.length) ∧
      (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).val
        (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y)) = _
    by_cases hal : a = (elim k pre (idStats k, [])).1.length
    · rw [hal, getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨(hS y).1, by rw [(hS y).2, hgv]⟩
    · rw [getD_snoc_ne _ _ _ _ hal, getD_snoc_ne _ _ _ _ (by omega)]
      exact hi a
  have inv3 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom (pre ++ g :: post) (List.ofFn y))
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)) := by
    intro y
    rw [hfull]
    exact inv_elim k _ (by simp) post _ _ hokpost (inv2 y)
  have hc1 : CleanL k (elim k pre (idStats k, [])).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) pre _ _ hokpre (inv_id k _)
      (by intro p g' hp; simp at hp)
  have hc3 : CleanL k
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) post _ _ hokpost (inv2 _) hc1
  have hlen : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).2.length + 1 ≤ (pre ++ g :: post).length := by
    have h1 : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).2.length
        ≤ (elim k pre (idStats k, [])).2.length + post.length := elim_len k post _
    have h2 : (elim k pre (idStats k, [])).2.length ≤ 0 + pre.length :=
      elim_len k pre (idStats k, [])
    simp only [List.length_append, List.length_cons]
    omega
  have hval : ∀ y : Fin k → Bool,
      ((elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false)).val
        (wiresFrom (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
          (elim k pre (idStats k, [])).2)).2 (List.ofFn y))
      = vl (pre ++ g :: post) y o := fun y => ((inv3 y).2 o).2
  cases hst : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | wire j =>
    refine ⟨_, j, hc3, hlen, ?_⟩
    intro y
    have h := hval y
    rw [hst] at h
    exact h


theorem drop_alias (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p j : ℕ) (hp : p < gs.length)
    (hj : j < k + p) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = vl gs y j)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  apply drop_core k pre g post hcl o ((elim k pre (idStats k, [])).1.getD j (Stat.const false))
    ?_ hnc
  intro y
  have hokpre : ∀ g' ∈ pre, Ok g' :=
    fun g' h => (clean_nok _ _ hcl g' (List.mem_append_left _ h)).1
  have inv1 := inv_elim k (List.ofFn y) (by simp) pre _ _ hokpre (inv_id k y)
  refine ⟨(inv1.2 j).1, ?_⟩
  rw [(inv1.2 j).2, heq y]
  show (wiresFrom pre (List.ofFn y)).getD j false
    = (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD j false
  rw [wiresFrom_append, getD_wiresFrom (g :: post) (wiresFrom pre (List.ofFn y)) j
    (by rw [length_wiresFrom]; simp; omega)]


theorem drop_const (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (c : Bool)
    (hp : p < gs.length) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = c)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  exact drop_core k pre g post hcl o (Stat.const c) (fun y => ⟨trivial, (heq y).symm⟩) hnc




abbrev ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.insertNth i b y


def passG (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) : List Gate :=
  (elim n gs (statAt n i b, [])).2


def IsC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Prop :=
  ∃ c, stF n gs i b a = Stat.const c

theorem inv_stF (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (y : Fin n → Bool) :
    Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (ins i b y))) (elim n gs (statAt n i b, [])) :=
  inv_elim n _ (by simp) gs _ _ (fun g hg => (clean_nok _ gs hcl g hg).1) (inv_at n i b y)

theorem st_val_const (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j : ℕ) (c : Bool) (h : stF n gs i b j = Stat.const c) (y : Fin n → Bool) :
    vl gs (ins i b y) j = c := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.const c from h] at h1
  exact h1.symm

theorem st_val_wire (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j q : ℕ) (h : stF n gs i b j = Stat.wire q) (y : Fin n → Bool) :
    vl gs (ins i b y) j = vl (passG n gs i b) y q := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.wire q from h] at h1
  exact h1.symm

theorem st_other (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (X : Fin (n + 1))
    (h : X ≠ i) : ∃ k, k < n ∧ stF n gs i b X = Stat.wire k := by
  rcases Fin.eq_self_or_eq_succAbove i X with e | ⟨k, e⟩
  · exact absurd e h
  · refine ⟨k, k.isLt, ?_⟩
    rw [e]
    show (elim n gs (statAt n i b, [])).1.getD (i.succAbove k) (Stat.const false) = _
    rw [elim_getD n _ _ gs _ (by
      show ((i.succAbove k : Fin (n + 1)) : ℕ) < (statAt n i b).length
      rw [statAt_length]; exact (i.succAbove k).isLt)]
    exact statAt_above n i b k


theorem st_gate (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g) :
    ∃ t, stF n gs i b (n + 1 + p)
      = (simplify g.op (n + t) (g.inputs.map (stF n gs i b))).2 := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  refine ⟨(elim n pre (statAt n i b, [])).2.length, ?_⟩
  have e1 : stF n (pre ++ g :: post) i b (n + 1 + pre.length)
      = (elimStep n (elim n pre (statAt n i b, [])) g).1.getD (n + 1 + pre.length)
        (Stat.const false) :=
    elim_split_getD n pre g post _ _ _ (by rw [hL])
  have e2 : (elimStep n (elim n pre (statAt n i b, [])) g).1.getD (n + 1 + pre.length)
        (Stat.const false)
      = (simplify g.op (n + (elim n pre (statAt n i b, [])).2.length)
          (g.inputs.map fun a => (elim n pre (statAt n i b, [])).1.getD a (Stat.const false))).2 :=
    getD_snoc_len _ _ _ _ (by rw [elim_fst_len, hL])
  have e3 : (g.inputs.map fun a => (elim n pre (statAt n i b, [])).1.getD a (Stat.const false))
      = g.inputs.map (stF n (pre ++ g :: post) i b) :=
    List.map_congr_left (fun a ha =>
      (elim_split_getD_lt n pre g post _ a _ (by rw [hL]; exact hlt a ha)).symm)
  rw [e1, e2, e3]

theorem simp_allconst (op : GateOp) (t : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (h : ∀ s ∈ ins, ∃ c, s = Stat.const c) : ∃ c, (simplify op t ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      obtain ⟨c', rfl⟩ := h d (by simp)
      exact ⟨_, rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      obtain ⟨c', rfl⟩ := h d (by simp)
      exact ⟨_, rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩

theorem simp_fresh (g : Gate) (m : ℕ) (hg : CleanGate m g) (t : ℕ) (F : ℕ → Stat)
    (h : ∀ a ∈ g.inputs, ∀ c, F a ≠ Stat.const c) :
    (simplify g.op t (g.inputs.map F)).2 = Stat.wire t := by
  rcases hg with ⟨hop, j, _, hin⟩ | ⟨hop | hop, j, k, _, _, hin⟩
  · have h1 := h j (by rw [hin]; simp)
    rw [hop, hin]
    cases hF : F j with
    | const c => exact absurd hF (h1 c)
    | wire q => simp [simplify, simpNot, hF]
  · have h1 := h j (by rw [hin]; simp)
    have h2 := h k (by rw [hin]; simp)
    rw [hop, hin]
    cases hF : F j with
    | const c => exact absurd hF (h1 c)
    | wire q =>
      cases hF' : F k with
      | const c => exact absurd hF' (h2 c)
      | wire q' => simp [simplify, simpAnd, hF, hF']
  · have h1 := h j (by rw [hin]; simp)
    have h2 := h k (by rw [hin]; simp)
    rw [hop, hin]
    cases hF : F j with
    | const c => exact absurd hF (h1 c)
    | wire q =>
      cases hF' : F k with
      | const c => exact absurd hF' (h2 c)
      | wire q' => simp [simplify, simpOr, hF, hF']

theorem st_allconst (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (h : ∀ a ∈ g.inputs, IsC n gs i b a) : IsC n gs i b (n + 1 + p) := by
  obtain ⟨t, ht⟩ := st_gate n gs hcl i b p g hp
  have hn := (hcl p g hp).nok
  obtain ⟨c, hc⟩ := simp_allconst g.op (n + t) (g.inputs.map (stF n gs i b)) hn.1.1
    (by simpa using hn.1.2) (by
      intro s hs
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
      exact h a ha)
  exact ⟨c, by rw [ht]; exact hc⟩


theorem st_fresh (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (h : ∀ a ∈ g.inputs, ∀ c, stF n gs i b a ≠ Stat.const c) :
    ∃ q, n ≤ q ∧ stF n gs i b (n + 1 + p) = Stat.wire q := by
  obtain ⟨t, ht⟩ := st_gate n gs hcl i b p g hp
  exact ⟨n + t, by omega, by rw [ht]; exact simp_fresh g _ (hcl p g hp) _ _ h⟩

theorem rc_of_const (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (hc : IsC n gs i b (n + 1 + p)) :
    RC n gs i b p := by
  by_contra hno
  obtain ⟨q, _, hq⟩ := st_fresh n gs hcl i b p g hp
    (fun a ha c' hc' => hno ⟨g, hp, a, ha, c', hc'⟩)
  obtain ⟨c, hc⟩ := hc
  rw [hq] at hc
  cases hc

theorem const_read (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (a : ℕ) (ha : a ∈ g.inputs)
    (hc : stF n gs i b a = Stat.const (fixBit g)) : IsC n gs i b (n + 1 + p) := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have h := const_of_read n gs (statAt n i b, []) p g hp ((hcl p g hp).nok) a ha
    (by rw [hL]; exact (hcl p g hp).lt a ha) hc
  rw [hL] at h
  exact h


theorem st_shape (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (a : ℕ) (ha : a ∈ g.inputs) (c : Bool)
    (hc : stF n gs i b a = Stat.const c) (hn : ∀ c', stF n gs i b (n + 1 + p) ≠ Stat.const c') :
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ c ≠ fixBit g ∧
      ∃ w ∈ g.inputs, ∀ c', stF n gs i b w ≠ Stat.const c' := by
  have hw : ∃ w ∈ g.inputs, ∀ c', stF n gs i b w ≠ Stat.const c' := by
    by_contra hno
    obtain ⟨c', hc'⟩ := st_allconst n gs hcl i b p g hp (fun a' ha' => by
      by_contra h'
      exact hno ⟨a', ha', fun c' hc' => h' ⟨c', hc'⟩⟩)
    exact hn c' hc'
  refine ⟨?_, ?_, hw⟩
  · rcases hcl p g hp with ⟨_, j, _, hin⟩ | ⟨hop, _⟩
    · exfalso
      obtain ⟨w, hw1, hw2⟩ := hw
      have e1 : w = j := by rw [hin] at hw1; simpa using hw1
      have e2 : a = j := by rw [hin] at ha; simpa using ha
      exact hw2 c (by rw [e1, ← e2]; exact hc)
    · exact hop
  · intro e
    obtain ⟨c', hc'⟩ := const_read n gs hcl i b p g hp a ha (by rw [← e]; exact hc)
    exact hn c' hc'

theorem four_count (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p1 p2 p3 p4 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
    (passG n gs i b).length + 4 ≤ gs.length := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have hcount := elim_count n (statAt n i b, []) gs (clean_nok _ gs hcl) {p1, p2, p3, p4} (by
    intro p hp
    have hR : RC n gs i b p := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨g, hg, a, ha, c, hc⟩ := hR
    refine ⟨g, hg, a, ha, ?_, c, hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  have hcard : ({p1, p2, p3, p4} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_eq_three.2 ⟨p2, p3, p4, h23, h24, h34, rfl⟩]
  rw [hcard] at hcount
  simpa [passG] using hcount




def Red (n : ℕ) (gs : List Gate) (o : ℕ) : Prop :=
  ∃ (i : Fin (n + 1)) (b : Bool) (gs' : List Gate) (o' : ℕ), CleanL n gs' ∧
    gs'.length + 4 ≤ gs.length ∧ ∀ y : Fin n → Bool, vl gs' y o' = vl gs (ins i b y) o


structure Min (n : ℕ) (gs : List Gate) (o : ℕ) : Prop where
  hcl : CleanL (n + 1) gs
  hdep : ∀ (i : Fin (n + 1)) (u : Fin (n + 1) → Bool),
    vl gs (Function.update u i (!u i)) o ≠ vl gs u o
  hnc : ∀ (i : Fin (n + 1)) (b : Bool), ∃ y y' : Fin n → Bool,
    vl gs (ins i b y) o ≠ vl gs (ins i b y') o
  m1 : ∀ p g, gs[p]? = some g → ∀ c, ¬ ∀ u : Fin (n + 1) → Bool, vl gs u (n + 1 + p) = c
  m2 : ∀ p g, gs[p]? = some g → ∀ j, j < n + 1 + p →
    ¬ ∀ u : Fin (n + 1) → Bool, vl gs u (n + 1 + p) = vl gs u j
  nored : ¬ Red n gs o

section

variable {n : ℕ} {gs : List Gate} {o : ℕ}

theorem Min.out (M : Min n gs o) (i : Fin (n + 1)) (b c : Bool) :
    stF n gs i b o ≠ Stat.const c := by
  intro h
  obtain ⟨y, y', hne⟩ := M.hnc i b
  exact hne ((st_val_const n gs M.hcl i b o c h y).trans
    (st_val_const n gs M.hcl i b o c h y').symm)

theorem Min.pass (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) :
    ∃ j, CleanL n (passG n gs i b) ∧
      ∀ y : Fin n → Bool, vl (passG n gs i b) y j = vl gs (ins i b y) o := by
  cases hst : stF n gs i b o with
  | const c => exact absurd hst (M.out i b c)
  | wire j =>
    refine ⟨j, ?_, fun y => (st_val_wire n gs M.hcl i b o j hst y).symm⟩
    exact clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) gs _ _
      (fun g hg => (clean_nok _ gs M.hcl g hg).1) (inv_at n i b _) (by intro p g hp; simp at hp)

theorem Min.nf4 (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (p1 p2 p3 p4 : ℕ) (h12 : p1 ≠ p2)
    (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
    False := by
  obtain ⟨j, hc, he⟩ := M.pass i b
  exact M.nored ⟨i, b, _, j, hc,
    four_count n gs M.hcl i b p1 p2 p3 p4 h12 h13 h14 h23 h24 h34 h1 h2 h3 h4, he⟩


theorem Min.ndup (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (p1 p2 p3 : ℕ) (h12 : p1 ≠ p2)
    (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) (h1 : RC n gs i b p1) (h2 : RC n gs i b p2)
    (h3 : RC n gs i b p3) (p j q k : ℕ) (hq : stF n gs i b p = Stat.wire q) (hnq : n ≤ q)
    (hk : stF n gs i b j = Stat.wire k) (hkq : k < q)
    (heq : ∀ y : Fin n → Bool, vl gs (ins i b y) p = vl gs (ins i b y) j) : False := by
  obtain ⟨jo, hc, he⟩ := M.pass i b
  have h3c : (passG n gs i b).length + 3 ≤ gs.length :=
    three_count n gs M.hcl i b p1 p2 p3 h12 h13 h23 h1 h2 h3
  have hqv : q < n + (passG n gs i b).length := by
    have h := ((inv_stF n gs M.hcl i b (fun _ => false)).2 p).1
    rw [show (elim n gs (statAt n i b, [])).1.getD p (Stat.const false) = Stat.wire q from hq]
      at h
    exact h
  have heq1 : ∀ y : Fin n → Bool,
      vl (passG n gs i b) y (n + (q - n)) = vl (passG n gs i b) y k := by
    intro y
    rw [show n + (q - n) = q by omega, ← st_val_wire n gs M.hcl i b p q hq y,
      ← st_val_wire n gs M.hcl i b j k hk y]
    exact heq y
  obtain ⟨y, y', hne⟩ := M.hnc i b
  obtain ⟨gs2, o2, hc2, hl2, he2⟩ := drop_alias n (passG n gs i b) hc jo (q - n) k (by omega)
    (by omega) heq1 ⟨y, y', by rw [he y, he y']; exact hne⟩
  exact M.nored ⟨i, b, gs2, o2, hc2, by omega, fun y => by rw [he2 y, he y]⟩

theorem Min.reader (M : Min n gs o) (i : Fin (n + 1)) (B : ℕ → Prop) (hi : B i) (ho : ¬ B o) :
    ∃ p g, gs[p]? = some g ∧ ¬ B (n + 1 + p) ∧ ∃ a ∈ g.inputs, B a := by
  apply exists_reader (n + 1) i B hi gs o ho
  by_contra hns
  refine M.hdep i (fun _ => false) ?_
  exact (agree_wiresFrom (Function.update (fun _ => false) i (!false)) (fun _ => false) gs _ _ _
    (agree_inputs _ _)).2.2 o (by
      intro k hk
      have : k ≠ i := fun e => hns (e ▸ hk)
      simp [Function.update_of_ne this])


theorem Min.cb (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (B : ℕ → Prop) (hi : B i)
    (hB : ∀ a, B a → IsC n gs i b a) :
    ∃ h1 h2, h1 ≠ h2 ∧ ¬ B (n + 1 + h1) ∧ ¬ B (n + 1 + h2) ∧ RC n gs i b h1 ∧ RC n gs i b h2 := by
  have ho : ¬ B o := fun h => by
    obtain ⟨c, hc⟩ := hB o h
    exact M.out i b c hc
  obtain ⟨h1, g1, hg1, hB1, a1, ha1, hBa1⟩ := M.reader i B hi ho
  have r1 : RC n gs i b h1 := ⟨g1, hg1, a1, ha1, hB a1 hBa1⟩
  by_cases hex : ∃ h2 g2, h2 ≠ h1 ∧ gs[h2]? = some g2 ∧ ¬ B (n + 1 + h2) ∧ ∃ a ∈ g2.inputs, B a
  · obtain ⟨h2, g2, hne, hg2, hB2, a2, ha2, hBa2⟩ := hex
    exact ⟨h1, h2, Ne.symm hne, hB1, hB2, r1, ⟨g2, hg2, a2, ha2, hB a2 hBa2⟩⟩
  by_cases hc1 : IsC n gs i b (n + 1 + h1)
  · obtain ⟨h2, g2, hg2, hB2, a2, ha2, hBa2⟩ := M.reader i (fun a => B a ∨ a = n + 1 + h1)
      (Or.inl hi) (fun h => h.elim ho (fun e => by
        obtain ⟨c, hc⟩ := hc1
        exact M.out i b c (by rw [e]; exact hc)))
    have hB2' : ¬ (B (n + 1 + h2) ∨ n + 1 + h2 = n + 1 + h1) := hB2
    have hBa2' : B a2 ∨ a2 = n + 1 + h1 := hBa2
    refine ⟨h1, h2, fun e => hB2' (Or.inr (by rw [e])), hB1, fun h => hB2' (Or.inl h), r1,
      g2, hg2, a2, ha2, ?_⟩
    rcases hBa2' with h | h
    · exact hB a2 h
    · rw [h]; exact hc1
  · exfalso
    obtain ⟨c1, hc1'⟩ := hB a1 hBa1
    obtain ⟨hop, _, w, hw, hwn⟩ := st_shape n gs M.hcl i b h1 g1 hg1 a1 ha1 c1 hc1'
      (fun c' h => hc1 ⟨c', h⟩)
    have hBw : ¬ B w := fun h => by
      obtain ⟨c, hc⟩ := hB w h
      exact hwn c hc
    have hwlt : w < n + 1 + h1 := (M.hcl h1 g1 hg1).lt w hw
    have hl1 : h1 < gs.length := (List.getElem?_eq_some_iff.1 hg1).1
    obtain ⟨u, hu⟩ := takes gs M.m1 w (by omega) (fixBit g1)
    apply M.hdep i u
    refine agree_B gs M.hcl _ _ B (o + 1) ?_ ?_ o (by omega) ho
    · intro j hj hBj
      rw [vl_input gs _ j hj, vl_input gs _ j hj]
      exact Function.update_of_ne
        (fun e => hBj (by rw [show j = (i : ℕ) from congrArg Fin.val e]; exact hi)) _ _
    · intro p g hp _ hBp hr hear
      obtain ⟨a, ha, hBa⟩ := hr
      have hp1 : p = h1 := by
        by_contra hne
        exact hex ⟨p, g, hne, hp, hBp, a, ha, hBa⟩
      rw [hp1] at hear ⊢
      rw [vl_abs gs M.hcl _ h1 g1 hg1 hop w hw (by rw [hear w hwlt hBw]; exact hu),
        vl_abs gs M.hcl u h1 g1 hg1 hop w hw hu]


theorem Min.one_const (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (p q : ℕ) (hpq : p ≠ q)
    (gp gq : Gate) (hp : gs[p]? = some gp) (hq : gs[q]? = some gq)
    (cp : IsC n gs i b (n + 1 + p)) (cq : IsC n gs i b (n + 1 + q)) : False := by
  obtain ⟨h1, h2, h12, hB1, hB2, r1, r2⟩ := M.cb i b
    (fun a => a = (i : ℕ) ∨ a = n + 1 + p ∨ a = n + 1 + q) (Or.inl rfl) (by
      intro a ha
      rcases ha with e | e | e
      · rw [e]; exact ⟨b, stF_self n gs i b⟩
      · rw [e]; exact cp
      · rw [e]; exact cq)
  have hB1' : ¬ (n + 1 + h1 = (i : ℕ) ∨ n + 1 + h1 = n + 1 + p ∨ n + 1 + h1 = n + 1 + q) := hB1
  have hB2' : ¬ (n + 1 + h2 = (i : ℕ) ∨ n + 1 + h2 = n + 1 + p ∨ n + 1 + h2 = n + 1 + q) := hB2
  exact M.nf4 i b p q h1 h2 hpq (fun e => hB1' (Or.inr (Or.inl (by rw [e]))))
    (fun e => hB2' (Or.inr (Or.inl (by rw [e])))) (fun e => hB1' (Or.inr (Or.inr (by rw [e]))))
    (fun e => hB2' (Or.inr (Or.inr (by rw [e])))) h12
    (rc_of_const n gs M.hcl i b p gp hp cp) (rc_of_const n gs M.hcl i b q gq hq cq) r1 r2

theorem Min.reader_const (M : Min n gs o) (i : Fin (n + 1)) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hr : (i : ℕ) ∈ g.inputs) : IsC n gs i (fixBit g) (n + 1 + p) :=
  const_read n gs M.hcl i _ p g hp i hr (stF_self n gs i _)


theorem Min.no_not (M : Min n gs o) (i : Fin (n + 1)) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hop : g.op = GateOp.not) (hr : (i : ℕ) ∈ g.inputs) : False := by
  have hin : g.inputs = [(i : ℕ)] := by
    rcases M.hcl p g hp with ⟨_, j, _, hin⟩ | ⟨h, _⟩
    · rw [hin] at hr
      have e : (i : ℕ) = j := by simpa using hr
      rw [hin, e]
    · rcases h with h | h <;> rw [hop] at h <;> cases h
  have hN : ∀ b, IsC n gs i b (n + 1 + p) := fun b =>
    st_allconst n gs M.hcl i b p g hp (fun a ha => by
      rw [hin] at ha
      have e : a = (i : ℕ) := by simpa using ha
      rw [e]; exact ⟨b, stF_self n gs i b⟩)
  have hNv : ∀ b, stF n gs i b (n + 1 + p) = Stat.const (!b) := by
    intro b
    obtain ⟨c, hc⟩ := hN b
    have h1 := st_val_const n gs M.hcl i b (n + 1 + p) c hc (fun _ => false)
    have h2 : vl gs (ins i b fun _ => false) (i : ℕ) = b := by
      rw [vl_input gs _ i i.isLt]; simp [ins]
    have h3 : c = !b := by
      rw [← h1, vl_gate gs M.hcl _ p g hp, hop, hin]
      simp [GateOp.eval, h2]
    rw [hc, h3]
  have ho : ¬ (o = (i : ℕ) ∨ o = n + 1 + p) := by
    intro h
    rcases h with e | e
    · exact M.out i false false (by rw [e]; exact stF_self n gs i false)
    · exact M.out i false _ (by rw [e]; exact hNv false)
  obtain ⟨q, gq, hq, hBq, a, ha, hBa⟩ :=
    M.reader i (fun a => a = (i : ℕ) ∨ a = n + 1 + p) (Or.inl rfl) ho
  have hBq' : ¬ (n + 1 + q = (i : ℕ) ∨ n + 1 + q = n + 1 + p) := hBq
  have hBa' : a = (i : ℕ) ∨ a = n + 1 + p := hBa
  have hpq : p ≠ q := fun e => hBq' (Or.inr (by rw [e]))
  have hcq : ∃ b, IsC n gs i b (n + 1 + q) := by
    rcases hBa' with e | e
    · exact ⟨fixBit gq, M.reader_const i q gq hq (e ▸ ha)⟩
    · refine ⟨!fixBit gq, const_read n gs M.hcl i _ q gq hq (n + 1 + p) (e ▸ ha) ?_⟩
      rw [hNv]; simp
  obtain ⟨b0, hb0⟩ := hcq
  exact M.one_const i b0 p q hpq g gq hp hq (hN b0) hb0


theorem Min.forced (M : Min n gs o) (X : Fin (n + 1)) (p q : ℕ) (gp : Gate)
    (hp : gs[p]? = some gp) (hXp : (X : ℕ) ∈ gp.inputs)
    (hR : ∀ p' g', gs[p']? = some g' → (X : ℕ) ∈ g'.inputs → p' = p ∨ p' = q)
    (hqo : o ≠ n + 1 + q) (u : Fin (n + 1) → Bool)
    (hq : vl gs (Function.update u X (!u X)) (n + 1 + q) = vl gs u (n + 1 + q) ∨
      ∀ (p' : ℕ) (g' : Gate), gs[p']? = some g' → (n + 1 + q) ∉ g'.inputs) :
    vl gs u (n + 1 + p) = u X := by
  by_contra hne
  have hX : vl gs u X = u X := vl_input gs u X X.isLt
  have hX' : vl gs (Function.update u X (!u X)) X = !u X := by
    rw [vl_input gs _ X X.isLt]; simp
  have key : vl gs (Function.update u X (!u X)) (n + 1 + p) = vl gs u (n + 1 + p) := by
    rcases M.hcl p gp hp with ⟨hopn, _⟩ | ⟨hop, j, k, _, _, hin⟩
    · exact (M.no_not X p gp hp hopn hXp).elim
    · have e1 : ∀ v : Fin (n + 1) → Bool,
          vl gs v (n + 1 + p) = gp.op.eval [vl gs v j, vl gs v k] := by
        intro v
        rw [vl_gate gs M.hcl v p gp hp, hin]
        rfl
      rw [e1 u] at hne
      rw [e1 u, e1 (Function.update u X (!u X))]
      have hjk : (X : ℕ) = j ∨ (X : ℕ) = k := by rw [hin] at hXp; simpa using hXp
      rcases hjk with e | e
      · rw [← e, hX] at hne
        rw [← e, hX', hX]
        revert hne
        generalize vl gs (Function.update u X (!u X)) k = w'
        generalize vl gs u k = w
        generalize u X = x
        rcases hop with hop | hop <;> rw [hop] <;> cases x <;> cases w <;> cases w' <;>
          simp [GateOp.eval]
      · rw [← e, hX] at hne
        rw [← e, hX', hX]
        revert hne
        generalize vl gs (Function.update u X (!u X)) j = w'
        generalize vl gs u j = w
        generalize u X = x
        rcases hop with hop | hop <;> rw [hop] <;> cases x <;> cases w <;> cases w' <;>
          simp [GateOp.eval]
  apply M.hdep X u
  refine agree_B gs M.hcl _ _ (fun a => a = (X : ℕ) ∨ a = n + 1 + q) (o + 1) ?_ ?_ o (by omega) ?_
  · intro j hj hBj
    have hBj' : ¬ (j = (X : ℕ) ∨ j = n + 1 + q) := hBj
    rw [vl_input gs _ j hj, vl_input gs _ j hj]
    exact Function.update_of_ne (fun e => hBj' (Or.inl (congrArg Fin.val e))) _ _
  · intro p' g' hp' _ hB' hr hear
    have hB'' : ¬ (n + 1 + p' = (X : ℕ) ∨ n + 1 + p' = n + 1 + q) := hB'
    obtain ⟨a, ha, hBa⟩ := hr
    have hBa' : a = (X : ℕ) ∨ a = n + 1 + q := hBa
    by_cases hx : (X : ℕ) ∈ g'.inputs
    · rcases hR p' g' hp' hx with e | e
      · rw [e]; exact key
      · exact absurd (Or.inr (by rw [e])) hB''
    · rcases hq with hq | hq
      · apply vl_congr gs M.hcl _ _ p' g' hp'
        intro a' ha'
        by_cases e1 : a' = n + 1 + q
        · rw [e1]; exact hq
        · exact hear a' ((M.hcl p' g' hp').lt a' ha')
            (fun hb => (hb : a' = (X : ℕ) ∨ a' = n + 1 + q).elim (fun e => hx (e ▸ ha')) e1)
      · rcases hBa' with e | e
        · exact absurd (e ▸ ha) hx
        · exact absurd (e ▸ ha) (hq p' g' hp')
  · exact fun (h : o = (X : ℕ) ∨ o = n + 1 + q) => h.elim
      (fun e => M.out X false false (by rw [e]; exact stF_self n gs X false)) hqo


theorem Min.block2 (M : Min n gs o) (Z : Fin (n + 1)) (B : ℕ → Prop) (hZ : B Z) (ho : ¬ B o)
    (u : Fin (n + 1) → Bool) (ha hb : ℕ) (ga gb : Gate) (hga : gs[ha]? = some ga)
    (hgb : gs[hb]? = some gb)
    (hout : ∀ p' g', gs[p']? = some g' → ¬ B (n + 1 + p') → (∃ a ∈ g'.inputs, B a) →
      p' = ha ∨ p' = hb)
    (hopa : ga.op = GateOp.and ∨ ga.op = GateOp.or) (w : ℕ) (hw : w ∈ ga.inputs) (hBw : ¬ B w)
    (hv : vl gs u w = fixBit ga)
    (hagree : ∀ a ∈ gb.inputs, B a → vl gs (Function.update u Z (!u Z)) a = vl gs u a) :
    False := by
  apply M.hdep Z u
  refine agree_B gs M.hcl _ _ B (o + 1) ?_ ?_ o (by omega) ho
  · intro j hj hBj
    rw [vl_input gs _ j hj, vl_input gs _ j hj]
    exact Function.update_of_ne
      (fun e => hBj (by rw [show j = (Z : ℕ) from congrArg Fin.val e]; exact hZ)) _ _
  · intro p' g' hp' _ hB' hr hear
    rcases hout p' g' hp' hB' hr with e | e
    · rw [e] at hear ⊢
      have hwlt : w < n + 1 + ha := (M.hcl ha ga hga).lt w hw
      rw [vl_abs gs M.hcl _ ha ga hga hopa w hw (by rw [hear w hwlt hBw]; exact hv),
        vl_abs gs M.hcl u ha ga hga hopa w hw hv]
    · rw [e] at hear ⊢
      apply vl_congr gs M.hcl _ _ hb gb hgb
      intro a haa
      by_cases hBa : B a
      · exact hagree a haa hBa
      · exact hear a ((M.hcl hb gb hgb).lt a haa) hBa


theorem Min.before (M : Min n gs o) (Z : Fin (n + 1)) (B : ℕ → Prop) (hZ : B Z)
    (u : Fin (n + 1) → Bool) (w : ℕ) (hBw : ¬ B w)
    (hne : vl gs (Function.update u Z (!u Z)) w ≠ vl gs u w) :
    ∃ p' g', gs[p']? = some g' ∧ n + 1 + p' ≤ w ∧ ¬ B (n + 1 + p') ∧ ∃ a ∈ g'.inputs, B a := by
  by_contra hno
  apply hne
  refine agree_B gs M.hcl _ _ B (w + 1) ?_ ?_ w (by omega) hBw
  · intro j hj hBj
    rw [vl_input gs _ j hj, vl_input gs _ j hj]
    exact Function.update_of_ne
      (fun e => hBj (by rw [show j = (Z : ℕ) from congrArg Fin.val e]; exact hZ)) _ _
  · intro p' g' hp' hlt hB' hr _
    exact (hno ⟨p', g', hp', by omega, hB', hr⟩).elim


theorem Min.second (M : Min n gs o) (X Y : Fin (n + 1)) (hXY : X ≠ Y) (pG : ℕ) (gG : Gate)
    (hG : gs[pG]? = some gG) (hop : gG.op = GateOp.and ∨ gG.op = GateOp.or)
    (hY : (Y : ℕ) ∈ gG.inputs) :
    ∃ r gr, r ≠ pG ∧ gs[r]? = some gr ∧ (X : ℕ) ∈ gr.inputs := by
  by_contra hno
  have hu : ∀ v : Fin (n + 1) → Bool, v Y = fixBit gG → vl gs v (n + 1 + pG) = fixBit gG :=
    fun v hv => vl_abs gs M.hcl v pG gG hG hop Y hY (by rw [vl_input gs v Y Y.isLt]; exact hv)
  apply M.hdep X (fun _ => fixBit gG)
  refine agree_B gs M.hcl _ _ (fun a => a = (X : ℕ)) (o + 1) ?_ ?_ o (by omega) ?_
  · intro j hj hBj
    have hBj' : ¬ (j = (X : ℕ)) := hBj
    rw [vl_input gs _ j hj, vl_input gs _ j hj]
    exact Function.update_of_ne (fun e => hBj' (congrArg Fin.val e)) _ _
  · intro p g hp _ _ hr _
    obtain ⟨a, ha, hBa⟩ := hr
    have hBa' : a = (X : ℕ) := hBa
    have hpG : p = pG := by
      by_contra hne
      exact hno ⟨p, g, hne, hp, hBa' ▸ ha⟩
    rw [hpG]
    rw [hu _ (by rw [Function.update_of_ne hXY.symm]), hu _ rfl]
  · exact fun (e : o = (X : ℕ)) => M.out X false false (by rw [e]; exact stF_self n gs X false)


theorem Min.side (M : Min n gs o) (X Y : Fin (n + 1)) (hXY : X ≠ Y) (pG : ℕ) (gG : Gate)
    (hG : gs[pG]? = some gG) (hop : gG.op = GateOp.and ∨ gG.op = GateOp.or)
    (hX : (X : ℕ) ∈ gG.inputs) (hY : (Y : ℕ) ∈ gG.inputs) :
    ∃ r gr, r ≠ pG ∧ gs[r]? = some gr ∧ (X : ℕ) ∈ gr.inputs ∧
      (∀ p' g', gs[p']? = some g' → (X : ℕ) ∈ g'.inputs → p' = r ∨ p' = pG) ∧
      IsC n gs X (!fixBit gG) (n + 1 + r) ∧ fixBit gr = !fixBit gG ∧
      (gr.op = GateOp.and ∨ gr.op = GateOp.or) ∧ (n + 1 + pG) ∉ gr.inputs := by
  have cG : IsC n gs X (fixBit gG) (n + 1 + pG) := M.reader_const X pG gG hG hX
  obtain ⟨r, gr, hrG, hr, hXr⟩ := M.second X Y hXY pG gG hG hop hY
  have ncr : ¬ IsC n gs X (fixBit gG) (n + 1 + r) :=
    fun h => M.one_const X _ pG r (Ne.symm hrG) gG gr hG hr cG h
  have cr := M.reader_const X r gr hr hXr
  have hfr : fixBit gr = !fixBit gG := by
    by_contra hne
    apply ncr
    have e : fixBit gr = fixBit gG := by
      revert hne
      cases fixBit gr <;> cases fixBit gG <;> simp
    rw [← e]; exact cr
  have cr' : IsC n gs X (!fixBit gG) (n + 1 + r) := by rw [← hfr]; exact cr
  refine ⟨r, gr, hrG, hr, hXr, ?_, cr', hfr, ?_, ?_⟩
  · intro p' g' hp' hx
    by_contra hne
    have h1 : p' ≠ r := fun e => hne (Or.inl e)
    have h2 : p' ≠ pG := fun e => hne (Or.inr e)
    have cp := M.reader_const X p' g' hp' hx
    by_cases e : fixBit g' = fixBit gG
    · rw [e] at cp
      exact M.one_const X _ pG p' (Ne.symm h2) gG g' hG hp' cG cp
    · have e' : fixBit g' = !fixBit gG := by
        revert e
        cases fixBit g' <;> cases fixBit gG <;> simp
      rw [e'] at cp
      exact M.one_const X _ r p' (Ne.symm h1) gr g' hr hp' cr' cp
  · rcases M.hcl r gr hr with ⟨hopn, _⟩ | ⟨h, _⟩
    · exact (M.no_not X r gr hr hopn hXr).elim
    · exact h
  · intro hGr
    obtain ⟨c0, hc0⟩ := cG
    obtain ⟨_, _, w, hw, hwn⟩ := st_shape n gs M.hcl X (fixBit gG) r gr hr (n + 1 + pG) hGr c0 hc0
      (fun c' h => ncr ⟨c', h⟩)
    rcases two_inputs (M.hcl r gr hr) (X : ℕ) (n + 1 + pG) w hXr hGr
      (by have := X.isLt; omega) hw with e | e
    · exact hwn _ (by rw [e]; exact stF_self n gs X _)
    · exact hwn c0 (by rw [e]; exact hc0)


theorem Min.pair_false (M : Min n gs o) (X Y : Fin (n + 1)) (hXY : X ≠ Y) (pG : ℕ) (gG : Gate)
    (hG : gs[pG]? = some gG) (hop : gG.op = GateOp.and ∨ gG.op = GateOp.or)
    (hX : (X : ℕ) ∈ gG.inputs) (hY : (Y : ℕ) ∈ gG.inputs) : False := by
  have hXYn : (X : ℕ) ≠ (Y : ℕ) := fun e => hXY (Fin.ext e)
  obtain ⟨r, gr, hrG, hr, hXr, hRX, crX, hfr, hopr, hGr⟩ := M.side X Y hXY pG gG hG hop hX hY
  obtain ⟨r', gr', hr'G, hr', hYr', hRY, _, _, _, hGr'⟩ :=
    M.side Y X hXY.symm pG gG hG hop hY hX
  have cGX : IsC n gs X (fixBit gG) (n + 1 + pG) := M.reader_const X pG gG hG hX
  have cGY : IsC n gs Y (fixBit gG) (n + 1 + pG) := M.reader_const Y pG gG hG hY
  have hoX : o ≠ (X : ℕ) := fun e => M.out X false false (by rw [e]; exact stF_self n gs X false)
  have hoY : o ≠ (Y : ℕ) := fun e => M.out Y false false (by rw [e]; exact stF_self n gs Y false)
  have hoG : o ≠ n + 1 + pG := fun e => by
    have ⟨c, hc⟩ := cGX
    exact M.out X _ c (by rw [e]; exact hc)
  have hor : o ≠ n + 1 + r := fun e => by
    have ⟨c, hc⟩ := crX
    exact M.out X _ c (by rw [e]; exact hc)
  have hGv : ∀ (Z : Fin (n + 1)) (v : Fin (n + 1) → Bool), (Z : ℕ) ∈ gG.inputs →
      v Z = fixBit gG → vl gs v (n + 1 + pG) = fixBit gG :=
    fun Z v hZ hv => vl_abs gs M.hcl v pG gG hG hop Z hZ (by rw [vl_input gs v Z Z.isLt]; exact hv)
  have hrX : ∀ v : Fin (n + 1) → Bool, v X = fixBit gr → vl gs v (n + 1 + r) = fixBit gr :=
    fun v hv => vl_abs gs M.hcl v r gr hr hopr X hXr (by rw [vl_input gs v X X.isLt]; exact hv)
  have hGin : ∀ w ∈ gG.inputs, w = (X : ℕ) ∨ w = (Y : ℕ) :=
    fun w hw => two_inputs (M.hcl pG gG hG) X Y w hX hY hXYn hw
  have fX : ∀ u : Fin (n + 1) → Bool, u Y = fixBit gG → vl gs u (n + 1 + r) = u X := fun u hu =>
    M.forced X r pG gr hr hXr hRX hoG u (Or.inl (by
      rw [hGv Y _ hY (by rw [Function.update_of_ne hXY.symm]; exact hu), hGv Y u hY hu]))
  have hex1 : ∃ (h1 : ℕ) (g1 : Gate), gs[h1]? = some g1 ∧ (n + 1 + pG) ∈ g1.inputs := by
    by_contra hno
    refine M.m2 r gr hr X (by have := X.isLt; omega) (fun u => ?_)
    rw [vl_input gs u X X.isLt]
    exact M.forced X r pG gr hr hXr hRX hoG u
      (Or.inr (fun p' g' hp' hin => hno ⟨p', g', hp', hin⟩))
  obtain ⟨h1, g1, hg1, hGh1⟩ := hex1
  have h1G : h1 ≠ pG := fun e => by
    have := (M.hcl h1 g1 hg1).lt _ hGh1
    omega
  have h1r : h1 ≠ r := fun e => hGr (gate_eq hg1 hr e ▸ hGh1)
  have h1r' : h1 ≠ r' := fun e => hGr' (gate_eq hg1 hr' e ▸ hGh1)
  by_cases hrr : r = r'
  swap
  · by_cases hrc : RC n gs Y (fixBit gG) r
    · exact M.nf4 Y (fixBit gG) pG r' h1 r (Ne.symm hr'G) (Ne.symm h1G) (Ne.symm hrG)
        (Ne.symm h1r') (Ne.symm hrr) h1r ⟨gG, hG, Y, hY, _, stF_self n gs Y _⟩
        ⟨gr', hr', Y, hYr', _, stF_self n gs Y _⟩ ⟨g1, hg1, _, hGh1, cGY⟩ hrc
    · obtain ⟨q, hnq, hq⟩ := st_fresh n gs M.hcl Y (fixBit gG) r gr hr
        (fun a ha c hc => hrc ⟨gr, hr, a, ha, c, hc⟩)
      obtain ⟨k, hk, hkX⟩ := st_other n gs Y (fixBit gG) X hXY
      refine M.ndup Y (fixBit gG) pG r' h1 (Ne.symm hr'G) (Ne.symm h1G) (Ne.symm h1r')
        ⟨gG, hG, Y, hY, _, stF_self n gs Y _⟩ ⟨gr', hr', Y, hYr', _, stF_self n gs Y _⟩
        ⟨g1, hg1, _, hGh1, cGY⟩ (n + 1 + r) X q k hq hnq hkX (by omega) (fun y => ?_)
      rw [vl_input gs _ X X.isLt]
      exact fX _ (by simp [ins])
  · have hRY' : ∀ p' g', gs[p']? = some g' → (Y : ℕ) ∈ g'.inputs → p' = r ∨ p' = pG := by
      intro p' g' hp' hy
      rw [hrr]; exact hRY p' g' hp' hy
    have hex2 : ∃ (h2 : ℕ) (g2 : Gate), gs[h2]? = some g2 ∧ (n + 1 + r) ∈ g2.inputs := by
      by_contra hno
      refine M.m2 pG gG hG X (by have := X.isLt; omega) (fun u => ?_)
      rw [vl_input gs u X X.isLt]
      exact M.forced X pG r gG hG hX (fun p' g' hp' hx => (hRX p' g' hp' hx).symm) hor u
        (Or.inr (fun p' g' hp' hin => hno ⟨p', g', hp', hin⟩))
    obtain ⟨h2, g2, hg2, hrh2⟩ := hex2
    have hrG' : (n + 1 + r) ∉ gG.inputs := fun h => by
      rcases hGin _ h with e | e
      · have := X.isLt; omega
      · have := Y.isLt; omega
    have h2r : h2 ≠ r := fun e => by
      have := (M.hcl h2 g2 hg2).lt _ hrh2
      omega
    have h2G : h2 ≠ pG := fun e => hrG' (gate_eq hg2 hG e ▸ hrh2)
    have h1u : ∀ p' g', gs[p']? = some g' → (n + 1 + pG) ∈ g'.inputs → p' = h1 := by
      intro p' g' hp' hin
      by_contra hne
      have e1 : p' ≠ pG := fun e => by
        have := (M.hcl p' g' hp').lt _ hin
        omega
      have e2 : p' ≠ r := fun e => hGr (gate_eq hp' hr e ▸ hin)
      exact M.nf4 X (fixBit gG) pG r h1 p' (Ne.symm hrG) (Ne.symm h1G) (Ne.symm e1)
        (Ne.symm h1r) (Ne.symm e2) (Ne.symm hne) ⟨gG, hG, X, hX, _, stF_self n gs X _⟩
        ⟨gr, hr, X, hXr, _, stF_self n gs X _⟩ ⟨g1, hg1, _, hGh1, cGX⟩ ⟨g', hp', _, hin, cGX⟩
    have h2u : ∀ p' g', gs[p']? = some g' → (n + 1 + r) ∈ g'.inputs → p' = h2 := by
      intro p' g' hp' hin
      by_contra hne
      have e1 : p' ≠ pG := fun e => hrG' (gate_eq hp' hG e ▸ hin)
      have e2 : p' ≠ r := fun e => by
        have := (M.hcl p' g' hp').lt _ hin
        omega
      exact M.nf4 X (!fixBit gG) pG r h2 p' (Ne.symm hrG) (Ne.symm h2G) (Ne.symm e1)
        (Ne.symm h2r) (Ne.symm e2) (Ne.symm hne) ⟨gG, hG, X, hX, _, stF_self n gs X _⟩
        ⟨gr, hr, X, hXr, _, stF_self n gs X _⟩ ⟨g2, hg2, _, hrh2, crX⟩ ⟨g', hp', _, hin, crX⟩
    have n1X : ¬ IsC n gs X (fixBit gG) (n + 1 + h1) :=
      fun h => M.one_const X _ pG h1 (Ne.symm h1G) gG g1 hG hg1 cGX h
    have n2X : ¬ IsC n gs X (!fixBit gG) (n + 1 + h2) :=
      fun h => M.one_const X _ r h2 (Ne.symm h2r) gr g2 hr hg2 crX h
    have ⟨cg, hcg⟩ := cGX
    have ⟨cr, hcr⟩ := crX
    obtain ⟨hop1, hf1, w1, hw1, hw1n⟩ := st_shape n gs M.hcl X (fixBit gG) h1 g1 hg1 _ hGh1 cg hcg
      (fun c' h => n1X ⟨c', h⟩)
    obtain ⟨hop2, hf2, w2, hw2, hw2n⟩ := st_shape n gs M.hcl X (!fixBit gG) h2 g2 hg2 _ hrh2 cr
      hcr (fun c' h => n2X ⟨c', h⟩)
    have hcgv : cg = fixBit gG := by
      have h := st_val_const n gs M.hcl X (fixBit gG) (n + 1 + pG) cg hcg (fun _ => false)
      rw [hGv X _ hX (by simp [ins])] at h
      exact h.symm
    have hcrv : cr = fixBit gr := by
      have h := st_val_const n gs M.hcl X (!fixBit gG) (n + 1 + r) cr hcr (fun _ => false)
      rw [hrX _ (by simp [ins, hfr])] at h
      exact h.symm
    have f1 : fixBit g1 = !fixBit gG := by
      rw [hcgv] at hf1
      revert hf1
      cases fixBit g1 <;> cases fixBit gG <;> simp
    have f2 : fixBit g2 = fixBit gG := by
      rw [hcrv, hfr] at hf2
      revert hf2
      cases fixBit g2 <;> cases fixBit gG <;> simp
    have h12 : h1 ≠ h2 := fun e => by
      have e' : g1 = g2 := gate_eq hg1 hg2 e
      rw [e', f2] at f1
      revert f1
      cases fixBit gG <;> simp
    have hr1 : (n + 1 + r) ∉ g1.inputs := fun h => h12 (h2u h1 g1 hg1 h)
    have hG2 : (n + 1 + pG) ∉ g2.inputs := fun h => h12 (h1u h2 g2 hg2 h).symm
    have hX1 : (X : ℕ) ∉ g1.inputs := fun h => (hRX h1 g1 hg1 h).elim h1r h1G
    have hY1 : (Y : ℕ) ∉ g1.inputs := fun h => (hRY' h1 g1 hg1 h).elim h1r h1G
    have hX2 : (X : ℕ) ∉ g2.inputs := fun h => (hRX h2 g2 hg2 h).elim h2r h2G
    have hY2 : (Y : ℕ) ∉ g2.inputs := fun h => (hRY' h2 g2 hg2 h).elim h2r h2G
    have hBw1X : ¬ (w1 = (X : ℕ) ∨ w1 = n + 1 + pG ∨ w1 = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hX1 (e ▸ hw1)
      · exact hw1n cg (by rw [e]; exact hcg)
      · exact hr1 (e ▸ hw1)
    have hBw1Y : ¬ (w1 = (Y : ℕ) ∨ w1 = n + 1 + pG ∨ w1 = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hY1 (e ▸ hw1)
      · exact hw1n cg (by rw [e]; exact hcg)
      · exact hr1 (e ▸ hw1)
    have hBw2X : ¬ (w2 = (X : ℕ) ∨ w2 = n + 1 + pG ∨ w2 = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hX2 (e ▸ hw2)
      · exact hG2 (e ▸ hw2)
      · exact hw2n cr (by rw [e]; exact hcr)
    have hBw2Y : ¬ (w2 = (Y : ℕ) ∨ w2 = n + 1 + pG ∨ w2 = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hY2 (e ▸ hw2)
      · exact hG2 (e ▸ hw2)
      · exact hw2n cr (by rw [e]; exact hcr)
    have hout : ∀ (Z : Fin (n + 1)),
        (∀ p' g', gs[p']? = some g' → (Z : ℕ) ∈ g'.inputs → p' = r ∨ p' = pG) →
        ∀ p' g', gs[p']? = some g' →
          ¬ (n + 1 + p' = (Z : ℕ) ∨ n + 1 + p' = n + 1 + pG ∨ n + 1 + p' = n + 1 + r) →
          (∃ a ∈ g'.inputs, a = (Z : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) →
          p' = h1 ∨ p' = h2 := by
      intro Z hRZ p' g' hp' hB hr
      obtain ⟨a, ha, hBa⟩ := hr
      rcases hBa with e | e | e
      · exfalso
        rcases hRZ p' g' hp' (e ▸ ha) with e' | e'
        · exact hB (Or.inr (Or.inr (by rw [e'])))
        · exact hB (Or.inr (Or.inl (by rw [e'])))
      · exact Or.inl (h1u p' g' hp' (e ▸ ha))
      · exact Or.inr (h2u p' g' hp' (e ▸ ha))
    have hoBY : ¬ (o = (Y : ℕ) ∨ o = n + 1 + pG ∨ o = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hoY e
      · exact hoG e
      · exact hor e
    have A2 : ∀ u : Fin (n + 1) → Bool, vl gs u w2 = fixBit gG → u X = fixBit gG → False := by
      intro u hv hx
      refine M.block2 Y (fun a => a = (Y : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) (Or.inl rfl)
        hoBY u h2 h1 g2 g1 hg2 hg1 (fun p' g' hp' hB hr => (hout Y hRY' p' g' hp' hB hr).symm)
        hop2 w2 hw2 hBw2Y (by rw [f2]; exact hv) ?_
      intro a ha hBa
      rcases (hBa : a = (Y : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) with e | e | e
      · exact absurd (e ▸ ha) hY1
      · rw [e, hGv X _ hX (by rw [Function.update_of_ne hXY]; exact hx), hGv X u hX hx]
      · exact absurd (e ▸ ha) hr1
    have A4 : ∀ u : Fin (n + 1) → Bool, vl gs u w1 = !fixBit gG → u X = !fixBit gG → False := by
      intro u hv hx
      refine M.block2 Y (fun a => a = (Y : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) (Or.inl rfl)
        hoBY u h1 h2 g1 g2 hg1 hg2 (hout Y hRY') hop1 w1 hw1 hBw1Y (by rw [f1]; exact hv) ?_
      intro a ha hBa
      rcases (hBa : a = (Y : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) with e | e | e
      · exact absurd (e ▸ ha) hY2
      · exact absurd (e ▸ ha) hG2
      · rw [e, hrX _ (by rw [Function.update_of_ne hXY, hfr]; exact hx),
          hrX u (by rw [hfr]; exact hx)]
    have hl1 : h1 < gs.length := (List.getElem?_eq_some_iff.1 hg1).1
    have hl2 : h2 < gs.length := (List.getElem?_eq_some_iff.1 hg2).1
    have hw1lt := (M.hcl h1 g1 hg1).lt w1 hw1
    have hw2lt := (M.hcl h2 g2 hg2).lt w2 hw2
    have lt12 : h1 < h2 := by
      obtain ⟨u, hu⟩ := takes gs M.m1 w2 (by omega) (fixBit gG)
      have hx : u X = !fixBit gG := by
        have h := A2 u hu
        revert h
        cases u X <;> cases fixBit gG <;> simp
      have hne : vl gs (Function.update u X (!u X)) w2 ≠ vl gs u w2 := fun e =>
        A2 _ (by rw [e]; exact hu) (by simp [hx])
      obtain ⟨p', g', hp', hle, hB', hr'⟩ := M.before X
        (fun a => a = (X : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) (Or.inl rfl) u w2 hBw2X hne
      rcases hout X hRX p' g' hp' hB' hr' with e | e
      · rw [e] at hle; omega
      · rw [e] at hle; omega
    have lt21 : h2 < h1 := by
      obtain ⟨u, hu⟩ := takes gs M.m1 w1 (by omega) (!fixBit gG)
      have hx : u X = fixBit gG := by
        have h := A4 u hu
        revert h
        cases u X <;> cases fixBit gG <;> simp
      have hne : vl gs (Function.update u X (!u X)) w1 ≠ vl gs u w1 := fun e =>
        A4 _ (by rw [e]; exact hu) (by simp [hx])
      obtain ⟨p', g', hp', hle, hB', hr'⟩ := M.before X
        (fun a => a = (X : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) (Or.inl rfl) u w1 hBw1X hne
      rcases hout X hRX p' g' hp' hB' hr' with e | e
      · rw [e] at hle; omega
      · rw [e] at hle; omega
    omega


theorem Min.contra (M : Min n gs o) : False := by
  have hg0 : ∃ g0, gs[0]? = some g0 := by
    cases hgs : gs with
    | nil =>
      exfalso
      obtain ⟨p, g, hp, _⟩ := M.reader 0 (fun a => a = ((0 : Fin (n + 1)) : ℕ)) rfl
        (fun (e : o = ((0 : Fin (n + 1)) : ℕ)) =>
          M.out 0 false false (by rw [e]; exact stF_self n gs 0 false))
      rw [hgs] at hp
      simp at hp
    | cons g _ => exact ⟨g, rfl⟩
  obtain ⟨g0, h0⟩ := hg0
  rcases M.hcl 0 g0 h0 with ⟨hop, j, hj, hin⟩ | ⟨hop, j, k, hj, hk, hin⟩
  · exact M.no_not ⟨j, by omega⟩ 0 g0 h0 hop (by rw [hin]; simp)
  · by_cases hjk : j = k
    · refine M.m2 0 g0 h0 j (by omega) (fun u => ?_)
      rw [vl_gate gs M.hcl u 0 g0 h0, hin, hjk]
      rcases hop with h | h <;> rw [h] <;> simp [GateOp.eval]
    · exact M.pair_false ⟨j, by omega⟩ ⟨k, by omega⟩ (fun e => hjk (congrArg Fin.val e)) 0 g0 h0
        hop (by rw [hin]; simp) (by rw [hin]; simp)

end




theorem par_lower4 : ∀ (n : ℕ) (c : Bool) (s : ℕ),
    HasClean (n + 1) (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) c) s → 4 * n ≤ s := by
  intro n
  induction n with
  | zero => intro c s _; omega
  | succ n ih =>
    intro c s h
    classical
    have hex : ∃ t, HasClean (n + 1 + 1)
        (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) t := ⟨s, h⟩
    obtain ⟨gs, o, hcl, hsz, hev⟩ := Nat.find_spec hex
    have hfs : Nat.find hex ≤ s := Nat.find_min' hex h
    have hev' : ∀ x : Fin (n + 1 + 1) → Bool, vl gs x o = xor (par (n + 1 + 1) x) c := hev
    have hmin : ∀ (gs' : List Gate) (o' : ℕ), CleanL (n + 1 + 1) gs' →
        (∀ x : Fin (n + 1 + 1) → Bool, vl gs' x o' = xor (par (n + 1 + 1) x) c) →
        gs.length ≤ gs'.length := by
      intro gs' o' hc' he'
      by_contra hlt
      exact Nat.find_min hex (m := gs'.length) (by omega) ⟨gs', o', hc', le_refl _, he'⟩
    suffices 4 * (n + 1) ≤ gs.length by omega
    by_contra hsmall
    have hncf : ∃ y y' : Fin (n + 1 + 1) → Bool, vl gs y o ≠ vl gs y' o := by
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      rw [hev', hev', par_snoc, par_snoc]
      cases par (n + 1) (fun _ => false) <;> cases c <;> simp
    have M : Min (n + 1) gs o :=
      { hcl := hcl
        hdep := by
          intro i u
          rw [hev', hev', par_flip]
          cases par (n + 1 + 1) u <;> cases c <;> simp
        hnc := by
          intro i b
          refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
          rw [hev', hev', par_insertNth, par_insertNth, par_snoc, par_snoc]
          cases par n (fun _ => false) <;> cases b <;> cases c <;> simp
        m1 := by
          intro p g hp c' hall
          have hpl : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
          obtain ⟨gs', o', hc', hl', he'⟩ := drop_const (n + 1 + 1) gs hcl o p c' hpl hall hncf
          have := hmin gs' o' hc' (fun x => by rw [he' x]; exact hev' x)
          omega
        m2 := by
          intro p g hp j hj hall
          have hpl : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
          obtain ⟨gs', o', hc', hl', he'⟩ :=
            drop_alias (n + 1 + 1) gs hcl o p j hpl hj hall hncf
          have := hmin gs' o' hc' (fun x => by rw [he' x]; exact hev' x)
          omega
        nored := by
          rintro ⟨i, b, gs', o', hc', hl', he'⟩
          have h' : HasClean (n + 1)
              (fun y : Fin (n + 1) → Bool => xor (par (n + 1) y) (xor b c)) gs'.length :=
            ⟨gs', o', hc', le_refl _, fun y => by
              show vl gs' y o' = _
              rw [he' y, hev', par_insertNth, Bool.xor_assoc]⟩
          have := ih _ _ h'
          omega }
    exact M.contra


theorem parity_lower4 : ∀ (n s : ℕ),
    HasCircuitSize n (fun x : Fin n → Bool =>
      decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)) s →
    4 * (n - 1) ≤ s := by
  intro n s h
  cases n with
  | zero => omega
  | succ n =>
    have e : (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false)
        = fun x : Fin (n + 1) → Bool =>
          decide ((Finset.univ.filter fun i : Fin (n + 1) => x i = true).card % 2 = 1) := by
      funext x
      simp [par]
    have h' : HasCircuitSize (n + 1)
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) s := by
      rw [e]; exact h
    have hnc : ∃ y y' : Fin (n + 1) → Bool,
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) y
          ≠ (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) y' := by
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      simp only [par_snoc]
      simp
    have := par_lower4 n false s (clean_of (n + 1) _ s hnc h')
    omega

end PEqualNP.MetaComplexity.Helpers




namespace PEqualNP.MetaComplexity.Helpers.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity


def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m


def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩


def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩


def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]


def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]


theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this


theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

theorem snoc_swap (n : ℕ) (p : Fin (n + 1)) (x : Fin (n + 1) → Bool) (b : Bool) :
    (Fin.snoc (fun j : Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
        Fin (n + 1) → Bool) ∘ (Equiv.swap p (Fin.last n))
      = Function.update x p b := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j = p
  · subst hj
    rw [Equiv.swap_apply_left, Fin.snoc_last, Function.update_self]
  · have hl : Equiv.swap p (Fin.last n) j ≠ Fin.last n := by
      intro e
      apply hj
      have := congrArg (Equiv.swap p (Fin.last n)) e
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hl
    rw [← ht, Fin.snoc_castSucc, ht, Equiv.swap_apply_self, Function.update_of_ne hj]


theorem gate_elim_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := relabel_size (⇑σ) f s h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by
      simp [hσ, Equiv.swap_apply_right]
    rw [this]
    exact hx0
  have hnc' : ∀ b : Bool, ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    intro b
    obtain ⟨x, y, hxy⟩ := hnc b
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨b, s', hs, h'⟩ := gate_elim_two n _ s hdep' hnc' hg
  refine ⟨b, s', hs, ?_⟩
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s' h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''


theorem fix_many {N : ℕ} (T : Finset (Fin N)) (hT : T.Nonempty) :
    ∀ (L : List (Fin N)) (f : (Fin N → Bool) → Bool), L.Nodup → (∀ p ∈ L, p ∉ T) →
    (∀ (a : Fin N → Bool) (pre post : List (Fin N)) (p : Fin N), L = pre ++ p :: post →
      ∃ x : Fin N → Bool, (∀ q ∈ pre, x q = a q) ∧ f (Function.update x p (!x p)) ≠ f x) →
    (∀ (a : Fin N → Bool), ∀ i ∈ T, ∃ x : Fin N → Bool, (∀ q ∈ L, x q = a q) ∧
      f (Function.update x i (!x i)) ≠ f x) →
    ∀ s : ℕ, HasCircuitSize N f s → T.card + 2 * L.length ≤ s + 1 := by
  obtain ⟨i0, hi0⟩ := hT
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i0.2; omega⟩
  intro L
  induction L with
  | nil =>
    intro f _ _ _ hC s h
    have := dep_lower_set (n + 1) f T (fun i hi => by
      obtain ⟨x, _, hx⟩ := hC (fun _ => false) i hi
      exact ⟨x, hx⟩) s h
    simpa using this
  | cons p L ih =>
    intro f hnd hdis hA hC s h
    have hpL : p ∉ L := (List.nodup_cons.1 hnd).1
    have hpT : p ∉ T := hdis p List.mem_cons_self
    have hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x := by
      obtain ⟨x, _, hx⟩ := hA (fun _ => false) [] L p rfl
      exact ⟨x, hx⟩
    have hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
        f (Function.update x p b) ≠ f (Function.update y p b) := by
      intro b
      obtain ⟨x, hxa, hx⟩ := hC (fun _ => b) i0 hi0
      have hxp : x p = b := hxa p List.mem_cons_self
      have hi0p : i0 ≠ p := fun e => hpT (e ▸ hi0)
      refine ⟨Function.update x i0 (!x i0), x, ?_⟩
      have e1 : Function.update (Function.update x i0 (!x i0)) p b
          = Function.update x i0 (!x i0) :=
        Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hi0p), hxp])
      have e2 : Function.update x p b = x := Function.update_eq_self_iff.2 hxp.symm
      rw [e1, e2]
      exact hx
    obtain ⟨b, s', hs, h'⟩ := gate_elim_at n f p s hdep hnc h
    have := ih (fun x => f (Function.update x p b)) (List.nodup_cons.1 hnd).2
      (fun q hq => hdis q (List.mem_cons_of_mem _ hq)) ?_ ?_ s' h'
    · simp only [List.length_cons]; omega
    · intro a pre post p' hL
      obtain ⟨x, hxa, hx⟩ := hA (Function.update a p b) (p :: pre) post p' (by rw [hL]; rfl)
      have hxp : x p = b := by
        rw [hxa p List.mem_cons_self, Function.update_self]
      have hp' : p' ≠ p := by
        intro e; apply hpL; rw [← e, hL]; simp
      refine ⟨x, fun q hq => ?_, ?_⟩
      · have hqp : q ≠ p := by
          intro e; apply hpL; rw [← e, hL]; simp [hq]
        rw [hxa q (List.mem_cons_of_mem _ hq), Function.update_of_ne hqp]
      · have e1 : Function.update (Function.update x p' (!x p')) p b
            = Function.update x p' (!x p') :=
          Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hp'), hxp])
        have e2 : Function.update x p b = x := Function.update_eq_self_iff.2 hxp.symm
        show f _ ≠ f _
        rw [e1, e2]
        exact hx
    · intro a i hi
      obtain ⟨x, hxa, hx⟩ := hC (Function.update a p b) i hi
      have hxp : x p = b := by
        rw [hxa p List.mem_cons_self, Function.update_self]
      have hip : i ≠ p := fun e => hpT (e ▸ hi)
      refine ⟨x, fun q hq => ?_, ?_⟩
      · have hqp : q ≠ p := fun e => hpL (e ▸ hq)
        rw [hxa q (List.mem_cons_of_mem _ hq), Function.update_of_ne hqp]
      · have e1 : Function.update (Function.update x i (!x i)) p b
            = Function.update x i (!x i) :=
          Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hip), hxp])
        have e2 : Function.update x p b = x := Function.update_eq_self_iff.2 hxp.symm
        show f _ ≠ f _
        rw [e1, e2]
        exact hx

end PEqualNP.MetaComplexity.Helpers.PermInputs




namespace PEqualNP.MetaComplexity.Helpers.Forest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs


theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool)
    (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) (s + 1) := relabel_size (⇑σ) f _ h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by
      simp [hσ, Equiv.swap_apply_right]
    rw [this]
    exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  have h' := PEqualNP.MetaComplexity.Helpers.gate_elim n _ b s hdep' hnc' hg
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''

end PEqualNP.MetaComplexity.Helpers.Forest




namespace PEqualNP.MetaComplexity.Helpers.Readers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.MetaComplexity.Helpers.PermInputs




def Dep {m : ℕ} (f : (Fin m → Bool) → Bool) (p : Fin m) : Prop :=
  ∃ x : Fin m → Bool, f (Function.update x p (!x p)) ≠ f x


abbrev set2 {m : ℕ} (x : Fin m → Bool) (p : Fin m) (a : Bool) (q : Fin m) (b : Bool) :
    Fin m → Bool :=
  Function.update (Function.update x p a) q b


def PairFunnel {m : ℕ} (f : (Fin m → Bool) → Bool) (p q : Fin m) : Prop :=
  ∃ a b : Bool, ∀ x : Fin m → Bool,
    f (set2 x p (!a) q b) = f (set2 x p a q (!b)) ∧
    f (set2 x p a q (!b)) = f (set2 x p (!a) q (!b))


def Drop {m : ℕ} (f : (Fin m → Bool) → Bool) (y : Fin m) (b : Bool) (k s : ℕ) : Prop :=
  ∃ s' : ℕ, s' + k ≤ s ∧ HasCircuitSize m (fun x => f (Function.update x y b)) s'


def Pays {m : ℕ} (f : (Fin m → Bool) → Bool) (y : Fin m) (s : ℕ) : Prop :=
  (Drop f y false 3 s ∧ Drop f y true 3 s) ∨ (Drop f y false 4 s ∧ Drop f y true 2 s) ∨
    (Drop f y false 2 s ∧ Drop f y true 4 s)


def RestrNC {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ p : Fin m, Dep f p → ∀ b : Bool, ∃ x y : Fin m → Bool,
    f (Function.update x p b) ≠ f (Function.update y p b)


def NoFunnel {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ p q : Fin m, p ≠ q → Dep f p → Dep f q → ¬ PairFunnel f p q




structure Least (m : ℕ) (f : (Fin m → Bool) → Bool) (gs : List Gate) (o : ℕ) : Prop where
  hcl : CleanL m gs
  hev : ∀ x : Fin m → Bool, vl gs x o = f x
  hmin : ∀ (gs' : List Gate) (o' : ℕ), CleanL m gs' → (∀ x : Fin m → Bool, vl gs' x o' = f x) →
    gs.length ≤ gs'.length


def Reads (gs : List Gate) (p w : ℕ) : Prop := ∃ g, gs[p]? = some g ∧ w ∈ g.inputs



theorem dep_nc {m : ℕ} {f : (Fin m → Bool) → Bool} {p : Fin m} (h : Dep f p) :
    ∃ x y : Fin m → Bool, f x ≠ f y := by
  obtain ⟨x, hx⟩ := h
  exact ⟨_, _, hx⟩

theorem Drop.mono {m : ℕ} {f : (Fin m → Bool) → Bool} {y : Fin m} {b : Bool} {k s k' s' : ℕ}
    (h : Drop f y b k s) (hk : k' ≤ k) (hs : s ≤ s') : Drop f y b k' s' := by
  obtain ⟨t, ht, hc⟩ := h
  exact ⟨t, by omega, hc⟩


theorem has_of_clean (k : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL k gs) :
    HasCircuitSize k (fun y => vl gs y o) gs.length := by
  refine ⟨⟨gs, o⟩, ?_, le_refl _, fun y => rfl⟩
  intro g hg
  exact (clean_nok k gs hcl g hg).1

theorem reads_lt {k : ℕ} {gs : List Gate} (hcl : CleanL k gs) {q w : ℕ} (h : Reads gs q w) :
    w < k + q := by
  obtain ⟨g, hg, hw⟩ := h
  exact (hcl q g hg).lt w hw

theorem reads_len {gs : List Gate} {q w : ℕ} (h : Reads gs q w) : q < gs.length := by
  obtain ⟨g, hg, _⟩ := h
  exact (List.getElem?_eq_some_iff.1 hg).1

theorem vl_beyond {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (w : ℕ) (h : k + gs.length ≤ w) :
    vl gs u w = false := by
  unfold vl
  exact List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)

theorem vl_not {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (q : ℕ) (g : Gate)
    (hq : gs[q]? = some g) (j : ℕ) (hop : g.op = GateOp.not) (hin : g.inputs = [j]) :
    vl gs u (k + q) = !vl gs u j := by
  rw [vl_gate gs hcl u q g hq, hop, hin]
  rfl




theorem exists_least (m : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ)
    (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (h : HasCircuitSize m f s) :
    ∃ (gs : List Gate) (o : ℕ), Least m f gs o ∧ gs.length ≤ s := by
  classical
  have hc := clean_of m f s hnc h
  have hex : ∃ t, HasClean m f t := ⟨s, hc⟩
  obtain ⟨gs, o, hcl, hsz, hev⟩ := Nat.find_spec hex
  have hfs : Nat.find hex ≤ s := Nat.find_min' hex hc
  refine ⟨gs, o, ⟨hcl, hev, ?_⟩, by omega⟩
  intro gs' o' hc' he'
  have := Nat.find_min' hex ⟨gs', o', hc', le_refl _, he'⟩
  omega




theorem drop_dead (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (hp : p < gs.length)
    (ho : o ≠ k + p) (hno : ∀ q, ¬ Reads gs q (k + p))
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  have hpos : 0 < k + p := by
    rcases hcl p g hg with ⟨_, j, hj, _⟩ | ⟨_, j, _, hj, _, _⟩ <;> omega
  let g0 : Gate := ⟨GateOp.and, [0, 0]⟩
  let gs' := gs.set p g0
  have hlen : gs'.length = gs.length := by simp [gs']
  have hget_p : gs'[p]? = some g0 := by simp [gs', hp]
  have hget_ne : ∀ r, r ≠ p → gs'[r]? = gs[r]? := by
    intro r hr
    simp [gs', Ne.symm hr]
  have hcl' : CleanL k gs' := by
    intro r g' hr'
    by_cases hrp : r = p
    · subst hrp
      rw [hget_p] at hr'
      cases hr'
      exact Or.inr ⟨Or.inl rfl, 0, 0, hpos, hpos, rfl⟩
    · rw [hget_ne r hrp] at hr'
      exact hcl r g' hr'
  have hagree : ∀ y : Fin k → Bool, ∀ w, w ≠ k + p → vl gs' y w = vl gs y w := by
    intro y w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hw
      by_cases hwk : w < k
      · rw [vl_input gs' y w hwk, vl_input gs y w hwk]
      · obtain ⟨r, rfl⟩ : ∃ r, w = k + r := ⟨w - k, by omega⟩
        have hrp : r ≠ p := fun e => hw (by rw [e])
        cases hr : gs[r]? with
        | none =>
          have hl : gs.length ≤ r := List.getElem?_eq_none_iff.1 hr
          rw [vl_beyond gs' y _ (by omega), vl_beyond gs y _ (by omega)]
        | some g' =>
          have hr' : gs'[r]? = some g' := by rw [hget_ne r hrp]; exact hr
          rw [vl_gate gs' hcl' y r g' hr', vl_gate gs hcl y r g' hr]
          congr 1
          apply List.map_congr_left
          intro a ha
          have hlt := (hcl r g' hr).lt a ha
          exact ih a hlt (fun e => hno r ⟨g', hr, e ▸ ha⟩)
  have halias : ∀ y : Fin k → Bool, vl gs' y (k + p) = vl gs' y 0 := by
    intro y
    rw [vl_gate gs' hcl' y p g0 hget_p]
    simp [g0, GateOp.eval]
  have hnc' : ∃ y y' : Fin k → Bool, vl gs' y o ≠ vl gs' y' o := by
    obtain ⟨y, y', h⟩ := hnc
    exact ⟨y, y', by rw [hagree y o ho, hagree y' o ho]; exact h⟩
  obtain ⟨gs'', o'', hc'', hl'', he''⟩ :=
    drop_alias k gs' hcl' o p 0 (by omega) hpos halias hnc'
  exact ⟨gs'', o'', hc'', by omega, fun y => by rw [he'' y, hagree y o ho]⟩



section

variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}

theorem Least.ncv (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) :
    ∃ y y' : Fin m → Bool, vl gs y o ≠ vl gs y' o := by
  obtain ⟨x, y, h⟩ := hnc
  exact ⟨x, y, by rw [L.hev, L.hev]; exact h⟩


theorem Least.lower (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (s : ℕ)
    (h : HasCircuitSize m f s) : gs.length ≤ s := by
  obtain ⟨gs', o', hc', hl', he'⟩ := clean_of m f s hnc h
  have := L.hmin gs' o' hc' he'
  omega


theorem Least.no_const (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (c : Bool) : ¬ ∀ u : Fin m → Bool, vl gs u (m + p) = c := by
  intro hall
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_const m gs L.hcl o p c hp hall (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega


theorem Least.no_alias (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (j : ℕ) (hj : j < m + p) :
    ¬ ∀ u : Fin m → Bool, vl gs u (m + p) = vl gs u j := by
  intro hall
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_alias m gs L.hcl o p j hp hj hall (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega


theorem Least.live (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (ho : o ≠ m + p) : ∃ q, p < q ∧ Reads gs q (m + p) := by
  by_contra hno
  have hno' : ∀ q, ¬ Reads gs q (m + p) := by
    intro q hq
    by_cases hpq : p < q
    · exact hno ⟨q, hpq, hq⟩
    · have := reads_lt L.hcl hq
      omega
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_dead m gs L.hcl o p hp ho hno' (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega


theorem Least.dep_read (L : Least m f gs o) (i : Fin m) (hd : Dep f i)
    (hnc : ∀ b : Bool, ∃ x y : Fin m → Bool,
      f (Function.update x i b) ≠ f (Function.update y i b)) : ∃ q, Reads gs q i := by
  by_contra hno
  have hno' : ∀ g ∈ gs, (i : ℕ) ∉ g.inputs := by
    intro g hg hi
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hg
    exact hno ⟨q, g, hq, hi⟩
  have hoi : o ≠ i := by
    intro e
    obtain ⟨x, y, hxy⟩ := hnc false
    apply hxy
    rw [← L.hev, ← L.hev, e, vl_input gs _ i i.isLt, vl_input gs _ i i.isLt]
    simp
  obtain ⟨x, hx⟩ := hd
  apply hx
  rw [← L.hev, ← L.hev]
  refine agree_except i gs _ _ hno' (by simp) ?_ o hoi
  intro j hj
  by_cases hjm : j < m
  · rw [show (List.ofFn (Function.update x i (!x i))).getD j false
        = Function.update x i (!x i) ⟨j, hjm⟩ from getD_ofFn m _ false ⟨j, hjm⟩,
      show (List.ofFn x).getD j false = x ⟨j, hjm⟩ from getD_ofFn m x false ⟨j, hjm⟩]
    exact Function.update_of_ne (fun e => hj (congrArg Fin.val e)) _ _
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

end



theorem upd_ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Fin (n + 1) → Bool) :
    Function.update x i b = ins i b (Fin.removeNth i x) :=
  (Fin.insertNth_removeNth i b x).symm

theorem restr_const {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hcl : CleanL (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool, vl gs x o = f x)
    (i : Fin (n + 1)) (b c : Bool) (h : stF n gs i b o = Stat.const c) (x : Fin (n + 1) → Bool) :
    f (Function.update x i b) = c := by
  rw [upd_ins, ← hev]
  exact st_val_const n gs hcl i b o c h _


theorem save (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o : ℕ)
    (hcl : CleanL (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool, vl gs x o = f x)
    (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (S : Finset ℕ) (hS : ∀ p ∈ S, RC n gs i b p) : Drop f i b S.card gs.length := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have hcount := elim_count n (statAt n i b, []) gs (clean_nok _ gs hcl) S (by
    intro p hp
    obtain ⟨g, hg, a, ha, c, hc⟩ := hS p hp
    refine ⟨g, hg, a, ha, ?_, c, hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  simp only [List.length_nil, zero_add] at hcount
  cases hst : stF n gs i b o with
  | const c =>
    exfalso
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy ((restr_const hcl hev i b c hst x).trans (restr_const hcl hev i b c hst y).symm)
  | wire j =>
    have hc : CleanL n (passG n gs i b) :=
      clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) gs _ _
        (fun g hg => (clean_nok _ gs hcl g hg).1) (inv_at n i b _) (by intro p g hp; simp at hp)
    have h2 := relabel_size (Fin.succAbove i) _ _ (has_of_clean n (passG n gs i b) j hc)
    have e : (fun x : Fin (n + 1) → Bool => f (Function.update x i b))
        = fun x => vl (passG n gs i b) (x ∘ Fin.succAbove i) j := by
      funext x
      rw [upd_ins, ← hev, st_val_wire n gs hcl i b o j hst]
      rfl
    refine ⟨(passG n gs i b).length, hcount, ?_⟩
    rw [e]
    exact h2



section

variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}

theorem Least.save (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (S : Finset ℕ) (hS : ∀ p ∈ S, RC n gs i b p) : Drop f i b S.card gs.length :=
  PEqualNP.MetaComplexity.Helpers.Readers.save n f gs o L.hcl L.hev i b hnc S hS

theorem Least.save2 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 : ℕ) (h12 : p1 ≠ p2) (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) :
    Drop f i b 2 gs.length := by
  have := L.save i b hnc {p1, p2} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption)
  rwa [Finset.card_pair h12] at this

theorem Least.save3 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 p3 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) :
    Drop f i b 3 gs.length := by
  have := L.save i b hnc {p1, p2, p3} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption)
  rwa [Finset.card_eq_three.2 ⟨p1, p2, p3, h12, h13, h23, rfl⟩] at this

theorem Least.save4 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 p3 p4 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
    Drop f i b 4 gs.length := by
  have := L.save i b hnc {p1, p2, p3, p4} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption)
  have hcard : ({p1, p2, p3, p4} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_eq_three.2 ⟨p2, p3, p4, h23, h24, h34, rfl⟩]
  rwa [hcard] at this

theorem rc_input {gs : List Gate} {q : ℕ} {i : Fin (n + 1)} (b : Bool) (h : Reads gs q i) :
    RC n gs i b q := by
  obtain ⟨g, hg, hin⟩ := h
  exact ⟨g, hg, i, hin, b, stF_self n gs i b⟩

theorem rc_of_reads {gs : List Gate} {q w : ℕ} {i : Fin (n + 1)} {b : Bool} (h : Reads gs q w)
    (hc : IsC n gs i b w) : RC n gs i b q := by
  obtain ⟨g, hg, hin⟩ := h
  obtain ⟨c, hc⟩ := hc
  exact ⟨g, hg, w, hin, c, hc⟩


theorem Least.read_dep (L : Least (n + 1) f gs o) (hnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y)
    (i : Fin (n + 1)) (q : ℕ) (hq : Reads gs q i) : Dep f i := by
  by_contra hnd
  have hnd' : ∀ x : Fin (n + 1) → Bool, f (Function.update x i (!x i)) = f x := by
    intro x
    by_contra h
    exact hnd ⟨x, h⟩
  have hfix : ∀ x : Fin (n + 1) → Bool, f (Function.update x i false) = f x := by
    intro x
    by_cases hx : x i = false
    · have e : Function.update x i false = x := by
        rw [← hx]
        exact Function.update_eq_self i x
      rw [e]
    · have e : (!x i) = false := by simpa using hx
      have := hnd' x
      rwa [e] at this
  have hnc' : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x i false) ≠ f (Function.update y i false) := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨x, y, by rw [hfix, hfix]; exact h⟩
  obtain ⟨s', hs', hc⟩ := L.save i false hnc' {q} (by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    exact rc_input false hq)
  rw [Finset.card_singleton] at hs'
  have e : (fun x : Fin (n + 1) → Bool => f (Function.update x i false)) = f := funext hfix
  rw [e] at hc
  have := L.lower hnc s' hc
  omega


theorem Least.next (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p : ℕ) (hp : p < gs.length) (hc : IsC n gs i b (n + 1 + p)) :
    ∃ q, p < q ∧ Reads gs q (n + 1 + p) ∧ RC n gs i b q := by
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨_, _, h⟩
  have ho : o ≠ n + 1 + p := by
    intro e
    obtain ⟨c, hc'⟩ := hc
    obtain ⟨x, y, hxy⟩ := hnc
    rw [← e] at hc'
    exact hxy ((restr_const L.hcl L.hev i b c hc' x).trans (restr_const L.hcl L.hev i b c hc' y).symm)
  obtain ⟨q, hpq, hr⟩ := L.live hfnc p hp ho
  exact ⟨q, hpq, hr, rc_of_reads hr hc⟩

end

end PEqualNP.MetaComplexity.Helpers.Readers




namespace PEqualNP.MetaComplexity.Helpers.Readers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers


theorem gate_cases {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (q : ℕ) (g : Gate)
    (hq : gs[q]? = some g) (a : ℕ) (ha : a ∈ g.inputs) :
    (g.op = GateOp.not ∧ g.inputs = [a] ∧ ∀ u : Fin k → Bool, vl gs u (k + q) = !vl gs u a) ∨
    ∃ w, (g.inputs = [a, w] ∨ g.inputs = [w, a]) ∧
      ((g.op = GateOp.and ∧ ∀ u : Fin k → Bool, vl gs u (k + q) = (vl gs u a && vl gs u w)) ∨
       (g.op = GateOp.or ∧ ∀ u : Fin k → Bool, vl gs u (k + q) = (vl gs u a || vl gs u w))) := by
  rcases hcl q g hq with ⟨hop, j, _, hin⟩ | ⟨hop, j, j', _, _, hin⟩
  · left
    have e : a = j := by rw [hin] at ha; simpa using ha
    subst e
    exact ⟨hop, hin, fun u => vl_not gs hcl u q g hq a hop hin⟩
  · right
    have e : a = j ∨ a = j' := by rw [hin] at ha; simpa using ha
    rcases e with e | e
    · subst e
      refine ⟨j', Or.inl hin, ?_⟩
      rcases hop with hop | hop
      · exact Or.inl ⟨hop, fun u => by rw [vl_gate gs hcl u q g hq, hop, hin]; simp [GateOp.eval]⟩
      · exact Or.inr ⟨hop, fun u => by rw [vl_gate gs hcl u q g hq, hop, hin]; simp [GateOp.eval]⟩
    · subst e
      refine ⟨j, Or.inr hin, ?_⟩
      rcases hop with hop | hop
      · refine Or.inl ⟨hop, fun u => ?_⟩
        rw [vl_gate gs hcl u q g hq, hop, hin]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id,
          Bool.and_true]
        exact Bool.and_comm _ _
      · refine Or.inr ⟨hop, fun u => ?_⟩
        rw [vl_gate gs hcl u q g hq, hop, hin]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id,
          Bool.or_false]
        exact Bool.or_comm _ _

section

variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}


theorem Least.no_tri (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p q a : ℕ)
    (hpa : Reads gs p a) (hqa : Reads gs q a) (hqp : Reads gs q (m + p)) : False := by
  obtain ⟨gp, hgp, hap⟩ := hpa
  obtain ⟨gq, hgq, haq⟩ := hqa
  obtain ⟨gq', hgq', hpq⟩ := hqp
  have e : gq' = gq := by rw [hgq] at hgq'; exact (Option.some.inj hgq').symm
  subst e
  have hlt_a : a < m + p := (L.hcl p gp hgp).lt a hap
  have hlt_p : m + p < m + q := (L.hcl q gq' hgq).lt _ hpq
  have hqlen : q < gs.length := (List.getElem?_eq_some_iff.1 hgq).1
  rcases gate_cases gs L.hcl q gq' hgq a haq with ⟨_, hin, _⟩ | ⟨w, hin, hq⟩
  · rw [hin] at hpq
    simp at hpq
    omega
  · have hw : w = m + p := by
      rcases hin with hin | hin <;> rw [hin] at hpq <;> simp at hpq <;> omega
    subst hw
    rcases gate_cases gs L.hcl p gp hgp a hap with ⟨_, _, hp⟩ | ⟨w', _, hp⟩
    · rcases hq with ⟨_, hq⟩ | ⟨_, hq⟩
      · exact L.no_const hnc q hqlen false (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> rfl)
      · exact L.no_const hnc q hqlen true (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> rfl)
    · rcases hq with ⟨_, hq⟩ | ⟨_, hq⟩ <;> rcases hp with ⟨_, hp⟩ | ⟨_, hp⟩
      · exact L.no_alias hnc q hqlen (m + p) hlt_p (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen a (by omega) (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen a (by omega) (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen (m + p) hlt_p (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)

end

section

variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}


theorem isC_reader (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (p : ℕ) (gp : Gate)
    (hgp : gs[p]? = some gp) (hip : (i : ℕ) ∈ gp.inputs) (b : Bool)
    (h : gp.op = GateOp.not ∨ b = fixBit gp) : IsC n gs i b (n + 1 + p) := by
  rcases h with h | rfl
  · apply st_allconst n gs hcl i b p gp hgp
    intro a ha
    rcases hcl p gp hgp with ⟨_, j, _, hin⟩ | ⟨hop, _⟩
    · rw [hin] at ha hip
      simp at ha hip
      rw [ha, ← hip]
      exact ⟨b, stF_self n gs i b⟩
    · rcases hop with hop | hop <;> rw [hop] at h <;> cases h
  · exact const_read n gs hcl i _ p gp hgp i hip (stF_self n gs i _)


theorem Least.third (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i)
    (hc : IsC n gs i b (n + 1 + p)) : Drop f i b 3 gs.length := by
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨_, _, h⟩
  obtain ⟨J, hJp, hJr, hJrc⟩ := L.next i b hnc p (reads_len hp) hc
  have hJq : J ≠ q := by
    rintro rfl
    exact L.no_tri hfnc p J i hp hq hJr
  exact L.save3 i b hnc p q J hpq (by omega) (Ne.symm hJq) (rc_input b hp) (rc_input b hq) hJrc


theorem Least.fourth (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i)
    (hcp : IsC n gs i b (n + 1 + p)) (hcq : IsC n gs i b (n + 1 + q)) :
    Drop f i b 4 gs.length := by
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨_, _, h⟩
  obtain ⟨J1, h1p, h1r, h1rc⟩ := L.next i b hnc p (reads_len hp) hcp
  obtain ⟨J2, h2q, h2r, h2rc⟩ := L.next i b hnc q (reads_len hq) hcq
  have h1q : J1 ≠ q := by
    rintro rfl
    exact L.no_tri hfnc p J1 i hp hq h1r
  have h2p : J2 ≠ p := by
    rintro rfl
    exact L.no_tri hfnc q J2 i hq hp h2r
  by_cases h12 : J1 = J2
  · have h2r' : Reads gs J1 (n + 1 + q) := by rw [h12]; exact h2r
    have h2q' : q < J1 := by rw [h12]; exact h2q
    obtain ⟨gJ, hgJ, hinp⟩ := h1r
    obtain ⟨gJ', hgJ', hinq⟩ := h2r'
    have e : gJ' = gJ := gate_eq hgJ' hgJ rfl
    subst e
    have hcJ : IsC n gs i b (n + 1 + J1) := st_allconst n gs L.hcl i b J1 gJ' hgJ (fun a ha => by
      rcases two_inputs (L.hcl J1 gJ' hgJ) (n + 1 + p) (n + 1 + q) a hinp hinq (by omega) ha
        with e | e
      · rw [e]; exact hcp
      · rw [e]; exact hcq)
    obtain ⟨K, hKJ, _, hKrc⟩ := L.next i b hnc J1 (List.getElem?_eq_some_iff.1 hgJ).1 hcJ
    exact L.save4 i b hnc p q J1 K hpq (by omega) (by omega) (Ne.symm h1q) (by omega) (by omega)
      (rc_input b hp) (rc_input b hq) h1rc hKrc
  · exact L.save4 i b hnc p q J1 J2 hpq (by omega) (Ne.symm h2p) (Ne.symm h1q) (by omega) h12
      (rc_input b hp) (rc_input b hq) h1rc h2rc


theorem Least.two_readers (L : Least (n + 1) f gs o) (i : Fin (n + 1))
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x i b) ≠ f (Function.update y i b))
    (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i) : Pays f i gs.length := by
  obtain ⟨gp, hgp, hip⟩ := hp
  obtain ⟨gq, hgq, hiq⟩ := hq
  have hp : Reads gs p i := ⟨gp, hgp, hip⟩
  have hq : Reads gs q i := ⟨gq, hgq, hiq⟩
  have cp := isC_reader L.hcl i p gp hgp hip
  have cq := isC_reader L.hcl i q gq hgq hiq
  by_cases hnp : gp.op = GateOp.not
  · exact Or.inl ⟨L.third i false (hnc false) p q hpq hp hq (cp false (Or.inl hnp)),
      L.third i true (hnc true) p q hpq hp hq (cp true (Or.inl hnp))⟩
  by_cases hnq : gq.op = GateOp.not
  · exact Or.inl ⟨L.third i false (hnc false) q p (Ne.symm hpq) hq hp (cq false (Or.inl hnq)),
      L.third i true (hnc true) q p (Ne.symm hpq) hq hp (cq true (Or.inl hnq))⟩
  by_cases hfb : fixBit gp = fixBit gq
  · cases hc : fixBit gp
    · exact Or.inr (Or.inl ⟨L.fourth i false (hnc false) p q hpq hp hq
        (cp false (Or.inr hc.symm)) (cq false (Or.inr (by rw [← hfb, hc]))),
        L.save2 i true (hnc true) p q hpq (rc_input true hp) (rc_input true hq)⟩)
    · exact Or.inr (Or.inr ⟨L.save2 i false (hnc false) p q hpq (rc_input false hp)
        (rc_input false hq), L.fourth i true (hnc true) p q hpq hp hq
        (cp true (Or.inr hc.symm)) (cq true (Or.inr (by rw [← hfb, hc])))⟩)
  · have key : ∀ b, Drop f i b 3 gs.length := by
      intro b
      by_cases hb : b = fixBit gp
      · exact L.third i b (hnc b) p q hpq hp hq (cp b (Or.inr hb))
      · have hb' : b = fixBit gq := by
          revert hb hfb
          cases b <;> cases fixBit gp <;> cases fixBit gq <;> simp
        exact L.third i b (hnc b) q p (Ne.symm hpq) hq hp (cq b (Or.inr hb'))
    exact Or.inl ⟨key false, key true⟩


theorem Least.not_two_readers (L : Least (n + 1) f gs o) (i : Fin (n + 1))
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x i b) ≠ f (Function.update y i b))
    (r : ℕ) (g : Gate) (hr : gs[r]? = some g) (hop : g.op = GateOp.not)
    (hin : (i : ℕ) ∈ g.inputs) (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p (n + 1 + r))
    (hq : Reads gs q (n + 1 + r)) : Drop f i false 3 gs.length ∧ Drop f i true 3 gs.length := by
  have key : ∀ b, Drop f i b 3 gs.length := by
    intro b
    have hc := isC_reader L.hcl i r g hr hin b (Or.inl hop)
    have hpr := reads_lt L.hcl hp
    have hqr := reads_lt L.hcl hq
    exact L.save3 i b (hnc b) r p q (by omega) (by omega) hpq (rc_input b ⟨g, hr, hin⟩)
      (rc_of_reads hp hc) (rc_of_reads hq hc)
  exact ⟨key false, key true⟩

end

end PEqualNP.MetaComplexity.Helpers.Readers




namespace PEqualNP.MetaComplexity.Helpers.Readers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers


theorem lit_contra {m : ℕ} {f : (Fin m → Bool) → Bool} (hnc : RestrNC f) (v : Fin m) (c : Bool)
    (h : ∀ u, f u = xor (u v) c) : False := by
  have hd : Dep f v := ⟨fun _ => false, by rw [h, h]; cases c <;> simp⟩
  obtain ⟨x, y, hxy⟩ := hnc v hd false
  apply hxy
  rw [h, h]
  simp

theorem set2_p {m : ℕ} (x : Fin m → Bool) {p q : Fin m} (h : p ≠ q) (a b : Bool) :
    set2 x p a q b p = a := by
  simp [set2, Function.update_of_ne h]

theorem set2_q {m : ℕ} (x : Fin m → Bool) (p q : Fin m) (a b : Bool) :
    set2 x p a q b q = b := by
  simp [set2]

theorem set2_o {m : ℕ} (x : Fin m → Bool) (p q : Fin m) (a b : Bool) (i : Fin m) (hp : i ≠ p)
    (hq : i ≠ q) : set2 x p a q b i = x i := by
  simp [set2, Function.update_of_ne hp, Function.update_of_ne hq]

section

variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}


theorem Least.not_input (L : Least (n + 1) f gs o) (hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y)
    (t : ℕ) (ht : ∀ r < t, ∀ g, gs[r]? = some g → g.op = GateOp.not) (r : ℕ) (hr : r < t)
    (g : Gate) (hg : gs[r]? = some g) : ∃ v : Fin (n + 1), g.inputs = [(v : ℕ)] := by
  rcases L.hcl r g hg with ⟨hop, j, hj, hin⟩ | ⟨hop, _⟩
  · by_cases hjn : j < n + 1
    · exact ⟨⟨j, hjn⟩, hin⟩
    · exfalso
      obtain ⟨r', rfl⟩ : ∃ r', j = n + 1 + r' := ⟨j - (n + 1), by omega⟩
      have hrl : r < gs.length := (List.getElem?_eq_some_iff.1 hg).1
      obtain ⟨g', hg'⟩ : ∃ g', gs[r']? = some g' :=
        ⟨gs[r'], List.getElem?_eq_getElem (by omega)⟩
      have hop' := ht r' (by omega) g' hg'
      rcases L.hcl r' g' hg' with ⟨_, j', hj', hin'⟩ | ⟨hop2, _⟩
      · exact L.no_alias hfnc r hrl j' (by omega) (fun u => by
          rw [vl_not gs L.hcl u r g hg _ hop hin, vl_not gs L.hcl u r' g' hg' _ hop' hin']
          simp)
      · rcases hop2 with h | h <;> rw [h] at hop' <;> cases hop'
  · rcases hop with h | h <;> rw [ht r hr g hg] at h <;> cases h


theorem Least.lit_wire (L : Least (n + 1) f gs o) (hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y)
    (t : ℕ) (ht : ∀ r < t, ∀ g, gs[r]? = some g → g.op = GateOp.not) (w : ℕ)
    (hw : w < n + 1 + t) (hwl : w < n + 1 + gs.length) :
    ∃ (v : Fin (n + 1)) (c : Bool), (∀ u, vl gs u w = xor (u v) c) ∧
      (w = v ∨ ∃ r g, r < t ∧ w = n + 1 + r ∧ gs[r]? = some g ∧ g.op = GateOp.not ∧
        g.inputs = [(v : ℕ)]) := by
  by_cases hwn : w < n + 1
  · exact ⟨⟨w, hwn⟩, false, fun u => by rw [vl_input gs u w hwn]; simp, Or.inl rfl⟩
  · obtain ⟨r, rfl⟩ : ∃ r, w = n + 1 + r := ⟨w - (n + 1), by omega⟩
    obtain ⟨g, hg⟩ : ∃ g, gs[r]? = some g := ⟨gs[r], List.getElem?_eq_getElem (by omega)⟩
    have hop := ht r (by omega) g hg
    obtain ⟨v, hin⟩ := L.not_input hfnc t ht r (by omega) g hg
    exact ⟨v, true, fun u => by
      rw [vl_not gs L.hcl u r g hg _ hop hin, vl_input gs u v v.isLt]; simp,
      Or.inr ⟨r, g, by omega, rfl, hg, hop, hin⟩⟩


theorem Least.funnel (L : Least (n + 1) f gs o) (hdep : ∃ p, Dep f p) (hnc : RestrNC f)
    (h1 : ∀ (i : Fin (n + 1)) (p q : ℕ), Reads gs p i → Reads gs q i → p = q)
    (h2 : ∀ (i : Fin (n + 1)) (r : ℕ) (g : Gate), gs[r]? = some g → g.op = GateOp.not →
      (i : ℕ) ∈ g.inputs → ∀ p q : ℕ, Reads gs p (n + 1 + r) → Reads gs q (n + 1 + r) → p = q) :
    ∃ p q : Fin (n + 1), p ≠ q ∧ Dep f p ∧ Dep f q ∧ PairFunnel f p q := by
  classical
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨p, hp⟩ := hdep
    exact dep_nc hp
  by_cases hex : ∃ (t : ℕ) (g : Gate), gs[t]? = some g ∧ g.op ≠ GateOp.not
  swap
  · exfalso
    push Not at hex
    have ht : ∀ r < gs.length, ∀ g, gs[r]? = some g → g.op = GateOp.not :=
      fun r _ g hg => hex r g hg
    by_cases hol : o < n + 1 + gs.length
    · obtain ⟨v, c, hv, _⟩ := L.lit_wire hfnc gs.length ht o hol hol
      exact lit_contra hnc v c (fun u => by rw [← L.hev, hv])
    · obtain ⟨x, y, hxy⟩ := hfnc
      apply hxy
      rw [← L.hev, ← L.hev, vl_beyond gs x o (by omega), vl_beyond gs y o (by omega)]
  obtain ⟨g, hg, hgop⟩ := Nat.find_spec hex
  set t := Nat.find hex with htdef
  have ht : ∀ r < t, ∀ g', gs[r]? = some g' → g'.op = GateOp.not := by
    intro r hr g' hg'
    by_contra hne
    exact Nat.find_min hex hr ⟨g', hg', hne⟩
  have htl : t < gs.length := (List.getElem?_eq_some_iff.1 hg).1
  rcases L.hcl t g hg with ⟨hop, _⟩ | ⟨hop, j, k, hj, hk, hin⟩
  · exact absurd hop hgop
  obtain ⟨vj, cj, hvj, hsj⟩ := L.lit_wire hfnc t ht j hj (by omega)
  obtain ⟨vk, ck, hvk, hsk⟩ := L.lit_wire hfnc t ht k hk (by omega)
  have hRj : Reads gs t j := ⟨g, hg, by rw [hin]; simp⟩
  have hRk : Reads gs t k := ⟨g, hg, by rw [hin]; simp⟩
  have hRv : ∀ (w : ℕ) (v : Fin (n + 1)), Reads gs t w →
      (w = v ∨ ∃ r g', r < t ∧ w = n + 1 + r ∧ gs[r]? = some g' ∧ g'.op = GateOp.not ∧
        g'.inputs = [(v : ℕ)]) → ∃ r, Reads gs r v := by
    intro w v hw hs
    rcases hs with e | ⟨r, g', _, _, hg', _, hin'⟩
    · exact ⟨t, by rw [← e]; exact hw⟩
    · exact ⟨r, g', hg', by rw [hin']; simp⟩
  have hopnd : ∀ (w : ℕ) (v : Fin (n + 1)), Reads gs t w →
      (w = v ∨ ∃ r g', r < t ∧ w = n + 1 + r ∧ gs[r]? = some g' ∧ g'.op = GateOp.not ∧
        g'.inputs = [(v : ℕ)]) →
      ∀ p' a, (a = (v : ℕ) ∨ a = w) → Reads gs p' a → n + 1 + p' ≠ w → p' = t := by
    intro w v hw hs p' a ha hr hne
    rcases hs with e | ⟨r, g', _, er, hg', hop', hin'⟩
    · have ha' : a = v := by
        rcases ha with ha | ha
        · exact ha
        · rw [ha, e]
      rw [ha'] at hr
      exact h1 v p' t hr (by rw [← e]; exact hw)
    · have hrv : Reads gs r v := ⟨g', hg', by rw [hin']; simp⟩
      rcases ha with ha | ha
      · rw [ha] at hr
        have := h1 v p' r hr hrv
        exact (hne (by rw [this, er])).elim
      · rw [ha, er] at hr
        rw [er] at hw
        exact h2 v r g' hg' hop' (by rw [hin']; simp) p' t hr hw
  have hvjk : vj ≠ vk := by
    intro e
    have hjk : j ≠ k := by
      intro e'
      subst e'
      exact L.no_alias hfnc t htl j hj (fun u => by
        rw [vl_gate gs L.hcl u t g hg, hin]
        rcases hop with h | h <;> rw [h] <;> simp [GateOp.eval])
    rcases hsj with ej | ⟨r1, g1, hr1, ej, hg1, hop1, hin1⟩ <;>
      rcases hsk with ek | ⟨r2, g2, hr2, ek, hg2, hop2, hin2⟩
    · exact hjk (by rw [ej, ek, e])
    · have := h1 vj t r2 (by rw [← ej]; exact hRj) ⟨g2, hg2, by rw [hin2, ← e]; simp⟩
      omega
    · have := h1 vk t r1 (by rw [← ek]; exact hRk) ⟨g1, hg1, by rw [hin1, e]; simp⟩
      omega
    · have := h1 vj r1 r2 ⟨g1, hg1, by rw [hin1]; simp⟩ ⟨g2, hg2, by rw [hin2, ← e]; simp⟩
      exact hjk (by rw [ej, ek, this])
  obtain ⟨rj, hrj⟩ := hRv j vj hRj hsj
  obtain ⟨rk, hrk⟩ := hRv k vk hRk hsk
  have hdj := L.read_dep hfnc vj rj hrj
  have hdk := L.read_dep hfnc vk rk hrk
  have KC : ∀ u u' : Fin (n + 1) → Bool, (∀ i, i ≠ vj → i ≠ vk → u i = u' i) →
      vl gs u (n + 1 + t) = vl gs u' (n + 1 + t) → f u = f u' := by
    intro u u' hagr hgv
    rw [← L.hev, ← L.hev]
    refine agree_B gs L.hcl u u' (fun a => a = (vj : ℕ) ∨ a = (vk : ℕ) ∨ a = j ∨ a = k) (o + 1)
      ?_ ?_ o (by omega) ?_
    · intro a ha hBa
      have hBa' : ¬ (a = (vj : ℕ) ∨ a = (vk : ℕ) ∨ a = j ∨ a = k) := hBa
      rw [vl_input gs u a ha, vl_input gs u' a ha]
      apply hagr
      · intro e
        exact hBa' (Or.inl (congrArg Fin.val e))
      · intro e
        exact hBa' (Or.inr (Or.inl (congrArg Fin.val e)))
    · intro p' g' hp' _ hB' hr _
      have hB'' : ¬ (n + 1 + p' = (vj : ℕ) ∨ n + 1 + p' = (vk : ℕ) ∨ n + 1 + p' = j ∨
          n + 1 + p' = k) := hB'
      obtain ⟨a, ha, hBa⟩ := hr
      have hBa' : a = (vj : ℕ) ∨ a = (vk : ℕ) ∨ a = j ∨ a = k := hBa
      have hR : Reads gs p' a := ⟨g', hp', ha⟩
      have hpt : p' = t := by
        rcases hBa' with e | e | e | e
        · exact hopnd j vj hRj hsj p' a (Or.inl e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inl e'))))
        · exact hopnd k vk hRk hsk p' a (Or.inl e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inr e'))))
        · exact hopnd j vj hRj hsj p' a (Or.inr e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inl e'))))
        · exact hopnd k vk hRk hsk p' a (Or.inr e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inr e'))))
      rw [hpt]
      exact hgv
    · intro hB
      have hB' : o = (vj : ℕ) ∨ o = (vk : ℕ) ∨ o = j ∨ o = k := hB
      rcases hB' with e | e | e | e
      · exact lit_contra hnc vj false (fun x => by
          rw [← L.hev, e, vl_input gs x vj vj.isLt]; simp)
      · exact lit_contra hnc vk false (fun x => by
          rw [← L.hev, e, vl_input gs x vk vk.isLt]; simp)
      · exact lit_contra hnc vj cj (fun x => by rw [← L.hev, e, hvj])
      · exact lit_contra hnc vk ck (fun x => by rw [← L.hev, e, hvk])
  have hag : ∀ (x : Fin (n + 1) → Bool) (a b a' b' : Bool), ∀ i, i ≠ vj → i ≠ vk →
      set2 x vj a vk b i = set2 x vj a' vk b' i := by
    intro x a b a' b' i e1 e2
    rw [set2_o x vj vk a b i e1 e2, set2_o x vj vk a' b' i e1 e2]
  have hval : ∀ (x : Fin (n + 1) → Bool) (a b : Bool),
      vl gs (set2 x vj a vk b) (n + 1 + t) = g.op.eval [xor a cj, xor b ck] := by
    intro x a b
    rw [vl_gate gs L.hcl _ t g hg, hin]
    simp only [List.map_cons, List.map_nil]
    rw [hvj, hvk, set2_p x hvjk, set2_q x]
  refine ⟨vj, vk, hvjk, hdj, hdk, ?_⟩
  rcases hop with hop | hop
  · refine ⟨!cj, !ck, fun x => ⟨KC _ _ (hag x _ _ _ _) ?_, KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval, hval, hop] <;> cases cj <;> cases ck <;> rfl
  · refine ⟨cj, ck, fun x => ⟨KC _ _ (hag x _ _ _ _) ?_, KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval, hval, hop] <;> cases cj <;> cases ck <;> rfl

end

end PEqualNP.MetaComplexity.Helpers.Readers




namespace PEqualNP.MetaComplexity.Helpers.Readers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers


theorem fanout_step (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ) (hdep : ∃ p, Dep f p)
    (hnc : RestrNC f) (hnf : NoFunnel f) (h : HasCircuitSize (n + 1) f s) :
    ∃ y : Fin (n + 1), Dep f y ∧ Pays f y s := by
  classical
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨p, hp⟩ := hdep
    exact dep_nc hp
  obtain ⟨gs, o, L, hls⟩ := exists_least (n + 1) f s hfnc h
  have mono : ∀ y, Pays f y gs.length → Pays f y s := by
    intro y hp
    rcases hp with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a.mono le_rfl hls, b.mono le_rfl hls⟩
    · exact Or.inr (Or.inl ⟨a.mono le_rfl hls, b.mono le_rfl hls⟩)
    · exact Or.inr (Or.inr ⟨a.mono le_rfl hls, b.mono le_rfl hls⟩)
  by_cases hA : ∃ (i : Fin (n + 1)) (p q : ℕ), p ≠ q ∧ Reads gs p i ∧ Reads gs q i
  · obtain ⟨i, p, q, hpq, hp, hq⟩ := hA
    have hd := L.read_dep hfnc i p hp
    exact ⟨i, hd, mono i (L.two_readers i (hnc i hd) p q hpq hp hq)⟩
  by_cases hB : ∃ (i : Fin (n + 1)) (r : ℕ) (g : Gate), gs[r]? = some g ∧ g.op = GateOp.not ∧
      (i : ℕ) ∈ g.inputs ∧ ∃ p q : ℕ, p ≠ q ∧ Reads gs p (n + 1 + r) ∧ Reads gs q (n + 1 + r)
  · obtain ⟨i, r, g, hr, hop, hin, p, q, hpq, hp, hq⟩ := hB
    have hd := L.read_dep hfnc i r ⟨g, hr, hin⟩
    obtain ⟨d1, d2⟩ := L.not_two_readers i (hnc i hd) r g hr hop hin p q hpq hp hq
    exact ⟨i, hd, mono i (Or.inl ⟨d1, d2⟩)⟩
  exfalso
  obtain ⟨p, q, hpq, hdp, hdq, hf⟩ := L.funnel hdep hnc
    (fun i p q hp hq => by
      by_contra hne
      exact hA ⟨i, p, q, hne, hp, hq⟩)
    (fun i r g hr hop hin p q hp hq => by
      by_contra hne
      exact hB ⟨i, r, g, hr, hop, hin, p, q, hne, hp, hq⟩)
  exact hnf p q hpq hdp hdq hf


theorem fanout_step_3_4 (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ) (hdep : ∃ p, Dep f p)
    (hnc : RestrNC f) (hnf : NoFunnel f) (h : HasCircuitSize (n + 1) f s) :
    (∃ (y : Fin (n + 1)) (s' : ℕ), s' + 3 ≤ s ∧
        HasCircuitSize (n + 1) (fun x => f (Function.update x y false)) s') ∨
      (∃ (y : Fin (n + 1)) (s' : ℕ), s' + 4 ≤ s ∧
        HasCircuitSize (n + 1) (fun x => f (Function.update x y true)) s') := by
  obtain ⟨y, _, hp⟩ := fanout_step n f s hdep hnc hnf h
  rcases hp with ⟨⟨s', h1, h2⟩, _⟩ | ⟨⟨s', h1, h2⟩, _⟩ | ⟨_, ⟨s', h1, h2⟩⟩
  · exact Or.inl ⟨y, s', h1, h2⟩
  · exact Or.inl ⟨y, s', by omega, h2⟩
  · exact Or.inr ⟨y, s', h1, h2⟩


theorem noFunnel_of_sep {m : ℕ} (f : (Fin m → Bool) → Bool)
    (h : ∀ p q : Fin m, p ≠ q → Dep f p → Dep f q →
      (∃ x, f (set2 x p true q false) ≠ f (set2 x p false q false)) ∧
      (∃ x, f (set2 x p false q true) ≠ f (set2 x p false q false)) ∧
      (∃ x, f (set2 x p true q false) ≠ f (set2 x p false q true))) : NoFunnel f := by
  intro p q hpq hdp hdq hf
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨⟨x1, h1⟩, ⟨x2, h2⟩, ⟨x3, h3⟩⟩ := h p q hpq hdp hdq
  cases a <;> cases b
  · exact h3 (hab x3).1
  · exact h1 (hab x1).2.symm
  · exact h2 ((hab x2).1.trans (hab x2).2).symm
  · exact h1 (hab x1).2

end PEqualNP.MetaComplexity.Helpers.Readers


namespace PEqualNP.Outside.FormReplay9829
abbrev V := Fin 24
abbrev X := V → Bool
abbrev F := Finset (Finset V)
def holds (f : F) (x : X) : Prop :=
  ∃ a ∈ f, ∀ i ∈ a, x i = true
instance (f : F) (x : X) : Decidable (holds f x) := by unfold holds; infer_instance
def ev (f : F) (x : X) := decide (holds f x)

def pin (f : F) (p : V) (b : Bool) : F :=
  (f.filter (fun a => b = true ∨ p ∉ a)).image (fun a => a.erase p)

theorem pinEval (f : F) (p : V) (b : Bool) (x : X) :
    ev (pin f p b) x = ev f (Function.update x p b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ev, decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,vals⟩
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨mem,active⟩ := Finset.mem_filter.mp hs
    refine ⟨s,mem,?_⟩
    intro i hi
    by_cases e : i=p
    · subst i
      simpa using active.resolve_right (fun h => h hi)
    · simpa [Function.update_of_ne e] using vals i (Finset.mem_erase.mpr ⟨e,hi⟩)
  · rintro ⟨s,hs,vals⟩
    refine ⟨s.erase p,Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,?_⟩,rfl⟩,?_⟩
    · by_cases h : p∈s
      · exact Or.inl (by simpa using vals p h)
      · exact Or.inr h
    · intro i hi
      obtain ⟨ne,isin⟩ := Finset.mem_erase.mp hi
      simpa [Function.update_of_ne ne] using vals i isin

def rename (f : F) (σ : V → V) : F := f.image (fun a => a.image σ)

theorem renameEval (f : F) (σ : V → V) (x : X) :
    ev (rename f σ) x = ev f (x ∘ σ) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ev,decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,vals⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨p,hp,fun i hi => vals (σ i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩)⟩
  · rintro ⟨a,ha,vals⟩
    refine ⟨a.image σ,Finset.mem_image.mpr ⟨a,ha,rfl⟩,?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact vals j hj

def raw (f : F) := f.biUnion id

theorem agree (f : F) (x y : X) (eqn : ∀ i ∈ raw f, x i = y i) : ev f x = ev f y := by
  apply Bool.eq_iff_iff.mpr
  simp only [ev,decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,vals⟩
    exact ⟨a,ha,fun i hi => (eqn i (Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)).symm.trans (vals i hi)⟩
  · rintro ⟨a,ha,vals⟩
    exact ⟨a,ha,fun i hi => (eqn i (Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)).trans (vals i hi)⟩

end PEqualNP.Outside.FormReplay9829
namespace PEqualNP.Outside.FormReplay9829
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.Readers
open PEqualNP.MetaComplexity.Helpers.PermInputs PEqualNP.MetaComplexity.Helpers.Forest
def Bound (f : F) (n : Nat) := ∀ k, HasCircuitSize 24 (ev f) k → n ≤ k
def atom (v : Nat) (i : V) := v.testBit i.val
def flipWitness (f : F) (p : V) (v : Nat) := ev f (Function.update (atom v) p (!(atom v p))) != ev f (atom v)
def liveWitness (f : F) (p : V) (b : Bool) (v : Nat) :=
  ev f (Function.update (atom v) p b) != ev f (Function.update (atom 0) p b)
theorem depOf (f : F) (p : V) (v : Nat) (ok : flipWitness f p v = true) : Dep (ev f) p :=
  ⟨atom v, by simpa [flipWitness] using ok⟩
theorem ncOf (f : F) (p : V) (b : Bool) (v : Nat) (ok : liveWitness f p b v = true) :
    ∃ x y, ev f (Function.update x p b) ≠ ev f (Function.update y p b) :=
  ⟨atom v,atom 0,by simpa [liveWitness] using ok⟩
theorem raiseCap {f : X → Bool} {s t : Nat} (le : s ≤ t) (x : HasCircuitSize 24 f s) :
    HasCircuitSize 24 f t := by
  obtain ⟨C,fan,cost,sem⟩ := x
  exact ⟨C,fan,cost.trans le,sem⟩
theorem one (f : F) (p : V) (b : Bool) (s v w : Nat)
    (hd : flipWitness f p v = true) (hc : liveWitness f p b w = true)
    (hb : Bound (pin f p b) (s+1)) : Bound f (s+2) := by
  intro k called
  by_contra! small
  have q := one_gate_at 23 (ev f) p b s (depOf f p v hd) (ncOf f p b w hc)
    (raiseCap (by omega) called)
  have e : (fun x => ev f (Function.update x p b)) = ev (pin f p b) :=
    funext (fun x => (pinEval f p b x).symm)
  rw [e] at q
  have := hb s q
  omega
theorem two (f : F) (p : V) (s v w : Nat)
    (hd : flipWitness f p v = true) (hc : ∀ b, liveWitness f p b w = true)
    (hb : ∀ b, Bound (pin f p b) s) : Bound f (s+2) := by
  intro k called
  obtain ⟨b,r,le,q⟩ := gate_elim_at 23 (ev f) p k
    (depOf f p v hd) (fun b => ncOf f p b w (hc b)) called
  have e : (fun x => ev f (Function.update x p b)) = ev (pin f p b) :=
    funext (fun x => (pinEval f p b x).symm)
  rw [e] at q
  have := hb b r q
  omega
theorem rel (f h : F) (π : V → V) (n : Nat) (eqn : rename f π = h) (hb : Bound h n) :
    Bound f n := by
  intro k called
  have q := relabel_size π (ev f) k called
  have e : (fun x => ev f (x ∘ π)) = ev h := funext (fun x => by rw [←eqn,renameEval])
  rw [e] at q
  exact hb k q
theorem active (f : F) (p : V) (dep : Dep (ev f) p) : p ∈ raw f := by
  by_contra no
  obtain ⟨x,h⟩ := dep
  apply h (agree _ _ _ ?_)
  intro i hi
  have ne : i ≠ p := by rintro rfl; exact no hi
  simp [Function.update_of_ne ne]
theorem fan (f : F) (n : Nat)
    (hd : ∃ p, Dep (ev f) p) (nc : RestrNC (ev f)) (nf : NoFunnel (ev f))
    (arm : ∀ p ∈ raw f, ∀ k, Pays (ev f) p k → n ≤ k) : Bound f n := by
  intro k h
  obtain ⟨p,dep,hp⟩ := fanout_step 23 (ev f) k hd nc nf h
  exact arm p (active _ _ dep) k hp
theorem dropBound (f : F) (p : V) (b : Bool) (n d k : Nat)
    (pr : Bound (pin f p b) n) (payment : Drop (ev f) p b d k) : n+d ≤ k := by
  obtain ⟨s,le,h⟩ := payment
  have e : (fun x => ev f (Function.update x p b)) = ev (pin f p b) :=
    funext (fun x => (pinEval f p b x).symm)
  rw [e] at h
  have := pr s h
  omega
theorem arms (f : F) (p : V) (n a b : Nat)
    (ha : Bound (pin f p false) a) (hb : Bound (pin f p true) b)
    (cost : n ≤ min (max (a+3) (b+3)) (min (max (a+4) (b+2)) (max (a+2) (b+4)))) :
    ∀ k, Pays (ev f) p k → n ≤ k := by
  intro k hp
  rcases hp with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  all_goals have hl := dropBound _ _ _ _ _ _ ha l
  all_goals have hr := dropBound _ _ _ _ _ _ hb r
  all_goals omega
end PEqualNP.Outside.FormReplay9829
namespace PEqualNP.Outside.FormReplay9829
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.Readers
open PEqualNP.MetaComplexity.Helpers.PermInputs
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
def form (es : List (V × V)) : F :=
  (es.map (fun e => ({e.1,e.2} : Finset V))).toFinset
theorem formEval (es : List (V × V)) (x : X) :
    ev (form es) x = es.any (fun e => x e.1 && x e.2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ev,decide_eq_true_eq,holds,form,List.mem_toFinset,List.any_eq_true]
  constructor
  · rintro ⟨s,mem,h⟩
    obtain ⟨e,he,eqn⟩ := List.mem_map.mp mem
    subst s
    exact ⟨e,he,by simp [h e.1 (by simp),h e.2 (by simp)]⟩
  · rintro ⟨e,mem,h⟩
    refine ⟨{e.1,e.2},List.mem_map.mpr ⟨e,mem,rfl⟩,?_⟩
    have hv : x e.1 = true ∧ x e.2 = true := by simpa only [Bool.and_eq_true] using h
    intro i hi
    rcases Finset.mem_insert.mp hi with eq|eq
    · simpa [eq] using hv.1
    · simpa [Finset.mem_singleton.mp eq] using hv.2
def donor (x : Fin 12 → Bool) : Bool := (x 0 && x 6) || (x 0 && x 10) || (x 0 && x 11) || (x 1 && x 5) || (x 1 && x 9) || (x 1 && x 10) || (x 2 && x 8) || (x 2 && x 9) || (x 2 && x 11) || (x 3 && x 7) || (x 3 && x 8) || (x 3 && x 10) || (x 4 && x 6) || (x 4 && x 7) || (x 4 && x 9)
end PEqualNP.Outside.FormReplay9829

namespace MaskFaces9829

abbrev V := Fin 24
abbrev X := V → Bool
def clamp (m : Nat) (x : X) : X := fun i => m.testBit i.val && x i
def sample (r : Nat) : X := fun i => decide (i.val = r)
def place (x : X) (p q : V) (a b : Bool) : X :=
  Function.update (Function.update x p a) q b
def defeats (f : X → Bool) (p q : V) (a b : Bool) (r : Nat) : Bool :=
  let x := sample r
  (f (place x p q (!a) b) != f (place x p q a (!b))) ||
    (f (place x p q a (!b)) != f (place x p q (!a) (!b)))
def usable (m : Nat) (r : Nat) := r = 24 ∨ m.testBit r = true
def funnel (f : X → Bool) (p q : V) : Prop :=
  ∃ a b, ∀ x, f (place x p q (!a) b) = f (place x p q a (!b)) ∧
    f (place x p q a (!b)) = f (place x p q (!a) (!b))
theorem clamp_sample (m r : Nat) (h : usable m r) : clamp m (sample r) = sample r := by
  funext i
  by_cases hi : i.val = r
  · have good : m.testBit r = true := by
      rcases h with e | e
      · have hb := i.isLt
        omega
      · exact e
    simp [clamp, sample, hi, good]
  · simp [clamp, sample, hi]
theorem clamp_place (m : Nat) (x : X) (p q : V) (a b : Bool)
    (hp : m.testBit p.val = true) (hq : m.testBit q.val = true) :
    clamp m (place x p q a b) = place (clamp m x) p q a b := by
  funext i
  by_cases iq : i = q
  · subst i
    simp [clamp,place,hq]
  · by_cases ip : i = p
    · subst i
      simp [clamp,place,Function.update_of_ne iq,hp]
    · simp [clamp,place,Function.update_of_ne iq,Function.update_of_ne ip]
theorem induced_defeat (f : X → Bool) (m r : Nat) (p q : V) (a b : Bool)
    (hp : m.testBit p.val = true) (hq : m.testBit q.val = true) (hr : usable m r) :
    defeats (fun x => f (clamp m x)) p q a b r = defeats f p q a b r := by
  simp only [defeats,clamp_place m _ p q _ _ hp hq,clamp_sample m r hr]

def Signature (f : X → Bool) (T : V → V → Bool → Bool → Nat) : Prop :=
  ∀ p q a b (r : Fin 25), p ≠ q → (T p q a b).testBit r.val = defeats f p q a b r.val
def Separates (T : V → V → Bool → Bool → Nat) (m : Nat) : Prop :=
  ∀ p q : V, p ≠ q → m.testBit p.val = true → m.testBit q.val = true →
    ∀ a b, ∃ r : Fin 25, usable m r.val ∧ (T p q a b).testBit r.val = true
theorem noFunnel (f : X → Bool) (T : V → V → Bool → Bool → Nat)
    (s : Signature f T) (m : Nat) (good : Separates T m) (p q : V)
    (pq : p ≠ q) (hp : m.testBit p.val = true) (hq : m.testBit q.val = true) :
    ¬ funnel (fun x => f (clamp m x)) p q := by
  rintro ⟨a,b,h⟩
  obtain ⟨r,hr,hit⟩ := good p q pq hp hq a b
  rw [s p q a b r pq, ← induced_defeat f m r.val p q a b hp hq hr] at hit
  obtain ⟨u,v⟩ := h (sample r.val)
  simp [defeats,u,v] at hit


def boardEdges : List (V × V) := [(0,15),(0,21),(0,23),(1,16),(1,22),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22),(12,14),(12,20),(12,22),(12,23)]
def board (es : List (V × V)) (x : X) := es.any (fun e => x e.1 && x e.2)
def allOn : Nat := 33554431
theorem onBit : ∀ (r : Fin 25), allOn.testBit r.val = true := by decide +kernel
def srcWord (p q : V) (a b : Bool) (i : V) : Nat :=
  if i = q then (if b then allOn else 0) else if i = p then (if a then allOn else 0)
  else 2^i.val
theorem srcBit (p q : V) (a b : Bool) (r : Fin 25) (i : V) :
    (srcWord p q a b i).testBit r.val = place (sample r.val) p q a b i := by
  by_cases hq : i = q
  · subst i
    cases b <;> simp [srcWord,place,onBit]
  · by_cases hp : i = p
    · subst i
      cases a <;> simp [srcWord,place,Function.update_of_ne hq,hq,onBit]
    · simp [srcWord,hp,hq,place,Function.update_of_ne hp,Function.update_of_ne hq,
        Nat.testBit_two_pow,sample,eq_comm]
def word (w : V → Nat) : List (V × V) → Nat
  | [] => 0
  | e :: es => (w e.1 &&& w e.2) ||| word w es
theorem wordBit (w : V → Nat) (x : X) (r : Nat) (hw : ∀ i, (w i).testBit r = x i)
    (es : List (V × V)) : (word w es).testBit r = board es x := by
  induction es with
  | nil => simp [word,board]
  | cons e es ih => simp only [word,Nat.testBit_or,Nat.testBit_and,hw,ih,board,List.any_cons]
def row : V → Nat := ![10518528,4259840,8527872,286720,573440,1155072,2310144,4620288,9240576,1703936,3407872,6823936,13647872,2092,4184,177,354,708,1416,2832,5664,3137,6274,4357]
def fast (p q : V) (a b : Bool) : Nat :=
  let bar := 2^p.val ||| 2^q.val
  let left := row p - (row p &&& bar)
  let right := row q - (row q &&& bar)
  if a && b && (row p).testBit q.val then allOn else
    (if a then left else 0) ||| (if b then right else 0)
def sigs (p q : V) (a b : Bool) : Nat :=
  let l := fast p q (!a) b
  let c := fast p q a (!b)
  let h := fast p q (!a) (!b)
  (l ^^^ c) ||| (c ^^^ h)
def EqRow (p : V) : Prop := ∀ q : V, p ≠ q → ∀ a b : Bool,
    fast p q a b = word (srcWord p q a b) boardEdges
instance (p : V) : Decidable (EqRow p) := by unfold EqRow; infer_instance
theorem sigOK (tables : ∀ p, EqRow p) : Signature (board boardEdges) sigs := by
  intro p q a b r sep
  have cast (j k : Bool) : (fast p q j k).testBit r.val =
      board boardEdges (place (sample r.val) p q j k) := by
    rw [tables p q sep j k]
    exact wordBit _ _ _ (srcBit p q j k r) _
  simp only [sigs,Nat.testBit_or,Nat.testBit_xor,cast,defeats]

def probe (m : Nat) (p q : V) (a b : Bool) : Fin 25 :=
  ⟨min 24 ((sigs p q a b &&& (m ||| 16777216)).log2), by omega⟩
def checked (m : Nat) : Prop :=
  ∀ p q : V, p ≠ q → m.testBit p.val = true → m.testBit q.val = true →
    ∀ a b : Bool, let r := probe m p q a b
                  (r.val = 24 ∨ m.testBit r.val = true) ∧ (sigs p q a b).testBit r.val = true
instance (m : Nat) : Decidable (checked m) := by unfold checked; infer_instance
theorem separated (m : Nat) (h : checked m) : Separates sigs m := by
  intro p q sep hp hq a b
  exact ⟨probe m p q a b,h p q sep hp hq a b⟩

set_option maxRecDepth 8192
private theorem row0 : EqRow 0 := by decide +kernel
private theorem row1 : EqRow 1 := by decide +kernel
private theorem row2 : EqRow 2 := by decide +kernel
private theorem row3 : EqRow 3 := by decide +kernel
private theorem row4 : EqRow 4 := by decide +kernel
private theorem row5 : EqRow 5 := by decide +kernel
private theorem row6 : EqRow 6 := by decide +kernel
private theorem row7 : EqRow 7 := by decide +kernel
private theorem row8 : EqRow 8 := by decide +kernel
private theorem row9 : EqRow 9 := by decide +kernel
private theorem row10 : EqRow 10 := by decide +kernel
private theorem row11 : EqRow 11 := by decide +kernel
private theorem row12 : EqRow 12 := by decide +kernel
private theorem row13 : EqRow 13 := by decide +kernel
private theorem row14 : EqRow 14 := by decide +kernel
private theorem row15 : EqRow 15 := by decide +kernel
private theorem row16 : EqRow 16 := by decide +kernel
private theorem row17 : EqRow 17 := by decide +kernel
private theorem row18 : EqRow 18 := by decide +kernel
private theorem row19 : EqRow 19 := by decide +kernel
private theorem row20 : EqRow 20 := by decide +kernel
private theorem row21 : EqRow 21 := by decide +kernel
private theorem row22 : EqRow 22 := by decide +kernel
private theorem row23 : EqRow 23 := by decide +kernel
theorem entire : Signature (board boardEdges) sigs := by
  apply sigOK
  intro p
  fin_cases p
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
end MaskFaces9829
namespace PEqualNP.Outside.FormReplay9829
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.Readers
open MaskFaces9829
theorem filterBoard (es : List (V × V)) (m : Nat) (x : X) :
    board (es.filter (fun e => m.testBit e.1.val && m.testBit e.2.val)) x =
      board es (clamp m x) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases ha : m.testBit e.1.val <;> cases hb : m.testBit e.2.val <;>
      simp [List.filter,board,clamp,ha,hb] at ih ⊢ <;> rw [ih]
def masked (m : Nat) := form (boardEdges.filter (fun e => m.testBit e.1.val && m.testBit e.2.val))
theorem masked_eq (m : Nat) : ev (masked m) = fun x => board boardEdges (clamp m x) := by
  funext x
  unfold masked
  rw [formEval]
  exact filterBoard boardEdges m x
theorem needed {m : Nat} {f : X → Bool} {p : V} (h : Dep (fun x => f (clamp m x)) p) :
    m.testBit p.val = true := by
  cases b : m.testBit p.val
  · exfalso
    obtain ⟨x,d⟩ := h
    apply d
    apply congrArg f
    funext i
    by_cases e : i = p
    · subst i
      simp [clamp,b]
    · simp [clamp,Function.update_of_ne e]
  · rfl
theorem physicalFan (m : Nat) (h : checked m) (hs : Signature (board boardEdges) sigs) :
    NoFunnel (ev (masked m)) := by
  rw [masked_eq]
  intro p q pq hp hq
  exact MaskFaces9829.noFunnel _ _ hs m (separated m h) p q pq (needed hp) (needed hq)
def pins : F → List V → F
  | f, [] => f
  | f, p :: ps => pins (pin f p false) ps
def checks : F → List V → Nat → Bool
  | _, [], _ => true
  | f, p :: ps, z => (flipWitness f p 0 && liveWitness f p false z) && checks (pin f p false) ps z
theorem chain (f : F) (ps : List V) (n z : Nat) (pos : 0 < n)
    (ok : checks f ps z = true) (base : Bound (pins f ps) n) : Bound f (n + ps.length) := by
  induction ps generalizing f with
  | nil => simpa [pins] using base
  | cons p ps ih =>
    simp only [checks,Bool.and_eq_true] at ok
    have b := ih (pin f p false) ok.2 base
    have e : (n + ps.length - 1) + 1 = n + ps.length := by omega
    have v := one f p false (n + ps.length - 1) 0 z ok.1.1 ok.1.2 (e.symm ▸ b)
    have fix : (n + ps.length - 1) + 2 = n + (p::ps).length := by simp only [List.length_cons]; omega
    exact fix ▸ v
theorem low {h : F} {n : Nat} (f : F) (p : V) (σ : V → V)
    (hb : Bound h n) (eqn : rename (pin f p false) σ = h) : Bound (pin f p false) n :=
  rel _ _ _ _ eqn hb
theorem high {h : F} {n : Nat} (f : F) (p : V) (xs : List V) (z : Nat) (σ : V → V)
    (hb : Bound h n) (pos : 0 < n) (eqn : rename (pins (pin f p true) xs) σ = h)
    (ok : checks (pin f p true) xs z = true) : Bound (pin f p true) (n + xs.length) :=
  chain _ xs n z pos ok (rel _ _ _ _ eqn hb)
end PEqualNP.Outside.FormReplay9829
namespace PEqualNP.Outside.FormReplay9829
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.Readers
open PEqualNP.MetaComplexity.Helpers.PermInputs
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
open WordAtlas9829 in
def ws (m : Nat) : List W := fromEdges (MaskFaces9829.boardEdges.filter
  (fun e => m.testBit e.1.val && m.testBit e.2.val))
open WordAtlas9829 in
def Enc (f : F) (s : List W) : Prop := ∀ x, ev f x = poly s x
open WordAtlas9829 in
theorem em (m : Nat) : Enc (masked m) (ws m) := by
  intro x; unfold masked ws; rw [formEval,fromEval]
open WordAtlas9829 in
theorem ep {f : F} {s : List W} (h : Enc f s) (p : V) (b : Bool) :
    Enc (pin f p b) (mapped (plug p b) s) := by
  intro x
  rw [pinEval,h]
  exact (mappedEval s (plug p b) x _ (plugRead x p b)).symm
open WordAtlas9829 in
def wordPins : List W → List V → List W
  | s, [] => s
  | s, p :: ps => wordPins (mapped (plug p false) s) ps
open WordAtlas9829 in
theorem eps {f : F} {s : List W} (h : Enc f s) (ps : List V) : Enc (pins f ps) (wordPins s ps) := by
  induction ps generalizing f s with
  | nil => exact h
  | cons p ps ih => exact ih (ep h p false)
open WordAtlas9829 in
theorem wordRel {f g : F} {s t : List W} {n : Nat} (hf : Enc f s) (hg : Enc g t)
    (σ : V → V) (hp : packed (mapped (perm σ) s) = packed t) (hb : Bound g n) : Bound f n := by
  intro k h
  have c := relabel_size σ (ev f) k h
  have eqn : (fun x => ev f (x ∘ σ)) = ev g := by
    funext x
    rw [hf,hg,← mappedEval s (perm σ) x (x ∘ σ) (permRead x σ)]
    exact equalPoly hp x
  rw [eqn] at c
  exact hb k c
open WordAtlas9829 in
theorem wl (m d : Nat) (p : V) (σ : V → V) {n : Nat}
    (hb : Bound (masked d) n) (ok : packed (mapped (perm σ) (mapped (plug p false) (ws m))) = packed (ws d)) :
    Bound (pin (masked m) p false) n := wordRel (ep (em m) p false) (em d) σ ok hb
open WordAtlas9829 in
def wflip (s : List W) (p : V) (v : Nat) :=
  poly s (Function.update (atom v) p (!(atom v p))) != poly s (atom v)
open WordAtlas9829 in
def wlive (s : List W) (p : V) (b : Bool) (w : Nat) :=
  poly s (Function.update (atom w) p b) != poly s (Function.update (atom 0) p b)
open WordAtlas9829 in
theorem flips {f : F} {s : List W} (h : Enc f s) (p : V) (v : Nat) :
    flipWitness f p v = wflip s p v := by unfold flipWitness wflip; rw [h,h]
open WordAtlas9829 in
theorem lives {f : F} {s : List W} (h : Enc f s) (p : V) (b : Bool) (w : Nat) :
    liveWitness f p b w = wlive s p b w := by unfold liveWitness wlive; rw [h,h]
open WordAtlas9829 in
def wcheck : List W → List V → Nat → Bool
  | _, [], _ => true
  | s, p :: ps,z => (wflip s p 0 && wlive s p false z) && wcheck (mapped (plug p false) s) ps z
open WordAtlas9829 in
theorem checksW {f : F} {s : List W} (h : Enc f s) (ps : List V) (z : Nat) :
    checks f ps z = wcheck s ps z := by
  induction ps generalizing f s with
  | nil => rfl
  | cons p ps ih =>
    rw [checks,wcheck,flips h,lives h,ih (ep h p false)]
open WordAtlas9829 in
theorem wh (m d : Nat) (p : V) (ps : List V) (z : Nat) (σ : V → V) {n : Nat}
    (hb : Bound (masked d) n) (pos : 0 < n)
    (eqn : packed (mapped (perm σ) (wordPins (mapped (plug p true) (ws m)) ps)) = packed (ws d))
    (ok : wcheck (mapped (plug p true) (ws m)) ps z = true) : Bound (pin (masked m) p true) (n + ps.length) := by
  exact chain _ ps n z pos ((checksW (ep (em m) p true) ps z).trans ok)
    (wordRel (eps (ep (em m) p true) ps) (em d) σ eqn hb)
def map5 (table : Nat) (p : V) : V := Fin.ofNat 24 ((table >>> (5*p.val)) % 32)
theorem absent {m : Nat} {p : V} (bit : m.testBit p.val = false) : p ∉ raw (masked m) := by
  intro mem
  obtain ⟨s,hs,hp⟩ := Finset.mem_biUnion.mp mem
  change s ∈ ((MaskFaces9829.boardEdges.filter _).map (fun e => ({e.1,e.2} : Finset V))).toFinset at hs
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  have both := Bool.and_eq_true_iff.mp (List.mem_filter.mp he).2
  rcases Finset.mem_insert.mp hp with h|h
  · rw [h,both.1] at bit; contradiction
  · rw [Finset.mem_singleton.mp h,both.2] at bit; contradiction
theorem wf (m : Nat) (p : V) (v : Nat) (h : wflip (ws m) p v = true) :
    flipWitness (masked m) p v = true := (flips (em m) p v).trans h
theorem wv (m : Nat) (p : V) (b : Bool) (z : Nat) (h : wlive (ws m) p b z = true) :
    liveWitness (masked m) p b z = true := (lives (em m) p b z).trans h
private abbrev g386429 := masked 386429
private abbrev g717821 := masked 717821
private abbrev g719868 := masked 719868
private abbrev g719869 := masked 719869
private abbrev g764901 := masked 764901
private abbrev g764909 := masked 764909
private abbrev g778878 := masked 778878
private abbrev g1026552 := masked 1026552
private abbrev g1026556 := masked 1026556
private abbrev g1027068 := masked 1027068
private abbrev g1040633 := masked 1040633
private abbrev g1040760 := masked 1040760
private abbrev g1991672 := masked 1991672
private abbrev g1993212 := masked 1993212
private abbrev g1994748 := masked 1994748
private abbrev g1997308 := masked 1997308
private abbrev g1997804 := masked 1997804
private abbrev g1997820 := masked 1997820
private abbrev g1998332 := masked 1998332
private abbrev g1998844 := masked 1998844
private abbrev g2056830 := masked 2056830
private abbrev g2057086 := masked 2057086
private abbrev g2058110 := masked 2058110
private abbrev g2089336 := masked 2089336
private abbrev g2089596 := masked 2089596
private abbrev g2089658 := masked 2089658
private abbrev g2089788 := masked 2089788
private abbrev g2089940 := masked 2089940
private abbrev g2090877 := masked 2090877
private abbrev g2092028 := masked 2092028
private abbrev g3058677 := masked 3058677
private abbrev g3079933 := masked 3079933
private abbrev g3123929 := masked 3123929
private abbrev g3123931 := masked 3123931
private abbrev g3123935 := masked 3123935
private abbrev g3124205 := masked 3124205
private abbrev g3124221 := masked 3124221
private abbrev g3124927 := masked 3124927
private abbrev g3124989 := masked 3124989
private abbrev g3124991 := masked 3124991
private abbrev g3125245 := masked 3125245
private abbrev g3139801 := masked 3139801
private abbrev g4121464 := masked 4121464
private abbrev g4121468 := masked 4121468
private abbrev g4122173 := masked 4122173
private abbrev g4122237 := masked 4122237
private abbrev g4122488 := masked 4122488
private abbrev g4122493 := masked 4122493
private abbrev g4122872 := masked 4122872
private abbrev g4123384 := masked 4123384
private abbrev g4124408 := masked 4124408
private abbrev g4124669 := masked 4124669
private abbrev g4125548 := masked 4125548
private abbrev g4125549 := masked 4125549
private abbrev g4125565 := masked 4125565
private abbrev g4128765 := masked 4128765
private abbrev g4186744 := masked 4186744
private abbrev g4187001 := masked 4187001
private abbrev g4187898 := masked 4187898
private abbrev g4187960 := masked 4187960
private abbrev g4188029 := masked 4188029
private abbrev g4188888 := masked 4188888
private abbrev g4189882 := masked 4189882
private abbrev g4189944 := masked 4189944
private abbrev g4448764 := masked 4448764
private abbrev g4450812 := masked 4450812
private abbrev g4455407 := masked 4455407
private abbrev g4553196 := masked 4553196
private abbrev g4553212 := masked 4553212
private abbrev g4587007 := masked 4587007
private abbrev g4977648 := masked 4977648
private abbrev g4979192 := masked 4979192
private abbrev g4979695 := masked 4979695
private abbrev g4979704 := masked 4979704
private abbrev g4979711 := masked 4979711
private abbrev g5104056 := masked 5104056
private abbrev g5234936 := masked 5234936
private abbrev g5239288 := masked 5239288
private abbrev g5241342 := masked 5241342
private abbrev g6251512 := masked 6251512
private abbrev g6251516 := masked 6251516
private abbrev g6252540 := masked 6252540
private abbrev g6252542 := masked 6252542
private abbrev g6254588 := masked 6254588
private abbrev g6254590 := masked 6254590
private abbrev g6257148 := masked 6257148
private abbrev g6257660 := masked 6257660
private abbrev g6258174 := masked 6258174
private abbrev g6258684 := masked 6258684
private abbrev g6258686 := masked 6258686
private abbrev g6283704 := masked 6283704
private abbrev g6283960 := masked 6283960
private abbrev g6284222 := masked 6284222
private abbrev g6284244 := masked 6284244
private abbrev g6285816 := masked 6285816
private abbrev g6286320 := masked 6286320
private abbrev g6286332 := masked 6286332
private abbrev g7332316 := masked 7332316
private abbrev g7332318 := masked 7332318
private abbrev g7332319 := masked 7332319
private abbrev g7334072 := masked 7334072
private abbrev g7334107 := masked 7334107
private abbrev g7334111 := masked 7334111
private abbrev g7334361 := masked 7334361
private abbrev g7334365 := masked 7334365
private abbrev g7334367 := masked 7334367
private abbrev g7338493 := masked 7338493
private abbrev g7338737 := masked 7338737
private abbrev g7338745 := masked 7338745
private abbrev g7338973 := masked 7338973
private abbrev g7339773 := masked 7339773
private abbrev g7339775 := masked 7339775
private abbrev g8380664 := masked 8380664
private abbrev g8381168 := masked 8381168
private abbrev g8381176 := masked 8381176
private abbrev g8381178 := masked 8381178
private abbrev g8381688 := masked 8381688
private abbrev g8381690 := masked 8381690
private abbrev g8381912 := masked 8381912
private abbrev g8382136 := masked 8382136
private abbrev g8382138 := masked 8382138
private abbrev g8382200 := masked 8382200
private abbrev g8382202 := masked 8382202
private abbrev g8384248 := masked 8384248
private abbrev g8384250 := masked 8384250
private abbrev g8384505 := masked 8384505
private abbrev g8384509 := masked 8384509
private abbrev g8384511 := masked 8384511
private abbrev g8385016 := masked 8385016
private abbrev g8385520 := masked 8385520
private abbrev g8385528 := masked 8385528
private abbrev g8386552 := masked 8386552
private abbrev g8386559 := masked 8386559
private abbrev g8387064 := masked 8387064
private abbrev g8387576 := masked 8387576
private abbrev g8388600 := masked 8388600
private abbrev g8388601 := masked 8388601
private abbrev g8388605 := masked 8388605
private abbrev g8388607 := masked 8388607
private abbrev g12511101 := masked 12511101
private abbrev g12512221 := masked 12512221
private abbrev g12513277 := masked 12513277
private abbrev g12515837 := masked 12515837
private abbrev g12516349 := masked 12516349
private abbrev g12517373 := masked 12517373
private abbrev g12574845 := masked 12574845
private abbrev g12575357 := masked 12575357
private abbrev g12575597 := masked 12575597
private abbrev g12575613 := masked 12575613
private abbrev g12575615 := masked 12575615
private abbrev g12576381 := masked 12576381
private abbrev g12576637 := masked 12576637
private abbrev g12576639 := masked 12576639
private abbrev g12577260 := masked 12577260
private abbrev g12577791 := masked 12577791
private abbrev g12578815 := masked 12578815
private abbrev g12581349 := masked 12581349
private abbrev g12581357 := masked 12581357
private abbrev g12581373 := masked 12581373
private abbrev g12581885 := masked 12581885
private abbrev g12582653 := masked 12582653
private abbrev g12582655 := masked 12582655
private abbrev g12582909 := masked 12582909
private abbrev g12582911 := masked 12582911
private abbrev g16769273 := masked 16769273
private abbrev g16769525 := masked 16769525
private abbrev g16769533 := masked 16769533
private abbrev g16769535 := masked 16769535
private abbrev g16769773 := masked 16769773
private abbrev g16769981 := masked 16769981
private abbrev g16769983 := masked 16769983
private abbrev g16770045 := masked 16770045
private abbrev g16770047 := masked 16770047
private abbrev g16770815 := masked 16770815
private abbrev g16770943 := masked 16770943
private abbrev g16771069 := masked 16771069
private abbrev g16771071 := masked 16771071
private abbrev g16771309 := masked 16771309
private abbrev g16771325 := masked 16771325
private abbrev g16771564 := masked 16771564
private abbrev g16771581 := masked 16771581
private abbrev g16771837 := masked 16771837
private abbrev g16772076 := masked 16772076
private abbrev g16772085 := masked 16772085
private abbrev g16772093 := masked 16772093
private abbrev g16772095 := masked 16772095
private abbrev g16772861 := masked 16772861
private abbrev g16772863 := masked 16772863
private abbrev g16773117 := masked 16773117
private abbrev g16773119 := masked 16773119
private abbrev g16775679 := masked 16775679
private abbrev g16776189 := masked 16776189
private abbrev g16776191 := masked 16776191
private abbrev g16777213 := masked 16777213
private abbrev g16777215 := masked 16777215
private def r0 : V → V := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
private def r1 : V → V := ![2,1,0,4,3,5,6,11,8,10,9,7,12,15,14,13,16,21,19,18,20,17,22,23]
private def r2 : V → V := ![0,1,2,9,10,6,5,11,8,3,4,7,12,17,20,21,16,13,19,18,14,15,22,23]
private def r3 : V → V := ![2,1,0,10,9,6,5,7,8,4,3,11,12,21,20,17,16,15,18,19,14,13,22,23]
private def r4 : V → V := ![0,1,2,9,4,7,11,5,12,3,10,6,8,17,19,15,22,13,20,14,18,21,16,23]
private def r5 : V → V := ![2,1,0,4,9,7,11,6,12,10,3,5,8,15,19,17,22,21,14,20,18,13,16,23]
private def r6 : V → V := ![0,1,2,3,10,11,7,6,12,9,4,5,8,13,18,21,22,17,14,20,19,15,16,23]
private def r7 : V → V := ![2,1,0,10,3,11,7,5,12,4,9,6,8,21,18,13,22,15,20,14,19,17,16,23]
private def r8 : V → V := ![0,1,4,3,10,6,8,11,5,9,2,12,7,14,18,21,16,19,13,20,17,23,22,15]
private def r9 : V → V := ![4,1,0,10,3,6,8,12,5,2,9,11,7,21,18,14,16,23,20,13,17,19,22,15]
private def r10 : V → V := ![0,1,4,9,2,8,6,12,5,3,10,11,7,19,17,23,16,14,20,13,18,21,22,15]
private def r11 : V → V := ![4,1,0,2,9,8,6,11,5,10,3,12,7,23,17,19,16,21,13,20,18,14,22,15]
private def r12 : V → V := ![0,1,4,9,10,11,12,6,7,3,2,8,5,19,20,21,22,14,17,18,13,23,16,15]
private def r13 : V → V := ![4,1,0,10,9,11,12,8,7,2,3,6,5,21,20,19,22,23,18,17,13,14,16,15]
private def r14 : V → V := ![0,1,4,3,2,12,11,8,7,9,10,6,5,14,13,23,22,19,18,17,20,21,16,15]
private def r15 : V → V := ![4,1,0,2,3,12,11,6,7,10,9,8,5,23,13,14,22,21,17,18,20,19,16,15]
private def r16 : V → V := ![0,1,10,9,4,5,8,7,6,3,2,12,11,20,19,15,16,18,17,14,13,23,22,21]
private def r17 : V → V := ![10,1,0,4,9,5,8,12,6,2,3,7,11,15,19,20,16,23,14,17,13,18,22,21]
private def r18 : V → V := ![0,1,10,3,4,7,12,5,11,9,2,8,6,18,14,15,22,20,13,19,17,23,16,21]
private def r19 : V → V := ![10,1,0,4,3,7,12,8,11,2,9,5,6,15,14,18,22,23,19,13,17,20,16,21]
private def r20 : V → V := ![0,1,10,3,2,8,5,12,6,9,4,7,11,18,13,23,16,20,14,17,19,15,22,21]
private def r21 : V → V := ![10,1,0,2,3,8,5,7,6,4,9,12,11,23,13,18,16,15,17,14,19,20,22,21]
private def r22 : V → V := ![0,1,10,9,2,12,7,8,11,3,4,5,6,20,17,23,22,18,19,13,14,15,16,21]
private def r23 : V → V := ![10,1,0,2,9,12,7,5,11,4,3,8,6,23,17,20,22,15,13,19,14,18,16,21]
private def r24 : V → V := ![2,1,3,4,9,6,8,7,5,10,0,12,11,14,19,17,16,18,15,20,21,23,22,13]
private def r25 : V → V := ![3,1,2,9,4,6,8,12,5,0,10,7,11,17,19,14,16,23,20,15,21,18,22,13]
private def r26 : V → V := ![2,1,3,10,9,7,12,6,11,4,0,8,5,18,20,17,22,14,21,19,15,23,16,13]
private def r27 : V → V := ![3,1,2,9,10,7,12,8,11,0,4,6,5,17,20,18,22,23,19,21,15,14,16,13]
private def r28 : V → V := ![2,1,3,10,0,8,6,12,5,4,9,7,11,18,21,23,16,14,20,15,19,17,22,13]
private def r29 : V → V := ![3,1,2,0,10,8,6,7,5,9,4,12,11,23,21,18,16,17,15,20,19,14,22,13]
private def r30 : V → V := ![2,1,3,4,0,12,7,8,11,10,9,6,5,14,15,23,22,18,19,21,20,17,16,13]
private def r31 : V → V := ![3,1,2,0,4,12,7,6,11,9,10,8,5,23,15,14,22,17,21,19,20,18,16,13]
private def r32 : V → V := ![2,1,9,10,3,5,8,11,6,4,0,12,7,20,18,13,16,19,21,14,15,23,22,17]
private def r33 : V → V := ![9,1,2,3,10,5,8,12,6,0,4,11,7,13,18,20,16,23,14,21,15,19,22,17]
private def r34 : V → V := ![2,1,9,4,0,8,5,12,6,10,3,11,7,19,15,23,16,20,14,21,18,13,22,17]
private def r35 : V → V := ![9,1,2,0,4,8,5,11,6,3,10,12,7,23,15,19,16,13,21,14,18,20,22,17]
private def r36 : V → V := ![2,1,9,4,3,11,12,5,7,10,0,8,6,19,14,13,22,20,15,18,21,23,16,17]
private def r37 : V → V := ![9,1,2,3,4,11,12,8,7,0,10,5,6,13,14,19,22,23,18,15,21,20,16,17]
private def r38 : V → V := ![2,1,9,10,0,12,11,8,7,4,3,5,6,20,21,23,22,19,18,15,14,13,16,17]
private def r39 : V → V := ![9,1,2,0,10,12,11,5,7,3,4,8,6,23,21,20,22,13,15,18,14,19,16,17]
private def r40 : V → V := ![3,1,4,0,2,5,8,11,6,9,10,7,12,15,23,13,16,19,21,17,20,18,22,14]
private def r41 : V → V := ![4,1,3,2,0,5,8,7,6,10,9,11,12,13,23,15,16,18,17,21,20,19,22,14]
private def r42 : V → V := ![3,1,4,0,10,7,11,8,12,9,2,5,6,15,21,18,22,19,23,20,17,13,16,14]
private def r43 : V → V := ![4,1,3,10,0,7,11,5,12,2,9,8,6,18,21,15,22,13,20,23,17,19,16,14]
private def r44 : V → V := ![3,1,4,9,10,8,5,7,6,0,2,11,12,19,20,18,16,15,17,21,23,13,22,14]
private def r45 : V → V := ![4,1,3,10,9,8,5,11,6,2,0,7,12,18,20,19,16,13,21,17,23,15,22,14]
private def r46 : V → V := ![3,1,4,9,2,11,7,5,12,0,10,8,6,19,17,13,22,15,20,23,21,18,16,14]
private def r47 : V → V := ![4,1,3,2,9,11,7,8,12,10,0,5,6,13,17,19,22,18,23,20,21,15,16,14]
private def r48 : V → V := ![3,1,10,9,2,5,6,11,8,0,4,12,7,20,17,13,16,21,19,23,15,14,22,18]
private def r49 : V → V := ![10,1,3,2,9,5,6,12,8,4,0,11,7,13,17,20,16,14,23,19,15,21,22,18]
private def r50 : V → V := ![3,1,10,0,4,6,5,12,8,9,2,11,7,21,15,14,16,20,23,19,17,13,22,18]
private def r51 : V → V := ![10,1,3,4,0,6,5,11,8,2,9,12,7,14,15,21,16,13,19,23,17,20,22,18]
private def r52 : V → V := ![3,1,10,0,2,11,12,5,7,9,4,6,8,21,23,13,22,20,15,17,19,14,16,18]
private def r53 : V → V := ![10,1,3,2,0,11,12,6,7,4,9,5,8,13,23,21,22,14,17,15,19,20,16,18]
private def r54 : V → V := ![3,1,10,9,4,12,11,6,7,0,2,5,8,20,19,14,22,21,17,15,23,13,16,18]
private def r55 : V → V := ![10,1,3,4,9,12,11,5,7,2,0,6,8,14,19,20,22,13,15,17,23,21,16,18]
private def r56 : V → V := ![4,1,9,10,0,5,6,7,8,2,3,12,11,20,21,15,16,17,18,23,13,14,22,19]
private def r57 : V → V := ![9,1,4,0,10,5,6,12,8,3,2,7,11,15,21,20,16,14,23,18,13,17,22,19]
private def r58 : V → V := ![4,1,9,2,3,6,5,12,8,10,0,7,11,17,13,14,16,20,23,18,21,15,22,19]
private def r59 : V → V := ![9,1,4,3,2,6,5,7,8,0,10,12,11,14,13,17,16,15,18,23,21,20,22,19]
private def r60 : V → V := ![4,1,9,2,0,7,12,5,11,10,3,6,8,17,23,15,22,20,13,21,18,14,16,19]
private def r61 : V → V := ![9,1,4,0,2,7,12,6,11,3,10,5,8,15,23,17,22,14,21,13,18,20,16,19]
private def r62 : V → V := ![4,1,9,10,3,12,7,6,11,2,0,5,8,20,18,14,22,17,21,13,23,15,16,19]
private def r63 : V → V := ![9,1,4,3,10,12,7,5,11,0,2,6,8,14,18,20,22,15,13,21,23,17,16,19]
private def r64 : V → V := ![9,1,10,0,2,6,8,7,5,3,4,11,12,21,23,17,16,18,15,13,14,19,22,20]
private def r65 : V → V := ![10,1,9,2,0,6,8,11,5,4,3,7,12,17,23,21,16,19,13,15,14,18,22,20]
private def r66 : V → V := ![9,1,10,3,2,7,11,6,12,0,4,8,5,18,13,17,22,21,14,23,15,19,16,20]
private def r67 : V → V := ![10,1,9,2,3,7,11,8,12,4,0,6,5,17,13,18,22,19,23,14,15,21,16,20]
private def r68 : V → V := ![9,1,10,3,4,8,6,11,5,0,2,7,12,18,14,19,16,21,13,15,23,17,22,20]
private def r69 : V → V := ![10,1,9,4,3,8,6,7,5,2,0,11,12,19,14,18,16,17,15,13,23,21,22,20]
private def r70 : V → V := ![9,1,10,0,4,11,7,8,12,3,2,6,5,21,15,19,22,18,23,14,13,17,16,20]
private def r71 : V → V := ![10,1,9,4,0,11,7,6,12,2,3,8,5,19,15,21,22,17,14,23,13,18,16,20]
private def toDonor : V → Fin 12 := ![0,0,0,0,2,4,0,1,3,0,0,0,0,6,11,9,7,0,10,8,0,0,5,0]
private theorem start19 : Bound g5104056 19 := by
  intro k h
  by_contra! small
  have z := relabel_size toDonor (ev g5104056) 18 (raiseCap (by omega) h)
  have eqn : (fun x => ev g5104056 (x ∘ toDonor)) = donor := by
    funext x
    change ev (form [(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(7,15),(7,18),(7,22),(8,16),(8,18),(8,19)]) _ = donor _
    rw [formEval]
    simp [Function.comp_def,toDonor,donor,List.any] <;> ac_rfl
  rw [eqn] at z
  exact PEqualNP.Outside.L_meta_9752 z
private theorem nf1994748 : NoFunnel (ev g1994748) := physicalFan 1994748 (by decide +kernel) MaskFaces9829.entire
private theorem nf1998844 : NoFunnel (ev g1998844) := physicalFan 1998844 (by decide +kernel) MaskFaces9829.entire
private theorem nf4122237 : NoFunnel (ev g4122237) := physicalFan 4122237 (by decide +kernel) MaskFaces9829.entire
private theorem nf4124408 : NoFunnel (ev g4124408) := physicalFan 4124408 (by decide +kernel) MaskFaces9829.entire
private theorem nf6258686 : NoFunnel (ev g6258686) := physicalFan 6258686 (by decide +kernel) MaskFaces9829.entire
private theorem nf8382202 : NoFunnel (ev g8382202) := physicalFan 8382202 (by decide +kernel) MaskFaces9829.entire
private theorem nf8384248 : NoFunnel (ev g8384248) := physicalFan 8384248 (by decide +kernel) MaskFaces9829.entire
private theorem nf8384250 : NoFunnel (ev g8384250) := physicalFan 8384250 (by decide +kernel) MaskFaces9829.entire
private theorem nf8388600 : NoFunnel (ev g8388600) := physicalFan 8388600 (by decide +kernel) MaskFaces9829.entire
private theorem nf12511101 : NoFunnel (ev g12511101) := physicalFan 12511101 (by decide +kernel) MaskFaces9829.entire
private theorem nf12513277 : NoFunnel (ev g12513277) := physicalFan 12513277 (by decide +kernel) MaskFaces9829.entire
private theorem nf12517373 : NoFunnel (ev g12517373) := physicalFan 12517373 (by decide +kernel) MaskFaces9829.entire
private theorem nf12576637 : NoFunnel (ev g12576637) := physicalFan 12576637 (by decide +kernel) MaskFaces9829.entire
private theorem nf16771071 : NoFunnel (ev g16771071) := physicalFan 16771071 (by decide +kernel) MaskFaces9829.entire
private theorem nf16773119 : NoFunnel (ev g16773119) := physicalFan 16773119 (by decide +kernel) MaskFaces9829.entire
private theorem nf16777213 : NoFunnel (ev g16777213) := physicalFan 16777213 (by decide +kernel) MaskFaces9829.entire
private theorem nf16777215 : NoFunnel (ev g16777215) := physicalFan 16777215 (by decide +kernel) MaskFaces9829.entire
private def j0 : V → V := map5 696476084334811472023290740736
private def j1 : V → V := map5 207981331381737882854012551168
private def j2 : V → V := map5 316895694105072063932188672
private def j3 : V → V := map5 2704048022666900388202852909056
private def j4 : V → V := map5 28557655024220949521991292090941440
private def j5 : V → V := map5 9081535470628880876925995286528
private def j6 : V → V := map5 753345109508485332220155791360
private def j7 : V → V := map5 894411695391981609320013992960
private def j8 : V → V := map5 771421794411560771299443088719876
private def j9 : V → V := map5 19767987509438926456382827858976
private def j10 : V → V := map5 11844927116166334418132741357568
private def j11 : V → V := map5 446497933641571908617669337088000
private def j12 : V → V := map5 22068014913016249159620744441757696
private def j13 : V → V := map5 775628030215621860508995518464
private def j14 : V → V := map5 24691949568840551077633150009049088
private def j15 : V → V := map5 28557633399523702817099428504111104
private def j16 : V → V := map5 22960420555351344829383706382860288
private def j17 : V → V := map5 24661603845179054062471813791744
private def j18 : V → V := map5 22207970306204046402337566097408
private def j19 : V → V := map5 2664240403466279777793106099200
private def j20 : V → V := map5 545865289513753146580627746717696
private def j21 : V → V := map5 877989824061865140551856198615040
private def j22 : V → V := map5 870145036725844830606633662193664
private def j23 : V → V := map5 162618472982369890776003433742350
private def j24 : V → V := map5 515602723728082028199452999680
private def j25 : V → V := map5 714267224664423868989452149850112
private def j26 : V → V := map5 26049469349411478130644228345856
private def j27 : V → V := map5 594869495017889052677522170880
private def j28 : V → V := map5 23358013623587890152787813896224
private def j29 : V → V := map5 673660547117024284823142969606144
private def j30 : V → V := map5 20769742561376171203287398157156352
private def j31 : V → V := map5 775628046743508233545026994176
private def j32 : V → V := map5 534229836113129291729974984704
private def j33 : V → V := map5 29393590709932797827931494874611712
private def j34 : V → V := map5 16903546947096996783184491350065152
private def j35 : V → V := map5 852636831383585779974156637536256
private def j36 : V → V := map5 747336994197724757338669741899776
private def j37 : V → V := map5 9196664158476706226892839485440
private def j38 : V → V := map5 27949818653346655640251201563525120
private def j39 : V → V := map5 690213063439480704829450921017344
private def j40 : V → V := map5 27949731997770653041789294866497536
private def j41 : V → V := map5 26128640051308096580378790201344
private def j42 : V → V := map5 9451682268080207290048227384656448
private def j43 : V → V := map5 24776905674806862702286957805568
private def j44 : V → V := map5 753325783237489246252405196800
private def j45 : V → V := map5 19471787301317711435868202959110144
private def j46 : V → V := map5 568779503968172734880892619589638
private def j47 : V → V := map5 634515568553444923800969854164992
private def j48 : V → V := map5 796621185962055878604358918799368
private def j49 : V → V := map5 707969978429334343563014642343938
private def j50 : V → V := map5 789329796508705840346285341837320
private def j51 : V → V := map5 626956474566857680732785909991424
private def j52 : V → V := map5 877989824061865151802052731570176
private def j53 : V → V := map5 553546823507240279592442460774402
private def j54 : V → V := map5 756140469343802836056157592946696
private def j55 : V → V := map5 173757496220289797560828935361551
private def j56 : V → V := map5 168676874390126796735055650277395
private def j57 : V → V := map5 255117313922240910596002218949653
private def j58 : V → V := map5 206946436529299448792095911367695
private def j59 : V → V := map5 256382450297955324424562656392209
private def j60 : V → V := map5 370164072453678616389149601117201
private def j61 : V → V := map5 365086235759200300971986378999827
private def j62 : V → V := map5 3892277149090884365357271333909
private def j63 : V → V := map5 24776905674806866889227236376576
private def j64 : V → V := map5 24691872816671341643295586126036992
private def j65 : V → V := map5 20769742561376171203392963084288000
private def j66 : V → V := map5 707969978429334595764971732205568
private def j67 : V → V := map5 633367920770312999010298329399296
private def j68 : V → V := map5 634515568553445176002926608482304
private def j69 : V → V := map5 876636871660564391435859613810688
private def j70 : V → V := map5 792861794175101736319069759635456
private def j71 : V → V := map5 553546823507240675909450187538432
private def j72 : V → V := map5 877989824061865536860067832365056
private def j73 : V → V := map5 874221611952536780898096353738752
private def j74 : V → V := map5 255242346054919682483068532752384
private def j75 : V → V := map5 248820183927207055355757550174208
private def j76 : V → V := map5 173959280257983663104265623601152
private def j77 : V → V := map5 135882488760582387717964427657216
private def j78 : V → V := map5 257491876539265156032735378735104
private def j79 : V → V := map5 457627012138895531334867301629952
private def j80 : V → V := map5 446418857766780234176239001600000
private def j81 : V → V := map5 11653000544240988609568318062592
private def j82 : V → V := map5 26043279655112250666095345762304
private def j83 : V → V := map5 23396331739834608504225681901568
private def j84 : V → V := map5 27157425690505951569054479388672
private def j85 : V → V := map5 23515251346741893100445259628544
private def j86 : V → V := map5 17253982747475324181317108858880
private def j87 : V → V := map5 24781857435947275130725170516992
private def j88 : V → V := map5 26123668386376639582461501736960
private def j89 : V → V := map5 26123668386376639270200199448576
private def j90 : V → V := map5 23507823715877225879764801523712
private def j91 : V → V := map5 18481709782801519235014980834304
private def j92 : V → V := map5 24661583822345609173839765372928
private def j93 : V → V := map5 19586184389059738268927856288768
private def j94 : V → V := map5 17170228367873123185358705655808
private def j95 : V → V := map5 24640538842304729715347169549312
private def j96 : V → V := map5 16498684582150320955229147895808
private def j97 : V → V := map5 539161590960511099048041781248
private def j98 : V → V := map5 29435622565346230211295097229672448
private def j99 : V → V := map5 12129206602444785690514361808289792
private def j100 : V → V := map5 28583761361426176075553751343136768
private def j101 : V → V := map5 852636831383585779974156637536288
private def j102 : V → V := map5 17055815628489008828294619234336
private def j103 : V → V := map5 21012809968838722472284993749056
private def j104 : V → V := map5 582065444346614245564526077304672259
private def j105 : V → V := map5 29435622565346230210978437880971264
private def j106 : V → V := map5 21605106020675584148495007957090304
private def j107 : V → V := map5 29410269553341665622957299742115840
private def j108 : V → V := map5 877989824061878975609911476586496
private def j109 : V → V := map5 22359170098206807619166521102336
private def j110 : V → V := map5 28582294325786731443325766120505344
private def j111 : V → V := map5 28582294325786731010980201624502272
private def j112 : V → V := map5 28574688538136724943585069089718272
private def j113 : V → V := map5 29393590709932797838064593767759872
private def j114 : V → V := map5 26128640051308096580131997452288
private def j115 : V → V := map5 29247972055038255498893035213815840
private def j116 : V → V := map5 833583618844780794433228827000864
private def j117 : V → V := map5 20769956775208177413618575269232640
private def j118 : V → V := map5 22319594698000248155667930644480
private def j119 : V → V := map5 18173039719838772718656110293164162
private def j120 : V → V := map5 17034771191336024751399562651648
private def j121 : V → V := map5 455418452119769733969590223896576
private def j122 : V → V := map5 877989824061865151802059174021120
private def j123 : V → V := map5 29393590709932810510074642619695104
private def j124 : V → V := map5 730866936715047583711900725149699
private def j125 : V → V := map5 771265137080750826940882810306569
private def j126 : V → V := map5 29103498030798118217323868777873408
private def j127 : V → V := map5 29247972055038255498901831306838016
private def j128 : V → V := map5 690412236142948953000166569418754
private def j129 : V → V := map5 28574688537570040965746264948113408
private def j130 : V → V := map5 730777805334524281407232352003104
private def j131 : V → V := map5 582293468104620306314955466569945091
private def j132 : V → V := map5 207703722977676640861057621698822159
private def j133 : V → V := map5 748524529241162322713139457472728064
private def j134 : V → V := map5 22716881168208078631798228940488712
private def j135 : V → V := map5 29435622565346230211295097229770752
private def j136 : V → V := map5 29435622565346230222237436949397504
private def j137 : V → V := map5 29435622565346230222554089855746048
private def j138 : V → V := map5 29410269553341665622957299742115872
private def j139 : V → V := map5 416149793606942003009116085583872
private def j140 : V → V := map5 23397569678702527896216206837760
private def j141 : V → V := map5 24895631867414540555011389229056
private def j142 : V → V := map5 26122430441813174262374873537536
private def j143 : V → V := map5 24775667740519479059953512198144
private def j144 : V → V := map5 24781857434816403249886174228480
private def j145 : V → V := map5 24900583622844708397661699540992
private def j146 : V → V := map5 26128620141825247119116947523584
private def j147 : V → V := map5 26128620141825236176777227896832
private def j148 : V → V := map5 24894393922832572176064583932928
private def j149 : V → V := map5 26043279655112250666095345766400
private def j150 : V → V := map5 24661583822358291310390440689664
private def j151 : V → V := map5 24701159203117409122623535778816
private def j152 : V → V := map5 22088564138057833146143388860416
private def j153 : V → V := map5 24680114242520766998254084754432
private def j154 : V → V := map5 21574083996001177889972754189312
private def j155 : V → V := map5 697463173484237185959375014912
private def j156 : V → V := map5 28574688538136737623469820119121920
private def j157 : V → V := map5 748218983471135571886597102184472576
private def j158 : V → V := map5 860177525520719983695192067262251018
private def j159 : V → V := map5 18173061307627096622459493004869826
private def j160 : V → V := map5 706987067972556619923020165446369289
private def j161 : V → V := map5 25983608161568194152520336840589312
private def j162 : V → V := map5 20792585030414381062281044298827776
private def j163 : V → V := map5 11688016029728006122712131723870208
private def j164 : V → V := map5 28581005552139222512936259009120256
private def j165 : V → V := map5 20769742561353739962599332265625632
private def j166 : V → V := map5 5192534827308943875785259250371188
private def j167 : V → V := map5 16875697207693094388943775489720384
private def j168 : V → V := map5 730777805334524281412738500076544
private def j169 : V → V := map5 545865308855791497163598741176322
private def j170 : V → V := map5 550930996973247681438329613582338
private def j171 : V → V := map5 25983605683990056330882940162899968
private def j172 : V → V := map5 25986140366217320317077847455891456
private def j173 : V → V := map5 28583761361426176086812750411565056
private def j174 : V → V := map5 748278605333903407119799256210505731
private def j175 : V → V := map5 748562405293254469793659104703613952
private def j176 : V → V := map5 83414146928619934391680029890659328
private def j177 : V → V := map5 83454634957085628043713036581044241
private def j178 : V → V := map5 166288237060647470835846540128435214
private def j179 : V → V := map5 125032267302589797667058793109239826
private def j180 : V → V := map5 207824079064773694387376890071137293
private def j181 : V → V := map5 373930709044947479374452766616833041
private def j182 : V → V := map5 332720332618355908676077588720372754
private def j183 : V → V := map5 208107746680597838036113213839850516
private def j184 : V → V := map5 249321916310103669610543169172650001
private def j185 : V → V := map5 873141830202499474360442537290825738
private def j186 : V → V := map5 582293468085277493212380398845169667
private def j187 : V → V := map5 872939121427635385638709145307817984
private def j188 : V → V := map5 873020297334587754982708376528650246
private def j189 : V → V := map5 540753799608406016543059119274202115
private def j190 : V → V := map5 706743114769502125733740264676303878
private def j191 : V → V := map5 831498361575269578592143840878138378
private def j192 : V → V := map5 872330772818039421789513578980677632
private def j193 : V → V := map5 877989824061865151810855267043328
private def j194 : V → V := map5 28152755204988680790195004078393344
private def j195 : V → V := map5 415505652507326653705451423704580114
private def j196 : V → V := map5 796620605530494725548377445203972
private def j197 : V → V := map5 21320158247083809413939522123726848
private def j198 : V → V := map5 20791506255674941901600823055581184
private def j199 : V → V := map5 17750421770846125251128120033280000
private def j200 : V → V := map5 818624695149192231267571779881766912
private def j201 : V → V := map5 540756280575642161770720912354576387
private def j202 : V → V := map5 5646432882180900637237316994203648
private def j203 : V → V := map5 5402737189996579111031567695806464
private def j204 : V → V := map5 21483454685400102424766378103078912
private def j205 : V → V := map5 21644446234334425985904942541733888
private def j206 : V → V := map5 29273325067042820097407534371045376
private def j207 : V → V := map5 5480063799318274502311303311785984
private def j208 : V → V := map5 5561500369264919397212312669159424
private def j209 : V → V := map5 29435622565346230222554096298196992
private def j210 : V → V := map5 5647715310654598047047230484512768
private def j211 : V → V := map5 29346645663767544861255168967049216
private def j212 : V → V := map5 5323350570819600114007696793403392
private def j213 : V → V := map5 29190881935068709368532540397289472
private def j214 : V → V := map5 21645824305799874905557855668109312
private def j215 : V → V := map5 2855109586118807663002821376671744
private def j216 : V → V := map5 5442509302116983924346274347286528
private def j217 : V → V := map5 29273324254644669316024878805155840
private def j218 : V → V := map5 21640618755952966190744623203287040
private def j219 : V → V := map5 21558951928894820147391372873269248
private def j220 : V → V := map5 29410028155147563526699790539816960
private def j221 : V → V := map5 5198967114120113735621818874265600
private def j222 : V → V := map5 28583761361992860053489306233307136
private def j223 : V → V := map5 877989843404678661953133696090112
private def j224 : V → V := map5 247523908618646507027382253780992
private def j225 : V → V := map5 806860900056136112880513016813457416
private def j226 : V → V := map5 852636831383585791233155873736704
private def j227 : V → V := map5 775478541978443416540065440716562435
private def j228 : V → V := map5 818625606273061144875099745316605952
private def j229 : V → V := map5 29410269553341679854639985656332288
private def j230 : V → V := map5 21459344565172964159347371617026050
private def j231 : V → V := map5 609211841963461057361955657025540
private def j232 : V → V := map5 29103498030798118217323868777873440
private def j233 : V → V := map5 29103498030798118217323868768763936
private def j234 : V → V := map5 29103498030798118217323868576874528
private def j235 : V → V := map5 29435622565346230222554089855746080
private def j236 : V → V := map5 1312387438238991192464484126491136
private def j237 : V → V := map5 29435622565346230222237436949397536
private def j238 : V → V := map5 29435622565346230211295097229770784
private def j239 : V → V := map5 29393590709932797838064594036260896
private def j240 : V → V := map5 16033527164346145114355615520522880
private def j241 : V → V := map5 29346645663767544464938401758445600
private def j242 : V → V := map5 498509950239623052425741738607264
private def j243 : V → V := map5 21362031232943480141176903905280032
private def j244 : V → V := map5 10473340404330223769725145741656640
private def j245 : V → V := map5 17788426607386800189534721565261888
private def j246 : V → V := map5 21558951928894819859160996721557536
private def j247 : V → V := map5 10472075582617151303076399104557632
private def j248 : V → V := map5 29410028155147563130383023331213344
private def j249 : V → V := map5 28574688538136724943684025303990304
private def j250 : V → V := map5 15591159233406094911964829293511296
private def j251 : V → V := map5 877989843404678265636366487486496
private def j252 : V → V := map5 11764040635842751081976621315905536
private def j253 : V → V := map5 20770059464353013743044561521150144
private def j254 : V → V := map5 9086955419518293819601586700157492
private def j255 : V → V := map5 28582409646959171937957683191185408
private def j256 : V → V := map5 28582294325106723361921449558343712
private def j257 : V → V := map5 14776015294213230618560273060986880
private def j258 : V → V := map5 873141830221842287474276604086124554
private def j259 : V → V := map5 956260611813812961903997247570413568
private def j260 : V → V := map5 21644446234334435198031186278481920
private def j261 : V → V := map5 29103498030798132052390720153059328
private def j262 : V → V := map5 984567211186259506648803060838565888
private def j263 : V → V := map5 873141830221843149128712513493467136
private def j264 : V → V := map5 790041075841403719145383252669344777
private def j265 : V → V := map5 582268033446625274104603333316876291
private def j266 : V → V := map5 28583761361426176483129517620168704
private def j267 : V → V := map5 26128620141811412377721014159360
private def j268 : V → V := map5 984655947037451103736534294022062082
private def j269 : V → V := map5 610891819111751044455916745898655748
private def j270 : V → V := map5 860114143029367118632596204234473481
private def j271 : V → V := map5 748562405293254469793667900796636160
private def j272 : V → V := map5 7976323314216240077595891648512
private def j273 : V → V := map5 748278605333903407124302855837876227
private def j274 : V → V := map5 292006539361617836674533102845970
private def j275 : V → V := map5 789814443508379307726844276607296516
private def j276 : V → V := map5 291026155341435555799402944219072529
private def j277 : V → V := map5 789935945969426960023224283157237769
private def j278 : V → V := map5 290904269118824756871822040137090066
private def j279 : V → V := map5 706703383142045221765632112103400450
private def j280 : V → V := map5 706942969221435219424637837010634761
private def j281 : V → V := map5 956260611813812961915247450545817600
private def j282 : V → V := map5 956098314315509551537556502376218626
private def j283 : V → V := map5 125061345048791917086776504099588109
private def j284 : V → V := map5 124615362719976259976374858557305874
private def j285 : V → V := map5 582293468104620306326214465640468483
private def j286 : V → V := map5 872939121446978198752543212103116800
private def j287 : V → V := map5 956260611794470148801422179843540992
private def j288 : V → V := map5 873053209228048766350462061640810506
private def j289 : V → V := map5 789935917496806056459477960487866377
private def j290 : V → V := map5 789813532384510393686961950852195332
private def j291 : V → V := map5 582065444346614245566784474188124163
private def j292 : V → V := map5 872322928050046214579896035353864192
private def j293 : V → V := map5 877989843404678265644922062342144
private def j294 : V → V := map5 29247845785381046496810733572030473
private def j295 : V → V := map5 713081432851396322205280916344834
private def j296 : V → V := map5 707349770658362631977207815384071
private def j297 : V → V := map5 5564050486985843803252869397413888
private def j298 : V → V := map5 877989824061865548119066900791296
private def j299 : V → V := map5 9458191515092082633107594593436352
private def j300 : V → V := map5 9344209259571770773585059291071040
private def j301 : V → V := map5 9417780239097534900373011936248512
private def j302 : V → V := map5 9262734313068745660015835490157120
private def j303 : V → V := map5 9416238875603926571984409197150912
private def j304 : V → V := map5 6652921381970942758605838895186560
private def j305 : V → V := map5 9498636010026117922354675833209536
private def j306 : V → V := map5 6498267892792620910652597906014848
private def j307 : V → V := map5 1634205041258695112951582976049856
private def j308 : V → V := map5 176441123972271126237577257484928
private def j309 : V → V := map5 9213688221927223952201768749236928
private def j310 : V → V := map5 4137625185147521728872021326660160
private def j311 : V → V := map5 9172969936802933362194330453410496
private def j312 : V → V := map5 3894658639533113267158597823496768
private def j313 : V → V := map5 1715296226311799070652334885733056
private def j314 : V → V := map5 13951745151481205690585441665664
private def j315 : V → V := map5 28095674988949704500637505994948608
private def j316 : V → V := map5 28053643133523396324813351484948480
private def j317 : V → V := map5 9181837181463659728582601219244608
private def j318 : V → V := map5 27933377490193389518676837905039360
private def j319 : V → V := map5 15708893791522622941615065827672704
private def j320 : V → V := map5 12007347688596901489470172557640320
private def j321 : V → V := map5 27844641175227624875293348237410304
private def j322 : V → V := map5 15753341603172626157858291841565312
private def j323 : V → V := map5 20177908225019066244548433947951104
private def j324 : V → V := map5 10756451183671319926876415714132544
private def j325 : V → V := map5 20055523113025339670944614278496256
private def j326 : V → V := map5 27949811222309858053625326185054208
private def j327 : V → V := map5 27276772623914395127090313473327104
private def j328 : V → V := map5 333395987542714211377381278909056
private def j329 : V → V := map5 787872663665876150335623395672073
private def j330 : V → V := map5 610733209088877271927537398266727424
private def j331 : V → V := map5 873141830221843149128712513496612864
private def j332 : V → V := map5 790067973531776792918838859708600320
private def j333 : V → V := map5 977027068204742709624257279860672512
private def j334 : V → V := map5 984818244535754513860598558550493184
private def j335 : V → V := map5 901699462943784687971288865892794368
private def j336 : V → V := map5 984818244535754513860915211456841728
private def j337 : V → V := map5 748562405293254469793667900796636192
private def j338 : V → V := map5 26128639484624129894780082685984
private def j339 : V → V := map5 29410028155147577361757845821989888
private def j340 : V → V := map5 28178108216993245392052396541181952
private def j341 : V → V := map5 28583761361426190318187572902332416
private def j342 : V → V := map5 22093192407658733800936840385265728
private def j343 : V → V := map5 28576116926948329156912873247606816
private def j344 : V → V := map5 16901212157121221160934678265598016
private def j345 : V → V := map5 16901212157121221160934677964656704
private def j346 : V → V := map5 16895988243588105595053460007817280
private def j347 : V → V := map5 22090738694447457176131658677882944
private def j348 : V → V := map5 16893528572784634600911829203158080
private def j349 : V → V := map5 28583761361426190317870913553532960
private def j350 : V → V := map5 22095962607980572540477259802480704
private def j351 : V → V := map5 22095962607980572217343986538647616
private def j352 : V → V := map5 22092078029511011198069309589292096
private def j353 : V → V := map5 28574767647257099756322963069370752
private def j354 : V → V := map5 28578533383463538069998887254657408
private def j355 : V → V := map5 19488482253303198493757889091675136
private def j356 : V → V := map5 28574802969652250876073705986981920
private def j357 : V → V := map5 28577163099917078734203042035704192
private def j358 : V → V := map5 28579206825280366248641769360198688
private def j359 : V → V := map5 28558166951114186430424329915343904
private def j360 : V → V := map5 24621020739569005991529692737536
private def j361 : V → V := map5 26128620141825247435776296323072
private def j362 : V → V := map5 25986300054437769329555784384839840
private def j363 : V → V := map5 22085762020720534469546962847793216
private def j364 : V → V := map5 24686253222226421663868895795251328
private def j365 : V → V := map5 19471804725089776896589926234169344
private def j366 : V → V := map5 19493233970068303260428431666814976
private def j367 : V → V := map5 18420565934506216807358091599872
private def j368 : V → V := map5 19495199238582598535166139310376960
private def j369 : V → V := map5 22067278995672598356693915516665920
private def j370 : V → V := map5 25962237517554716188302556350617760
private def j371 : V → V := map5 21566906601711432476404104667136
private def j372 : V → V := map5 770674494448696603449701271552
private def j373 : V → V := map5 3908530918086084765004831830049344
private def j374 : V → V := map5 9100629894801321654359829841465920
private def j375 : V → V := map5 5206446629251644257122801479632896
private def j376 : V → V := map5 9094337097421606047503016234943040
private def j377 : V → V := map5 3899729357836263506285219244167744
private def j378 : V → V := map5 3901842366738604685054570842935872
private def j379 : V → V := map5 9086762335751876043373494440415808
private def j380 : V → V := map5 29103498030798132448707487361662976
private def j381 : V → V := map5 21483429926577300528122102279045120
private def j382 : V → V := map5 29184589215851236838753391171895296
private def j383 : V → V := map5 21401763099066249906368407245258752
private def j384 : V → V := map5 5405547004523292282469652590395392
private def j385 : V → V := map5 24015147263547876004617856085983232
private def j386 : V → V := map5 4390125407988094053529980085305344
private def j387 : V → V := map5 20791506255674941904169282218065920
private def j388 : V → V := map5 15707706258864889114748722433589248
private def j389 : V → V := map5 671339853214520533824159991562240
private def j390 : V → V := map5 20382024691660995792904368265920512
private def j391 : V → V := map5 20144236346730588489717508909137920
private def j392 : V → V := map5 29273325067042833932122919982465024
private def j393 : V → V := map5 29247258189177490184023838620254208
private def j394 : V → V := map5 29435622565346244442678715813560320
private def j395 : V → V := map5 28558386067067602559998049011204096
private def j396 : V → V := map5 15667218230776615343151851471798272
private def j397 : V → V := map5 21574218863904039754690505048064
private def j398 : V → V := map5 893196697659585105064443345207296
private def j399 : V → V := map5 10512917513198666283967506592464896
private def j400 : V → V := map5 10512917513198665635449159579336704
private def j401 : V → V := map5 29346645663767558696318721807351808
private def j402 : V → V := map5 11851591275580547948572169415426048
private def j403 : V → V := map5 10553635797945536477138261045182464
private def j404 : V → V := map5 10553635797945536477137641876783104
private def j405 : V → V := map5 5523596964247299713422883727900672
private def j406 : V → V := map5 5523596964247299713399773985275904
private def j407 : V → V := map5 15712773074036497194517180349644800
private def j408 : V → V := map5 10757727428637374466096015726837760
private def j409 : V → V := map5 21475824139277963596776228312317952
private def j410 : V → V := map5 5564035631705389649993660536717312
private def j411 : V → V := map5 21515851653898075004814543338733568
private def j412 : V → V := map5 5442034281312551176049638771326976
private def j413 : V → V := map5 29247845785381046499062533654151168
private def j414 : V → V := map5 15591040356141538041213627259191296
private def j415 : V → V := map5 10392490899415150395610235156201472
private def j416 : V → V := map5 500928844278965236753170671632384
private def j417 : V → V := map5 332408299001576172023673279381504
private def j418 : V → V := map5 775478541978443416936382207925460995
private def j419 : V → V := map5 610623077068555797917767411643486211
private def j420 : V → V := map5 831484648990754757675694577063924736
private def j421 : V → V := map5 831400984166969014109278961154588677
private def j422 : V → V := map5 707110066000162714704047918518638594
private def j423 : V → V := map5 748651051684210567105685012904840200
private def j424 : V → V := map5 790188078397059754509736231237266440
private def j425 : V → V := map5 873019222299728704737107688827300870
private def j426 : V → V := map5 374170132915544742194302309554901011
private def j427 : V → V := map5 706907179465034045389402394652215303
private def j428 : V → V := map5 831399561967296470605229259247267845
private def j429 : V → V := map5 873264907593780816916581146336275456
private def j430 : V → V := map5 748406637754464283630111117279595527
private def j431 : V → V := map5 124696660519896780321675430964344845
private def j432 : V → V := map5 706177748597774153759077342876276738
private def j433 : V → V := map5 706826389525631769220513042054580230
private def j434 : V → V := map5 873021366257131401236584683170430982
private def j435 : V → V := map5 665372629367943489326327981370577928
private def j436 : V → V := map5 582293468085277493464582347343007747
private def j437 : V → V := map5 706704541678973478031902007351449602
private def j438 : V → V := map5 872940466952406965693461144681945088
private def j439 : V → V := map5 706746373530414235385355978473310214
private def j440 : V → V := map5 831565459898219353707079198097637385
private def j441 : V → V := map5 789985197703876213821467040667479048
private def j442 : V → V := map5 831403145571593087099743146494403589
private def j443 : V → V := map5 790146919559872646234146254614634507
private def j444 : V → V := map5 831483737866885843563741463122646025
private def j445 : V → V := map5 914574993939488017682739952433146887
private def j446 : V → V := map5 706178620107562400998630027584346114
private def j447 : V → V := map5 872331916752012839991827830615944192
private def j448 : V → V := map5 718305346384511697820400548581378
private def j449 : V → V := map5 20145050936663880481856599948886016
private def j450 : V → V := map5 22985771896703078513605822432542720
private def j451 : V → V := map5 29273325067042833932474385746231296
private def j452 : V → V := map5 29435622565346244057620947673382912
private def j453 : V → V := map5 15748267639043001565913141587902464
private def j454 : V → V := map5 10798125474147752337068422151438336
private def j455 : V → V := map5 10757292060599808289660098905079808
private def j456 : V → V := map5 15982744391612060926276108549652480
private def j457 : V → V := map5 860073655001278845618729635570328576
private def j458 : V → V := map5 790067973551119606032672926503899136
private def j459 : V → V := map5 976866076655808386074377703048347650
private def j460 : V → V := map5 901699462943784687971288865892794400
private def j461 : V → V := map5 901699462943784687981421965054377984
private def j462 : V → V := map5 901699462943784687981415367984611360
private def j463 : V → V := map5 29103498030798118613649432079826944
private def j464 : V → V := map5 29435622565346244453937714881986560
private def j465 : V → V := map5 873135539145967540051431214793436160
private def j466 : V → V := map5 831355117250946524417602365050683404
private def j467 : V → V := map5 956096889195072716752119106882240514
private def j468 : V → V := map5 956015989891178605872006853900208128
private def j469 : V → V := map5 623791156971171935534253093497962503
private def j470 : V → V := map5 789981413282758496856906086358363144
private def j471 : V → V := map5 790180559458743493283929137775553544
private def j472 : V → V := map5 872936709882623150148337892258327552
private def j473 : V → V := map5 789861226635767966734563454711049220
private def j474 : V → V := map5 956260611794470163021538243784050688
private def j475 : V → V := map5 956216205569911028399313387917770764
private def j476 : V → V := map5 873264907593780816916897805685074944
private def j477 : V → V := map5 873021366257131412837857323679744006
private def j478 : V → V := map5 748281024172023014208206857623830531
private def j479 : V → V := map5 582293468085277507299640411217203203
private def j480 : V → V := map5 872940466952406977222676259880933376
private def j481 : V → V := map5 748483886450281971521610193253338112
private def j482 : V → V := map5 873020297334587767917046918653575174
private def j483 : V → V := map5 748285891017237193534690972908421123
private def j484 : V → V := map5 582086933883156932395479593828487171
private def j485 : V → V := map5 582292293202826894127111289688823811
private def j486 : V → V := map5 582250960899782796107040645630299142
private def j487 : V → V := map5 748277694190691688041028577397090307
private def j488 : V → V := map5 706721058353134008695131416703441926
private def j489 : V → V := map5 872330772818039434903995934401730560
private def j490 : V → V := map5 747718060842442601723340878500760576
private def j491 : V → V := map5 877989824061879383185918275979264
private def j492 : V → V := map5 984818244535754514256915325759096832
private def j493 : V → V := map5 956260611813812961915256246638839840
private def j494 : V → V := map5 956260611813812961915256246638839808
private def j495 : V → V := map5 29410269553341679865898984724858880
private def j496 : V → V := map5 852636812057314795147188118849536
private def j497 : V → V := map5 956015989891178605871993659771160576
private def j498 : V → V := map5 790107270680894685334910340293693451
private def j499 : V → V := map5 796818675930883095124428429787140
private def j500 : V → V := map5 748283533399093685927392012097559555
private def j501 : V → V := map5 748404460217343713477454281799011335
private def j502 : V → V := map5 706883317474426806318128868162181127
private def j503 : V → V := map5 789252753535233112233889575030828036
private def j504 : V → V := map5 706907179465034055765695936113838087
private def j505 : V → V := map5 793549933951525904322391257024516
private def j506 : V → V := map5 540729064792706295631815802018367491
private def j507 : V → V := map5 747691500838824176422064582745558023
private def j508 : V → V := map5 830791600754989785569720663521044485
private def j509 : V → V := map5 812071876701180291548618262026245
private def j510 : V → V := map5 914559741164242055760581532417393671
private def j511 : V → V := map5 748284709519502851888474226857910275
private def j512 : V → V := map5 914519406639888329249196041192971265
private def j513 : V → V := map5 914558513746692513001388274196055047
private def j514 : V → V := map5 748240433356121519419031680660316163
private def j515 : V → V := map5 748404460218193739444370817938525191
private def j516 : V → V := map5 706883317475258533114924284458997767
private def j517 : V → V := map5 913869142734595825219975323409554433
private def j518 : V → V := map5 918549691551524577262899260655617
private def j519 : V → V := map5 860073655001278845622107335290856448
private def j520 : V → V := map5 873055630135857116286761271126207488
private def j521 : V → V := map5 345291991139446592618861123246538752
private def j522 : V → V := map5 29273325067042833932474763703353344
private def j523 : V → V := map5 984818244535754514257231985107896320
private def j524 : V → V := map5 984818244535754514268482188083300352
private def j525 : V → V := map5 25331478871379442038311551705917729
private def j526 : V → V := map5 29435622565346230618879659599824896
private def j527 : V → V := map5 877989824061865548127862993815552
private def j528 : V → V := map5 831516022279337293665189605480145952
private def j529 : V → V := map5 470024888678393700364150228120033293
private def j530 : V → V := map5 901699462943784687981421965054378016
private def j531 : V → V := map5 28583761361426176086812750411565088
private def j532 : V → V := map5 984818244535754513872174216967718912
private def j533 : V → V := map5 901813551613755743376315579241889824
private def j534 : V → V := map5 29103497450512950039059565211090978
private def j535 : V → V := map5 818372076230320859683762246936175652
private def j536 : V → V := map5 860114124460238600985868092703778857
private def j537 : V → V := map5 610652233032361046799936868680241187
private def j538 : V → V := map5 818371165105860469241900498118059044
private def j539 : V → V := map5 610652233032361046799936868422291491
private def j540 : V → V := map5 727693023885315782518459782282610729
private def j541 : V → V := map5 610891819111751044466401680191196196
private def j542 : V → V := map5 768484712433532686791013229326772259
private def j543 : V → V := map5 984818244535754513872173976449550368
private def j544 : V → V := map5 984818244535754513872165420874696736
private def j545 : V → V := map5 21525975423271854041142139801604131
private def j546 : V → V := map5 610891819111751044466049845060242468
private def j547 : V → V := map5 818598073906303044614031780098445353
private def j548 : V → V := map5 984818244535754513860915217899292704
private def j549 : V → V := map5 568557299007538042770981311944461346
private def j550 : V → V := map5 1383171691763318130557125849142999
private def j551 : V → V := map5 417052105859218139822130422334096084
private def j552 : V → V := map5 84501953283721707039983677840481997
private def j553 : V → V := map5 126087273198151082300512988427204302
private def j554 : V → V := map5 167829339996895109798946912777714387
private def j555 : V → V := map5 167585953748541869182408035186298368
private def j556 : V → V := map5 125994734734530487228808055046650573
private def j557 : V → V := map5 167575809644972046229900207802961614
private def j558 : V → V := map5 167819201033866766508598557413016083
private def j559 : V → V := map5 416684477242986484945952178057106133
private def j560 : V → V := map5 375309906675843420264464635512505875
private def j561 : V → V := map5 125994338602180396644422491549842125
private def j562 : V → V := map5 167575809954457056050419543273262798
private def j563 : V → V := map5 84375188107760175267282270733940439
private def j564 : V → V := map5 125994734742992967939475889095031501
private def j565 : V → V := map5 375143535003084120729197003291446996
private def j566 : V → V := map5 416684487146506799203098663286592192
private def j567 : V → V := map5 415754031644584432914997798755882708
private def j568 : V → V := map5 1668357176431929539690716500580052
private def j569 : V → V := map5 956260611813812976146622513554753536
private def j570 : V → V := map5 956260611794470163032797242852476928
private def j571 : V → V := map5 777082161963103883172862457809079328
private def j572 : V → V := map5 901610842839759734478085406160191488
private def j573 : V → V := map5 901813551613755756490797694144774144
private def j574 : V → V := map5 735662592432210769136564910037148674
private def j575 : V → V := map5 984567211186259520488364715748395008
private def j576 : V → V := map5 893823742890546669576151826395365386
private def j577 : V → V := map5 893684071156378340618256510410336256
private def j578 : V → V := map5 894030370131619381204368796499945472
private def j579 : V → V := map5 893097378489525983497292665527052288
private def j580 : V → V := map5 901610842839759734478084993843331082
private def j581 : V → V := map5 872939103342105137138194821511489536
private def j582 : V → V := map5 977027068204742718858888315784169472
private def j583 : V → V := map5 21643866851799681619786496573999104
private def j584 : V → V := map5 984655947037451117581734244558962690
private def j585 : V → V := map5 984818244535754528092290040390060032
private def j586 : V → V := map5 901813551613755756058452129917216768
private def j587 : V → V := map5 872322373452907889541906723357632512
private def j588 : V → V := map5 984818244535754514268490984176322560
private def j589 : V → V := map5 852636831383585791241951966758912
private def j590 : V → V := map5 901699462943783852545676689317888010
private def j591 : V → V := map5 610851100826561872370392207823212547
private def j592 : V → V := map5 901496754168919763643799484038752256
private def j593 : V → V := map5 977027068178146350827379668080166912
private def j594 : V → V := map5 810717916391751175258979278931464201
private def j595 : V → V := map5 901610841949990331241718333576445962
private def j596 : V → V := map5 818493550218747621350734232423501833
private def j597 : V → V := map5 852283349019470495569693956013958154
private def j598 : V → V := map5 610623077068555811755077267007770627
private def j599 : V → V := map5 900880560771987779651296120585627648
private def j600 : V → V := map5 956260611813812976146631309647775744
private def j601 : V → V := map5 29435622565346244453937714881988608
private def j602 : V → V := map5 28178108216993256921267442609653760
private def j603 : V → V := map5 860073655001278845622107335290856480
private def j604 : V → V := map5 28583761361426176483129517620168736
private def j605 : V → V := map5 860114143029367119033416579660382249
private def j606 : V → V := map5 29103497450512950435376332419694626
private def j607 : V → V := map5 984486120001206402263260756655996962
private def j608 : V → V := map5 860114124460238601382184859912382505
private def j609 : V → V := map5 984567211186259506653306660466231328
private def j610 : V → V := map5 932691693038854978154933107931815041
private def j611 : V → V := map5 610652233032361047196253635630895139
private def j612 : V → V := map5 769312488777925392124623308440341546
private def j613 : V → V := map5 610851100826589012142610644411093027
private def j614 : V → V := map5 768484712433532687007186011440556067
private def j615 : V → V := map5 984655947037451103747027655040565282
private def j616 : V → V := map5 984818244535754514268482188083300384
private def j617 : V → V := map5 21482875302865348835275883838504994
private def j618 : V → V := map5 984655947037451103746676189276799010
private def j619 : V → V := map5 610622244592565004729452475655163939
private def j620 : V → V := map5 984818244535754514257231985107896352
private def j621 : V → V := map5 932017801771311877415632061372636289
private def j622 : V → V := map5 984818244535754513872174216967718944
private def j623 : V → V := map5 568013496667075897716240028346124291
private def j624 : V → V := map5 901699462943783839431194574146502698
private def j625 : V → V := map5 610851100826561858535334152541048867
private def j626 : V → V := map5 306683982553847722372477392143795858
private def j627 : V → V := map5 901496754168919750961662933363435552
private def j628 : V → V := map5 901496754168919750961662520776042528
private def j629 : V → V := map5 977028446276208158555171379267874848
private def j630 : V → V := map5 567854886179975052785535835340834819
private def j631 : V → V := map5 901610841949990318559510993250156586
private def j632 : V → V := map5 817166161814803526656391754640598024
private def j633 : V → V := map5 818493550218747608666336673524617257
private def j634 : V → V := map5 817235345215717329022770359769113608
private def j635 : V → V := map5 818371165106451945643800756343874596
private def j636 : V → V := map5 610623077068555797920019211725606947
private def j637 : V → V := map5 306426649366071057763183851646601873
private def j638 : V → V := map5 900880560771987766969159569910310944
private def j639 : V → V := map5 900880560771987766534562197279123488
private def j640 : V → V := map5 956260611813812962311573254365612064
private def j641 : V → V := map5 29435622565346230618879659599824928
private def j642 : V → V := map5 15591159233406095764271074879505024
private def j643 : V → V := map5 777120038015196030217353342380739616
private def j644 : V → V := map5 28583761361426190318187572902332448
private def j645 : V → V := map5 984818244535754528103549039458486272
private def j646 : V → V := map5 776836238055844967584017060081205283
private def j647 : V → V := map5 22985771084304374330252817554604097
private def j648 : V → V := map5 818372076230320872798244361839060004
private def j649 : V → V := map5 569149291799173843974997929308981283
private def j650 : V → V := map5 818493578691368524914480555092873257
private def j651 : V → V := map5 936583387879313473060822120747118657
private def j652 : V → V := map5 810717916418347543290513222919098409
private def j653 : V → V := map5 894030370131619381204368796499945504
private def j654 : V → V := map5 818493578691368524914480142786498601
private def j655 : V → V := map5 977027068204742718858888315784169504
private def j656 : V → V := map5 984655947037451117581734244558962722
private def j657 : V → V := map5 569286697533990660702567598624376867
private def j658 : V → V := map5 984818244535754528092290040390060064
private def j659 : V → V := map5 935912261976387828219779075012898881
private def j660 : V → V := map5 901813551613755756058452129917216800
private def j661 : V → V := map5 984818244535754514268490984176322592
private def j662 : V → V := map5 941939922091079379804149107194397708
private def j663 : V → V := map5 901699462943783852113331124821819434
private def j664 : V → V := map5 775544268044944584232478770206908419
private def j665 : V → V := map5 610891819111723891255441946939755556
private def j666 : V → V := map5 901496754168919763643799484038752288
private def j667 : V → V := map5 901496754168919763643799071451359264
private def j668 : V → V := map5 977028446276208167778543416122650656
private def j669 : V → V := map5 941688888277357300178804949436859404
private def j670 : V → V := map5 901610841949990331241647543925473322
private def j671 : V → V := map5 817195317701323682455059928562311177
private def j672 : V → V := map5 818493550218747621348473224199933993
private def j673 : V → V := map5 609629677150316958175842863016053772
private def j674 : V → V := map5 818371165106451958325937307019191332
private def j675 : V → V := map5 775478541978443428467884238179704835
private def j676 : V → V := map5 610623077068555797917767411643486243
private def j677 : V → V := map5 900880560771987779651296120585627680
private def j678 : V → V := map5 900880560771987779216698747954440224
private def j679 : V → V := map5 956260611813812976146631309647775776
private def j680 : V → V := map5 29435622565346244453937714881988640
private def j681 : V → V := map5 29435622565346230618870863506800672
private theorem z1040760_19 : Bound g1040760 19 := rel _ _ ![0,0,0,4,5,3,7,0,8,0,0,0,0,14,15,13,18,22,19,16,0,0,0,0] 19 (by decide +kernel) start19
private theorem z386429_18 : Bound g386429 18 := fun s h => Nat.le_trans (by decide : 18 ≤ 19) (rel g386429 g5104056 ![13,0,22,15,14,18,19,0,16,0,13,0,0,7,4,3,8,0,5,0,0,0,0,0] 19 (by decide +kernel) start19 s h)
private theorem z764901_18 : Bound g764901 18 := fun s h => Nat.le_trans (by decide : 18 ≤ 19) (rel g764901 g5104056 ![22,0,19,0,0,15,16,18,13,18,0,14,0,4,0,7,5,8,0,3,0,0,0,0] 19 (by decide +kernel) start19 s h)
private theorem z764901_19 : Bound g764901 19 := rel _ _ ![22,0,19,0,0,15,16,18,13,18,0,14,0,4,0,7,5,8,0,3,0,0,0,0] 19 (by decide +kernel) start19
private theorem z4553196_19 : Bound g4553196 19 := rel _ _ ![0,0,22,15,0,18,19,13,16,0,0,18,14,7,4,0,8,0,5,0,0,0,3,0] 19 (by decide +kernel) start19
private theorem z386429_19 : Bound g386429 19 := rel _ _ ![13,0,22,15,14,18,19,0,16,0,13,0,0,7,4,3,8,0,5,0,0,0,0,0] 19 (by decide +kernel) start19
private theorem z2089336_19 : Bound g2089336 19 := rel _ _ ![0,0,0,4,5,3,7,0,8,0,0,0,0,14,15,13,18,22,19,16,14,0,0,0] 19 (by decide +kernel) start19
private theorem z1991672_19 : Bound g1991672 19 := rel _ _ ![0,0,0,15,19,22,14,13,16,18,0,0,0,7,4,0,0,3,5,8,7,0,0,0] 19 (by decide +kernel) start19
private theorem z778878_19 : Bound g778878 19 := rel _ _ ![0,22,19,14,13,15,18,0,0,16,0,0,0,4,3,5,7,8,0,5,0,0,0,0] 19 (by decide +kernel) start19
private theorem z5234936_20 : Bound g5234936 20 := one g5234936 22 false 18 128 8200 (wf 5234936 22 128 (by decide +kernel)) (wv 5234936 22 false 8200 (by decide +kernel)) (wl 5234936 1040760 22 j0 z1040760_19 (by decide +kernel))
private theorem z1026552_20 : Bound g1026552 20 := one g1026552 17 false 18 64 8200 (wf 1026552 17 64 (by decide +kernel)) (wv 1026552 17 false 8200 (by decide +kernel)) (wl 1026552 1040760 17 j1 z1040760_19 (by decide +kernel))
private theorem z1040633_20 : Bound g1040633 20 := one g1040633 0 false 18 32768 8200 (wf 1040633 0 32768 (by decide +kernel)) (wv 1040633 0 false 8200 (by decide +kernel)) (wl 1040633 1040760 0 j0 z1040760_19 (by decide +kernel))
private theorem z4448764_20 : Bound g4448764 20 := one g4448764 22 false 18 128 8196 (wf 4448764 22 128 (by decide +kernel)) (wv 4448764 22 false 8196 (by decide +kernel)) (wl 4448764 1040760 22 j2 z1040760_19 (by decide +kernel))
private theorem z4122872_19 : Bound g4122872 19 := one g4122872 6 false 17 16384 8200 (wf 4122872 6 16384 (by decide +kernel)) (wv 4122872 6 false 8200 (by decide +kernel)) (wl 4122872 386429 6 j3 z386429_18 (by decide +kernel))
private theorem z6283960_19 : Bound g6283960 19 := rel _ _ ![0,0,0,4,3,8,0,7,0,5,0,0,0,19,14,18,19,15,15,13,16,0,22,0] 19 (by decide +kernel) start19
private theorem z2089788_19 : Bound g2089788 19 := rel _ _ ![0,0,7,5,3,4,0,0,8,7,0,0,0,15,13,14,19,22,16,18,15,0,0,0] 19 (by decide +kernel) start19
private theorem z4186744_19 : Bound g4186744 19 := rel _ _ ![0,0,0,7,8,4,3,0,0,5,0,0,0,15,18,19,14,13,22,16,15,13,0,0] 19 (by decide +kernel) start19
private theorem z4121464_19 : Bound g4121464 19 := rel _ _ ![0,0,0,3,8,5,7,0,4,4,0,0,0,13,18,16,0,15,14,19,15,22,0,0] 19 (by decide +kernel) start19
private theorem z2089658_19 : Bound g2089658 19 := rel _ _ ![0,7,0,4,3,7,0,8,0,5,0,0,0,15,14,18,22,16,19,13,15,0,0,0] 19 (by decide +kernel) start19
private theorem z4553212_20 : Bound g4553212 20 := one g4553212 2 false 18 8192 8200 (wf 4553212 2 8192 (by decide +kernel)) (wv 4553212 2 false 8200 (by decide +kernel)) (wl 4553212 4553196 2 j4 z4553196_19 (by decide +kernel))
private theorem z2089788_20 : Bound g2089788 20 := one g2089788 2 false 18 8192 8200 (wf 2089788 2 8192 (by decide +kernel)) (wv 2089788 2 false 8200 (by decide +kernel)) (wl 2089788 764901 2 j5 z764901_19 (by decide +kernel))
private theorem z4122872_20 : Bound g4122872 20 := one g4122872 6 false 18 16384 8200 (wf 4122872 6 16384 (by decide +kernel)) (wv 4122872 6 false 8200 (by decide +kernel)) (wl 4122872 386429 6 j3 z386429_19 (by decide +kernel))
private theorem z764909_20 : Bound g764909 20 := one g764909 3 false 18 8192 32769 (wf 764909 3 8192 (by decide +kernel)) (wv 764909 3 false 32769 (by decide +kernel)) (wl 764909 764901 3 j6 z764901_19 (by decide +kernel))
private theorem z1993212_20 : Bound g1993212 20 := one g1993212 20 false 18 32 8196 (wf 1993212 20 32 (by decide +kernel)) (wv 1993212 20 false 8196 (by decide +kernel)) (wl 1993212 4553196 20 j7 z4553196_19 (by decide +kernel))
private theorem z3123929_20 : Bound g3123929 20 := one g3123929 16 false 18 64 32769 (wf 3123929 16 64 (by decide +kernel)) (wv 3123929 16 false 32769 (by decide +kernel)) (wl 3123929 1991672 16 j8 z1991672_19 (by decide +kernel))
private theorem z2056830_20 : Bound g2056830 20 := one g2056830 18 false 18 8 65538 (wf 2056830 18 8 (by decide +kernel)) (wv 2056830 18 false 65538 (by decide +kernel)) (wl 2056830 778878 18 j9 z778878_19 (by decide +kernel))
private theorem z2089596_20 : Bound g2089596 20 := one g2089596 2 false 18 8192 8200 (wf 2089596 2 8192 (by decide +kernel)) (wv 2089596 2 false 8200 (by decide +kernel)) (wl 2089596 764901 2 j10 z764901_19 (by decide +kernel))
private theorem z3139801_20 : Bound g3139801 20 := one g3139801 0 false 18 32768 8200 (wf 3139801 0 32768 (by decide +kernel)) (wv 3139801 0 false 8200 (by decide +kernel)) (wl 3139801 4553196 0 j11 z4553196_19 (by decide +kernel))
private theorem z4977648_21 : Bound g4977648 21 := one g4977648 13 false 19 32 16400 (wf 4977648 13 32 (by decide +kernel)) (wv 4977648 13 false 16400 (by decide +kernel)) (wl 4977648 1026552 13 j12 z1026552_20 (by decide +kernel))
private theorem z1026556_21 : Bound g1026556 21 := one g1026556 2 false 19 8192 8200 (wf 1026556 2 8192 (by decide +kernel)) (wv 1026556 2 false 8200 (by decide +kernel)) (wl 1026556 1026552 2 j13 z1026552_20 (by decide +kernel))
private theorem z6283704_21 : Bound g6283704 21 := one g6283704 17 false 19 128 8200 (wf 6283704 17 128 (by decide +kernel)) (wv 6283704 17 false 8200 (by decide +kernel)) (wl 6283704 5234936 17 j14 z5234936_20 (by decide +kernel))
private theorem z4450812_21 : Bound g4450812 21 := one g4450812 11 false 19 8192 8196 (wf 4450812 11 8192 (by decide +kernel)) (wv 4450812 11 false 8196 (by decide +kernel)) (wl 4450812 4448764 11 j15 z4448764_20 (by decide +kernel))
private theorem z7334072_21 : Bound g7334072 21 := one g7334072 17 false 19 128 8200 (wf 7334072 17 128 (by decide +kernel)) (wv 7334072 17 false 8200 (by decide +kernel)) (wl 7334072 5234936 17 j16 z5234936_20 (by decide +kernel))
private theorem z2089940_22 : Bound g2089940 22 := by
  apply two g2089940 13 20 4 131076 (wf 2089940 13 4 (by decide +kernel)) (fun b => wv 2089940 13 b 131076 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 2089940 1040633 13 j17 z1040633_20 (by decide +kernel))
  · exact (wh 2089940 1040760 13 [2] 16400 j18 z1040760_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z1997804_20 : Bound g1997804 20 := one g1997804 5 false 18 8192 8196 (wf 1997804 5 8192 (by decide +kernel)) (wv 1997804 5 false 8196 (by decide +kernel)) (wl 1997804 2089788 5 j19 z2089788_19 (by decide +kernel))
private theorem z4122488_20 : Bound g4122488 20 := one g4122488 3 false 18 8192 16400 (wf 4122488 3 8192 (by decide +kernel)) (wv 4122488 3 false 16400 (by decide +kernel)) (wl 4122488 4121464 3 j20 z4121464_19 (by decide +kernel))
private theorem z4121468_20 : Bound g4121468 20 := one g4121468 2 false 18 8192 8200 (wf 4121468 2 8192 (by decide +kernel)) (wv 4121468 2 false 8200 (by decide +kernel)) (wl 4121468 4121464 2 j21 z4121464_19 (by decide +kernel))
private theorem z4122173_20 : Bound g4122173 20 := one g4122173 0 false 18 32768 8196 (wf 4122173 0 32768 (by decide +kernel)) (wv 4122173 0 false 8196 (by decide +kernel)) (wl 4122173 4121464 0 j22 z4121464_19 (by decide +kernel))
private theorem z3058677_20 : Bound g3058677 20 := one g3058677 4 false 18 32768 32769 (wf 3058677 4 32768 (by decide +kernel)) (wv 3058677 4 false 32769 (by decide +kernel)) (wl 3058677 2089788 4 j23 z2089788_19 (by decide +kernel))
private theorem z1997804_21 : Bound g1997804 21 := one g1997804 5 false 19 8192 8196 (wf 1997804 5 8192 (by decide +kernel)) (wv 1997804 5 false 8196 (by decide +kernel)) (wl 1997804 2089788 5 j19 z2089788_20 (by decide +kernel))
private theorem z719868_21 : Bound g719868 21 := one g719868 2 false 19 8192 8200 (wf 719868 2 8192 (by decide +kernel)) (wv 719868 2 false 8200 (by decide +kernel)) (wl 719868 4553212 2 j24 z4553212_20 (by decide +kernel))
private theorem z4123384_21 : Bound g4123384 21 := one g4123384 3 false 19 8192 16400 (wf 4123384 3 8192 (by decide +kernel)) (wv 4123384 3 false 16400 (by decide +kernel)) (wl 4123384 4122872 3 j25 z4122872_20 (by decide +kernel))
private theorem z1997308_21 : Bound g1997308 21 := one g1997308 5 false 19 8192 8196 (wf 1997308 5 8192 (by decide +kernel)) (wv 1997308 5 false 8196 (by decide +kernel)) (wl 1997308 1993212 5 j26 z1993212_20 (by decide +kernel))
private theorem z3058677_21 : Bound g3058677 21 := one g3058677 4 false 19 32768 32769 (wf 3058677 4 32768 (by decide +kernel)) (wv 3058677 4 false 32769 (by decide +kernel)) (wl 3058677 2089788 4 j23 z2089788_20 (by decide +kernel))
private theorem z717821_21 : Bound g717821 21 := one g717821 0 false 19 32768 8196 (wf 717821 0 32768 (by decide +kernel)) (wv 717821 0 false 8196 (by decide +kernel)) (wl 717821 764909 0 j27 z764909_20 (by decide +kernel))
private theorem z2057086_21 : Bound g2057086 21 := one g2057086 5 false 19 8192 65538 (wf 2057086 5 8192 (by decide +kernel)) (wv 2057086 5 false 65538 (by decide +kernel)) (wl 2057086 2056830 5 j28 z2056830_20 (by decide +kernel))
private theorem z4125548_21 : Bound g4125548 21 := one g4125548 15 false 19 32 8196 (wf 4125548 15 32 (by decide +kernel)) (wv 4125548 15 false 8196 (by decide +kernel)) (wl 4125548 3123929 15 j29 z3123929_20 (by decide +kernel))
private theorem z4979192_22 : Bound g4979192 22 := one g4979192 6 false 20 16384 8200 (wf 4979192 6 16384 (by decide +kernel)) (wv 4979192 6 false 8200 (by decide +kernel)) (wl 4979192 4977648 6 j30 z4977648_21 (by decide +kernel))
private theorem z5239288_22 : Bound g5239288 22 := one g5239288 22 true 20 128 8200 (wf 5239288 22 128 (by decide +kernel)) (wv 5239288 22 true 8200 (by decide +kernel)) (wh 5239288 1040760 22 [7,12] 8200 j31 z1040760_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z1027068_22 : Bound g1027068 22 := one g1027068 2 false 20 8192 8200 (wf 1027068 2 8192 (by decide +kernel)) (wv 1027068 2 false 8200 (by decide +kernel)) (wl 1027068 1026556 2 j32 z1026556_21 (by decide +kernel))
private theorem z8381168_22 : Bound g8381168 22 := one g8381168 13 false 20 32 16400 (wf 8381168 13 32 (by decide +kernel)) (wv 8381168 13 false 16400 (by decide +kernel)) (wl 8381168 6283704 13 j33 z6283704_21 (by decide +kernel))
private theorem z6251512_22 : Bound g6251512 22 := one g6251512 13 false 20 8 16392 (wf 6251512 13 8 (by decide +kernel)) (wv 6251512 13 false 16392 (by decide +kernel)) (wl 6251512 4977648 13 j34 z4977648_21 (by decide +kernel))
private theorem z3123931_22 : Bound g3123931 22 := by
  apply two g3123931 1 20 65536 32769 (wf 3123931 1 65536 (by decide +kernel)) (fun b => wv 3123931 1 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 3123931 3123929 1 j35 z3123929_20 (by decide +kernel))
  · exact (wh 3123931 1991672 1 [16] 32769 j8 z1991672_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z4187960_22 : Bound g4187960 22 := by
  apply two g4187960 17 20 512 8200 (wf 4187960 17 512 (by decide +kernel)) (fun b => wv 4187960 17 b 8200 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 4187960 2089596 17 j36 z2089596_20 (by decide +kernel))
  · exact (wh 4187960 764901 17 [9] 8200 j37 z764901_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8380664_22 : Bound g8380664 22 := one g8380664 20 false 20 32 8200 (wf 8380664 20 32 (by decide +kernel)) (wv 8380664 20 false 8200 (by decide +kernel)) (wl 8380664 7334072 20 j38 z7334072_21 (by decide +kernel))
private theorem z4188888_22 : Bound g4188888 22 := by
  apply two g4188888 20 20 512 8200 (wf 4188888 20 512 (by decide +kernel)) (fun b => wv 4188888 20 b 8200 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 4188888 3139801 20 j39 z3139801_20 (by decide +kernel))
  · exact (wh 4188888 4553196 20 [9] 8200 j11 z4553196_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z7332316_22 : Bound g7332316 22 := one g7332316 2 false 20 8192 8200 (wf 7332316 2 8192 (by decide +kernel)) (wv 7332316 2 false 8200 (by decide +kernel)) (wl 7332316 7334072 2 j40 z7334072_21 (by decide +kernel))
private theorem z6284244_23 : Bound g6284244 23 := one g6284244 22 false 21 128 8196 (wf 6284244 22 128 (by decide +kernel)) (wv 6284244 22 false 8196 (by decide +kernel)) (wl 6284244 2089940 22 j41 z2089940_22 (by decide +kernel))
private theorem z7334107_21 : Bound g7334107 21 := one g7334107 0 false 19 32768 65538 (wf 7334107 0 32768 (by decide +kernel)) (wv 7334107 0 false 65538 (by decide +kernel)) (wl 7334107 3058677 0 j42 z3058677_20 (by decide +kernel))
private theorem z1997820_22 : Bound g1997820 22 := one g1997820 2 false 20 8192 8200 (wf 1997820 2 8192 (by decide +kernel)) (wv 1997820 2 false 8200 (by decide +kernel)) (wl 1997820 1997804 2 j43 z1997804_21 (by decide +kernel))
private theorem z719869_22 : Bound g719869 22 := one g719869 0 false 20 32768 8196 (wf 719869 0 32768 (by decide +kernel)) (wv 719869 0 false 8196 (by decide +kernel)) (wl 719869 719868 0 j44 z719868_21 (by decide +kernel))
private theorem z4979704_22 : Bound g4979704 22 := one g4979704 3 true 20 8192 16400 (wf 4979704 3 8192 (by decide +kernel)) (wv 4979704 3 true 16400 (by decide +kernel)) (wh 4979704 764901 3 [13,14] 32784 j45 z764901_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z3124205_22 : Bound g3124205 22 := one g3124205 3 true 20 8192 32769 (wf 3124205 3 8192 (by decide +kernel)) (wv 3124205 3 true 32769 (by decide +kernel)) (wh 3124205 4553196 3 [13,18] 32769 j46 z4553196_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z4187001_22 : Bound g4187001 22 := one g4187001 21 true 20 1 32769 (wf 4187001 21 1 (by decide +kernel)) (wv 4187001 21 true 32769 (by decide +kernel)) (wh 4187001 764901 21 [0,6] 8200 j5 z764901_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem a4122237_22_0 : ∀ s, Pays (ev g4122237) 0 s → 22 ≤ s := arms g4122237 0 22 20 0 (wl 4122237 4122488 0 j47 z4122488_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_2 : ∀ s, Pays (ev g4122237) 2 s → 22 ≤ s := arms g4122237 2 22 20 0 (wl 4122237 4122488 2 j48 z4122488_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_3 : ∀ s, Pays (ev g4122237) 3 s → 22 ≤ s := arms g4122237 3 22 20 0 (wl 4122237 4121468 3 j49 z4121468_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_4 : ∀ s, Pays (ev g4122237) 4 s → 22 ≤ s := arms g4122237 4 22 20 0 (wl 4122237 4121468 4 j50 z4121468_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_5 : ∀ s, Pays (ev g4122237) 5 s → 22 ≤ s := arms g4122237 5 22 20 0 (wl 4122237 4122173 5 j51 z4122173_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_6 : ∀ s, Pays (ev g4122237) 6 s → 22 ≤ s := arms g4122237 6 22 20 0 (wl 4122237 4122173 6 j52 z4122173_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_9 : ∀ s, Pays (ev g4122237) 9 s → 22 ≤ s := arms g4122237 9 22 20 0 (wl 4122237 4121468 9 j53 z4121468_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_10 : ∀ s, Pays (ev g4122237) 10 s → 22 ≤ s := arms g4122237 10 22 20 0 (wl 4122237 4121468 10 j54 z4121468_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_13 : ∀ s, Pays (ev g4122237) 13 s → 22 ≤ s := arms g4122237 13 22 20 0 (wl 4122237 4121468 13 j55 z4121468_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_14 : ∀ s, Pays (ev g4122237) 14 s → 22 ≤ s := arms g4122237 14 22 20 0 (wl 4122237 4122173 14 j56 z4122173_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_15 : ∀ s, Pays (ev g4122237) 15 s → 22 ≤ s := arms g4122237 15 22 20 0 (wl 4122237 4121468 15 j57 z4121468_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_17 : ∀ s, Pays (ev g4122237) 17 s → 22 ≤ s := arms g4122237 17 22 20 0 (wl 4122237 4121468 17 j58 z4121468_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_18 : ∀ s, Pays (ev g4122237) 18 s → 22 ≤ s := arms g4122237 18 22 20 0 (wl 4122237 4122488 18 j59 z4122488_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_19 : ∀ s, Pays (ev g4122237) 19 s → 22 ≤ s := arms g4122237 19 22 20 0 (wl 4122237 4122488 19 j60 z4122488_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_20 : ∀ s, Pays (ev g4122237) 20 s → 22 ≤ s := arms g4122237 20 22 20 0 (wl 4122237 4122173 20 j61 z4122173_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_21 : ∀ s, Pays (ev g4122237) 21 s → 22 ≤ s := arms g4122237 21 22 20 0 (wl 4122237 4121468 21 j62 z4121468_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem z4122237_22 : Bound g4122237 22 := by
  apply fan g4122237 22 ⟨0,depOf _ 0 32768 (wf 4122237 0 32768 (by decide +kernel))⟩ ?_ nf4122237 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 8196 (wv 4122237 0 b 8196 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 4122237) (p := 1) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 2 b 32769 (wv 4122237 2 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 3 b 32769 (wv 4122237 3 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 32769 (wv 4122237 4 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 32769 (wv 4122237 5 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 32769 (wv 4122237 6 b 32769 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 4122237) (p := 7) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 4122237) (p := 8) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 9 b 32769 (wv 4122237 9 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 32769 (wv 4122237 10 b 32769 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 4122237) (p := 11) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 4122237) (p := 12) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 13 b 32769 (wv 4122237 13 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 32769 (wv 4122237 14 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 15 b 2097153 (wv 4122237 15 b 2097153 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 4122237) (p := 16) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 17 b 32769 (wv 4122237 17 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 32769 (wv 4122237 18 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 32769 (wv 4122237 19 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 32769 (wv 4122237 20 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 21 b 32769 (wv 4122237 21 b 32769 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 4122237) (p := 22) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 4122237) (p := 23) (by decide +kernel)) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact a4122237_22_0
    · exact False.elim ((absent (m := 4122237) (p := 1) (by decide +kernel)) mem)
    · exact a4122237_22_2
    · exact a4122237_22_3
    · exact a4122237_22_4
    · exact a4122237_22_5
    · exact a4122237_22_6
    · exact False.elim ((absent (m := 4122237) (p := 7) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 4122237) (p := 8) (by decide +kernel)) mem)
    · exact a4122237_22_9
    · exact a4122237_22_10
    · exact False.elim ((absent (m := 4122237) (p := 11) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 4122237) (p := 12) (by decide +kernel)) mem)
    · exact a4122237_22_13
    · exact a4122237_22_14
    · exact a4122237_22_15
    · exact False.elim ((absent (m := 4122237) (p := 16) (by decide +kernel)) mem)
    · exact a4122237_22_17
    · exact a4122237_22_18
    · exact a4122237_22_19
    · exact a4122237_22_20
    · exact a4122237_22_21
    · exact False.elim ((absent (m := 4122237) (p := 22) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 4122237) (p := 23) (by decide +kernel)) mem)
private theorem z1998332_22 : Bound g1998332 22 := one g1998332 2 false 20 8192 8200 (wf 1998332 2 8192 (by decide +kernel)) (wv 1998332 2 false 8200 (by decide +kernel)) (wl 1998332 1997308 2 j63 z1997308_21 (by decide +kernel))
private theorem z6285816_23 : Bound g6285816 23 := one g6285816 17 true 21 64 8200 (wf 6285816 17 64 (by decide +kernel)) (wv 6285816 17 true 8200 (by decide +kernel)) (wh 6285816 5234936 17 [6,7] 8200 j64 z5234936_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z4979704_23 : Bound g4979704 23 := one g4979704 3 false 21 8192 16400 (wf 4979704 3 8192 (by decide +kernel)) (wv 4979704 3 false 16400 (by decide +kernel)) (wl 4979704 4979192 3 j65 z4979192_22 (by decide +kernel))
private theorem a4124408_23_3 : ∀ s, Pays (ev g4124408) 3 s → 23 ≤ s := arms g4124408 3 23 21 0 (wl 4124408 4123384 3 j66 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_4 : ∀ s, Pays (ev g4124408) 4 s → 23 ≤ s := arms g4124408 4 23 21 0 (wl 4124408 4123384 4 j67 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_5 : ∀ s, Pays (ev g4124408) 5 s → 23 ≤ s := arms g4124408 5 23 21 0 (wl 4124408 4123384 5 j68 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_6 : ∀ s, Pays (ev g4124408) 6 s → 23 ≤ s := arms g4124408 6 23 21 0 (wl 4124408 4123384 6 j69 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_7 : ∀ s, Pays (ev g4124408) 7 s → 23 ≤ s := arms g4124408 7 23 21 0 (wl 4124408 4123384 7 j70 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_9 : ∀ s, Pays (ev g4124408) 9 s → 23 ≤ s := arms g4124408 9 23 21 0 (wl 4124408 4123384 9 j71 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_10 : ∀ s, Pays (ev g4124408) 10 s → 23 ≤ s := arms g4124408 10 23 21 0 (wl 4124408 4123384 10 j72 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_11 : ∀ s, Pays (ev g4124408) 11 s → 23 ≤ s := arms g4124408 11 23 21 0 (wl 4124408 4123384 11 j73 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_13 : ∀ s, Pays (ev g4124408) 13 s → 23 ≤ s := arms g4124408 13 23 21 0 (wl 4124408 4123384 13 j74 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_14 : ∀ s, Pays (ev g4124408) 14 s → 23 ≤ s := arms g4124408 14 23 21 0 (wl 4124408 4123384 14 j75 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_15 : ∀ s, Pays (ev g4124408) 15 s → 23 ≤ s := arms g4124408 15 23 21 0 (wl 4124408 4123384 15 j76 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_17 : ∀ s, Pays (ev g4124408) 17 s → 23 ≤ s := arms g4124408 17 23 21 0 (wl 4124408 4123384 17 j77 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_18 : ∀ s, Pays (ev g4124408) 18 s → 23 ≤ s := arms g4124408 18 23 21 0 (wl 4124408 4123384 18 j78 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_19 : ∀ s, Pays (ev g4124408) 19 s → 23 ≤ s := arms g4124408 19 23 21 0 (wl 4124408 4123384 19 j79 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_20 : ∀ s, Pays (ev g4124408) 20 s → 23 ≤ s := arms g4124408 20 23 21 0 (wl 4124408 4123384 20 j80 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_21 : ∀ s, Pays (ev g4124408) 21 s → 23 ≤ s := arms g4124408 21 23 21 0 (wl 4124408 4123384 21 j81 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem z4124408_23 : Bound g4124408 23 := by
  apply fan g4124408 23 ⟨3,depOf _ 3 8192 (wf 4124408 3 8192 (by decide +kernel))⟩ ?_ nf4124408 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((absent (m := 4124408) (p := 0) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 4124408) (p := 1) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 4124408) (p := 2) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 3 b 16400 (wv 4124408 3 b 16400 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 8200 (wv 4124408 4 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 8200 (wv 4124408 5 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 8200 (wv 4124408 6 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 7 b 8200 (wv 4124408 7 b 8200 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 4124408) (p := 8) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 9 b 8200 (wv 4124408 9 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 8200 (wv 4124408 10 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 11 b 8200 (wv 4124408 11 b 8200 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 4124408) (p := 12) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 13 b 16392 (wv 4124408 13 b 16392 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 8200 (wv 4124408 14 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 15 b 8200 (wv 4124408 15 b 8200 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 4124408) (p := 16) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 17 b 8200 (wv 4124408 17 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 8200 (wv 4124408 18 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 8200 (wv 4124408 19 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 8200 (wv 4124408 20 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 21 b 8200 (wv 4124408 21 b 8200 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 4124408) (p := 22) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 4124408) (p := 23) (by decide +kernel)) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((absent (m := 4124408) (p := 0) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 4124408) (p := 1) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 4124408) (p := 2) (by decide +kernel)) mem)
    · exact a4124408_23_3
    · exact a4124408_23_4
    · exact a4124408_23_5
    · exact a4124408_23_6
    · exact a4124408_23_7
    · exact False.elim ((absent (m := 4124408) (p := 8) (by decide +kernel)) mem)
    · exact a4124408_23_9
    · exact a4124408_23_10
    · exact a4124408_23_11
    · exact False.elim ((absent (m := 4124408) (p := 12) (by decide +kernel)) mem)
    · exact a4124408_23_13
    · exact a4124408_23_14
    · exact a4124408_23_15
    · exact False.elim ((absent (m := 4124408) (p := 16) (by decide +kernel)) mem)
    · exact a4124408_23_17
    · exact a4124408_23_18
    · exact a4124408_23_19
    · exact a4124408_23_20
    · exact a4124408_23_21
    · exact False.elim ((absent (m := 4124408) (p := 22) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 4124408) (p := 23) (by decide +kernel)) mem)
private theorem a1994748_23_2 : ∀ s, Pays (ev g1994748) 2 s → 23 ≤ s := arms g1994748 2 23 21 0 (wl 1994748 1997804 2 j82 z1997804_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_3 : ∀ s, Pays (ev g1994748) 3 s → 23 ≤ s := arms g1994748 3 23 21 0 (wl 1994748 1997308 3 j83 z1997308_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_4 : ∀ s, Pays (ev g1994748) 4 s → 23 ≤ s := arms g1994748 4 23 21 0 (wl 1994748 3058677 4 j84 z3058677_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_5 : ∀ s, Pays (ev g1994748) 5 s → 23 ≤ s := arms g1994748 5 23 21 0 (wl 1994748 3058677 5 j85 z3058677_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_6 : ∀ s, Pays (ev g1994748) 6 s → 23 ≤ s := arms g1994748 6 23 21 0 (wl 1994748 3058677 6 j86 z3058677_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_7 : ∀ s, Pays (ev g1994748) 7 s → 23 ≤ s := arms g1994748 7 23 21 0 (wl 1994748 1997804 7 j87 z1997804_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_8 : ∀ s, Pays (ev g1994748) 8 s → 23 ≤ s := arms g1994748 8 23 21 0 (wl 1994748 1997804 8 j88 z1997804_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_9 : ∀ s, Pays (ev g1994748) 9 s → 23 ≤ s := arms g1994748 9 23 21 0 (wl 1994748 1997308 9 j89 z1997308_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_10 : ∀ s, Pays (ev g1994748) 10 s → 23 ≤ s := arms g1994748 10 23 21 0 (wl 1994748 3058677 10 j90 z3058677_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_11 : ∀ s, Pays (ev g1994748) 11 s → 23 ≤ s := arms g1994748 11 23 21 0 (wl 1994748 1997804 11 j91 z1997804_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_13 : ∀ s, Pays (ev g1994748) 13 s → 23 ≤ s := arms g1994748 13 23 21 0 (wl 1994748 717821 13 j92 z717821_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_14 : ∀ s, Pays (ev g1994748) 14 s → 23 ≤ s := arms g1994748 14 23 21 0 (wl 1994748 719868 14 j93 z719868_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_17 : ∀ s, Pays (ev g1994748) 17 s → 23 ≤ s := arms g1994748 17 23 21 0 (wl 1994748 717821 17 j94 z717821_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_18 : ∀ s, Pays (ev g1994748) 18 s → 23 ≤ s := arms g1994748 18 23 21 0 (wl 1994748 717821 18 j95 z717821_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_19 : ∀ s, Pays (ev g1994748) 19 s → 23 ≤ s := arms g1994748 19 23 21 0 (wl 1994748 717821 19 j96 z717821_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_20 : ∀ s, Pays (ev g1994748) 20 s → 23 ≤ s := arms g1994748 20 23 21 0 (wl 1994748 719868 20 j97 z719868_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem z1994748_23 : Bound g1994748 23 := by
  apply fan g1994748 23 ⟨2,depOf _ 2 8192 (wf 1994748 2 8192 (by decide +kernel))⟩ ?_ nf1994748 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((absent (m := 1994748) (p := 0) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 1994748) (p := 1) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 2 b 8200 (wv 1994748 2 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 3 b 8196 (wv 1994748 3 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 8196 (wv 1994748 4 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 8196 (wv 1994748 5 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 8196 (wv 1994748 6 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 7 b 8196 (wv 1994748 7 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 8 b 8196 (wv 1994748 8 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 9 b 8196 (wv 1994748 9 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 8196 (wv 1994748 10 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 11 b 8196 (wv 1994748 11 b 8196 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 1994748) (p := 12) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 13 b 131076 (wv 1994748 13 b 131076 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 8196 (wv 1994748 14 b 8196 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 1994748) (p := 15) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 1994748) (p := 16) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 17 b 8196 (wv 1994748 17 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 8196 (wv 1994748 18 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 8196 (wv 1994748 19 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 8196 (wv 1994748 20 b 8196 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 1994748) (p := 21) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 1994748) (p := 22) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 1994748) (p := 23) (by decide +kernel)) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((absent (m := 1994748) (p := 0) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 1994748) (p := 1) (by decide +kernel)) mem)
    · exact a1994748_23_2
    · exact a1994748_23_3
    · exact a1994748_23_4
    · exact a1994748_23_5
    · exact a1994748_23_6
    · exact a1994748_23_7
    · exact a1994748_23_8
    · exact a1994748_23_9
    · exact a1994748_23_10
    · exact a1994748_23_11
    · exact False.elim ((absent (m := 1994748) (p := 12) (by decide +kernel)) mem)
    · exact a1994748_23_13
    · exact a1994748_23_14
    · exact False.elim ((absent (m := 1994748) (p := 15) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 1994748) (p := 16) (by decide +kernel)) mem)
    · exact a1994748_23_17
    · exact a1994748_23_18
    · exact a1994748_23_19
    · exact a1994748_23_20
    · exact False.elim ((absent (m := 1994748) (p := 21) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 1994748) (p := 22) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 1994748) (p := 23) (by decide +kernel)) mem)
private theorem z8381176_23 : Bound g8381176 23 := one g8381176 3 false 21 8192 16400 (wf 8381176 3 8192 (by decide +kernel)) (wv 8381176 3 false 16400 (by decide +kernel)) (wl 8381176 8381168 3 j98 z8381168_22 (by decide +kernel))
private theorem z7334361_23 : Bound g7334361 23 := one g7334361 0 false 21 32768 8200 (wf 7334361 0 32768 (by decide +kernel)) (wv 7334361 0 false 8200 (by decide +kernel)) (wl 7334361 1027068 0 j99 z1027068_22 (by decide +kernel))
private theorem z6251516_23 : Bound g6251516 23 := one g6251516 2 false 21 8192 8200 (wf 6251516 2 8192 (by decide +kernel)) (wv 6251516 2 false 8200 (by decide +kernel)) (wl 6251516 6251512 2 j100 z6251512_22 (by decide +kernel))
private theorem z3123935_23 : Bound g3123935 23 := one g3123935 2 false 21 8192 32769 (wf 3123935 2 8192 (by decide +kernel)) (wv 3123935 2 false 32769 (by decide +kernel)) (wl 3123935 3123931 2 j101 z3123931_22 (by decide +kernel))
private theorem z2058110_23 : Bound g2058110 23 := by
  apply two g2058110 2 21 8192 65538 (wf 2058110 2 8192 (by decide +kernel)) (fun b => wv 2058110 2 b 65538 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 2058110 2057086 2 j102 z2057086_21 (by decide +kernel))
  · exact (wh 2058110 4553196 2 [13,17] 65538 j103 z4553196_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z12574845_23 : Bound g12574845 23 := one g12574845 20 false 21 32 32769 (wf 12574845 20 32 (by decide +kernel)) (wv 12574845 20 false 32769 (by decide +kernel)) (wl 12574845 4187960 20 j104 z4187960_22 (by decide +kernel))
private theorem z8381688_23 : Bound g8381688 23 := one g8381688 10 false 21 262144 8200 (wf 8381688 10 262144 (by decide +kernel)) (wv 8381688 10 false 8200 (by decide +kernel)) (wl 8381688 8380664 10 j105 z8380664_22 (by decide +kernel))
private theorem z8382136_23 : Bound g8382136 23 := one g8382136 16 false 21 32 8200 (wf 8382136 16 32 (by decide +kernel)) (wv 8382136 16 false 8200 (by decide +kernel)) (wl 8382136 4188888 16 j106 z4188888_22 (by decide +kernel))
private theorem z7332318_23 : Bound g7332318 23 := one g7332318 1 false 21 65536 8196 (wf 7332318 1 65536 (by decide +kernel)) (wv 7332318 1 false 8196 (by decide +kernel)) (wl 7332318 7332316 1 j107 z7332316_22 (by decide +kernel))
private theorem z4125549_23 : Bound g4125549 23 := by
  apply two g4125549 0 21 32768 8196 (wf 4125549 0 32768 (by decide +kernel)) (fun b => wv 4125549 0 b 8196 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 4125549 4125548 0 j108 z4125548_21 (by decide +kernel))
  · exact (wh 4125549 1991672 0 [15,21] 8196 j109 z1991672_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6286320_24 : Bound g6286320 24 := by
  apply two g6286320 13 22 32 16400 (wf 6286320 13 32 (by decide +kernel)) (fun b => wv 6286320 13 b 16400 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 6286320 5239288 13 j110 z5239288_22 (by decide +kernel))
  · exact (wh 6286320 5234936 13 [5,11] 16400 j111 z5234936_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8381912_24 : Bound g8381912 24 := one g8381912 21 false 22 64 8200 (wf 8381912 21 64 (by decide +kernel)) (wv 8381912 21 false 8200 (by decide +kernel)) (wl 8381912 6284244 21 j112 z6284244_23 (by decide +kernel))
private theorem z8382200_22 : Bound g8382200 22 := one g8382200 13 true 20 8 16392 (wf 8382200 13 8 (by decide +kernel)) (wv 8382200 13 true 16392 (by decide +kernel)) (wh 8382200 6283960 13 [3,5] 16400 j113 z6283960_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6284222_22 : Bound g6284222 22 := one g6284222 22 true 20 2 65538 (wf 6284222 22 2 (by decide +kernel)) (wv 6284222 22 true 65538 (by decide +kernel)) (wh 6284222 2089788 22 [1,7] 8196 j114 z2089788_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z7334111_22 : Bound g7334111 22 := one g7334111 0 false 20 32768 65538 (wf 7334111 0 32768 (by decide +kernel)) (wv 7334111 0 false 65538 (by decide +kernel)) (wl 7334111 7334107 0 j115 z7334107_21 (by decide +kernel))
private theorem z4187898_22 : Bound g4187898 22 := one g4187898 13 true 20 8 65538 (wf 4187898 13 8 (by decide +kernel)) (wv 4187898 13 true 65538 (by decide +kernel)) (wh 4187898 2089658 13 [3,5] 65538 j116 z2089658_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6257148_22 : Bound g6257148 22 := one g6257148 5 true 20 8192 8196 (wf 6257148 5 8192 (by decide +kernel)) (wv 6257148 5 true 8196 (by decide +kernel)) (wh 6257148 764901 5 [13,16,20] 131076 j117 z764901_18 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6257148_23 : Bound g6257148 23 := one g6257148 5 true 21 8192 8196 (wf 6257148 5 8192 (by decide +kernel)) (wv 6257148 5 true 8196 (by decide +kernel)) (wh 6257148 764901 5 [13,16,20] 131076 j117 z764901_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z1998844_23 : Bound g1998844 23 := one g1998844 2 false 21 8192 8200 (wf 1998844 2 8192 (by decide +kernel)) (wv 1998844 2 false 8200 (by decide +kernel)) (wl 1998844 1997820 2 j118 z1997820_22 (by decide +kernel))
private theorem z4455407_23 : Bound g4455407 23 := one g4455407 14 true 21 8 32769 (wf 4455407 14 8 (by decide +kernel)) (wv 4455407 14 true 32769 (by decide +kernel)) (wh 4455407 386429 14 [3,6,12] 32769 j119 z386429_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z2090877_23 : Bound g2090877 23 := one g2090877 3 true 21 8192 32769 (wf 2090877 3 8192 (by decide +kernel)) (wv 2090877 3 true 32769 (by decide +kernel)) (wh 2090877 386429 3 [13,14,18] 32769 j120 z386429_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z4189944_23 : Bound g4189944 23 := one g4189944 13 true 21 8 16392 (wf 4189944 13 8 (by decide +kernel)) (wv 4189944 13 true 16392 (by decide +kernel)) (wh 4189944 4553196 13 [3,5,11] 16400 j121 z4553196_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z4122493_23 : Bound g4122493 23 := one g4122493 8 false 21 262144 32769 (wf 4122493 8 262144 (by decide +kernel)) (wv 4122493 8 false 32769 (by decide +kernel)) (wl 4122493 4122237 8 j122 z4122237_22 (by decide +kernel))
private theorem z8385520_24 : Bound g8385520 24 := one g8385520 13 false 22 32 16400 (wf 8385520 13 32 (by decide +kernel)) (wv 8385520 13 false 16400 (by decide +kernel)) (wl 8385520 6285816 13 j123 z6285816_23 (by decide +kernel))
private theorem z2092028_24 : Bound g2092028 24 := one g2092028 13 true 22 4 131076 (wf 2092028 13 4 (by decide +kernel)) (wv 2092028 13 true 131076 (by decide +kernel)) (wh 2092028 1040760 13 [2,3,5,11] 16400 j18 z1040760_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z3124221_24 : Bound g3124221 24 := by
  apply two g3124221 2 22 8192 32769 (wf 3124221 2 8192 (by decide +kernel)) (fun b => wv 3124221 2 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 3124221 3124205 2 j124 z3124205_22 (by decide +kernel))
  · exact (wh 3124221 764909 2 [13,17] 32769 j125 z764909_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8382200_24 : Bound g8382200 24 := one g8382200 3 false 22 8192 16400 (wf 8382200 3 8192 (by decide +kernel)) (wv 8382200 3 false 16400 (by decide +kernel)) (wl 8382200 8381176 3 j126 z8381176_23 (by decide +kernel))
private theorem z7334365_24 : Bound g7334365 24 := one g7334365 0 false 22 32768 8196 (wf 7334365 0 32768 (by decide +kernel)) (wv 7334365 0 false 8196 (by decide +kernel)) (wl 7334365 7334361 0 j127 z7334361_23 (by decide +kernel))
private theorem z3124989_24 : Bound g3124989 24 := one g3124989 16 false 22 32 32769 (wf 3124989 16 32 (by decide +kernel)) (wv 3124989 16 false 32769 (by decide +kernel)) (wl 3124989 1994748 16 j128 z1994748_23 (by decide +kernel))
private theorem z6252540_24 : Bound g6252540 24 := one g6252540 2 false 22 8192 8200 (wf 6252540 2 8192 (by decide +kernel)) (wv 6252540 2 false 8200 (by decide +kernel)) (wl 6252540 6251516 2 j129 z6251516_23 (by decide +kernel))
private theorem z3124927_24 : Bound g3124927 24 := one g3124927 0 false 22 32768 65538 (wf 3124927 0 32768 (by decide +kernel)) (wv 3124927 0 false 65538 (by decide +kernel)) (wl 3124927 3123935 0 j130 z3123935_23 (by decide +kernel))
private theorem z12575597_24 : Bound g12575597 24 := by
  apply two g12575597 14 22 8 32769 (wf 12575597 14 8 (by decide +kernel)) (fun b => wv 12575597 14 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 12575597 4187001 14 j131 z4187001_22 (by decide +kernel))
  · exact (wh 12575597 764909 14 [3,6] 32769 j132 z764909_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z12575357_24 : Bound g12575357 24 := one g12575357 0 false 22 32768 8196 (wf 12575357 0 32768 (by decide +kernel)) (wv 12575357 0 false 8196 (by decide +kernel)) (wl 12575357 12574845 0 j133 z12574845_23 (by decide +kernel))
private theorem z7338737_24 : Bound g7338737 24 := one g7338737 5 true 22 8192 32769 (wf 7338737 5 8192 (by decide +kernel)) (wv 7338737 5 true 32769 (by decide +kernel)) (wh 7338737 4448764 5 [13,15,16] 2097153 j134 z4448764_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8381178_24 : Bound g8381178 24 := one g8381178 1 false 22 65536 8200 (wf 8381178 1 65536 (by decide +kernel)) (wv 8381178 1 false 8200 (by decide +kernel)) (wl 8381178 8381176 1 j135 z8381176_23 (by decide +kernel))
private theorem z8381690_24 : Bound g8381690 24 := one g8381690 1 false 22 65536 8200 (wf 8381690 1 65536 (by decide +kernel)) (wv 8381690 1 false 8200 (by decide +kernel)) (wl 8381690 8381688 1 j136 z8381688_23 (by decide +kernel))
private theorem z8382138_24 : Bound g8382138 24 := one g8382138 1 false 22 65536 8200 (wf 8382138 1 65536 (by decide +kernel)) (wv 8382138 1 false 8200 (by decide +kernel)) (wl 8382138 8382136 1 j137 z8382136_23 (by decide +kernel))
private theorem z7332319_24 : Bound g7332319 24 := one g7332319 0 false 22 32768 65538 (wf 7332319 0 32768 (by decide +kernel)) (wv 7332319 0 false 65538 (by decide +kernel)) (wl 7332319 7332318 0 j138 z7332318_23 (by decide +kernel))
private theorem z4125565_24 : Bound g4125565 24 := one g4125565 4 false 22 16384 32769 (wf 4125565 4 16384 (by decide +kernel)) (wv 4125565 4 false 32769 (by decide +kernel)) (wl 4125565 4125549 4 j108 z4125549_23 (by decide +kernel))
private theorem z4189882_24 : Bound g4189882 24 := one g4189882 1 false 22 65536 8200 (wf 4189882 1 65536 (by decide +kernel)) (wv 4189882 1 false 8200 (by decide +kernel)) (wl 4189882 2058110 1 j139 z2058110_23 (by decide +kernel))
private theorem a1998844_24_2 : ∀ s, Pays (ev g1998844) 2 s → 24 ≤ s := arms g1998844 2 24 22 0 (wl 1998844 1997820 2 j118 z1997820_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_3 : ∀ s, Pays (ev g1998844) 3 s → 24 ≤ s := arms g1998844 3 24 22 0 (wl 1998844 1998332 3 j140 z1998332_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_4 : ∀ s, Pays (ev g1998844) 4 s → 24 ≤ s := arms g1998844 4 24 22 0 (wl 1998844 1997820 4 j141 z1997820_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_5 : ∀ s, Pays (ev g1998844) 5 s → 24 ≤ s := arms g1998844 5 24 22 0 (wl 1998844 1997820 5 j142 z1997820_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_6 : ∀ s, Pays (ev g1998844) 6 s → 24 ≤ s := arms g1998844 6 24 22 0 (wl 1998844 1997820 6 j143 z1997820_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_7 : ∀ s, Pays (ev g1998844) 7 s → 24 ≤ s := arms g1998844 7 24 22 0 (wl 1998844 1997820 7 j144 z1997820_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_8 : ∀ s, Pays (ev g1998844) 8 s → 24 ≤ s := arms g1998844 8 24 22 0 (wl 1998844 1997820 8 j145 z1997820_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_9 : ∀ s, Pays (ev g1998844) 9 s → 24 ≤ s := arms g1998844 9 24 22 0 (wl 1998844 1998332 9 j146 z1998332_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_10 : ∀ s, Pays (ev g1998844) 10 s → 24 ≤ s := arms g1998844 10 24 22 0 (wl 1998844 1997820 10 j147 z1997820_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_11 : ∀ s, Pays (ev g1998844) 11 s → 24 ≤ s := arms g1998844 11 24 22 0 (wl 1998844 1997820 11 j148 z1997820_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_12 : ∀ s, Pays (ev g1998844) 12 s → 24 ≤ s := arms g1998844 12 24 22 0 (wl 1998844 1997820 12 j149 z1997820_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_13 : ∀ s, Pays (ev g1998844) 13 s → 24 ≤ s := arms g1998844 13 24 22 0 (wl 1998844 719869 13 j150 z719869_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_14 : ∀ s, Pays (ev g1998844) 14 s → 24 ≤ s := arms g1998844 14 24 22 0 (wl 1998844 719869 14 j151 z719869_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_17 : ∀ s, Pays (ev g1998844) 17 s → 24 ≤ s := arms g1998844 17 24 22 0 (wl 1998844 719869 17 j152 z719869_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_18 : ∀ s, Pays (ev g1998844) 18 s → 24 ≤ s := arms g1998844 18 24 22 0 (wl 1998844 719869 18 j153 z719869_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_19 : ∀ s, Pays (ev g1998844) 19 s → 24 ≤ s := arms g1998844 19 24 22 0 (wl 1998844 719869 19 j154 z719869_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_20 : ∀ s, Pays (ev g1998844) 20 s → 24 ≤ s := arms g1998844 20 24 22 0 (wl 1998844 719869 20 j155 z719869_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem z1998844_24 : Bound g1998844 24 := by
  apply fan g1998844 24 ⟨2,depOf _ 2 8192 (wf 1998844 2 8192 (by decide +kernel))⟩ ?_ nf1998844 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((absent (m := 1998844) (p := 0) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 1998844) (p := 1) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 2 b 8200 (wv 1998844 2 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 3 b 8196 (wv 1998844 3 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 8196 (wv 1998844 4 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 8196 (wv 1998844 5 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 8196 (wv 1998844 6 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 7 b 8196 (wv 1998844 7 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 8 b 8196 (wv 1998844 8 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 9 b 8196 (wv 1998844 9 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 8196 (wv 1998844 10 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 11 b 8196 (wv 1998844 11 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 12 b 8196 (wv 1998844 12 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 13 b 131076 (wv 1998844 13 b 131076 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 8196 (wv 1998844 14 b 8196 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 1998844) (p := 15) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 1998844) (p := 16) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 17 b 8196 (wv 1998844 17 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 8196 (wv 1998844 18 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 8196 (wv 1998844 19 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 8196 (wv 1998844 20 b 8196 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 1998844) (p := 21) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 1998844) (p := 22) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 1998844) (p := 23) (by decide +kernel)) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((absent (m := 1998844) (p := 0) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 1998844) (p := 1) (by decide +kernel)) mem)
    · exact a1998844_24_2
    · exact a1998844_24_3
    · exact a1998844_24_4
    · exact a1998844_24_5
    · exact a1998844_24_6
    · exact a1998844_24_7
    · exact a1998844_24_8
    · exact a1998844_24_9
    · exact a1998844_24_10
    · exact a1998844_24_11
    · exact a1998844_24_12
    · exact a1998844_24_13
    · exact a1998844_24_14
    · exact False.elim ((absent (m := 1998844) (p := 15) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 1998844) (p := 16) (by decide +kernel)) mem)
    · exact a1998844_24_17
    · exact a1998844_24_18
    · exact a1998844_24_19
    · exact a1998844_24_20
    · exact False.elim ((absent (m := 1998844) (p := 21) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 1998844) (p := 22) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 1998844) (p := 23) (by decide +kernel)) mem)
private theorem z8385016_25 : Bound g8385016 25 := one g8385016 21 false 23 64 8200 (wf 8385016 21 64 (by decide +kernel)) (wv 8385016 21 false 8200 (by decide +kernel)) (wl 8385016 6286320 21 j156 z6286320_24 (by decide +kernel))
private theorem z12577260_25 : Bound g12577260 25 := one g12577260 20 false 23 32 8196 (wf 12577260 20 32 (by decide +kernel)) (wv 12577260 20 false 8196 (by decide +kernel)) (wl 12577260 6286320 20 j157 z6286320_24 (by decide +kernel))
private theorem z16769273_25 : Bound g16769273 25 := one g16769273 20 false 23 32 32769 (wf 16769273 20 32 (by decide +kernel)) (wv 16769273 20 false 32769 (by decide +kernel)) (wl 16769273 8381912 20 j158 z8381912_24 (by decide +kernel))
private theorem z4587007_23 : Bound g4587007 23 := one g4587007 14 true 21 8 32769 (wf 4587007 14 8 (by decide +kernel)) (wv 4587007 14 true 32769 (by decide +kernel)) (wh 4587007 386429 14 [3,4,6,12] 32769 j159 z386429_18 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z12575613_23 : Bound g12575613 23 := one g12575613 13 true 21 4 32769 (wf 12575613 13 4 (by decide +kernel)) (wv 12575613 13 true 32769 (by decide +kernel)) (wh 12575613 4186744 13 [2,3,5] 32769 j160 z4186744_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z4587007_24 : Bound g4587007 24 := one g4587007 14 true 22 8 32769 (wf 4587007 14 8 (by decide +kernel)) (wv 4587007 14 true 32769 (by decide +kernel)) (wh 4587007 386429 14 [3,4,6,12] 32769 j159 z386429_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6286332_24 : Bound g6286332 24 := one g6286332 13 true 22 4 131076 (wf 6286332 13 4 (by decide +kernel)) (wv 6286332 13 true 131076 (by decide +kernel)) (wh 6286332 2089336 13 [2,3,5,11] 16400 j161 z2089336_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6257660_24 : Bound g6257660 24 := by
  apply two g6257660 3 22 8192 8196 (wf 6257660 3 8192 (by decide +kernel)) (fun b => wv 6257660 3 b 8196 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 6257660 6257148 3 j162 z6257148_22 (by decide +kernel))
  · exact (wh 6257660 6283960 3 [13,14,18] 131076 j163 z6283960_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6257660_25 : Bound g6257660 25 := by
  apply two g6257660 3 23 8192 8196 (wf 6257660 3 8192 (by decide +kernel)) (fun b => wv 6257660 3 b 8196 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 6257660 6257148 3 j162 z6257148_23 (by decide +kernel))
  · exact (wh 6257660 4553212 3 [13,14,18] 131076 j164 z4553212_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z4979695_25 : Bound g4979695 25 := by
  apply two g4979695 14 23 8 32769 (wf 4979695 14 8 (by decide +kernel)) (fun b => wv 4979695 14 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 4979695 4455407 14 j165 z4455407_23 (by decide +kernel))
  · exact (wh 4979695 4122872 14 [3,6,12] 32769 j166 z4122872_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z5241342_25 : Bound g5241342 25 := one g5241342 2 false 23 8192 65538 (wf 5241342 2 8192 (by decide +kernel)) (wv 5241342 2 false 65538 (by decide +kernel)) (wl 5241342 2092028 2 j167 z2092028_24 (by decide +kernel))
private theorem z3125245_25 : Bound g3125245 25 := one g3125245 0 false 23 32768 8196 (wf 3125245 0 32768 (by decide +kernel)) (wv 3125245 0 false 8196 (by decide +kernel)) (wl 3125245 3124221 0 j168 z3124221_24 (by decide +kernel))
private theorem z4188029_25 : Bound g4188029 25 := by
  apply two g4188029 13 23 4 32769 (wf 4188029 13 4 (by decide +kernel)) (fun b => wv 4188029 13 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 4188029 2090877 13 j169 z2090877_23 (by decide +kernel))
  · exact (wh 4188029 2089788 13 [2,3,5] 32769 j170 z2089788_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6254588_25 : Bound g6254588 25 := by
  apply two g6254588 2 23 8192 8200 (wf 6254588 2 8192 (by decide +kernel)) (fun b => wv 6254588 2 b 8200 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 6254588 6257148 2 j171 z6257148_23 (by decide +kernel))
  · exact (wh 6254588 1997308 2 [13,17] 16392 j172 z1997308_21 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6252542_25 : Bound g6252542 25 := one g6252542 1 false 23 65536 8196 (wf 6252542 1 65536 (by decide +kernel)) (wv 6252542 1 false 8196 (by decide +kernel)) (wl 6252542 6252540 1 j173 z6252540_24 (by decide +kernel))
private theorem z12575613_25 : Bound g12575613 25 := one g12575613 2 false 23 8192 32769 (wf 12575613 2 8192 (by decide +kernel)) (wv 12575613 2 false 32769 (by decide +kernel)) (wl 12575613 12575597 2 j174 z12575597_24 (by decide +kernel))
private theorem z12576381_25 : Bound g12576381 25 := one g12576381 0 false 23 32768 8196 (wf 12576381 0 32768 (by decide +kernel)) (wv 12576381 0 false 8196 (by decide +kernel)) (wl 12576381 12575357 0 j175 z12575357_24 (by decide +kernel))
private theorem a12511101_25_0 : ∀ s, Pays (ev g12511101) 0 s → 25 ≤ s := arms g12511101 0 25 23 0 (wl 12511101 4122493 0 j176 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_2 : ∀ s, Pays (ev g12511101) 2 s → 25 ≤ s := arms g12511101 2 25 23 0 (wl 12511101 4122493 2 j177 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_3 : ∀ s, Pays (ev g12511101) 3 s → 25 ≤ s := arms g12511101 3 25 23 0 (wl 12511101 4122493 3 j178 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_4 : ∀ s, Pays (ev g12511101) 4 s → 25 ≤ s := arms g12511101 4 25 23 0 (wl 12511101 4122493 4 j179 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_5 : ∀ s, Pays (ev g12511101) 5 s → 25 ≤ s := arms g12511101 5 25 23 0 (wl 12511101 4122493 5 j180 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_6 : ∀ s, Pays (ev g12511101) 6 s → 25 ≤ s := arms g12511101 6 25 23 0 (wl 12511101 4122493 6 j181 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_8 : ∀ s, Pays (ev g12511101) 8 s → 25 ≤ s := arms g12511101 8 25 23 0 (wl 12511101 4122493 8 j182 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_9 : ∀ s, Pays (ev g12511101) 9 s → 25 ≤ s := arms g12511101 9 25 23 0 (wl 12511101 4122493 9 j183 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_10 : ∀ s, Pays (ev g12511101) 10 s → 25 ≤ s := arms g12511101 10 25 23 0 (wl 12511101 4122493 10 j184 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_13 : ∀ s, Pays (ev g12511101) 13 s → 25 ≤ s := arms g12511101 13 25 23 0 (wl 12511101 4122493 13 j185 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_14 : ∀ s, Pays (ev g12511101) 14 s → 25 ≤ s := arms g12511101 14 25 23 0 (wl 12511101 4122493 14 j186 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_15 : ∀ s, Pays (ev g12511101) 15 s → 25 ≤ s := arms g12511101 15 25 23 0 (wl 12511101 4122493 15 j187 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_17 : ∀ s, Pays (ev g12511101) 17 s → 25 ≤ s := arms g12511101 17 25 23 0 (wl 12511101 4122493 17 j188 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_18 : ∀ s, Pays (ev g12511101) 18 s → 25 ≤ s := arms g12511101 18 25 23 0 (wl 12511101 4122493 18 j189 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_19 : ∀ s, Pays (ev g12511101) 19 s → 25 ≤ s := arms g12511101 19 25 23 0 (wl 12511101 4122493 19 j190 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_20 : ∀ s, Pays (ev g12511101) 20 s → 25 ≤ s := arms g12511101 20 25 23 0 (wl 12511101 4122493 20 j191 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_21 : ∀ s, Pays (ev g12511101) 21 s → 25 ≤ s := arms g12511101 21 25 23 0 (wl 12511101 4122493 21 j192 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_23 : ∀ s, Pays (ev g12511101) 23 s → 25 ≤ s := arms g12511101 23 25 23 0 (wl 12511101 4122493 23 j193 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem z12511101_25 : Bound g12511101 25 := by
  apply fan g12511101 25 ⟨0,depOf _ 0 32768 (wf 12511101 0 32768 (by decide +kernel))⟩ ?_ nf12511101 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 8196 (wv 12511101 0 b 8196 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12511101) (p := 1) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 2 b 32769 (wv 12511101 2 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 3 b 32769 (wv 12511101 3 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 32769 (wv 12511101 4 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 32769 (wv 12511101 5 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 32769 (wv 12511101 6 b 32769 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12511101) (p := 7) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 8 b 32769 (wv 12511101 8 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 9 b 32769 (wv 12511101 9 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 32769 (wv 12511101 10 b 32769 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12511101) (p := 11) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 12511101) (p := 12) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 13 b 32769 (wv 12511101 13 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 32769 (wv 12511101 14 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 15 b 2097153 (wv 12511101 15 b 2097153 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12511101) (p := 16) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 17 b 32769 (wv 12511101 17 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 32769 (wv 12511101 18 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 32769 (wv 12511101 19 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 32769 (wv 12511101 20 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 21 b 32769 (wv 12511101 21 b 32769 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12511101) (p := 22) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 23 b 32769 (wv 12511101 23 b 32769 (by cases b <;> decide +kernel))
  · intro p mem
    fin_cases p
    · exact a12511101_25_0
    · exact False.elim ((absent (m := 12511101) (p := 1) (by decide +kernel)) mem)
    · exact a12511101_25_2
    · exact a12511101_25_3
    · exact a12511101_25_4
    · exact a12511101_25_5
    · exact a12511101_25_6
    · exact False.elim ((absent (m := 12511101) (p := 7) (by decide +kernel)) mem)
    · exact a12511101_25_8
    · exact a12511101_25_9
    · exact a12511101_25_10
    · exact False.elim ((absent (m := 12511101) (p := 11) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 12511101) (p := 12) (by decide +kernel)) mem)
    · exact a12511101_25_13
    · exact a12511101_25_14
    · exact a12511101_25_15
    · exact False.elim ((absent (m := 12511101) (p := 16) (by decide +kernel)) mem)
    · exact a12511101_25_17
    · exact a12511101_25_18
    · exact a12511101_25_19
    · exact a12511101_25_20
    · exact a12511101_25_21
    · exact False.elim ((absent (m := 12511101) (p := 22) (by decide +kernel)) mem)
    · exact a12511101_25_23
private theorem z7334367_25 : Bound g7334367 25 := one g7334367 0 false 23 32768 65538 (wf 7334367 0 32768 (by decide +kernel)) (wv 7334367 0 false 65538 (by decide +kernel)) (wl 7334367 7334365 0 j194 z7334365_24 (by decide +kernel))
private theorem z12512221_25 : Bound g12512221 25 := by
  apply two g12512221 2 23 8192 32769 (wf 12512221 2 8192 (by decide +kernel)) (fun b => wv 12512221 2 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 12512221 2090877 2 j195 z2090877_23 (by decide +kernel))
  · exact (wh 12512221 1993212 2 [13,17,23] 32769 j196 z1993212_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8387064_26 : Bound g8387064 26 := by
  apply two g8387064 6 24 16384 8200 (wf 8387064 6 16384 (by decide +kernel)) (fun b => wv 8387064 6 b 8200 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 8387064 8385520 6 j197 z8385520_24 (by decide +kernel))
  · exact (wh 8387064 1026552 6 [14,16,17,21] 8200 j198 z1026552_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8385528_26 : Bound g8385528 26 := one g8385528 8 false 24 65536 8200 (wf 8385528 8 65536 (by decide +kernel)) (wv 8385528 8 false 8200 (by decide +kernel)) (wl 8385528 8385016 8 j199 z8385016_25 (by decide +kernel))
private theorem z16771564_26 : Bound g16771564 26 := one g16771564 19 false 24 256 8196 (wf 16771564 19 256 (by decide +kernel)) (wv 16771564 19 false 8196 (by decide +kernel)) (wl 16771564 8385016 19 j200 z8385016_25 (by decide +kernel))
private theorem z12581349_26 : Bound g12581349 26 := one g12581349 7 false 24 32768 32769 (wf 12581349 7 32768 (by decide +kernel)) (wv 12581349 7 false 32769 (by decide +kernel)) (wl 12581349 12577260 7 j201 z12577260_25 (by decide +kernel))
private theorem a8384248_26_3 : ∀ s, Pays (ev g8384248) 3 s → 26 ≤ s := arms g8384248 3 26 24 0 (wl 8384248 3124221 3 j202 z3124221_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_4 : ∀ s, Pays (ev g8384248) 4 s → 26 ≤ s := arms g8384248 4 26 24 0 (wl 8384248 3124221 4 j203 z3124221_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_5 : ∀ s, Pays (ev g8384248) 5 s → 26 ≤ s := arms g8384248 5 26 24 0 (wl 8384248 8382200 5 j204 z8382200_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_6 : ∀ s, Pays (ev g8384248) 6 s → 26 ≤ s := arms g8384248 6 26 24 0 (wl 8384248 8382200 6 j205 z8382200_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_7 : ∀ s, Pays (ev g8384248) 7 s → 26 ≤ s := arms g8384248 7 26 24 0 (wl 8384248 8382200 7 j206 z8382200_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_9 : ∀ s, Pays (ev g8384248) 9 s → 26 ≤ s := arms g8384248 9 26 24 0 (wl 8384248 3124221 9 j207 z3124221_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_10 : ∀ s, Pays (ev g8384248) 10 s → 26 ≤ s := arms g8384248 10 26 24 0 (wl 8384248 3124221 10 j208 z3124221_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_11 : ∀ s, Pays (ev g8384248) 11 s → 26 ≤ s := arms g8384248 11 26 24 0 (wl 8384248 8382200 11 j209 z8382200_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_13 : ∀ s, Pays (ev g8384248) 13 s → 26 ≤ s := arms g8384248 13 26 23 22 (wl 8384248 6257148 13 j210 z6257148_23 (by decide +kernel)) (wh 8384248 6283960 13 [3,5,11] 16400 j113 z6283960_19 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384248_26_14 : ∀ s, Pays (ev g8384248) 14 s → 26 ≤ s := arms g8384248 14 26 24 0 (wl 8384248 7334365 14 j211 z7334365_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_15 : ∀ s, Pays (ev g8384248) 15 s → 26 ≤ s := arms g8384248 15 26 23 22 (wl 8384248 6257148 15 j212 z6257148_23 (by decide +kernel)) (wh 8384248 6283960 15 [4,5,7] 8200 j213 z6283960_19 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384248_26_16 : ∀ s, Pays (ev g8384248) 16 s → 26 ≤ s := arms g8384248 16 26 23 22 (wl 8384248 4189944 16 j214 z4189944_23 (by decide +kernel)) (wh 8384248 1997804 16 [5,6] 8200 j215 z1997804_20 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384248_26_17 : ∀ s, Pays (ev g8384248) 17 s → 26 ≤ s := arms g8384248 17 26 23 22 (wl 8384248 6257148 17 j216 z6257148_23 (by decide +kernel)) (wh 8384248 6283960 17 [6,7,9] 8200 j217 z6283960_19 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384248_26_18 : ∀ s, Pays (ev g8384248) 18 s → 26 ≤ s := arms g8384248 18 26 24 0 (wl 8384248 7334365 18 j218 z7334365_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_19 : ∀ s, Pays (ev g8384248) 19 s → 26 ≤ s := arms g8384248 19 26 24 0 (wl 8384248 7334365 19 j219 z7334365_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_20 : ∀ s, Pays (ev g8384248) 20 s → 26 ≤ s := arms g8384248 20 26 24 0 (wl 8384248 7334365 20 j220 z7334365_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_21 : ∀ s, Pays (ev g8384248) 21 s → 26 ≤ s := arms g8384248 21 26 23 22 (wl 8384248 6257148 21 j221 z6257148_23 (by decide +kernel)) (wh 8384248 6283960 21 [6,10,11] 8200 j222 z6283960_19 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384248_26_22 : ∀ s, Pays (ev g8384248) 22 s → 26 ≤ s := arms g8384248 22 26 23 22 (wl 8384248 4189944 22 j223 z4189944_23 (by decide +kernel)) (wh 8384248 1997804 22 [7,11] 8200 j224 z1997804_20 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z8384248_26 : Bound g8384248 26 := by
  apply fan g8384248 26 ⟨3,depOf _ 3 8192 (wf 8384248 3 8192 (by decide +kernel))⟩ ?_ nf8384248 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((absent (m := 8384248) (p := 0) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 8384248) (p := 1) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 8384248) (p := 2) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 3 b 16400 (wv 8384248 3 b 16400 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 8200 (wv 8384248 4 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 8200 (wv 8384248 5 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 8200 (wv 8384248 6 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 7 b 8200 (wv 8384248 7 b 8200 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 8384248) (p := 8) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 9 b 8200 (wv 8384248 9 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 8200 (wv 8384248 10 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 11 b 8200 (wv 8384248 11 b 8200 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 8384248) (p := 12) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 13 b 16392 (wv 8384248 13 b 16392 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 8200 (wv 8384248 14 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 15 b 8200 (wv 8384248 15 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 16 b 8200 (wv 8384248 16 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 17 b 8200 (wv 8384248 17 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 8200 (wv 8384248 18 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 8200 (wv 8384248 19 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 8200 (wv 8384248 20 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 21 b 8200 (wv 8384248 21 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 22 b 8200 (wv 8384248 22 b 8200 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 8384248) (p := 23) (by decide +kernel)) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((absent (m := 8384248) (p := 0) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 8384248) (p := 1) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 8384248) (p := 2) (by decide +kernel)) mem)
    · exact a8384248_26_3
    · exact a8384248_26_4
    · exact a8384248_26_5
    · exact a8384248_26_6
    · exact a8384248_26_7
    · exact False.elim ((absent (m := 8384248) (p := 8) (by decide +kernel)) mem)
    · exact a8384248_26_9
    · exact a8384248_26_10
    · exact a8384248_26_11
    · exact False.elim ((absent (m := 8384248) (p := 12) (by decide +kernel)) mem)
    · exact a8384248_26_13
    · exact a8384248_26_14
    · exact a8384248_26_15
    · exact a8384248_26_16
    · exact a8384248_26_17
    · exact a8384248_26_18
    · exact a8384248_26_19
    · exact a8384248_26_20
    · exact a8384248_26_21
    · exact a8384248_26_22
    · exact False.elim ((absent (m := 8384248) (p := 23) (by decide +kernel)) mem)
private theorem z16771309_26 : Bound g16771309 26 := one g16771309 19 false 24 2048 32769 (wf 16771309 19 2048 (by decide +kernel)) (wv 16771309 19 false 32769 (by decide +kernel)) (wl 16771309 8385016 19 j225 z8385016_25 (by decide +kernel))
private theorem z3124991_26 : Bound g3124991 26 := by
  apply two g3124991 1 24 65536 32769 (wf 3124991 1 65536 (by decide +kernel)) (fun b => wv 3124991 1 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 3124991 3124989 1 j226 z3124989_24 (by decide +kernel))
  · exact (wh 3124991 1994748 1 [16] 32769 j128 z1994748_23 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z16769525_26 : Bound g16769525 26 := one g16769525 20 false 24 32 32769 (wf 16769525 20 32 (by decide +kernel)) (wv 16769525 20 false 32769 (by decide +kernel)) (wl 16769525 8385016 20 j227 z8385016_25 (by decide +kernel))
private theorem z16769773_26 : Bound g16769773 26 := one g16769773 0 false 24 32768 8196 (wf 16769773 0 32768 (by decide +kernel)) (wv 16769773 0 false 8196 (by decide +kernel)) (wl 16769773 16769273 0 j228 z16769273_25 (by decide +kernel))
private theorem z7338745_26 : Bound g7338745 26 := by
  apply two g7338745 3 24 8192 32769 (wf 7338745 3 8192 (by decide +kernel)) (fun b => wv 7338745 3 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 7338745 7338737 3 j229 z7338737_24 (by decide +kernel))
  · exact (wh 7338745 4450812 3 [13,14,18] 32769 j230 z4450812_21 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z3079933_26 : Bound g3079933 26 := by
  apply two g3079933 12 24 16384 32769 (wf 3079933 12 16384 (by decide +kernel)) (fun b => wv 3079933 12 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 3079933 3124221 12 j231 z3124221_24 (by decide +kernel))
  · exact (wh 3079933 1994748 12 [14] 32769 j128 z1994748_23 (by decide) (by decide +kernel) (by decide +kernel))
private theorem a8382202_26_1 : ∀ s, Pays (ev g8382202) 1 s → 26 ≤ s := arms g8382202 1 26 22 23 (wl 8382202 8382200 1 j209 z8382200_22 (by decide +kernel)) (wh 8382202 4123384 1 [16,22] 8200 j73 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8382202_26_3 : ∀ s, Pays (ev g8382202) 3 s → 26 ≤ s := arms g8382202 3 26 24 0 (wl 8382202 8381178 3 j232 z8381178_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_4 : ∀ s, Pays (ev g8382202) 4 s → 26 ≤ s := arms g8382202 4 26 24 0 (wl 8382202 8381690 4 j233 z8381690_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_5 : ∀ s, Pays (ev g8382202) 5 s → 26 ≤ s := arms g8382202 5 26 24 0 (wl 8382202 8382138 5 j234 z8382138_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_6 : ∀ s, Pays (ev g8382202) 6 s → 26 ≤ s := arms g8382202 6 26 24 0 (wl 8382202 8382138 6 j235 z8382138_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_7 : ∀ s, Pays (ev g8382202) 7 s → 26 ≤ s := arms g8382202 7 26 24 0 (wl 8382202 3124927 7 j236 z3124927_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_9 : ∀ s, Pays (ev g8382202) 9 s → 26 ≤ s := arms g8382202 9 26 24 0 (wl 8382202 8381690 9 j237 z8381690_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_10 : ∀ s, Pays (ev g8382202) 10 s → 26 ≤ s := arms g8382202 10 26 24 0 (wl 8382202 8381178 10 j238 z8381178_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_13 : ∀ s, Pays (ev g8382202) 13 s → 26 ≤ s := arms g8382202 13 26 22 23 (wl 8382202 6284222 13 j239 z6284222_22 (by decide +kernel)) (wh 8382202 1997308 13 [3,5] 65538 j240 z1997308_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8382202_26_14 : ∀ s, Pays (ev g8382202) 14 s → 26 ≤ s := arms g8382202 14 26 24 0 (wl 8382202 7332319 14 j241 z7332319_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_15 : ∀ s, Pays (ev g8382202) 15 s → 26 ≤ s := arms g8382202 15 26 24 0 (wl 8382202 4125565 15 j242 z4125565_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_16 : ∀ s, Pays (ev g8382202) 16 s → 26 ≤ s := arms g8382202 16 26 24 0 (wl 8382202 4189882 16 j243 z4189882_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_17 : ∀ s, Pays (ev g8382202) 17 s → 26 ≤ s := arms g8382202 17 26 24 0 (wl 8382202 4125565 17 j244 z4125565_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_18 : ∀ s, Pays (ev g8382202) 18 s → 26 ≤ s := arms g8382202 18 26 24 0 (wl 8382202 7332319 18 j245 z7332319_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_19 : ∀ s, Pays (ev g8382202) 19 s → 26 ≤ s := arms g8382202 19 26 22 23 (wl 8382202 7334111 19 j246 z7334111_22 (by decide +kernel)) (wh 8382202 3058677 19 [4,9] 65538 j247 z3058677_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8382202_26_20 : ∀ s, Pays (ev g8382202) 20 s → 26 ≤ s := arms g8382202 20 26 24 0 (wl 8382202 7332319 20 j248 z7332319_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_21 : ∀ s, Pays (ev g8382202) 21 s → 26 ≤ s := arms g8382202 21 26 22 23 (wl 8382202 6284222 21 j249 z6284222_22 (by decide +kernel)) (wh 8382202 1997308 21 [6,10] 65538 j250 z1997308_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8382202_26_22 : ∀ s, Pays (ev g8382202) 22 s → 26 ≤ s := arms g8382202 22 26 22 23 (wl 8382202 4187898 22 j251 z4187898_22 (by decide +kernel)) (wh 8382202 1997804 22 [1,7] 8200 j224 z1997804_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z8382202_26 : Bound g8382202 26 := by
  apply fan g8382202 26 ⟨1,depOf _ 1 65536 (wf 8382202 1 65536 (by decide +kernel))⟩ ?_ nf8382202 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((absent (m := 8382202) (p := 0) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 1 b 8200 (wv 8382202 1 b 8200 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 8382202) (p := 2) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 3 b 65538 (wv 8382202 3 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 65538 (wv 8382202 4 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 65538 (wv 8382202 5 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 65538 (wv 8382202 6 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 7 b 65538 (wv 8382202 7 b 65538 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 8382202) (p := 8) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 9 b 65538 (wv 8382202 9 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 65538 (wv 8382202 10 b 65538 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 8382202) (p := 11) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 8382202) (p := 12) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 13 b 65538 (wv 8382202 13 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 65538 (wv 8382202 14 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 15 b 65538 (wv 8382202 15 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 16 b 4194306 (wv 8382202 16 b 4194306 (by cases b <;> decide +kernel))
    · exact ncOf _ 17 b 65538 (wv 8382202 17 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 65538 (wv 8382202 18 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 65538 (wv 8382202 19 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 65538 (wv 8382202 20 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 21 b 65538 (wv 8382202 21 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 22 b 65538 (wv 8382202 22 b 65538 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 8382202) (p := 23) (by decide +kernel)) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((absent (m := 8382202) (p := 0) (by decide +kernel)) mem)
    · exact a8382202_26_1
    · exact False.elim ((absent (m := 8382202) (p := 2) (by decide +kernel)) mem)
    · exact a8382202_26_3
    · exact a8382202_26_4
    · exact a8382202_26_5
    · exact a8382202_26_6
    · exact a8382202_26_7
    · exact False.elim ((absent (m := 8382202) (p := 8) (by decide +kernel)) mem)
    · exact a8382202_26_9
    · exact a8382202_26_10
    · exact False.elim ((absent (m := 8382202) (p := 11) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 8382202) (p := 12) (by decide +kernel)) mem)
    · exact a8382202_26_13
    · exact a8382202_26_14
    · exact a8382202_26_15
    · exact a8382202_26_16
    · exact a8382202_26_17
    · exact a8382202_26_18
    · exact a8382202_26_19
    · exact a8382202_26_20
    · exact a8382202_26_21
    · exact a8382202_26_22
    · exact False.elim ((absent (m := 8382202) (p := 23) (by decide +kernel)) mem)
private theorem z7338493_25 : Bound g7338493 25 := one g7338493 0 false 23 32768 8196 (wf 7338493 0 32768 (by decide +kernel)) (wv 7338493 0 false 8196 (by decide +kernel)) (wl 7338493 6286332 0 j252 z6286332_24 (by decide +kernel))
private theorem z4979711_25 : Bound g4979711 25 := by
  apply two g4979711 13 23 4 32769 (wf 4979711 13 4 (by decide +kernel)) (fun b => wv 4979711 13 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 4979711 4587007 13 j253 z4587007_23 (by decide +kernel))
  · exact (wh 4979711 4122872 13 [2,3,5,11] 32769 j254 z4122872_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6258684_25 : Bound g6258684 25 := one g6258684 2 false 23 8192 8200 (wf 6258684 2 8192 (by decide +kernel)) (wv 6258684 2 false 8200 (by decide +kernel)) (wl 6258684 6257660 2 j255 z6257660_24 (by decide +kernel))
private theorem z6258684_26 : Bound g6258684 26 := one g6258684 2 false 24 8192 8200 (wf 6258684 2 8192 (by decide +kernel)) (wv 6258684 2 false 8200 (by decide +kernel)) (wl 6258684 6257660 2 j255 z6257660_25 (by decide +kernel))
private theorem z6258174_26 : Bound g6258174 26 := one g6258174 13 false 24 4 65538 (wf 6258174 13 4 (by decide +kernel)) (wv 6258174 13 false 65538 (by decide +kernel)) (wl 6258174 4979695 13 j256 z4979695_25 (by decide +kernel))
private theorem z4979711_26 : Bound g4979711 26 := by
  apply two g4979711 13 24 4 32769 (wf 4979711 13 4 (by decide +kernel)) (fun b => wv 4979711 13 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 4979711 4587007 13 j253 z4587007_24 (by decide +kernel))
  · exact (wh 4979711 4122872 13 [2,3,5,11] 32769 j254 z4122872_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8387576_26 : Bound g8387576 26 := one g8387576 3 false 24 8192 16400 (wf 8387576 3 8192 (by decide +kernel)) (wv 8387576 3 false 16400 (by decide +kernel)) (wl 8387576 5241342 3 j257 z5241342_25 (by decide +kernel))
private theorem z12576637_26 : Bound g12576637 26 := one g12576637 13 false 24 4 32769 (wf 12576637 13 4 (by decide +kernel)) (wv 12576637 13 false 32769 (by decide +kernel)) (wl 12576637 4188029 13 j258 z4188029_25 (by decide +kernel))
private theorem z12575615_26 : Bound g12575615 26 := one g12575615 1 false 24 65536 32769 (wf 12575615 1 65536 (by decide +kernel)) (wv 12575615 1 false 32769 (by decide +kernel)) (wl 12575615 12575613 1 j259 z12575613_25 (by decide +kernel))
private theorem z8387576_27 : Bound g8387576 27 := one g8387576 3 false 25 8192 16400 (wf 8387576 3 8192 (by decide +kernel)) (wv 8387576 3 false 16400 (by decide +kernel)) (wl 8387576 8387064 3 j260 z8387064_26 (by decide +kernel))
private theorem z8386552_27 : Bound g8386552 27 := one g8386552 3 false 25 8192 16400 (wf 8386552 3 8192 (by decide +kernel)) (wv 8386552 3 false 16400 (by decide +kernel)) (wl 8386552 8385528 3 j261 z8385528_26 (by decide +kernel))
private theorem z16772076_27 : Bound g16772076 27 := one g16772076 3 false 25 8192 8196 (wf 16772076 3 8192 (by decide +kernel)) (wv 16772076 3 false 8196 (by decide +kernel)) (wl 16772076 16771564 3 j262 z16771564_26 (by decide +kernel))
private theorem z12581357_27 : Bound g12581357 27 := one g12581357 0 false 25 32768 8196 (wf 12581357 0 32768 (by decide +kernel)) (wv 12581357 0 false 8196 (by decide +kernel)) (wl 12581357 12581349 0 j263 z12581349_26 (by decide +kernel))
private theorem z12515837_27 : Bound g12515837 27 := by
  apply two g12515837 20 25 32 32769 (wf 12515837 20 32 (by decide +kernel)) (fun b => wv 12515837 20 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 12515837 6257660 20 j264 z6257660_25 (by decide +kernel))
  · exact (wh 12515837 4124408 20 [5,12] 32769 j265 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6254590_27 : Bound g6254590 27 := by
  apply two g6254590 1 25 65536 8196 (wf 6254590 1 65536 (by decide +kernel)) (fun b => wv 6254590 1 b 8196 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 6254590 6254588 1 j266 z6254588_25 (by decide +kernel))
  · exact (wh 6254590 1994748 1 [16,22] 8196 j267 z1994748_23 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z16771325_27 : Bound g16771325 27 := one g16771325 3 false 25 8192 32769 (wf 16771325 3 8192 (by decide +kernel)) (wv 16771325 3 false 32769 (by decide +kernel)) (wl 16771325 16771309 3 j268 z16771309_26 (by decide +kernel))
private theorem z16769533_27 : Bound g16769533 27 := one g16769533 2 false 25 8192 32769 (wf 16769533 2 8192 (by decide +kernel)) (wv 16769533 2 false 32769 (by decide +kernel)) (wl 16769533 16769525 2 j269 z16769525_26 (by decide +kernel))
private theorem z16769981_27 : Bound g16769981 27 := one g16769981 2 false 25 8192 32769 (wf 16769981 2 8192 (by decide +kernel)) (wv 16769981 2 false 32769 (by decide +kernel)) (wl 16769981 16769773 2 j270 z16769773_26 (by decide +kernel))
private theorem a12576637_27_0 : ∀ s, Pays (ev g12576637) 0 s → 27 ≤ s := arms g12576637 0 27 23 24 (wl 12576637 12575613 0 j271 z12575613_23 (by decide +kernel)) (wh 12576637 4123384 0 [15,21,23] 8196 j272 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12576637_27_2 : ∀ s, Pays (ev g12576637) 2 s → 27 ≤ s := arms g12576637 2 27 23 24 (wl 12576637 12575613 2 j273 z12575613_23 (by decide +kernel)) (wh 12576637 4123384 2 [13,17,23] 32769 j274 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12576637_27_3 : ∀ s, Pays (ev g12576637) 3 s → 27 ≤ s := arms g12576637 3 27 23 24 (wl 12576637 12575613 3 j275 z12575613_23 (by decide +kernel)) (wh 12576637 4123384 3 [13,14,18] 32769 j276 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12576637_27_4 : ∀ s, Pays (ev g12576637) 4 s → 27 ≤ s := arms g12576637 4 27 23 24 (wl 12576637 12575613 4 j277 z12575613_23 (by decide +kernel)) (wh 12576637 4123384 4 [14,15,19] 2097153 j278 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12576637_27_5 : ∀ s, Pays (ev g12576637) 5 s → 27 ≤ s := arms g12576637 5 27 25 0 (wl 12576637 12576381 5 j279 z12576381_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_6 : ∀ s, Pays (ev g12576637) 6 s → 27 ≤ s := arms g12576637 6 27 25 0 (wl 12576637 12576381 6 j280 z12576381_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_8 : ∀ s, Pays (ev g12576637) 8 s → 27 ≤ s := arms g12576637 8 27 25 0 (wl 12576637 12576381 8 j281 z12576381_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_9 : ∀ s, Pays (ev g12576637) 9 s → 27 ≤ s := arms g12576637 9 27 23 24 (wl 12576637 12575613 9 j282 z12575613_23 (by decide +kernel)) (wh 12576637 4123384 9 [17,19,20] 32769 j283 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12576637_27_10 : ∀ s, Pays (ev g12576637) 10 s → 27 ≤ s := arms g12576637 10 27 23 24 (wl 12576637 12575613 10 j259 z12575613_23 (by decide +kernel)) (wh 12576637 4123384 10 [18,20,21] 32769 j284 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12576637_27_13 : ∀ s, Pays (ev g12576637) 13 s → 27 ≤ s := arms g12576637 13 27 25 0 (wl 12576637 4188029 13 j258 z4188029_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_14 : ∀ s, Pays (ev g12576637) 14 s → 27 ≤ s := arms g12576637 14 27 25 0 (wl 12576637 4188029 14 j285 z4188029_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_15 : ∀ s, Pays (ev g12576637) 15 s → 27 ≤ s := arms g12576637 15 27 25 0 (wl 12576637 4188029 15 j286 z4188029_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_16 : ∀ s, Pays (ev g12576637) 16 s → 27 ≤ s := arms g12576637 16 27 25 0 (wl 12576637 12511101 16 j287 z12511101_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_17 : ∀ s, Pays (ev g12576637) 17 s → 27 ≤ s := arms g12576637 17 27 25 0 (wl 12576637 4188029 17 j288 z4188029_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_18 : ∀ s, Pays (ev g12576637) 18 s → 27 ≤ s := arms g12576637 18 27 25 0 (wl 12576637 4188029 18 j289 z4188029_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_19 : ∀ s, Pays (ev g12576637) 19 s → 27 ≤ s := arms g12576637 19 27 25 0 (wl 12576637 4188029 19 j290 z4188029_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_20 : ∀ s, Pays (ev g12576637) 20 s → 27 ≤ s := arms g12576637 20 27 25 0 (wl 12576637 4188029 20 j291 z4188029_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_21 : ∀ s, Pays (ev g12576637) 21 s → 27 ≤ s := arms g12576637 21 27 25 0 (wl 12576637 4188029 21 j292 z4188029_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_23 : ∀ s, Pays (ev g12576637) 23 s → 27 ≤ s := arms g12576637 23 27 25 0 (wl 12576637 4188029 23 j293 z4188029_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem z12576637_27 : Bound g12576637 27 := by
  apply fan g12576637 27 ⟨0,depOf _ 0 32768 (wf 12576637 0 32768 (by decide +kernel))⟩ ?_ nf12576637 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 8196 (wv 12576637 0 b 8196 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12576637) (p := 1) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 2 b 32769 (wv 12576637 2 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 3 b 32769 (wv 12576637 3 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 32769 (wv 12576637 4 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 32769 (wv 12576637 5 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 32769 (wv 12576637 6 b 32769 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12576637) (p := 7) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 8 b 32769 (wv 12576637 8 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 9 b 32769 (wv 12576637 9 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 32769 (wv 12576637 10 b 32769 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12576637) (p := 11) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 12576637) (p := 12) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 13 b 32769 (wv 12576637 13 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 32769 (wv 12576637 14 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 15 b 2097153 (wv 12576637 15 b 2097153 (by cases b <;> decide +kernel))
    · exact ncOf _ 16 b 32769 (wv 12576637 16 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 17 b 32769 (wv 12576637 17 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 32769 (wv 12576637 18 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 32769 (wv 12576637 19 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 32769 (wv 12576637 20 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 21 b 32769 (wv 12576637 21 b 32769 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12576637) (p := 22) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 23 b 32769 (wv 12576637 23 b 32769 (by cases b <;> decide +kernel))
  · intro p mem
    fin_cases p
    · exact a12576637_27_0
    · exact False.elim ((absent (m := 12576637) (p := 1) (by decide +kernel)) mem)
    · exact a12576637_27_2
    · exact a12576637_27_3
    · exact a12576637_27_4
    · exact a12576637_27_5
    · exact a12576637_27_6
    · exact False.elim ((absent (m := 12576637) (p := 7) (by decide +kernel)) mem)
    · exact a12576637_27_8
    · exact a12576637_27_9
    · exact a12576637_27_10
    · exact False.elim ((absent (m := 12576637) (p := 11) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 12576637) (p := 12) (by decide +kernel)) mem)
    · exact a12576637_27_13
    · exact a12576637_27_14
    · exact a12576637_27_15
    · exact a12576637_27_16
    · exact a12576637_27_17
    · exact a12576637_27_18
    · exact a12576637_27_19
    · exact a12576637_27_20
    · exact a12576637_27_21
    · exact False.elim ((absent (m := 12576637) (p := 22) (by decide +kernel)) mem)
    · exact a12576637_27_23
private theorem z7338973_27 : Bound g7338973 27 := one g7338973 2 false 25 8192 32769 (wf 7338973 2 8192 (by decide +kernel)) (wv 7338973 2 false 32769 (by decide +kernel)) (wl 7338973 7338745 2 j294 z7338745_26 (by decide +kernel))
private theorem z4124669_27 : Bound g4124669 27 := by
  apply two g4124669 8 25 262144 32769 (wf 4124669 8 262144 (by decide +kernel)) (fun b => wv 4124669 8 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 4124669 6257660 8 j295 z6257660_25 (by decide +kernel))
  · exact (wh 4124669 1994748 8 [18,19] 32769 j296 z1994748_23 (by decide) (by decide +kernel) (by decide +kernel))
private theorem a8384250_28_1 : ∀ s, Pays (ev g8384250) 1 s → 28 ≤ s := arms g8384250 1 28 24 25 (wl 8384250 6257660 1 j297 z6257660_24 (by decide +kernel)) (wh 8384250 4124408 1 [16,22] 8200 j298 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_3 : ∀ s, Pays (ev g8384250) 3 s → 28 ≤ s := arms g8384250 3 28 25 24 (wl 8384250 6254588 3 j299 z6254588_25 (by decide +kernel)) (wh 8384250 4123384 3 [13,14,18] 65538 j300 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_4 : ∀ s, Pays (ev g8384250) 4 s → 28 ≤ s := arms g8384250 4 28 25 24 (wl 8384250 6254588 4 j301 z6254588_25 (by decide +kernel)) (wh 8384250 4123384 4 [14,15,19] 65538 j302 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_5 : ∀ s, Pays (ev g8384250) 5 s → 28 ≤ s := arms g8384250 5 28 25 24 (wl 8384250 6252542 5 j303 z6252542_25 (by decide +kernel)) (wh 8384250 4122872 5 [13,15,16,20] 4194306 j304 z4122872_20 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_6 : ∀ s, Pays (ev g8384250) 6 s → 28 ≤ s := arms g8384250 6 28 25 24 (wl 8384250 6252542 6 j305 z6252542_25 (by decide +kernel)) (wh 8384250 4122872 6 [14,16,17,21] 4194306 j306 z4122872_20 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_7 : ∀ s, Pays (ev g8384250) 7 s → 28 ≤ s := arms g8384250 7 28 25 24 (wl 8384250 6252542 7 j307 z6252542_25 (by decide +kernel)) (wh 8384250 4122872 7 [15,17,18,22] 65538 j308 z4122872_20 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_9 : ∀ s, Pays (ev g8384250) 9 s → 28 ≤ s := arms g8384250 9 28 25 24 (wl 8384250 6254588 9 j309 z6254588_25 (by decide +kernel)) (wh 8384250 4123384 9 [17,19,20] 65538 j310 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_10 : ∀ s, Pays (ev g8384250) 10 s → 28 ≤ s := arms g8384250 10 28 25 24 (wl 8384250 6254588 10 j311 z6254588_25 (by decide +kernel)) (wh 8384250 4123384 10 [18,20,21] 65538 j312 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_11 : ∀ s, Pays (ev g8384250) 11 s → 28 ≤ s := arms g8384250 11 28 25 24 (wl 8384250 6252542 11 j313 z6252542_25 (by decide +kernel)) (wh 8384250 4122872 11 [13,19,21,22] 65538 j314 z4122872_20 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_13 : ∀ s, Pays (ev g8384250) 13 s → 28 ≤ s := arms g8384250 13 28 25 24 (wl 8384250 4188029 13 j315 z4188029_25 (by decide +kernel)) (wh 8384250 1997308 13 [3,5,11] 65538 j240 z1997308_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_14 : ∀ s, Pays (ev g8384250) 14 s → 28 ≤ s := arms g8384250 14 28 25 24 (wl 8384250 7334367 14 j316 z7334367_25 (by decide +kernel)) (wh 8384250 3058677 14 [3,4,6] 65538 j317 z3058677_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_15 : ∀ s, Pays (ev g8384250) 15 s → 28 ≤ s := arms g8384250 15 28 25 24 (wl 8384250 4188029 15 j318 z4188029_25 (by decide +kernel)) (wh 8384250 1997308 15 [4,5,7] 65538 j319 z1997308_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_16 : ∀ s, Pays (ev g8384250) 16 s → 28 ≤ s := arms g8384250 16 28 25 24 (wl 8384250 12512221 16 j320 z12512221_25 (by decide +kernel)) (wh 8384250 1997804 16 [1,5,6] 8200 j215 z1997804_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_17 : ∀ s, Pays (ev g8384250) 17 s → 28 ≤ s := arms g8384250 17 28 25 24 (wl 8384250 4188029 17 j321 z4188029_25 (by decide +kernel)) (wh 8384250 1997308 17 [6,7,9] 65538 j322 z1997308_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_18 : ∀ s, Pays (ev g8384250) 18 s → 28 ≤ s := arms g8384250 18 28 25 24 (wl 8384250 7334367 18 j323 z7334367_25 (by decide +kernel)) (wh 8384250 3058677 18 [3,7,10] 65538 j324 z3058677_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_19 : ∀ s, Pays (ev g8384250) 19 s → 28 ≤ s := arms g8384250 19 28 25 24 (wl 8384250 7334367 19 j325 z7334367_25 (by decide +kernel)) (wh 8384250 3058677 19 [4,9,11] 65538 j247 z3058677_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_20 : ∀ s, Pays (ev g8384250) 20 s → 28 ≤ s := arms g8384250 20 28 25 24 (wl 8384250 7334367 20 j326 z7334367_25 (by decide +kernel)) (wh 8384250 3058677 20 [5,9,10] 65538 j42 z3058677_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_21 : ∀ s, Pays (ev g8384250) 21 s → 28 ≤ s := arms g8384250 21 28 25 24 (wl 8384250 4188029 21 j327 z4188029_25 (by decide +kernel)) (wh 8384250 1997308 21 [6,10,11] 65538 j250 z1997308_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_22 : ∀ s, Pays (ev g8384250) 22 s → 28 ≤ s := arms g8384250 22 28 25 24 (wl 8384250 12512221 22 j328 z12512221_25 (by decide +kernel)) (wh 8384250 1997804 22 [1,7,11] 8200 j224 z1997804_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z8384250_28 : Bound g8384250 28 := by
  apply fan g8384250 28 ⟨1,depOf _ 1 65536 (wf 8384250 1 65536 (by decide +kernel))⟩ ?_ nf8384250 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((absent (m := 8384250) (p := 0) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 1 b 8200 (wv 8384250 1 b 8200 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 8384250) (p := 2) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 3 b 65538 (wv 8384250 3 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 65538 (wv 8384250 4 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 65538 (wv 8384250 5 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 65538 (wv 8384250 6 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 7 b 65538 (wv 8384250 7 b 65538 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 8384250) (p := 8) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 9 b 65538 (wv 8384250 9 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 65538 (wv 8384250 10 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 11 b 65538 (wv 8384250 11 b 65538 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 8384250) (p := 12) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 13 b 65538 (wv 8384250 13 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 65538 (wv 8384250 14 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 15 b 65538 (wv 8384250 15 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 16 b 4194306 (wv 8384250 16 b 4194306 (by cases b <;> decide +kernel))
    · exact ncOf _ 17 b 65538 (wv 8384250 17 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 65538 (wv 8384250 18 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 65538 (wv 8384250 19 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 65538 (wv 8384250 20 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 21 b 65538 (wv 8384250 21 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 22 b 65538 (wv 8384250 22 b 65538 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 8384250) (p := 23) (by decide +kernel)) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((absent (m := 8384250) (p := 0) (by decide +kernel)) mem)
    · exact a8384250_28_1
    · exact False.elim ((absent (m := 8384250) (p := 2) (by decide +kernel)) mem)
    · exact a8384250_28_3
    · exact a8384250_28_4
    · exact a8384250_28_5
    · exact a8384250_28_6
    · exact a8384250_28_7
    · exact False.elim ((absent (m := 8384250) (p := 8) (by decide +kernel)) mem)
    · exact a8384250_28_9
    · exact a8384250_28_10
    · exact a8384250_28_11
    · exact False.elim ((absent (m := 8384250) (p := 12) (by decide +kernel)) mem)
    · exact a8384250_28_13
    · exact a8384250_28_14
    · exact a8384250_28_15
    · exact a8384250_28_16
    · exact a8384250_28_17
    · exact a8384250_28_18
    · exact a8384250_28_19
    · exact a8384250_28_20
    · exact a8384250_28_21
    · exact a8384250_28_22
    · exact False.elim ((absent (m := 8384250) (p := 23) (by decide +kernel)) mem)
private theorem z4128765_26 : Bound g4128765 26 := one g4128765 13 false 24 4 32769 (wf 4128765 13 4 (by decide +kernel)) (wv 4128765 13 false 32769 (by decide +kernel)) (wl 4128765 4979711 13 j329 z4979711_25 (by decide +kernel))
private theorem z16772085_28 : Bound g16772085 28 := one g16772085 0 false 26 32768 8196 (wf 16772085 0 32768 (by decide +kernel)) (wv 16772085 0 false 8196 (by decide +kernel)) (wl 16772085 16772076 0 j330 z16772076_27 (by decide +kernel))
private theorem z12581373_28 : Bound g12581373 28 := one g12581373 0 false 26 32768 8196 (wf 12581373 0 32768 (by decide +kernel)) (wv 12581373 0 false 8196 (by decide +kernel)) (wl 12581373 12581357 0 j331 z12581357_27 (by decide +kernel))
private theorem z12516349_28 : Bound g12516349 28 := one g12516349 0 false 26 32768 8196 (wf 12516349 0 32768 (by decide +kernel)) (wv 12516349 0 false 8196 (by decide +kernel)) (wl 12516349 12515837 0 j332 z12515837_27 (by decide +kernel))
private theorem z16771837_28 : Bound g16771837 28 := one g16771837 3 false 26 8192 32769 (wf 16771837 3 8192 (by decide +kernel)) (wv 16771837 3 false 32769 (by decide +kernel)) (wl 16771837 16771325 3 j333 z16771325_27 (by decide +kernel))
private theorem z16769535_28 : Bound g16769535 28 := one g16769535 1 false 26 65536 32769 (wf 16769535 1 65536 (by decide +kernel)) (wv 16769535 1 false 32769 (by decide +kernel)) (wl 16769535 16769533 1 j334 z16769533_27 (by decide +kernel))
private theorem z16770045_28 : Bound g16770045 28 := one g16770045 0 false 26 32768 8196 (wf 16770045 0 32768 (by decide +kernel)) (wv 16770045 0 false 8196 (by decide +kernel)) (wl 16770045 16769533 0 j335 z16769533_27 (by decide +kernel))
private theorem z16769983_28 : Bound g16769983 28 := one g16769983 1 false 26 65536 32769 (wf 16769983 1 65536 (by decide +kernel)) (wv 16769983 1 false 32769 (by decide +kernel)) (wl 16769983 16769981 1 j336 z16769981_27 (by decide +kernel))
private theorem z12576639_28 : Bound g12576639 28 := by
  apply two g12576639 0 26 32768 65538 (wf 12576639 0 32768 (by decide +kernel)) (fun b => wv 12576639 0 b 65538 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 12576639 12575615 0 j337 z12575615_26 (by decide +kernel))
  · exact (wh 12576639 2058110 0 [15,21,23] 65538 j338 z2058110_23 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z7339773_28 : Bound g7339773 28 := one g7339773 0 false 26 32768 8196 (wf 7339773 0 32768 (by decide +kernel)) (wv 7339773 0 false 8196 (by decide +kernel)) (wl 7339773 7338973 0 j339 z7338973_27 (by decide +kernel))
private theorem z8384505_28 : Bound g8384505 28 := one g8384505 0 false 26 32768 8200 (wf 8384505 0 32768 (by decide +kernel)) (wv 8384505 0 false 8200 (by decide +kernel)) (wl 8384505 8387576 0 j340 z8387576_27 (by decide +kernel))
private theorem a6258686_28_1 : ∀ s, Pays (ev g6258686) 1 s → 28 ≤ s := arms g6258686 1 28 26 0 (wl 6258686 6258684 1 j341 z6258684_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_2 : ∀ s, Pays (ev g6258686) 2 s → 28 ≤ s := arms g6258686 2 28 26 0 (wl 6258686 6258684 2 j342 z6258684_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_3 : ∀ s, Pays (ev g6258686) 3 s → 28 ≤ s := arms g6258686 3 28 26 0 (wl 6258686 6258174 3 j343 z6258174_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_4 : ∀ s, Pays (ev g6258686) 4 s → 28 ≤ s := arms g6258686 4 28 26 0 (wl 6258686 6258684 4 j344 z6258684_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_5 : ∀ s, Pays (ev g6258686) 5 s → 28 ≤ s := arms g6258686 5 28 26 0 (wl 6258686 6258174 5 j345 z6258174_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_6 : ∀ s, Pays (ev g6258686) 6 s → 28 ≤ s := arms g6258686 6 28 26 0 (wl 6258686 6258174 6 j346 z6258174_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_7 : ∀ s, Pays (ev g6258686) 7 s → 28 ≤ s := arms g6258686 7 28 26 0 (wl 6258686 6258174 7 j347 z6258174_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_8 : ∀ s, Pays (ev g6258686) 8 s → 28 ≤ s := arms g6258686 8 28 26 0 (wl 6258686 6258174 8 j348 z6258174_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_9 : ∀ s, Pays (ev g6258686) 9 s → 28 ≤ s := arms g6258686 9 28 26 0 (wl 6258686 6258174 9 j349 z6258174_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_10 : ∀ s, Pays (ev g6258686) 10 s → 28 ≤ s := arms g6258686 10 28 26 0 (wl 6258686 6258684 10 j350 z6258684_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_11 : ∀ s, Pays (ev g6258686) 11 s → 28 ≤ s := arms g6258686 11 28 26 0 (wl 6258686 6258174 11 j351 z6258174_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_12 : ∀ s, Pays (ev g6258686) 12 s → 28 ≤ s := arms g6258686 12 28 26 0 (wl 6258686 6258174 12 j352 z6258174_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_13 : ∀ s, Pays (ev g6258686) 13 s → 28 ≤ s := arms g6258686 13 28 26 0 (wl 6258686 4979711 13 j353 z4979711_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_14 : ∀ s, Pays (ev g6258686) 14 s → 28 ≤ s := arms g6258686 14 28 26 0 (wl 6258686 4979711 14 j354 z4979711_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_16 : ∀ s, Pays (ev g6258686) 16 s → 28 ≤ s := arms g6258686 16 28 26 0 (wl 6258686 4979711 16 j355 z4979711_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_17 : ∀ s, Pays (ev g6258686) 17 s → 28 ≤ s := arms g6258686 17 28 26 0 (wl 6258686 4979711 17 j356 z4979711_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_18 : ∀ s, Pays (ev g6258686) 18 s → 28 ≤ s := arms g6258686 18 28 26 0 (wl 6258686 4979711 18 j357 z4979711_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_19 : ∀ s, Pays (ev g6258686) 19 s → 28 ≤ s := arms g6258686 19 28 26 0 (wl 6258686 4979711 19 j358 z4979711_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_20 : ∀ s, Pays (ev g6258686) 20 s → 28 ≤ s := arms g6258686 20 28 26 0 (wl 6258686 4979711 20 j359 z4979711_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_22 : ∀ s, Pays (ev g6258686) 22 s → 28 ≤ s := arms g6258686 22 28 26 0 (wl 6258686 4979711 22 j360 z4979711_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem z6258686_28 : Bound g6258686 28 := by
  apply fan g6258686 28 ⟨1,depOf _ 1 65536 (wf 6258686 1 65536 (by decide +kernel))⟩ ?_ nf6258686 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((absent (m := 6258686) (p := 0) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 1 b 8196 (wv 6258686 1 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 2 b 65538 (wv 6258686 2 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 3 b 65538 (wv 6258686 3 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 65538 (wv 6258686 4 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 65538 (wv 6258686 5 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 65538 (wv 6258686 6 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 7 b 65538 (wv 6258686 7 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 8 b 65538 (wv 6258686 8 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 9 b 65538 (wv 6258686 9 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 65538 (wv 6258686 10 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 11 b 65538 (wv 6258686 11 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 12 b 65538 (wv 6258686 12 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 13 b 65538 (wv 6258686 13 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 65538 (wv 6258686 14 b 65538 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 6258686) (p := 15) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 16 b 4194306 (wv 6258686 16 b 4194306 (by cases b <;> decide +kernel))
    · exact ncOf _ 17 b 65538 (wv 6258686 17 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 65538 (wv 6258686 18 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 65538 (wv 6258686 19 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 65538 (wv 6258686 20 b 65538 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 6258686) (p := 21) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 22 b 65538 (wv 6258686 22 b 65538 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 6258686) (p := 23) (by decide +kernel)) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((absent (m := 6258686) (p := 0) (by decide +kernel)) mem)
    · exact a6258686_28_1
    · exact a6258686_28_2
    · exact a6258686_28_3
    · exact a6258686_28_4
    · exact a6258686_28_5
    · exact a6258686_28_6
    · exact a6258686_28_7
    · exact a6258686_28_8
    · exact a6258686_28_9
    · exact a6258686_28_10
    · exact a6258686_28_11
    · exact a6258686_28_12
    · exact a6258686_28_13
    · exact a6258686_28_14
    · exact False.elim ((absent (m := 6258686) (p := 15) (by decide +kernel)) mem)
    · exact a6258686_28_16
    · exact a6258686_28_17
    · exact a6258686_28_18
    · exact a6258686_28_19
    · exact a6258686_28_20
    · exact False.elim ((absent (m := 6258686) (p := 21) (by decide +kernel)) mem)
    · exact a6258686_28_22
    · exact False.elim ((absent (m := 6258686) (p := 23) (by decide +kernel)) mem)
private theorem a6258686_29_1 : ∀ s, Pays (ev g6258686) 1 s → 29 ≤ s := arms g6258686 1 29 26 25 (wl 6258686 6258684 1 j341 z6258684_26 (by decide +kernel)) (wh 6258686 1998844 1 [16,22] 8196 j361 z1998844_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_2 : ∀ s, Pays (ev g6258686) 2 s → 29 ≤ s := arms g6258686 2 29 26 25 (wl 6258686 6258684 2 j342 z6258684_26 (by decide +kernel)) (wh 6258686 1998844 2 [13,17] 65538 j362 z1998844_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_3 : ∀ s, Pays (ev g6258686) 3 s → 29 ≤ s := arms g6258686 3 29 26 25 (wl 6258686 6258174 3 j343 z6258174_26 (by decide +kernel)) (wh 6258686 719869 3 [13,14,18] 65538 j363 z719869_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_4 : ∀ s, Pays (ev g6258686) 4 s → 29 ≤ s := arms g6258686 4 29 26 25 (wl 6258686 6258684 4 j344 z6258684_26 (by decide +kernel)) (wh 6258686 1998844 4 [14,19] 65538 j364 z1998844_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_5 : ∀ s, Pays (ev g6258686) 5 s → 29 ≤ s := arms g6258686 5 29 26 25 (wl 6258686 6258174 5 j345 z6258174_26 (by decide +kernel)) (wh 6258686 719869 5 [13,16,20] 4194306 j365 z719869_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_6 : ∀ s, Pays (ev g6258686) 6 s → 29 ≤ s := arms g6258686 6 29 26 25 (wl 6258686 6258174 6 j346 z6258174_26 (by decide +kernel)) (wh 6258686 719869 6 [14,16,17] 4194306 j366 z719869_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_7 : ∀ s, Pays (ev g6258686) 7 s → 29 ≤ s := arms g6258686 7 29 26 25 (wl 6258686 6258174 7 j347 z6258174_26 (by decide +kernel)) (wh 6258686 719869 7 [17,18,22] 65538 j367 z719869_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_8 : ∀ s, Pays (ev g6258686) 8 s → 29 ≤ s := arms g6258686 8 29 26 25 (wl 6258686 6258174 8 j348 z6258174_26 (by decide +kernel)) (wh 6258686 719869 8 [16,18,19] 4194306 j368 z719869_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_9 : ∀ s, Pays (ev g6258686) 9 s → 29 ≤ s := arms g6258686 9 29 26 25 (wl 6258686 6258174 9 j349 z6258174_26 (by decide +kernel)) (wh 6258686 719869 9 [17,19,20] 65538 j369 z719869_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_10 : ∀ s, Pays (ev g6258686) 10 s → 29 ≤ s := arms g6258686 10 29 26 25 (wl 6258686 6258684 10 j350 z6258684_26 (by decide +kernel)) (wh 6258686 1998844 10 [18,20] 65538 j370 z1998844_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_11 : ∀ s, Pays (ev g6258686) 11 s → 29 ≤ s := arms g6258686 11 29 26 25 (wl 6258686 6258174 11 j351 z6258174_26 (by decide +kernel)) (wh 6258686 719869 11 [13,19,22] 65538 j371 z719869_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_12 : ∀ s, Pays (ev g6258686) 12 s → 29 ≤ s := arms g6258686 12 29 26 25 (wl 6258686 6258174 12 j352 z6258174_26 (by decide +kernel)) (wh 6258686 719869 12 [14,20,22] 65538 j372 z719869_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_13 : ∀ s, Pays (ev g6258686) 13 s → 29 ≤ s := arms g6258686 13 29 26 25 (wl 6258686 4979711 13 j353 z4979711_26 (by decide +kernel)) (wh 6258686 4123384 13 [2,3,5,11] 65538 j373 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_14 : ∀ s, Pays (ev g6258686) 14 s → 29 ≤ s := arms g6258686 14 29 26 25 (wl 6258686 4979711 14 j354 z4979711_26 (by decide +kernel)) (wh 6258686 4123384 14 [3,4,6,12] 65538 j374 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_16 : ∀ s, Pays (ev g6258686) 16 s → 29 ≤ s := arms g6258686 16 29 26 25 (wl 6258686 4979711 16 j355 z4979711_26 (by decide +kernel)) (wh 6258686 4123384 16 [1,5,6,8] 8196 j375 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_17 : ∀ s, Pays (ev g6258686) 17 s → 29 ≤ s := arms g6258686 17 29 26 25 (wl 6258686 4979711 17 j356 z4979711_26 (by decide +kernel)) (wh 6258686 4123384 17 [2,6,7,9] 65538 j376 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_18 : ∀ s, Pays (ev g6258686) 18 s → 29 ≤ s := arms g6258686 18 29 26 25 (wl 6258686 4979711 18 j357 z4979711_26 (by decide +kernel)) (wh 6258686 4123384 18 [3,7,8,10] 65538 j377 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_19 : ∀ s, Pays (ev g6258686) 19 s → 29 ≤ s := arms g6258686 19 29 26 25 (wl 6258686 4979711 19 j358 z4979711_26 (by decide +kernel)) (wh 6258686 4123384 19 [4,8,9,11] 65538 j378 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_20 : ∀ s, Pays (ev g6258686) 20 s → 29 ≤ s := arms g6258686 20 29 26 25 (wl 6258686 4979711 20 j359 z4979711_26 (by decide +kernel)) (wh 6258686 4123384 20 [5,9,10,12] 65538 j379 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_22 : ∀ s, Pays (ev g6258686) 22 s → 29 ≤ s := arms g6258686 22 29 26 25 (wl 6258686 4979711 22 j360 z4979711_26 (by decide +kernel)) (wh 6258686 4123384 22 [1,7,11,12] 8196 j272 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z6258686_29 : Bound g6258686 29 := by
  apply fan g6258686 29 ⟨1,depOf _ 1 65536 (wf 6258686 1 65536 (by decide +kernel))⟩ ?_ nf6258686 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((absent (m := 6258686) (p := 0) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 1 b 8196 (wv 6258686 1 b 8196 (by cases b <;> decide +kernel))
    · exact ncOf _ 2 b 65538 (wv 6258686 2 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 3 b 65538 (wv 6258686 3 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 65538 (wv 6258686 4 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 65538 (wv 6258686 5 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 65538 (wv 6258686 6 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 7 b 65538 (wv 6258686 7 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 8 b 65538 (wv 6258686 8 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 9 b 65538 (wv 6258686 9 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 65538 (wv 6258686 10 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 11 b 65538 (wv 6258686 11 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 12 b 65538 (wv 6258686 12 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 13 b 65538 (wv 6258686 13 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 65538 (wv 6258686 14 b 65538 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 6258686) (p := 15) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 16 b 4194306 (wv 6258686 16 b 4194306 (by cases b <;> decide +kernel))
    · exact ncOf _ 17 b 65538 (wv 6258686 17 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 65538 (wv 6258686 18 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 65538 (wv 6258686 19 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 65538 (wv 6258686 20 b 65538 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 6258686) (p := 21) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 22 b 65538 (wv 6258686 22 b 65538 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 6258686) (p := 23) (by decide +kernel)) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((absent (m := 6258686) (p := 0) (by decide +kernel)) mem)
    · exact a6258686_29_1
    · exact a6258686_29_2
    · exact a6258686_29_3
    · exact a6258686_29_4
    · exact a6258686_29_5
    · exact a6258686_29_6
    · exact a6258686_29_7
    · exact a6258686_29_8
    · exact a6258686_29_9
    · exact a6258686_29_10
    · exact a6258686_29_11
    · exact a6258686_29_12
    · exact a6258686_29_13
    · exact a6258686_29_14
    · exact False.elim ((absent (m := 6258686) (p := 15) (by decide +kernel)) mem)
    · exact a6258686_29_16
    · exact a6258686_29_17
    · exact a6258686_29_18
    · exact a6258686_29_19
    · exact a6258686_29_20
    · exact False.elim ((absent (m := 6258686) (p := 21) (by decide +kernel)) mem)
    · exact a6258686_29_22
    · exact False.elim ((absent (m := 6258686) (p := 23) (by decide +kernel)) mem)
private theorem a8388600_29_3 : ∀ s, Pays (ev g8388600) 3 s → 29 ≤ s := arms g8388600 3 29 26 25 (wl 8388600 8387576 3 j380 z8387576_26 (by decide +kernel)) (wh 8388600 4979704 3 [13,14,18] 32784 j381 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_4 : ∀ s, Pays (ev g8388600) 4 s → 29 ≤ s := arms g8388600 4 29 26 25 (wl 8388600 8387576 4 j382 z8387576_26 (by decide +kernel)) (wh 8388600 4979704 4 [14,15,19] 8200 j383 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_5 : ∀ s, Pays (ev g8388600) 5 s → 29 ≤ s := arms g8388600 5 29 25 26 (wl 8388600 7338493 5 j384 z7338493_25 (by decide +kernel)) (wh 8388600 1027068 5 [13,15,16,20] 16392 j385 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_6 : ∀ s, Pays (ev g8388600) 6 s → 29 ≤ s := arms g8388600 6 29 25 26 (wl 8388600 7338493 6 j386 z7338493_25 (by decide +kernel)) (wh 8388600 1027068 6 [14,16,17,21] 8200 j387 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_7 : ∀ s, Pays (ev g8388600) 7 s → 29 ≤ s := arms g8388600 7 29 25 26 (wl 8388600 7338493 7 j388 z7338493_25 (by decide +kernel)) (wh 8388600 1027068 7 [15,17,18,22] 8200 j389 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_8 : ∀ s, Pays (ev g8388600) 8 s → 29 ≤ s := arms g8388600 8 29 26 25 (wl 8388600 8387576 8 j390 z8387576_26 (by decide +kernel)) (wh 8388600 4979704 8 [16,18,19] 8200 j391 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_9 : ∀ s, Pays (ev g8388600) 9 s → 29 ≤ s := arms g8388600 9 29 26 25 (wl 8388600 8387576 9 j392 z8387576_26 (by decide +kernel)) (wh 8388600 4979704 9 [17,19,20] 8200 j393 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_10 : ∀ s, Pays (ev g8388600) 10 s → 29 ≤ s := arms g8388600 10 29 26 25 (wl 8388600 8387576 10 j394 z8387576_26 (by decide +kernel)) (wh 8388600 4979704 10 [18,20,21] 8200 j395 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_11 : ∀ s, Pays (ev g8388600) 11 s → 29 ≤ s := arms g8388600 11 29 25 26 (wl 8388600 7338493 11 j396 z7338493_25 (by decide +kernel)) (wh 8388600 1027068 11 [13,19,21,22] 16392 j397 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_12 : ∀ s, Pays (ev g8388600) 12 s → 29 ≤ s := arms g8388600 12 29 26 25 (wl 8388600 8387576 12 j340 z8387576_26 (by decide +kernel)) (wh 8388600 4979704 12 [14,20,22] 8200 j398 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_13 : ∀ s, Pays (ev g8388600) 13 s → 29 ≤ s := arms g8388600 13 29 26 25 (wl 8388600 8387576 13 j399 z8387576_26 (by decide +kernel)) (wh 8388600 4979704 13 [3,5,11] 16400 j400 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_14 : ∀ s, Pays (ev g8388600) 14 s → 29 ≤ s := arms g8388600 14 29 25 26 (wl 8388600 7338493 14 j401 z7338493_25 (by decide +kernel)) (wh 8388600 1027068 14 [3,4,6,12] 8224 j402 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_15 : ∀ s, Pays (ev g8388600) 15 s → 29 ≤ s := arms g8388600 15 29 26 25 (wl 8388600 8387576 15 j403 z8387576_26 (by decide +kernel)) (wh 8388600 4979704 15 [4,5,7] 8200 j404 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_16 : ∀ s, Pays (ev g8388600) 16 s → 29 ≤ s := arms g8388600 16 29 26 25 (wl 8388600 8387576 16 j405 z8387576_26 (by decide +kernel)) (wh 8388600 4979704 16 [5,6,8] 8200 j406 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_17 : ∀ s, Pays (ev g8388600) 17 s → 29 ≤ s := arms g8388600 17 29 26 25 (wl 8388600 8387576 17 j407 z8387576_26 (by decide +kernel)) (wh 8388600 4979704 17 [6,7,9] 8200 j408 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_18 : ∀ s, Pays (ev g8388600) 18 s → 29 ≤ s := arms g8388600 18 29 25 26 (wl 8388600 7338493 18 j409 z7338493_25 (by decide +kernel)) (wh 8388600 1027068 18 [3,7,8,10] 16400 j410 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_19 : ∀ s, Pays (ev g8388600) 19 s → 29 ≤ s := arms g8388600 19 29 25 26 (wl 8388600 7338493 19 j411 z7338493_25 (by decide +kernel)) (wh 8388600 1027068 19 [4,8,9,11] 8200 j412 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_20 : ∀ s, Pays (ev g8388600) 20 s → 29 ≤ s := arms g8388600 20 29 25 26 (wl 8388600 7338493 20 j413 z7338493_25 (by decide +kernel)) (wh 8388600 1027068 20 [5,9,10,12] 8200 j99 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_21 : ∀ s, Pays (ev g8388600) 21 s → 29 ≤ s := arms g8388600 21 29 26 25 (wl 8388600 8387576 21 j414 z8387576_26 (by decide +kernel)) (wh 8388600 4979704 21 [6,10,11] 8200 j415 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_22 : ∀ s, Pays (ev g8388600) 22 s → 29 ≤ s := arms g8388600 22 29 26 25 (wl 8388600 8387576 22 j416 z8387576_26 (by decide +kernel)) (wh 8388600 4979704 22 [7,11,12] 8200 j417 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z8388600_29 : Bound g8388600 29 := by
  apply fan g8388600 29 ⟨3,depOf _ 3 8192 (wf 8388600 3 8192 (by decide +kernel))⟩ ?_ nf8388600 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((absent (m := 8388600) (p := 0) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 8388600) (p := 1) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 8388600) (p := 2) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 3 b 16400 (wv 8388600 3 b 16400 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 8200 (wv 8388600 4 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 8200 (wv 8388600 5 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 8200 (wv 8388600 6 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 7 b 8200 (wv 8388600 7 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 8 b 8200 (wv 8388600 8 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 9 b 8200 (wv 8388600 9 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 8200 (wv 8388600 10 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 11 b 8200 (wv 8388600 11 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 12 b 8200 (wv 8388600 12 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 13 b 16392 (wv 8388600 13 b 16392 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 8200 (wv 8388600 14 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 15 b 8200 (wv 8388600 15 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 16 b 8200 (wv 8388600 16 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 17 b 8200 (wv 8388600 17 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 8200 (wv 8388600 18 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 8200 (wv 8388600 19 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 8200 (wv 8388600 20 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 21 b 8200 (wv 8388600 21 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 22 b 8200 (wv 8388600 22 b 8200 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 8388600) (p := 23) (by decide +kernel)) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((absent (m := 8388600) (p := 0) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 8388600) (p := 1) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 8388600) (p := 2) (by decide +kernel)) mem)
    · exact a8388600_29_3
    · exact a8388600_29_4
    · exact a8388600_29_5
    · exact a8388600_29_6
    · exact a8388600_29_7
    · exact a8388600_29_8
    · exact a8388600_29_9
    · exact a8388600_29_10
    · exact a8388600_29_11
    · exact a8388600_29_12
    · exact a8388600_29_13
    · exact a8388600_29_14
    · exact a8388600_29_15
    · exact a8388600_29_16
    · exact a8388600_29_17
    · exact a8388600_29_18
    · exact a8388600_29_19
    · exact a8388600_29_20
    · exact a8388600_29_21
    · exact a8388600_29_22
    · exact False.elim ((absent (m := 8388600) (p := 23) (by decide +kernel)) mem)
private theorem z16771581_29 : Bound g16771581 29 := by
  apply two g16771581 20 27 32 32769 (wf 16771581 20 32 (by decide +kernel)) (fun b => wv 16771581 20 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 16771581 8387576 20 j418 z8387576_27 (by decide +kernel))
  · exact (wh 16771581 8384248 20 [5] 32769 j419 z8384248_26 (by decide) (by decide +kernel) (by decide +kernel))
private theorem a12513277_29_0 : ∀ s, Pays (ev g12513277) 0 s → 29 ≤ s := arms g12513277 0 29 27 0 (wl 12513277 12515837 0 j420 z12515837_27 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12513277_29_2 : ∀ s, Pays (ev g12513277) 2 s → 29 ≤ s := arms g12513277 2 29 27 0 (wl 12513277 12515837 2 j421 z12515837_27 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12513277_29_3 : ∀ s, Pays (ev g12513277) 3 s → 29 ≤ s := arms g12513277 3 29 27 0 (wl 12513277 12515837 3 j422 z12515837_27 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12513277_29_4 : ∀ s, Pays (ev g12513277) 4 s → 29 ≤ s := arms g12513277 4 29 27 0 (wl 12513277 12515837 4 j423 z12515837_27 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12513277_29_5 : ∀ s, Pays (ev g12513277) 5 s → 29 ≤ s := arms g12513277 5 29 27 0 (wl 12513277 12515837 5 j424 z12515837_27 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12513277_29_6 : ∀ s, Pays (ev g12513277) 6 s → 29 ≤ s := arms g12513277 6 29 27 0 (wl 12513277 12515837 6 j425 z12515837_27 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12513277_29_7 : ∀ s, Pays (ev g12513277) 7 s → 29 ≤ s := arms g12513277 7 29 26 25 (wl 12513277 12576637 7 j426 z12576637_26 (by decide +kernel)) (wh 12513277 1998332 7 [15,17,18] 2097153 j427 z1998332_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_8 : ∀ s, Pays (ev g12513277) 8 s → 29 ≤ s := arms g12513277 8 29 27 0 (wl 12513277 12515837 8 j428 z12515837_27 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12513277_29_9 : ∀ s, Pays (ev g12513277) 9 s → 29 ≤ s := arms g12513277 9 29 27 0 (wl 12513277 12515837 9 j429 z12515837_27 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12513277_29_10 : ∀ s, Pays (ev g12513277) 10 s → 29 ≤ s := arms g12513277 10 29 27 0 (wl 12513277 12515837 10 j430 z12515837_27 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12513277_29_11 : ∀ s, Pays (ev g12513277) 11 s → 29 ≤ s := arms g12513277 11 29 26 25 (wl 12513277 12576637 11 j431 z12576637_26 (by decide +kernel)) (wh 12513277 1998332 11 [13,19,21] 32769 j432 z1998332_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_13 : ∀ s, Pays (ev g12513277) 13 s → 29 ≤ s := arms g12513277 13 29 26 25 (wl 12513277 6258174 13 j433 z6258174_26 (by decide +kernel)) (wh 12513277 4123384 13 [2,3,5,11] 32769 j434 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_14 : ∀ s, Pays (ev g12513277) 14 s → 29 ≤ s := arms g12513277 14 29 25 26 (wl 12513277 6258684 14 j435 z6258684_25 (by decide +kernel)) (wh 12513277 4124408 14 [3,4,6] 32769 j436 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_15 : ∀ s, Pays (ev g12513277) 15 s → 29 ≤ s := arms g12513277 15 29 26 25 (wl 12513277 6258174 15 j437 z6258174_26 (by decide +kernel)) (wh 12513277 4123384 15 [0,4,5,7] 8196 j438 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_17 : ∀ s, Pays (ev g12513277) 17 s → 29 ≤ s := arms g12513277 17 29 26 25 (wl 12513277 6258174 17 j439 z6258174_26 (by decide +kernel)) (wh 12513277 4123384 17 [2,6,7,9] 32769 j440 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_18 : ∀ s, Pays (ev g12513277) 18 s → 29 ≤ s := arms g12513277 18 29 26 25 (wl 12513277 6258174 18 j441 z6258174_26 (by decide +kernel)) (wh 12513277 4123384 18 [3,7,8,10] 32769 j442 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_19 : ∀ s, Pays (ev g12513277) 19 s → 29 ≤ s := arms g12513277 19 29 26 25 (wl 12513277 6258174 19 j443 z6258174_26 (by decide +kernel)) (wh 12513277 4123384 19 [4,8,9,11] 32769 j444 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_20 : ∀ s, Pays (ev g12513277) 20 s → 29 ≤ s := arms g12513277 20 29 25 26 (wl 12513277 6258684 20 j445 z6258684_25 (by decide +kernel)) (wh 12513277 4124408 20 [5,9,10] 32769 j265 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_21 : ∀ s, Pays (ev g12513277) 21 s → 29 ≤ s := arms g12513277 21 29 26 25 (wl 12513277 6258174 21 j446 z6258174_26 (by decide +kernel)) (wh 12513277 4123384 21 [0,6,10,11] 8196 j447 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_23 : ∀ s, Pays (ev g12513277) 23 s → 29 ≤ s := arms g12513277 23 29 25 26 (wl 12513277 6258684 23 j448 z6258684_25 (by decide +kernel)) (wh 12513277 4124408 23 [0,2,8] 8200 j298 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z12513277_29 : Bound g12513277 29 := by
  apply fan g12513277 29 ⟨0,depOf _ 0 32768 (wf 12513277 0 32768 (by decide +kernel))⟩ ?_ nf12513277 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 8196 (wv 12513277 0 b 8196 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12513277) (p := 1) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 2 b 32769 (wv 12513277 2 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 3 b 32769 (wv 12513277 3 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 32769 (wv 12513277 4 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 32769 (wv 12513277 5 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 32769 (wv 12513277 6 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 7 b 32769 (wv 12513277 7 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 8 b 32769 (wv 12513277 8 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 9 b 32769 (wv 12513277 9 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 32769 (wv 12513277 10 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 11 b 32769 (wv 12513277 11 b 32769 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12513277) (p := 12) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 13 b 32769 (wv 12513277 13 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 32769 (wv 12513277 14 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 15 b 2097153 (wv 12513277 15 b 2097153 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12513277) (p := 16) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 17 b 32769 (wv 12513277 17 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 32769 (wv 12513277 18 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 32769 (wv 12513277 19 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 32769 (wv 12513277 20 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 21 b 32769 (wv 12513277 21 b 32769 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12513277) (p := 22) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 23 b 32769 (wv 12513277 23 b 32769 (by cases b <;> decide +kernel))
  · intro p mem
    fin_cases p
    · exact a12513277_29_0
    · exact False.elim ((absent (m := 12513277) (p := 1) (by decide +kernel)) mem)
    · exact a12513277_29_2
    · exact a12513277_29_3
    · exact a12513277_29_4
    · exact a12513277_29_5
    · exact a12513277_29_6
    · exact a12513277_29_7
    · exact a12513277_29_8
    · exact a12513277_29_9
    · exact a12513277_29_10
    · exact a12513277_29_11
    · exact False.elim ((absent (m := 12513277) (p := 12) (by decide +kernel)) mem)
    · exact a12513277_29_13
    · exact a12513277_29_14
    · exact a12513277_29_15
    · exact False.elim ((absent (m := 12513277) (p := 16) (by decide +kernel)) mem)
    · exact a12513277_29_17
    · exact a12513277_29_18
    · exact a12513277_29_19
    · exact a12513277_29_20
    · exact a12513277_29_21
    · exact False.elim ((absent (m := 12513277) (p := 22) (by decide +kernel)) mem)
    · exact a12513277_29_23
private theorem a8388600_30_3 : ∀ s, Pays (ev g8388600) 3 s → 30 ≤ s := arms g8388600 3 30 27 26 (wl 8388600 8387576 3 j380 z8387576_27 (by decide +kernel)) (wh 8388600 4979704 3 [13,14,18] 32784 j381 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_4 : ∀ s, Pays (ev g8388600) 4 s → 30 ≤ s := arms g8388600 4 30 27 26 (wl 8388600 8387576 4 j382 z8387576_27 (by decide +kernel)) (wh 8388600 4979704 4 [14,15,19] 8200 j383 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_5 : ∀ s, Pays (ev g8388600) 5 s → 30 ≤ s := arms g8388600 5 30 27 26 (wl 8388600 8386552 5 j449 z8386552_27 (by decide +kernel)) (wh 8388600 1027068 5 [13,15,16,20] 16392 j385 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_6 : ∀ s, Pays (ev g8388600) 6 s → 30 ≤ s := arms g8388600 6 30 27 26 (wl 8388600 8386552 6 j450 z8386552_27 (by decide +kernel)) (wh 8388600 1027068 6 [14,16,17,21] 8200 j387 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_7 : ∀ s, Pays (ev g8388600) 7 s → 30 ≤ s := arms g8388600 7 30 27 26 (wl 8388600 8386552 7 j451 z8386552_27 (by decide +kernel)) (wh 8388600 1027068 7 [15,17,18,22] 8200 j389 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_8 : ∀ s, Pays (ev g8388600) 8 s → 30 ≤ s := arms g8388600 8 30 27 26 (wl 8388600 8387576 8 j390 z8387576_27 (by decide +kernel)) (wh 8388600 4979704 8 [16,18,19] 8200 j391 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_9 : ∀ s, Pays (ev g8388600) 9 s → 30 ≤ s := arms g8388600 9 30 27 26 (wl 8388600 8387576 9 j392 z8387576_27 (by decide +kernel)) (wh 8388600 4979704 9 [17,19,20] 8200 j393 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_10 : ∀ s, Pays (ev g8388600) 10 s → 30 ≤ s := arms g8388600 10 30 27 26 (wl 8388600 8387576 10 j394 z8387576_27 (by decide +kernel)) (wh 8388600 4979704 10 [18,20,21] 8200 j395 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_11 : ∀ s, Pays (ev g8388600) 11 s → 30 ≤ s := arms g8388600 11 30 27 26 (wl 8388600 8386552 11 j452 z8386552_27 (by decide +kernel)) (wh 8388600 1027068 11 [13,19,21,22] 16392 j397 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_12 : ∀ s, Pays (ev g8388600) 12 s → 30 ≤ s := arms g8388600 12 30 27 26 (wl 8388600 8387576 12 j340 z8387576_27 (by decide +kernel)) (wh 8388600 4979704 12 [14,20,22] 8200 j398 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_13 : ∀ s, Pays (ev g8388600) 13 s → 30 ≤ s := arms g8388600 13 30 27 26 (wl 8388600 8387576 13 j399 z8387576_27 (by decide +kernel)) (wh 8388600 4979704 13 [3,5,11] 16400 j400 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_14 : ∀ s, Pays (ev g8388600) 14 s → 30 ≤ s := arms g8388600 14 30 27 26 (wl 8388600 8386552 14 j453 z8386552_27 (by decide +kernel)) (wh 8388600 1027068 14 [3,4,6,12] 8224 j402 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_15 : ∀ s, Pays (ev g8388600) 15 s → 30 ≤ s := arms g8388600 15 30 27 26 (wl 8388600 8387576 15 j403 z8387576_27 (by decide +kernel)) (wh 8388600 4979704 15 [4,5,7] 8200 j404 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_16 : ∀ s, Pays (ev g8388600) 16 s → 30 ≤ s := arms g8388600 16 30 27 26 (wl 8388600 8387576 16 j405 z8387576_27 (by decide +kernel)) (wh 8388600 4979704 16 [5,6,8] 8200 j406 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_17 : ∀ s, Pays (ev g8388600) 17 s → 30 ≤ s := arms g8388600 17 30 27 26 (wl 8388600 8387576 17 j407 z8387576_27 (by decide +kernel)) (wh 8388600 4979704 17 [6,7,9] 8200 j408 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_18 : ∀ s, Pays (ev g8388600) 18 s → 30 ≤ s := arms g8388600 18 30 27 26 (wl 8388600 8386552 18 j454 z8386552_27 (by decide +kernel)) (wh 8388600 1027068 18 [3,7,8,10] 16400 j410 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_19 : ∀ s, Pays (ev g8388600) 19 s → 30 ≤ s := arms g8388600 19 30 27 26 (wl 8388600 8386552 19 j455 z8386552_27 (by decide +kernel)) (wh 8388600 1027068 19 [4,8,9,11] 8200 j412 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_20 : ∀ s, Pays (ev g8388600) 20 s → 30 ≤ s := arms g8388600 20 30 27 26 (wl 8388600 8386552 20 j456 z8386552_27 (by decide +kernel)) (wh 8388600 1027068 20 [5,9,10,12] 8200 j99 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_21 : ∀ s, Pays (ev g8388600) 21 s → 30 ≤ s := arms g8388600 21 30 27 26 (wl 8388600 8387576 21 j414 z8387576_27 (by decide +kernel)) (wh 8388600 4979704 21 [6,10,11] 8200 j415 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_22 : ∀ s, Pays (ev g8388600) 22 s → 30 ≤ s := arms g8388600 22 30 27 26 (wl 8388600 8387576 22 j416 z8387576_27 (by decide +kernel)) (wh 8388600 4979704 22 [7,11,12] 8200 j417 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z8388600_30 : Bound g8388600 30 := by
  apply fan g8388600 30 ⟨3,depOf _ 3 8192 (wf 8388600 3 8192 (by decide +kernel))⟩ ?_ nf8388600 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((absent (m := 8388600) (p := 0) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 8388600) (p := 1) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 8388600) (p := 2) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 3 b 16400 (wv 8388600 3 b 16400 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 8200 (wv 8388600 4 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 8200 (wv 8388600 5 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 8200 (wv 8388600 6 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 7 b 8200 (wv 8388600 7 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 8 b 8200 (wv 8388600 8 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 9 b 8200 (wv 8388600 9 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 8200 (wv 8388600 10 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 11 b 8200 (wv 8388600 11 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 12 b 8200 (wv 8388600 12 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 13 b 16392 (wv 8388600 13 b 16392 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 8200 (wv 8388600 14 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 15 b 8200 (wv 8388600 15 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 16 b 8200 (wv 8388600 16 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 17 b 8200 (wv 8388600 17 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 8200 (wv 8388600 18 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 8200 (wv 8388600 19 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 8200 (wv 8388600 20 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 21 b 8200 (wv 8388600 21 b 8200 (by cases b <;> decide +kernel))
    · exact ncOf _ 22 b 8200 (wv 8388600 22 b 8200 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 8388600) (p := 23) (by decide +kernel)) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((absent (m := 8388600) (p := 0) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 8388600) (p := 1) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 8388600) (p := 2) (by decide +kernel)) mem)
    · exact a8388600_30_3
    · exact a8388600_30_4
    · exact a8388600_30_5
    · exact a8388600_30_6
    · exact a8388600_30_7
    · exact a8388600_30_8
    · exact a8388600_30_9
    · exact a8388600_30_10
    · exact a8388600_30_11
    · exact a8388600_30_12
    · exact a8388600_30_13
    · exact a8388600_30_14
    · exact a8388600_30_15
    · exact a8388600_30_16
    · exact a8388600_30_17
    · exact a8388600_30_18
    · exact a8388600_30_19
    · exact a8388600_30_20
    · exact a8388600_30_21
    · exact a8388600_30_22
    · exact False.elim ((absent (m := 8388600) (p := 23) (by decide +kernel)) mem)
private theorem z16772093_29 : Bound g16772093 29 := one g16772093 0 false 27 32768 8196 (wf 16772093 0 32768 (by decide +kernel)) (wv 16772093 0 false 8196 (by decide +kernel)) (wl 16772093 16772085 0 j457 z16772085_28 (by decide +kernel))
private theorem z12581885_29 : Bound g12581885 29 := one g12581885 0 false 27 32768 8196 (wf 12581885 0 32768 (by decide +kernel)) (wv 12581885 0 false 8196 (by decide +kernel)) (wl 12581885 12581373 0 j458 z12581373_28 (by decide +kernel))
private theorem z16772861_29 : Bound g16772861 29 := one g16772861 3 false 27 8192 32769 (wf 16772861 3 8192 (by decide +kernel)) (wv 16772861 3 false 32769 (by decide +kernel)) (wl 16772861 16771837 3 j459 z16771837_28 (by decide +kernel))
private theorem z16770047_29 : Bound g16770047 29 := one g16770047 0 false 27 32768 65538 (wf 16770047 0 32768 (by decide +kernel)) (wv 16770047 0 false 65538 (by decide +kernel)) (wl 16770047 16769535 0 j460 z16769535_28 (by decide +kernel))
private theorem z16771069_29 : Bound g16771069 29 := one g16771069 0 false 27 32768 8196 (wf 16771069 0 32768 (by decide +kernel)) (wv 16771069 0 false 8196 (by decide +kernel)) (wl 16771069 16770045 0 j461 z16770045_28 (by decide +kernel))
private theorem z16770815_29 : Bound g16770815 29 := one g16770815 0 false 27 32768 65538 (wf 16770815 0 32768 (by decide +kernel)) (wv 16770815 0 false 65538 (by decide +kernel)) (wl 16770815 16769983 0 j462 z16769983_28 (by decide +kernel))
private theorem z8384509_29 : Bound g8384509 29 := one g8384509 0 false 27 32768 8196 (wf 8384509 0 32768 (by decide +kernel)) (wv 8384509 0 false 8196 (by decide +kernel)) (wl 8384509 8384505 0 j463 z8384505_28 (by decide +kernel))
private theorem z8388601_30 : Bound g8388601 30 := one g8388601 0 false 28 32768 8200 (wf 8388601 0 32768 (by decide +kernel)) (wv 8388601 0 false 8200 (by decide +kernel)) (wl 8388601 8388600 0 j464 z8388600_29 (by decide +kernel))
private theorem a12517373_30_0 : ∀ s, Pays (ev g12517373) 0 s → 30 ≤ s := arms g12517373 0 30 28 0 (wl 12517373 12516349 0 j465 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_2 : ∀ s, Pays (ev g12517373) 2 s → 30 ≤ s := arms g12517373 2 30 28 0 (wl 12517373 12516349 2 j466 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_3 : ∀ s, Pays (ev g12517373) 3 s → 30 ≤ s := arms g12517373 3 30 28 0 (wl 12517373 12516349 3 j467 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_4 : ∀ s, Pays (ev g12517373) 4 s → 30 ≤ s := arms g12517373 4 30 28 0 (wl 12517373 12516349 4 j468 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_5 : ∀ s, Pays (ev g12517373) 5 s → 30 ≤ s := arms g12517373 5 30 28 0 (wl 12517373 12516349 5 j469 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_6 : ∀ s, Pays (ev g12517373) 6 s → 30 ≤ s := arms g12517373 6 30 28 0 (wl 12517373 12516349 6 j470 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_7 : ∀ s, Pays (ev g12517373) 7 s → 30 ≤ s := arms g12517373 7 30 28 0 (wl 12517373 12516349 7 j471 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_8 : ∀ s, Pays (ev g12517373) 8 s → 30 ≤ s := arms g12517373 8 30 28 0 (wl 12517373 12516349 8 j472 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_9 : ∀ s, Pays (ev g12517373) 9 s → 30 ≤ s := arms g12517373 9 30 28 0 (wl 12517373 12516349 9 j473 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_10 : ∀ s, Pays (ev g12517373) 10 s → 30 ≤ s := arms g12517373 10 30 28 0 (wl 12517373 12516349 10 j474 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_11 : ∀ s, Pays (ev g12517373) 11 s → 30 ≤ s := arms g12517373 11 30 28 0 (wl 12517373 12516349 11 j475 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_12 : ∀ s, Pays (ev g12517373) 12 s → 30 ≤ s := arms g12517373 12 30 28 0 (wl 12517373 12516349 12 j476 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_13 : ∀ s, Pays (ev g12517373) 13 s → 30 ≤ s := arms g12517373 13 30 26 27 (wl 12517373 4128765 13 j477 z4128765_26 (by decide +kernel)) (wh 12517373 4124408 13 [2,3,5,11] 32769 j478 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_30_14 : ∀ s, Pays (ev g12517373) 14 s → 30 ≤ s := arms g12517373 14 30 26 27 (wl 12517373 4128765 14 j479 z4128765_26 (by decide +kernel)) (wh 12517373 4124408 14 [3,4,6,12] 32769 j436 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_30_15 : ∀ s, Pays (ev g12517373) 15 s → 30 ≤ s := arms g12517373 15 30 26 27 (wl 12517373 4128765 15 j480 z4128765_26 (by decide +kernel)) (wh 12517373 4124408 15 [0,4,5,7] 8196 j481 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_30_17 : ∀ s, Pays (ev g12517373) 17 s → 30 ≤ s := arms g12517373 17 30 26 27 (wl 12517373 4128765 17 j482 z4128765_26 (by decide +kernel)) (wh 12517373 4124408 17 [2,6,7,9] 32769 j483 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_30_18 : ∀ s, Pays (ev g12517373) 18 s → 30 ≤ s := arms g12517373 18 30 26 27 (wl 12517373 4128765 18 j484 z4128765_26 (by decide +kernel)) (wh 12517373 4124408 18 [3,7,8,10] 32769 j485 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_30_19 : ∀ s, Pays (ev g12517373) 19 s → 30 ≤ s := arms g12517373 19 30 26 27 (wl 12517373 4128765 19 j486 z4128765_26 (by decide +kernel)) (wh 12517373 4124408 19 [4,8,9,11] 32769 j487 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_30_20 : ∀ s, Pays (ev g12517373) 20 s → 30 ≤ s := arms g12517373 20 30 26 27 (wl 12517373 4128765 20 j488 z4128765_26 (by decide +kernel)) (wh 12517373 4124408 20 [5,9,10,12] 32769 j265 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_30_21 : ∀ s, Pays (ev g12517373) 21 s → 30 ≤ s := arms g12517373 21 30 26 27 (wl 12517373 4128765 21 j489 z4128765_26 (by decide +kernel)) (wh 12517373 4124408 21 [0,6,10,11] 8196 j490 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_30_23 : ∀ s, Pays (ev g12517373) 23 s → 30 ≤ s := arms g12517373 23 30 26 27 (wl 12517373 4128765 23 j491 z4128765_26 (by decide +kernel)) (wh 12517373 4124408 23 [0,2,8,12] 8200 j298 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z12517373_30 : Bound g12517373 30 := by
  apply fan g12517373 30 ⟨0,depOf _ 0 32768 (wf 12517373 0 32768 (by decide +kernel))⟩ ?_ nf12517373 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 8196 (wv 12517373 0 b 8196 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12517373) (p := 1) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 2 b 32769 (wv 12517373 2 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 3 b 32769 (wv 12517373 3 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 32769 (wv 12517373 4 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 32769 (wv 12517373 5 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 32769 (wv 12517373 6 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 7 b 32769 (wv 12517373 7 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 8 b 32769 (wv 12517373 8 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 9 b 32769 (wv 12517373 9 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 32769 (wv 12517373 10 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 11 b 32769 (wv 12517373 11 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 12 b 32769 (wv 12517373 12 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 13 b 32769 (wv 12517373 13 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 32769 (wv 12517373 14 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 15 b 2097153 (wv 12517373 15 b 2097153 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12517373) (p := 16) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 17 b 32769 (wv 12517373 17 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 32769 (wv 12517373 18 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 32769 (wv 12517373 19 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 32769 (wv 12517373 20 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 21 b 32769 (wv 12517373 21 b 32769 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12517373) (p := 22) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 23 b 32769 (wv 12517373 23 b 32769 (by cases b <;> decide +kernel))
  · intro p mem
    fin_cases p
    · exact a12517373_30_0
    · exact False.elim ((absent (m := 12517373) (p := 1) (by decide +kernel)) mem)
    · exact a12517373_30_2
    · exact a12517373_30_3
    · exact a12517373_30_4
    · exact a12517373_30_5
    · exact a12517373_30_6
    · exact a12517373_30_7
    · exact a12517373_30_8
    · exact a12517373_30_9
    · exact a12517373_30_10
    · exact a12517373_30_11
    · exact a12517373_30_12
    · exact a12517373_30_13
    · exact a12517373_30_14
    · exact a12517373_30_15
    · exact False.elim ((absent (m := 12517373) (p := 16) (by decide +kernel)) mem)
    · exact a12517373_30_17
    · exact a12517373_30_18
    · exact a12517373_30_19
    · exact a12517373_30_20
    · exact a12517373_30_21
    · exact False.elim ((absent (m := 12517373) (p := 22) (by decide +kernel)) mem)
    · exact a12517373_30_23
private theorem z16772093_30 : Bound g16772093 30 := one g16772093 9 false 28 131072 32769 (wf 16772093 9 131072 (by decide +kernel)) (wv 16772093 9 false 32769 (by decide +kernel)) (wl 16772093 16771581 9 j492 z16771581_29 (by decide +kernel))
private theorem z16770943_30 : Bound g16770943 30 := by
  apply two g16770943 22 28 2 32769 (wf 16770943 22 2 (by decide +kernel)) (fun b => wv 16770943 22 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 16770943 12576639 22 j493 z12576639_28 (by decide +kernel))
  · exact (wh 16770943 12576637 22 [1] 32769 j494 z12576637_27 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z7339775_30 : Bound g7339775 30 := by
  apply two g7339775 1 28 65536 32769 (wf 7339775 1 65536 (by decide +kernel)) (fun b => wv 7339775 1 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 7339775 7339773 1 j495 z7339773_28 (by decide +kernel))
  · exact (wh 7339775 3079933 1 [16,22] 32769 j496 z3079933_26 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z12582653_30 : Bound g12582653 30 := one g12582653 16 false 28 32 32769 (wf 12582653 16 32 (by decide +kernel)) (wv 12582653 16 false 32769 (by decide +kernel)) (wl 12582653 12513277 16 j497 z12513277_29 (by decide +kernel))
private theorem z12577791_30 : Bound g12577791 30 := by
  apply two g12577791 1 28 65536 32769 (wf 12577791 1 65536 (by decide +kernel)) (fun b => wv 12577791 1 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 12577791 12581373 1 j498 z12581373_28 (by decide +kernel))
  · exact (wh 12577791 12515837 1 [16] 32769 j430 z12515837_27 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8388601_31 : Bound g8388601 31 := one g8388601 0 false 29 32768 8200 (wf 8388601 0 32768 (by decide +kernel)) (wv 8388601 0 false 8200 (by decide +kernel)) (wl 8388601 8388600 0 j464 z8388600_30 (by decide +kernel))
private theorem a12517373_31_0 : ∀ s, Pays (ev g12517373) 0 s → 31 ≤ s := arms g12517373 0 31 28 27 (wl 12517373 12516349 0 j465 z12516349_28 (by decide +kernel)) (wh 12517373 1998844 0 [15,21,23] 8196 j361 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_2 : ∀ s, Pays (ev g12517373) 2 s → 31 ≤ s := arms g12517373 2 31 28 27 (wl 12517373 12516349 2 j466 z12516349_28 (by decide +kernel)) (wh 12517373 1998844 2 [13,17,23] 32769 j499 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_3 : ∀ s, Pays (ev g12517373) 3 s → 31 ≤ s := arms g12517373 3 31 28 27 (wl 12517373 12516349 3 j467 z12516349_28 (by decide +kernel)) (wh 12517373 1998844 3 [13,14,18] 32769 j500 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_4 : ∀ s, Pays (ev g12517373) 4 s → 31 ≤ s := arms g12517373 4 31 28 27 (wl 12517373 12516349 4 j468 z12516349_28 (by decide +kernel)) (wh 12517373 1998844 4 [14,15,19] 2097153 j501 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_5 : ∀ s, Pays (ev g12517373) 5 s → 31 ≤ s := arms g12517373 5 31 28 27 (wl 12517373 12516349 5 j469 z12516349_28 (by decide +kernel)) (wh 12517373 1998844 5 [13,15,20] 2097153 j502 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_6 : ∀ s, Pays (ev g12517373) 6 s → 31 ≤ s := arms g12517373 6 31 28 27 (wl 12517373 12516349 6 j470 z12516349_28 (by decide +kernel)) (wh 12517373 1998844 6 [14,17,21] 32769 j503 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_7 : ∀ s, Pays (ev g12517373) 7 s → 31 ≤ s := arms g12517373 7 31 28 27 (wl 12517373 12516349 7 j471 z12516349_28 (by decide +kernel)) (wh 12517373 1998844 7 [15,17,18] 2097153 j504 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_8 : ∀ s, Pays (ev g12517373) 8 s → 31 ≤ s := arms g12517373 8 31 28 27 (wl 12517373 12516349 8 j472 z12516349_28 (by decide +kernel)) (wh 12517373 1998844 8 [18,19,23] 32769 j505 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_9 : ∀ s, Pays (ev g12517373) 9 s → 31 ≤ s := arms g12517373 9 31 28 27 (wl 12517373 12516349 9 j473 z12516349_28 (by decide +kernel)) (wh 12517373 1998844 9 [17,19,20] 32769 j506 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_10 : ∀ s, Pays (ev g12517373) 10 s → 31 ≤ s := arms g12517373 10 31 28 27 (wl 12517373 12516349 10 j474 z12516349_28 (by decide +kernel)) (wh 12517373 1998844 10 [18,20,21] 32769 j507 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_11 : ∀ s, Pays (ev g12517373) 11 s → 31 ≤ s := arms g12517373 11 31 28 27 (wl 12517373 12516349 11 j475 z12516349_28 (by decide +kernel)) (wh 12517373 1998844 11 [13,19,21] 32769 j508 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_12 : ∀ s, Pays (ev g12517373) 12 s → 31 ≤ s := arms g12517373 12 31 28 27 (wl 12517373 12516349 12 j476 z12516349_28 (by decide +kernel)) (wh 12517373 1998844 12 [14,20,23] 32769 j509 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_13 : ∀ s, Pays (ev g12517373) 13 s → 31 ≤ s := arms g12517373 13 31 28 27 (wl 12517373 6258686 13 j510 z6258686_28 (by decide +kernel)) (wh 12517373 4124408 13 [2,3,5,11] 32769 j478 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_14 : ∀ s, Pays (ev g12517373) 14 s → 31 ≤ s := arms g12517373 14 31 28 27 (wl 12517373 6258686 14 j511 z6258686_28 (by decide +kernel)) (wh 12517373 4124408 14 [3,4,6,12] 32769 j436 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_15 : ∀ s, Pays (ev g12517373) 15 s → 31 ≤ s := arms g12517373 15 31 28 27 (wl 12517373 6258686 15 j512 z6258686_28 (by decide +kernel)) (wh 12517373 4124408 15 [0,4,5,7] 8196 j481 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_17 : ∀ s, Pays (ev g12517373) 17 s → 31 ≤ s := arms g12517373 17 31 28 27 (wl 12517373 6258686 17 j513 z6258686_28 (by decide +kernel)) (wh 12517373 4124408 17 [2,6,7,9] 32769 j483 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_18 : ∀ s, Pays (ev g12517373) 18 s → 31 ≤ s := arms g12517373 18 31 28 27 (wl 12517373 6258686 18 j514 z6258686_28 (by decide +kernel)) (wh 12517373 4124408 18 [3,7,8,10] 32769 j485 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_19 : ∀ s, Pays (ev g12517373) 19 s → 31 ≤ s := arms g12517373 19 31 28 27 (wl 12517373 6258686 19 j515 z6258686_28 (by decide +kernel)) (wh 12517373 4124408 19 [4,8,9,11] 32769 j487 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_20 : ∀ s, Pays (ev g12517373) 20 s → 31 ≤ s := arms g12517373 20 31 28 27 (wl 12517373 6258686 20 j516 z6258686_28 (by decide +kernel)) (wh 12517373 4124408 20 [5,9,10,12] 32769 j265 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_21 : ∀ s, Pays (ev g12517373) 21 s → 31 ≤ s := arms g12517373 21 31 28 27 (wl 12517373 6258686 21 j517 z6258686_28 (by decide +kernel)) (wh 12517373 4124408 21 [0,6,10,11] 8196 j490 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_23 : ∀ s, Pays (ev g12517373) 23 s → 31 ≤ s := arms g12517373 23 31 28 27 (wl 12517373 6258686 23 j518 z6258686_28 (by decide +kernel)) (wh 12517373 4124408 23 [0,2,8,12] 8200 j298 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z12517373_31 : Bound g12517373 31 := by
  apply fan g12517373 31 ⟨0,depOf _ 0 32768 (wf 12517373 0 32768 (by decide +kernel))⟩ ?_ nf12517373 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 8196 (wv 12517373 0 b 8196 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12517373) (p := 1) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 2 b 32769 (wv 12517373 2 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 3 b 32769 (wv 12517373 3 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 32769 (wv 12517373 4 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 32769 (wv 12517373 5 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 32769 (wv 12517373 6 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 7 b 32769 (wv 12517373 7 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 8 b 32769 (wv 12517373 8 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 9 b 32769 (wv 12517373 9 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 32769 (wv 12517373 10 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 11 b 32769 (wv 12517373 11 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 12 b 32769 (wv 12517373 12 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 13 b 32769 (wv 12517373 13 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 32769 (wv 12517373 14 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 15 b 2097153 (wv 12517373 15 b 2097153 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12517373) (p := 16) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 17 b 32769 (wv 12517373 17 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 32769 (wv 12517373 18 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 32769 (wv 12517373 19 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 32769 (wv 12517373 20 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 21 b 32769 (wv 12517373 21 b 32769 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 12517373) (p := 22) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 23 b 32769 (wv 12517373 23 b 32769 (by cases b <;> decide +kernel))
  · intro p mem
    fin_cases p
    · exact a12517373_31_0
    · exact False.elim ((absent (m := 12517373) (p := 1) (by decide +kernel)) mem)
    · exact a12517373_31_2
    · exact a12517373_31_3
    · exact a12517373_31_4
    · exact a12517373_31_5
    · exact a12517373_31_6
    · exact a12517373_31_7
    · exact a12517373_31_8
    · exact a12517373_31_9
    · exact a12517373_31_10
    · exact a12517373_31_11
    · exact a12517373_31_12
    · exact a12517373_31_13
    · exact a12517373_31_14
    · exact a12517373_31_15
    · exact False.elim ((absent (m := 12517373) (p := 16) (by decide +kernel)) mem)
    · exact a12517373_31_17
    · exact a12517373_31_18
    · exact a12517373_31_19
    · exact a12517373_31_20
    · exact a12517373_31_21
    · exact False.elim ((absent (m := 12517373) (p := 22) (by decide +kernel)) mem)
    · exact a12517373_31_23
private theorem z16773117_30 : Bound g16773117 30 := one g16773117 0 false 28 32768 8196 (wf 16773117 0 32768 (by decide +kernel)) (wv 16773117 0 false 8196 (by decide +kernel)) (wl 16773117 16772093 0 j519 z16772093_29 (by decide +kernel))
private theorem z12582909_30 : Bound g12582909 30 := one g12582909 0 false 28 32768 8196 (wf 12582909 0 32768 (by decide +kernel)) (wv 12582909 0 false 8196 (by decide +kernel)) (wl 12582909 12581885 0 j520 z12581885_29 (by decide +kernel))
private theorem z16776189_31 : Bound g16776189 31 := one g16776189 0 false 29 32768 8196 (wf 16776189 0 32768 (by decide +kernel)) (wv 16776189 0 false 8196 (by decide +kernel)) (wl 16776189 8388601 0 j521 z8388601_30 (by decide +kernel))
private theorem z8388605_31 : Bound g8388605 31 := one g8388605 0 false 29 32768 8196 (wf 8388605 0 32768 (by decide +kernel)) (wv 8388605 0 false 8196 (by decide +kernel)) (wl 8388605 8388601 0 j522 z8388601_30 (by decide +kernel))
private theorem z16772095_31 : Bound g16772095 31 := by
  apply two g16772095 1 29 65536 32769 (wf 16772095 1 65536 (by decide +kernel)) (fun b => wv 16772095 1 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 16772095 16772093 1 j523 z16772093_29 (by decide +kernel))
  · exact (wh 16772095 12515837 1 [16,22] 32769 j430 z12515837_27 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z16773117_31 : Bound g16773117 31 := one g16773117 0 false 29 32768 8196 (wf 16773117 0 32768 (by decide +kernel)) (wv 16773117 0 false 8196 (by decide +kernel)) (wl 16773117 16772093 0 j519 z16772093_30 (by decide +kernel))
private theorem z16772863_31 : Bound g16772863 31 := by
  apply two g16772863 1 29 65536 32769 (wf 16772863 1 65536 (by decide +kernel)) (fun b => wv 16772863 1 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 16772863 16772861 1 j524 z16772861_29 (by decide +kernel))
  · exact (wh 16772863 12515837 1 [16,22] 32769 j428 z12515837_27 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8386559_31 : Bound g8386559 31 := one g8386559 19 false 29 16 32769 (wf 8386559 19 16 (by decide +kernel)) (wv 8386559 19 false 32769 (by decide +kernel)) (wl 8386559 7339775 19 j525 z7339775_30 (by decide +kernel))
private theorem z8384511_31 : Bound g8384511 31 := by
  apply two g8384511 1 29 65536 32769 (wf 8384511 1 65536 (by decide +kernel)) (fun b => wv 8384511 1 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 8384511 8384509 1 j526 z8384509_29 (by decide +kernel))
  · exact (wh 8384511 4124669 1 [16,22] 32769 j527 z4124669_27 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z12578815_31 : Bound g12578815 31 := one g12578815 0 false 29 32768 65538 (wf 12578815 0 32768 (by decide +kernel)) (wv 12578815 0 false 65538 (by decide +kernel)) (wl 12578815 12577791 0 j528 z12577791_30 (by decide +kernel))
private theorem z16775679_32 : Bound g16775679 32 := one g16775679 1 false 30 65536 32769 (wf 16775679 1 65536 (by decide +kernel)) (wv 16775679 1 false 32769 (by decide +kernel)) (wl 16775679 8388601 1 j529 z8388601_31 (by decide +kernel))
private theorem a16771071_32_0 : ∀ s, Pays (ev g16771071) 0 s → 32 ≤ s := arms g16771071 0 32 29 28 (wl 16771071 16770047 0 j530 z16770047_29 (by decide +kernel)) (wh 16771071 6252542 0 [15,21,23] 65538 j531 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_1 : ∀ s, Pays (ev g16771071) 1 s → 32 ≤ s := arms g16771071 1 32 29 28 (wl 16771071 16771069 1 j532 z16771069_29 (by decide +kernel)) (wh 16771071 12576637 1 [16,22] 32769 j431 z12576637_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_2 : ∀ s, Pays (ev g16771071) 2 s → 32 ≤ s := arms g16771071 2 32 29 28 (wl 16771071 16770047 2 j533 z16770047_29 (by decide +kernel)) (wh 16771071 6252542 2 [13,17,23] 32769 j534 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_3 : ∀ s, Pays (ev g16771071) 3 s → 32 ≤ s := arms g16771071 3 32 29 28 (wl 16771071 16770047 3 j535 z16770047_29 (by decide +kernel)) (wh 16771071 6252542 3 [13,14,18] 32769 j536 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_4 : ∀ s, Pays (ev g16771071) 4 s → 32 ≤ s := arms g16771071 4 32 29 28 (wl 16771071 16770047 4 j537 z16770047_29 (by decide +kernel)) (wh 16771071 6252542 4 [14,15,19] 2097153 j538 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_5 : ∀ s, Pays (ev g16771071) 5 s → 32 ≤ s := arms g16771071 5 32 29 28 (wl 16771071 16770815 5 j539 z16770815_29 (by decide +kernel)) (wh 16771071 3124927 5 [13,15,16,20] 2097153 j540 z3124927_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_6 : ∀ s, Pays (ev g16771071) 6 s → 32 ≤ s := arms g16771071 6 32 29 28 (wl 16771071 16770815 6 j541 z16770815_29 (by decide +kernel)) (wh 16771071 3124927 6 [14,16,17,21] 32769 j542 z3124927_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_7 : ∀ s, Pays (ev g16771071) 7 s → 32 ≤ s := arms g16771071 7 32 30 0 (wl 16771071 16770943 7 j543 z16770943_30 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16771071_32_8 : ∀ s, Pays (ev g16771071) 8 s → 32 ≤ s := arms g16771071 8 32 29 28 (wl 16771071 16770815 8 j544 z16770815_29 (by decide +kernel)) (wh 16771071 3124927 8 [16,18,19,23] 32769 j545 z3124927_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_9 : ∀ s, Pays (ev g16771071) 9 s → 32 ≤ s := arms g16771071 9 32 29 28 (wl 16771071 16770047 9 j546 z16770047_29 (by decide +kernel)) (wh 16771071 6252542 9 [17,19,20] 32769 j547 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_10 : ∀ s, Pays (ev g16771071) 10 s → 32 ≤ s := arms g16771071 10 32 29 28 (wl 16771071 16770047 10 j548 z16770047_29 (by decide +kernel)) (wh 16771071 6252542 10 [18,20,21] 32769 j549 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_13 : ∀ s, Pays (ev g16771071) 13 s → 32 ≤ s := arms g16771071 13 32 29 28 (wl 16771071 16770047 13 j550 z16770047_29 (by decide +kernel)) (wh 16771071 6252542 13 [2,3,5] 32769 j551 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_14 : ∀ s, Pays (ev g16771071) 14 s → 32 ≤ s := arms g16771071 14 32 29 28 (wl 16771071 16770047 14 j552 z16770047_29 (by decide +kernel)) (wh 16771071 6252542 14 [3,4,6] 32769 j553 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_15 : ∀ s, Pays (ev g16771071) 15 s → 32 ≤ s := arms g16771071 15 32 29 28 (wl 16771071 16770815 15 j554 z16770815_29 (by decide +kernel)) (wh 16771071 3124927 15 [0,4,5,7] 65538 j555 z3124927_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_16 : ∀ s, Pays (ev g16771071) 16 s → 32 ≤ s := arms g16771071 16 32 30 0 (wl 16771071 16770943 16 j556 z16770943_30 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16771071_32_17 : ∀ s, Pays (ev g16771071) 17 s → 32 ≤ s := arms g16771071 17 32 29 28 (wl 16771071 16770815 17 j557 z16770815_29 (by decide +kernel)) (wh 16771071 3124927 17 [2,6,7,9] 32769 j558 z3124927_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_18 : ∀ s, Pays (ev g16771071) 18 s → 32 ≤ s := arms g16771071 18 32 29 28 (wl 16771071 16770815 18 j559 z16770815_29 (by decide +kernel)) (wh 16771071 3124927 18 [3,7,8,10] 32769 j560 z3124927_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_19 : ∀ s, Pays (ev g16771071) 19 s → 32 ≤ s := arms g16771071 19 32 29 28 (wl 16771071 16770047 19 j561 z16770047_29 (by decide +kernel)) (wh 16771071 6252542 19 [4,8,9] 32769 j562 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_20 : ∀ s, Pays (ev g16771071) 20 s → 32 ≤ s := arms g16771071 20 32 29 28 (wl 16771071 16770047 20 j563 z16770047_29 (by decide +kernel)) (wh 16771071 6252542 20 [5,9,10] 32769 j564 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_21 : ∀ s, Pays (ev g16771071) 21 s → 32 ≤ s := arms g16771071 21 32 29 28 (wl 16771071 16770047 21 j565 z16770047_29 (by decide +kernel)) (wh 16771071 6252542 21 [0,6,10] 65538 j566 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_22 : ∀ s, Pays (ev g16771071) 22 s → 32 ≤ s := arms g16771071 22 32 29 28 (wl 16771071 16771069 22 j567 z16771069_29 (by decide +kernel)) (wh 16771071 12576637 22 [1,7] 32769 j494 z12576637_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_23 : ∀ s, Pays (ev g16771071) 23 s → 32 ≤ s := arms g16771071 23 32 29 28 (wl 16771071 16770047 23 j568 z16770047_29 (by decide +kernel)) (wh 16771071 6252542 23 [0,2,8] 65538 j313 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z16771071_32 : Bound g16771071 32 := by
  apply fan g16771071 32 ⟨0,depOf _ 0 32768 (wf 16771071 0 32768 (by decide +kernel))⟩ ?_ nf16771071 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 65538 (wv 16771071 0 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 1 b 32769 (wv 16771071 1 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 2 b 32769 (wv 16771071 2 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 3 b 32769 (wv 16771071 3 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 32769 (wv 16771071 4 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 32769 (wv 16771071 5 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 32769 (wv 16771071 6 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 7 b 32769 (wv 16771071 7 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 8 b 32769 (wv 16771071 8 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 9 b 32769 (wv 16771071 9 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 32769 (wv 16771071 10 b 32769 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 16771071) (p := 11) (by decide +kernel)) (active _ _ dep))
    · exact False.elim ((absent (m := 16771071) (p := 12) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 13 b 32769 (wv 16771071 13 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 32769 (wv 16771071 14 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 15 b 2097153 (wv 16771071 15 b 2097153 (by cases b <;> decide +kernel))
    · exact ncOf _ 16 b 32769 (wv 16771071 16 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 17 b 32769 (wv 16771071 17 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 32769 (wv 16771071 18 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 32769 (wv 16771071 19 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 32769 (wv 16771071 20 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 21 b 32769 (wv 16771071 21 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 22 b 32769 (wv 16771071 22 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 23 b 32769 (wv 16771071 23 b 32769 (by cases b <;> decide +kernel))
  · intro p mem
    fin_cases p
    · exact a16771071_32_0
    · exact a16771071_32_1
    · exact a16771071_32_2
    · exact a16771071_32_3
    · exact a16771071_32_4
    · exact a16771071_32_5
    · exact a16771071_32_6
    · exact a16771071_32_7
    · exact a16771071_32_8
    · exact a16771071_32_9
    · exact a16771071_32_10
    · exact False.elim ((absent (m := 16771071) (p := 11) (by decide +kernel)) mem)
    · exact False.elim ((absent (m := 16771071) (p := 12) (by decide +kernel)) mem)
    · exact a16771071_32_13
    · exact a16771071_32_14
    · exact a16771071_32_15
    · exact a16771071_32_16
    · exact a16771071_32_17
    · exact a16771071_32_18
    · exact a16771071_32_19
    · exact a16771071_32_20
    · exact a16771071_32_21
    · exact a16771071_32_22
    · exact a16771071_32_23
private theorem z12582655_32 : Bound g12582655 32 := by
  apply two g12582655 1 30 65536 32769 (wf 12582655 1 65536 (by decide +kernel)) (fun b => wv 12582655 1 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 12582655 12582653 1 j569 z12582653_30 (by decide +kernel))
  · exact (wh 12582655 12513277 1 [16] 32769 j497 z12513277_29 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8388605_32 : Bound g8388605 32 := one g8388605 0 false 30 32768 8196 (wf 8388605 0 32768 (by decide +kernel)) (wv 8388605 0 false 8196 (by decide +kernel)) (wl 8388605 8388601 0 j522 z8388601_31 (by decide +kernel))
private theorem z12582909_32 : Bound g12582909 32 := one g12582909 16 false 30 32 32769 (wf 12582909 16 32 (by decide +kernel)) (wv 12582909 16 false 32769 (by decide +kernel)) (wl 12582909 12517373 16 j570 z12517373_31 (by decide +kernel))
private theorem z16776191_33 : Bound g16776191 33 := one g16776191 0 false 31 32768 65538 (wf 16776191 0 32768 (by decide +kernel)) (wv 16776191 0 false 65538 (by decide +kernel)) (wl 16776191 16775679 0 j571 z16775679_32 (by decide +kernel))
private theorem a16777213_33_0 : ∀ s, Pays (ev g16777213) 0 s → 33 ≤ s := arms g16777213 0 33 31 0 (wl 16777213 16776189 0 j572 z16776189_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_2 : ∀ s, Pays (ev g16777213) 2 s → 33 ≤ s := arms g16777213 2 33 31 0 (wl 16777213 16776189 2 j573 z16776189_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_3 : ∀ s, Pays (ev g16777213) 3 s → 33 ≤ s := arms g16777213 3 33 31 0 (wl 16777213 16776189 3 j574 z16776189_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_4 : ∀ s, Pays (ev g16777213) 4 s → 33 ≤ s := arms g16777213 4 33 31 0 (wl 16777213 16776189 4 j575 z16776189_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_5 : ∀ s, Pays (ev g16777213) 5 s → 33 ≤ s := arms g16777213 5 33 30 29 (wl 16777213 16773117 5 j576 z16773117_30 (by decide +kernel)) (wh 16777213 3125245 5 [13,15,16,20] 2097153 j577 z3125245_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777213_33_6 : ∀ s, Pays (ev g16777213) 6 s → 33 ≤ s := arms g16777213 6 33 30 29 (wl 16777213 16773117 6 j578 z16773117_30 (by decide +kernel)) (wh 16777213 3125245 6 [14,16,17,21] 32769 j579 z3125245_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777213_33_7 : ∀ s, Pays (ev g16777213) 7 s → 33 ≤ s := arms g16777213 7 33 30 29 (wl 16777213 16773117 7 j580 z16773117_30 (by decide +kernel)) (wh 16777213 3125245 7 [15,17,18,22] 2097153 j581 z3125245_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777213_33_8 : ∀ s, Pays (ev g16777213) 8 s → 33 ≤ s := arms g16777213 8 33 30 29 (wl 16777213 16773117 8 j582 z16773117_30 (by decide +kernel)) (wh 16777213 3125245 8 [16,18,19,23] 32769 j583 z3125245_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777213_33_9 : ∀ s, Pays (ev g16777213) 9 s → 33 ≤ s := arms g16777213 9 33 31 0 (wl 16777213 16776189 9 j584 z16776189_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_10 : ∀ s, Pays (ev g16777213) 10 s → 33 ≤ s := arms g16777213 10 33 31 0 (wl 16777213 16776189 10 j585 z16776189_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_11 : ∀ s, Pays (ev g16777213) 11 s → 33 ≤ s := arms g16777213 11 33 30 29 (wl 16777213 16773117 11 j586 z16773117_30 (by decide +kernel)) (wh 16777213 3125245 11 [13,19,21,22] 32769 j587 z3125245_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777213_33_12 : ∀ s, Pays (ev g16777213) 12 s → 33 ≤ s := arms g16777213 12 33 30 29 (wl 16777213 16773117 12 j588 z16773117_30 (by decide +kernel)) (wh 16777213 3125245 12 [14,20,22,23] 32769 j589 z3125245_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777213_33_13 : ∀ s, Pays (ev g16777213) 13 s → 33 ≤ s := arms g16777213 13 33 31 0 (wl 16777213 8388605 13 j590 z8388605_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_14 : ∀ s, Pays (ev g16777213) 14 s → 33 ≤ s := arms g16777213 14 33 31 0 (wl 16777213 8388605 14 j591 z8388605_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_15 : ∀ s, Pays (ev g16777213) 15 s → 33 ≤ s := arms g16777213 15 33 31 0 (wl 16777213 8388605 15 j592 z8388605_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_16 : ∀ s, Pays (ev g16777213) 16 s → 33 ≤ s := arms g16777213 16 33 30 29 (wl 16777213 12582909 16 j593 z12582909_30 (by decide +kernel)) (wh 16777213 12576637 16 [5,6,8] 32769 j594 z12576637_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777213_33_17 : ∀ s, Pays (ev g16777213) 17 s → 33 ≤ s := arms g16777213 17 33 31 0 (wl 16777213 8388605 17 j595 z8388605_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_18 : ∀ s, Pays (ev g16777213) 18 s → 33 ≤ s := arms g16777213 18 33 31 0 (wl 16777213 8388605 18 j596 z8388605_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_19 : ∀ s, Pays (ev g16777213) 19 s → 33 ≤ s := arms g16777213 19 33 31 0 (wl 16777213 8388605 19 j597 z8388605_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_20 : ∀ s, Pays (ev g16777213) 20 s → 33 ≤ s := arms g16777213 20 33 31 0 (wl 16777213 8388605 20 j598 z8388605_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_21 : ∀ s, Pays (ev g16777213) 21 s → 33 ≤ s := arms g16777213 21 33 31 0 (wl 16777213 8388605 21 j599 z8388605_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_22 : ∀ s, Pays (ev g16777213) 22 s → 33 ≤ s := arms g16777213 22 33 30 29 (wl 16777213 12582909 22 j600 z12582909_30 (by decide +kernel)) (wh 16777213 12576637 22 [7,11,12] 32769 j494 z12576637_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777213_33_23 : ∀ s, Pays (ev g16777213) 23 s → 33 ≤ s := arms g16777213 23 33 31 0 (wl 16777213 8388605 23 j601 z8388605_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem z16777213_33 : Bound g16777213 33 := by
  apply fan g16777213 33 ⟨0,depOf _ 0 32768 (wf 16777213 0 32768 (by decide +kernel))⟩ ?_ nf16777213 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 8196 (wv 16777213 0 b 8196 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 16777213) (p := 1) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 2 b 32769 (wv 16777213 2 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 3 b 32769 (wv 16777213 3 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 32769 (wv 16777213 4 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 32769 (wv 16777213 5 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 32769 (wv 16777213 6 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 7 b 32769 (wv 16777213 7 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 8 b 32769 (wv 16777213 8 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 9 b 32769 (wv 16777213 9 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 32769 (wv 16777213 10 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 11 b 32769 (wv 16777213 11 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 12 b 32769 (wv 16777213 12 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 13 b 32769 (wv 16777213 13 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 32769 (wv 16777213 14 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 15 b 2097153 (wv 16777213 15 b 2097153 (by cases b <;> decide +kernel))
    · exact ncOf _ 16 b 32769 (wv 16777213 16 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 17 b 32769 (wv 16777213 17 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 32769 (wv 16777213 18 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 32769 (wv 16777213 19 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 32769 (wv 16777213 20 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 21 b 32769 (wv 16777213 21 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 22 b 32769 (wv 16777213 22 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 23 b 32769 (wv 16777213 23 b 32769 (by cases b <;> decide +kernel))
  · intro p mem
    fin_cases p
    · exact a16777213_33_0
    · exact False.elim ((absent (m := 16777213) (p := 1) (by decide +kernel)) mem)
    · exact a16777213_33_2
    · exact a16777213_33_3
    · exact a16777213_33_4
    · exact a16777213_33_5
    · exact a16777213_33_6
    · exact a16777213_33_7
    · exact a16777213_33_8
    · exact a16777213_33_9
    · exact a16777213_33_10
    · exact a16777213_33_11
    · exact a16777213_33_12
    · exact a16777213_33_13
    · exact a16777213_33_14
    · exact a16777213_33_15
    · exact a16777213_33_16
    · exact a16777213_33_17
    · exact a16777213_33_18
    · exact a16777213_33_19
    · exact a16777213_33_20
    · exact a16777213_33_21
    · exact a16777213_33_22
    · exact a16777213_33_23
private theorem z8388607_33 : Bound g8388607 33 := one g8388607 0 false 31 32768 65538 (wf 8388607 0 32768 (by decide +kernel)) (wv 8388607 0 false 65538 (by decide +kernel)) (wl 8388607 8388605 0 j602 z8388605_32 (by decide +kernel))
private theorem a16773119_34_0 : ∀ s, Pays (ev g16773119) 0 s → 34 ≤ s := arms g16773119 0 34 31 30 (wl 16773119 16772095 0 j603 z16772095_31 (by decide +kernel)) (wh 16773119 6254590 0 [15,21,23] 65538 j604 z6254590_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_1 : ∀ s, Pays (ev g16773119) 1 s → 34 ≤ s := arms g16773119 1 34 31 30 (wl 16773119 16773117 1 j588 z16773117_31 (by decide +kernel)) (wh 16773119 12516349 1 [16,22] 32769 j476 z12516349_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_2 : ∀ s, Pays (ev g16773119) 2 s → 34 ≤ s := arms g16773119 2 34 31 30 (wl 16773119 16772095 2 j605 z16772095_31 (by decide +kernel)) (wh 16773119 6254590 2 [13,17,23] 32769 j606 z6254590_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_3 : ∀ s, Pays (ev g16773119) 3 s → 34 ≤ s := arms g16773119 3 34 31 30 (wl 16773119 16772095 3 j607 z16772095_31 (by decide +kernel)) (wh 16773119 6254590 3 [13,14,18] 32769 j608 z6254590_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_4 : ∀ s, Pays (ev g16773119) 4 s → 34 ≤ s := arms g16773119 4 34 31 30 (wl 16773119 16772095 4 j609 z16772095_31 (by decide +kernel)) (wh 16773119 6254590 4 [14,15,19] 2097153 j610 z6254590_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_5 : ∀ s, Pays (ev g16773119) 5 s → 34 ≤ s := arms g16773119 5 34 31 30 (wl 16773119 16772863 5 j611 z16772863_31 (by decide +kernel)) (wh 16773119 3124991 5 [13,15,16,20] 2097153 j612 z3124991_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_6 : ∀ s, Pays (ev g16773119) 6 s → 34 ≤ s := arms g16773119 6 34 31 30 (wl 16773119 16772863 6 j613 z16772863_31 (by decide +kernel)) (wh 16773119 3124991 6 [14,16,17,21] 32769 j614 z3124991_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_7 : ∀ s, Pays (ev g16773119) 7 s → 34 ≤ s := arms g16773119 7 34 32 0 (wl 16773119 16771071 7 j615 z16771071_32 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16773119_34_8 : ∀ s, Pays (ev g16773119) 8 s → 34 ≤ s := arms g16773119 8 34 31 30 (wl 16773119 16772863 8 j616 z16772863_31 (by decide +kernel)) (wh 16773119 3124991 8 [16,18,19,23] 32769 j617 z3124991_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_9 : ∀ s, Pays (ev g16773119) 9 s → 34 ≤ s := arms g16773119 9 34 31 30 (wl 16773119 16772095 9 j618 z16772095_31 (by decide +kernel)) (wh 16773119 6254590 9 [17,19,20] 32769 j619 z6254590_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_10 : ∀ s, Pays (ev g16773119) 10 s → 34 ≤ s := arms g16773119 10 34 31 30 (wl 16773119 16772095 10 j620 z16772095_31 (by decide +kernel)) (wh 16773119 6254590 10 [18,20,21] 32769 j621 z6254590_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_11 : ∀ s, Pays (ev g16773119) 11 s → 34 ≤ s := arms g16773119 11 34 32 0 (wl 16773119 16771071 11 j622 z16771071_32 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16773119_34_13 : ∀ s, Pays (ev g16773119) 13 s → 34 ≤ s := arms g16773119 13 34 31 30 (wl 16773119 8386559 13 j623 z8386559_31 (by decide +kernel)) (wh 16773119 8382202 13 [2,3,5,11] 32769 j624 z8382202_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_14 : ∀ s, Pays (ev g16773119) 14 s → 34 ≤ s := arms g16773119 14 34 31 30 (wl 16773119 8384511 14 j625 z8384511_31 (by decide +kernel)) (wh 16773119 12515837 14 [3,4,6] 32769 j626 z12515837_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_15 : ∀ s, Pays (ev g16773119) 15 s → 34 ≤ s := arms g16773119 15 34 31 30 (wl 16773119 8386559 15 j627 z8386559_31 (by decide +kernel)) (wh 16773119 8382202 15 [0,4,5,7] 65538 j628 z8382202_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_16 : ∀ s, Pays (ev g16773119) 16 s → 34 ≤ s := arms g16773119 16 34 32 0 (wl 16773119 12582655 16 j629 z12582655_32 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16773119_34_17 : ∀ s, Pays (ev g16773119) 17 s → 34 ≤ s := arms g16773119 17 34 31 30 (wl 16773119 8386559 17 j630 z8386559_31 (by decide +kernel)) (wh 16773119 8382202 17 [2,6,7,9] 32769 j631 z8382202_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_18 : ∀ s, Pays (ev g16773119) 18 s → 34 ≤ s := arms g16773119 18 34 31 30 (wl 16773119 8386559 18 j632 z8386559_31 (by decide +kernel)) (wh 16773119 8382202 18 [3,7,8,10] 32769 j633 z8382202_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_19 : ∀ s, Pays (ev g16773119) 19 s → 34 ≤ s := arms g16773119 19 34 31 30 (wl 16773119 8386559 19 j634 z8386559_31 (by decide +kernel)) (wh 16773119 8382202 19 [4,8,9,11] 32769 j635 z8382202_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_20 : ∀ s, Pays (ev g16773119) 20 s → 34 ≤ s := arms g16773119 20 34 31 30 (wl 16773119 8384511 20 j636 z8384511_31 (by decide +kernel)) (wh 16773119 12515837 20 [5,9,10] 32769 j637 z12515837_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_21 : ∀ s, Pays (ev g16773119) 21 s → 34 ≤ s := arms g16773119 21 34 31 30 (wl 16773119 8386559 21 j638 z8386559_31 (by decide +kernel)) (wh 16773119 8382202 21 [0,6,10,11] 65538 j639 z8382202_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_22 : ∀ s, Pays (ev g16773119) 22 s → 34 ≤ s := arms g16773119 22 34 31 30 (wl 16773119 12578815 22 j640 z12578815_31 (by decide +kernel)) (wh 16773119 12576637 22 [1,7,11] 32769 j494 z12576637_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_23 : ∀ s, Pays (ev g16773119) 23 s → 34 ≤ s := arms g16773119 23 34 31 30 (wl 16773119 8384511 23 j641 z8384511_31 (by decide +kernel)) (wh 16773119 12515837 23 [0,2,8] 65538 j642 z12515837_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z16773119_34 : Bound g16773119 34 := by
  apply fan g16773119 34 ⟨0,depOf _ 0 32768 (wf 16773119 0 32768 (by decide +kernel))⟩ ?_ nf16773119 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 65538 (wv 16773119 0 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 1 b 32769 (wv 16773119 1 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 2 b 32769 (wv 16773119 2 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 3 b 32769 (wv 16773119 3 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 32769 (wv 16773119 4 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 32769 (wv 16773119 5 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 32769 (wv 16773119 6 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 7 b 32769 (wv 16773119 7 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 8 b 32769 (wv 16773119 8 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 9 b 32769 (wv 16773119 9 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 32769 (wv 16773119 10 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 11 b 32769 (wv 16773119 11 b 32769 (by cases b <;> decide +kernel))
    · exact False.elim ((absent (m := 16773119) (p := 12) (by decide +kernel)) (active _ _ dep))
    · exact ncOf _ 13 b 32769 (wv 16773119 13 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 32769 (wv 16773119 14 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 15 b 2097153 (wv 16773119 15 b 2097153 (by cases b <;> decide +kernel))
    · exact ncOf _ 16 b 32769 (wv 16773119 16 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 17 b 32769 (wv 16773119 17 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 32769 (wv 16773119 18 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 32769 (wv 16773119 19 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 32769 (wv 16773119 20 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 21 b 32769 (wv 16773119 21 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 22 b 32769 (wv 16773119 22 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 23 b 32769 (wv 16773119 23 b 32769 (by cases b <;> decide +kernel))
  · intro p mem
    fin_cases p
    · exact a16773119_34_0
    · exact a16773119_34_1
    · exact a16773119_34_2
    · exact a16773119_34_3
    · exact a16773119_34_4
    · exact a16773119_34_5
    · exact a16773119_34_6
    · exact a16773119_34_7
    · exact a16773119_34_8
    · exact a16773119_34_9
    · exact a16773119_34_10
    · exact a16773119_34_11
    · exact False.elim ((absent (m := 16773119) (p := 12) (by decide +kernel)) mem)
    · exact a16773119_34_13
    · exact a16773119_34_14
    · exact a16773119_34_15
    · exact a16773119_34_16
    · exact a16773119_34_17
    · exact a16773119_34_18
    · exact a16773119_34_19
    · exact a16773119_34_20
    · exact a16773119_34_21
    · exact a16773119_34_22
    · exact a16773119_34_23
private theorem z12582911_34 : Bound g12582911 34 := by
  apply two g12582911 1 32 65536 32769 (wf 12582911 1 65536 (by decide +kernel)) (fun b => wv 12582911 1 b 32769 (by cases b <;> decide +kernel))
  intro b
  cases b
  · exact (wl 12582911 12582909 1 j600 z12582909_32 (by decide +kernel))
  · exact (wh 12582911 12517373 1 [16] 32769 j570 z12517373_31 (by decide) (by decide +kernel) (by decide +kernel))
private theorem a16777215_36_0 : ∀ s, Pays (ev g16777215) 0 s → 36 ≤ s := arms g16777215 0 36 33 32 (wl 16777215 16776191 0 j643 z16776191_33 (by decide +kernel)) (wh 16777215 6258686 0 [15,21,23] 65538 j644 z6258686_29 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_1 : ∀ s, Pays (ev g16777215) 1 s → 36 ≤ s := arms g16777215 1 36 33 32 (wl 16777215 16777213 1 j645 z16777213_33 (by decide +kernel)) (wh 16777215 12517373 1 [16,22] 32769 j570 z12517373_30 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_2 : ∀ s, Pays (ev g16777215) 2 s → 36 ≤ s := arms g16777215 2 36 33 32 (wl 16777215 16776191 2 j646 z16776191_33 (by decide +kernel)) (wh 16777215 6258686 2 [13,17,23] 32769 j647 z6258686_29 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_3 : ∀ s, Pays (ev g16777215) 3 s → 36 ≤ s := arms g16777215 3 36 33 32 (wl 16777215 16776191 3 j648 z16776191_33 (by decide +kernel)) (wh 16777215 6258686 3 [13,14,18] 32769 j649 z6258686_29 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_4 : ∀ s, Pays (ev g16777215) 4 s → 36 ≤ s := arms g16777215 4 36 33 32 (wl 16777215 16776191 4 j650 z16776191_33 (by decide +kernel)) (wh 16777215 6258686 4 [14,15,19] 2097153 j651 z6258686_29 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_5 : ∀ s, Pays (ev g16777215) 5 s → 36 ≤ s := arms g16777215 5 36 34 0 (wl 16777215 16773119 5 j652 z16773119_34 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777215_36_6 : ∀ s, Pays (ev g16777215) 6 s → 36 ≤ s := arms g16777215 6 36 34 0 (wl 16777215 16773119 6 j653 z16773119_34 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777215_36_7 : ∀ s, Pays (ev g16777215) 7 s → 36 ≤ s := arms g16777215 7 36 34 0 (wl 16777215 16773119 7 j654 z16773119_34 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777215_36_8 : ∀ s, Pays (ev g16777215) 8 s → 36 ≤ s := arms g16777215 8 36 34 0 (wl 16777215 16773119 8 j655 z16773119_34 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777215_36_9 : ∀ s, Pays (ev g16777215) 9 s → 36 ≤ s := arms g16777215 9 36 33 32 (wl 16777215 16776191 9 j656 z16776191_33 (by decide +kernel)) (wh 16777215 6258686 9 [17,19,20] 32769 j657 z6258686_29 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_10 : ∀ s, Pays (ev g16777215) 10 s → 36 ≤ s := arms g16777215 10 36 33 32 (wl 16777215 16776191 10 j658 z16776191_33 (by decide +kernel)) (wh 16777215 6258686 10 [18,20,21] 32769 j659 z6258686_29 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_11 : ∀ s, Pays (ev g16777215) 11 s → 36 ≤ s := arms g16777215 11 36 34 0 (wl 16777215 16773119 11 j660 z16773119_34 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777215_36_12 : ∀ s, Pays (ev g16777215) 12 s → 36 ≤ s := arms g16777215 12 36 34 0 (wl 16777215 16773119 12 j661 z16773119_34 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777215_36_13 : ∀ s, Pays (ev g16777215) 13 s → 36 ≤ s := arms g16777215 13 36 33 32 (wl 16777215 8388607 13 j662 z8388607_33 (by decide +kernel)) (wh 16777215 8384250 13 [2,3,5,11] 32769 j663 z8384250_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_14 : ∀ s, Pays (ev g16777215) 14 s → 36 ≤ s := arms g16777215 14 36 33 32 (wl 16777215 8388607 14 j664 z8388607_33 (by decide +kernel)) (wh 16777215 8384250 14 [3,4,6,12] 32769 j665 z8384250_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_15 : ∀ s, Pays (ev g16777215) 15 s → 36 ≤ s := arms g16777215 15 36 33 32 (wl 16777215 8388607 15 j666 z8388607_33 (by decide +kernel)) (wh 16777215 8384250 15 [0,4,5,7] 65538 j667 z8384250_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_16 : ∀ s, Pays (ev g16777215) 16 s → 36 ≤ s := arms g16777215 16 36 34 0 (wl 16777215 12582911 16 j668 z12582911_34 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777215_36_17 : ∀ s, Pays (ev g16777215) 17 s → 36 ≤ s := arms g16777215 17 36 33 32 (wl 16777215 8388607 17 j669 z8388607_33 (by decide +kernel)) (wh 16777215 8384250 17 [2,6,7,9] 32769 j670 z8384250_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_18 : ∀ s, Pays (ev g16777215) 18 s → 36 ≤ s := arms g16777215 18 36 33 32 (wl 16777215 8388607 18 j671 z8388607_33 (by decide +kernel)) (wh 16777215 8384250 18 [3,7,8,10] 32769 j672 z8384250_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_19 : ∀ s, Pays (ev g16777215) 19 s → 36 ≤ s := arms g16777215 19 36 33 32 (wl 16777215 8388607 19 j673 z8388607_33 (by decide +kernel)) (wh 16777215 8384250 19 [4,8,9,11] 32769 j674 z8384250_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_20 : ∀ s, Pays (ev g16777215) 20 s → 36 ≤ s := arms g16777215 20 36 33 32 (wl 16777215 8388607 20 j675 z8388607_33 (by decide +kernel)) (wh 16777215 8384250 20 [5,9,10,12] 32769 j676 z8384250_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_21 : ∀ s, Pays (ev g16777215) 21 s → 36 ≤ s := arms g16777215 21 36 33 32 (wl 16777215 8388607 21 j677 z8388607_33 (by decide +kernel)) (wh 16777215 8384250 21 [0,6,10,11] 65538 j678 z8384250_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_22 : ∀ s, Pays (ev g16777215) 22 s → 36 ≤ s := arms g16777215 22 36 34 0 (wl 16777215 12582911 22 j679 z12582911_34 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777215_36_23 : ∀ s, Pays (ev g16777215) 23 s → 36 ≤ s := arms g16777215 23 36 33 32 (wl 16777215 8388607 23 j680 z8388607_33 (by decide +kernel)) (wh 16777215 8384250 23 [0,2,8,12] 65538 j681 z8384250_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z16777215_36 : Bound g16777215 36 := by
  apply fan g16777215 36 ⟨0,depOf _ 0 32768 (wf 16777215 0 32768 (by decide +kernel))⟩ ?_ nf16777215 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 65538 (wv 16777215 0 b 65538 (by cases b <;> decide +kernel))
    · exact ncOf _ 1 b 32769 (wv 16777215 1 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 2 b 32769 (wv 16777215 2 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 3 b 32769 (wv 16777215 3 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 4 b 32769 (wv 16777215 4 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 5 b 32769 (wv 16777215 5 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 6 b 32769 (wv 16777215 6 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 7 b 32769 (wv 16777215 7 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 8 b 32769 (wv 16777215 8 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 9 b 32769 (wv 16777215 9 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 10 b 32769 (wv 16777215 10 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 11 b 32769 (wv 16777215 11 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 12 b 32769 (wv 16777215 12 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 13 b 32769 (wv 16777215 13 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 14 b 32769 (wv 16777215 14 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 15 b 2097153 (wv 16777215 15 b 2097153 (by cases b <;> decide +kernel))
    · exact ncOf _ 16 b 32769 (wv 16777215 16 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 17 b 32769 (wv 16777215 17 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 18 b 32769 (wv 16777215 18 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 19 b 32769 (wv 16777215 19 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 20 b 32769 (wv 16777215 20 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 21 b 32769 (wv 16777215 21 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 22 b 32769 (wv 16777215 22 b 32769 (by cases b <;> decide +kernel))
    · exact ncOf _ 23 b 32769 (wv 16777215 23 b 32769 (by cases b <;> decide +kernel))
  · intro p mem
    fin_cases p
    · exact a16777215_36_0
    · exact a16777215_36_1
    · exact a16777215_36_2
    · exact a16777215_36_3
    · exact a16777215_36_4
    · exact a16777215_36_5
    · exact a16777215_36_6
    · exact a16777215_36_7
    · exact a16777215_36_8
    · exact a16777215_36_9
    · exact a16777215_36_10
    · exact a16777215_36_11
    · exact a16777215_36_12
    · exact a16777215_36_13
    · exact a16777215_36_14
    · exact a16777215_36_15
    · exact a16777215_36_16
    · exact a16777215_36_17
    · exact a16777215_36_18
    · exact a16777215_36_19
    · exact a16777215_36_20
    · exact a16777215_36_21
    · exact a16777215_36_22
    · exact a16777215_36_23
def target (x : Fin 24 → Bool) : Bool := (x 0 && x 15) || (x 0 && x 21) || (x 0 && x 23) || (x 1 && x 16) || (x 1 && x 22) || (x 2 && x 13) || (x 2 && x 17) || (x 2 && x 23) || (x 3 && x 13) || (x 3 && x 14) || (x 3 && x 18) || (x 4 && x 14) || (x 4 && x 15) || (x 4 && x 19) || (x 5 && x 13) || (x 5 && x 15) || (x 5 && x 16) || (x 5 && x 20) || (x 6 && x 14) || (x 6 && x 16) || (x 6 && x 17) || (x 6 && x 21) || (x 7 && x 15) || (x 7 && x 17) || (x 7 && x 18) || (x 7 && x 22) || (x 8 && x 16) || (x 8 && x 18) || (x 8 && x 19) || (x 8 && x 23) || (x 9 && x 17) || (x 9 && x 19) || (x 9 && x 20) || (x 10 && x 18) || (x 10 && x 20) || (x 10 && x 21) || (x 11 && x 13) || (x 11 && x 19) || (x 11 && x 21) || (x 11 && x 22) || (x 12 && x 14) || (x 12 && x 20) || (x 12 && x 22) || (x 12 && x 23)
theorem lower36 (k : Nat) (h : HasCircuitSize 24 target k) : 36 ≤ k := by
  have eqn : ev g16777215 = target := by
    funext x
    change ev (form [(0,15),(0,21),(0,23),(1,16),(1,22),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22),(12,14),(12,20),(12,22),(12,23)]) _ = target _
    rw [formEval]
    simp [List.any,target] <;> ac_rfl
  rw [←eqn] at h
  exact z16777215_36 k h
end PEqualNP.Outside.FormReplay9829
