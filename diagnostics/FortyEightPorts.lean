import PEqualNP.Defs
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
end PEqualNP.MetaComplexity.Helpers.PermInputs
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

def raw (f : F) := f.biUnion id
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs
def Bound (f : F) (n : Nat) := ∀ k, HasCircuitSize 24 (ev f) k → n ≤ k
def atom (v : Nat) (i : V) := v.testBit i.val
def flipWitness (f : F) (p : V) (v : Nat) := ev f (Function.update (atom v) p (!(atom v p))) != ev f (atom v)
def liveWitness (f : F) (p : V) (b : Bool) (v : Nat) :=
  ev f (Function.update (atom v) p b) != ev f (Function.update (atom 0) p b)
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
end PEqualNP.Outside.FormReplay9829
namespace MaskFaces9829
abbrev V := Fin 24
def boardEdges : List (V × V) := [(0,15),(0,21),(0,23),(1,16),(1,22),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22),(12,14),(12,20),(12,22),(12,23)]
end MaskFaces9829
namespace PEqualNP.Outside.FormReplay9829
open MaskFaces9829
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs
def masked (m : Nat) := form (boardEdges.filter (fun e => m.testBit e.1.val && m.testBit e.2.val))
def pins : F → List V → F
  | f, [] => f
  | f, p :: ps => pins (pin f p false) ps
def checks : F → List V → Nat → Bool
  | _, [], _ => true
  | f, p :: ps, z => (flipWitness f p 0 && liveWitness f p false z) && checks (pin f p false) ps z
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

theorem supportFee {f : F} {s : List WordAtlas9829.W} (hf : Enc f s)
    (ts : List (V × Nat)) (n : Nat)
    (hits : ts.all (fun t => wflip s t.1 t.2) = true)
    (price : n + 1 ≤ (ts.map Prod.fst).toFinset.card) : Bound f n := by
  intro k H
  apply Nat.le_of_succ_le_succ
  apply price.trans
  apply PEqualNP.MetaComplexity.Helpers.PermInputs.dep_lower_set 24 (ev f) _ _ k H
  intro i hi
  obtain ⟨⟨p,v⟩,inside,e⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  change p=i at e; subst i
  have wit : wflip s p v = true := List.all_eq_true.mp hits (p,v) inside
  have val := (flips hf p v).trans wit
  refine ⟨atom v,?_⟩
  simpa [flipWitness] using val

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
theorem leaf188445_0 : Bound (pin (masked 188445) 0 true) 6 := supportFee (ep (em 188445) 0 true) [(2,8192),(3,8192),(4,16384),(13,4),(14,8),(15,0),(17,4)] 6 (by decide +kernel) (by decide +kernel)
theorem leaf57373_all : Bound (masked 57373) 5 := supportFee (em 57373) [(0,32768),(2,8192),(3,8192),(4,16384),(13,4),(14,8),(15,1)] 5 (by decide +kernel) (by decide +kernel)
theorem leaf57369_0 : Bound (pin (masked 57369) 0 true) 4 := supportFee (ep (em 57369) 0 true) [(3,8192),(4,16384),(13,8),(14,8),(15,0)] 4 (by decide +kernel) (by decide +kernel)
theorem leaf24604_all : Bound (masked 24604) 3 := supportFee (em 24604) [(2,8192),(3,8192),(4,16384),(13,4),(14,8)] 3 (by decide +kernel) (by decide +kernel)
theorem leaf188533_0 : Bound (pin (masked 188533) 0 true) 7 := supportFee (ep (em 188533) 0 true) [(2,8192),(4,16384),(5,8192),(6,16384),(13,4),(14,16),(15,0),(17,4)] 7 (by decide +kernel) (by decide +kernel)
theorem leaf188532_all : Bound (masked 188532) 7 := supportFee (em 188532) [(2,8192),(4,16384),(5,8192),(6,16384),(13,4),(14,16),(15,16),(17,4)] 7 (by decide +kernel) (by decide +kernel)
theorem leaf188532_2 : Bound (pin (masked 188532) 2 true) 6 := supportFee (ep (em 188532) 2 true) [(4,16384),(5,32768),(6,16384),(13,0),(14,16),(15,16),(17,0)] 6 (by decide +kernel) (by decide +kernel)
theorem leaf188572_2 : Bound (pin (masked 188572) 2 true) 6 := supportFee (ep (em 188572) 2 true) [(3,16384),(4,16384),(7,32768),(13,0),(14,8),(15,16),(17,0)] 6 (by decide +kernel) (by decide +kernel)
theorem leaf188572_3 : Bound (pin (masked 188572) 3 true) 6 := supportFee (ep (em 188572) 3 true) [(2,131072),(4,32768),(7,32768),(13,0),(14,0),(15,16),(17,4)] 6 (by decide +kernel) (by decide +kernel)
theorem leaf188572_4 : Bound (pin (masked 188572) 4 true) 6 := supportFee (ep (em 188572) 4 true) [(2,8192),(3,8192),(7,131072),(13,4),(14,0),(15,0),(17,4)] 6 (by decide +kernel) (by decide +kernel)
theorem leaf188572_7 : Bound (pin (masked 188572) 7 true) 6 := supportFee (ep (em 188572) 7 true) [(2,8192),(3,8192),(4,16384),(13,4),(14,8),(15,0),(17,0)] 6 (by decide +kernel) (by decide +kernel)
theorem leaf188572_13 : Bound (pin (masked 188572) 13 true) 6 := supportFee (ep (em 188572) 13 true) [(2,0),(3,0),(4,16384),(7,32768),(14,16),(15,16),(17,128)] 6 (by decide +kernel) (by decide +kernel)
theorem leaf188572_14 : Bound (pin (masked 188572) 14 true) 6 := supportFee (ep (em 188572) 14 true) [(2,8192),(3,0),(4,0),(7,32768),(13,4),(15,128),(17,4)] 6 (by decide +kernel) (by decide +kernel)
theorem leaf188572_15 : Bound (pin (masked 188572) 15 true) 6 := supportFee (ep (em 188572) 15 true) [(2,8192),(3,8192),(4,0),(7,0),(13,4),(14,8),(17,4)] 6 (by decide +kernel) (by decide +kernel)
theorem leaf188572_17 : Bound (pin (masked 188572) 17 true) 6 := supportFee (ep (em 188572) 17 true) [(2,0),(3,8192),(4,16384),(7,0),(13,8),(14,8),(15,16)] 6 (by decide +kernel) (by decide +kernel)
theorem leaf24588_2 : Bound (pin (masked 24588) 2 true) 2 := supportFee (ep (em 24588) 2 true) [(3,16384),(13,0),(14,8)] 2 (by decide +kernel) (by decide +kernel)
theorem leaf24588_3 : Bound (pin (masked 24588) 3 true) 1 := supportFee (ep (em 24588) 3 true) [(13,0),(14,0)] 1 (by decide +kernel) (by decide +kernel)
theorem leaf24588_13 : Bound (pin (masked 24588) 13 true) 1 := supportFee (ep (em 24588) 13 true) [(2,0),(3,0)] 1 (by decide +kernel) (by decide +kernel)
theorem leaf24588_14 : Bound (pin (masked 24588) 14 true) 2 := supportFee (ep (em 24588) 14 true) [(2,8192),(3,0),(13,4)] 2 (by decide +kernel) (by decide +kernel)
theorem leaf57400_3 : Bound (pin (masked 57400) 3 true) 4 := supportFee (ep (em 57400) 3 true) [(4,32768),(5,32768),(13,0),(14,0),(15,16)] 4 (by decide +kernel) (by decide +kernel)
theorem leaf57400_4 : Bound (pin (masked 57400) 4 true) 4 := supportFee (ep (em 57400) 4 true) [(3,8192),(5,8192),(13,8),(14,0),(15,0)] 4 (by decide +kernel) (by decide +kernel)
theorem leaf57400_5 : Bound (pin (masked 57400) 5 true) 4 := supportFee (ep (em 57400) 5 true) [(3,16384),(4,16384),(13,0),(14,8),(15,0)] 4 (by decide +kernel) (by decide +kernel)
theorem leaf57400_13 : Bound (pin (masked 57400) 13 true) 4 := supportFee (ep (em 57400) 13 true) [(3,0),(4,16384),(5,0),(14,16),(15,16)] 4 (by decide +kernel) (by decide +kernel)
theorem leaf57400_14 : Bound (pin (masked 57400) 14 true) 4 := supportFee (ep (em 57400) 14 true) [(3,0),(4,0),(5,8192),(13,32),(15,32)] 4 (by decide +kernel) (by decide +kernel)
theorem leaf57400_15 : Bound (pin (masked 57400) 15 true) 4 := supportFee (ep (em 57400) 15 true) [(3,8192),(4,0),(5,0),(13,8),(14,8)] 4 (by decide +kernel) (by decide +kernel)
theorem leaf127034_1 : Bound (pin (masked 127034) 1 true) 7 := supportFee (ep (em 127034) 1 true) [(3,8192),(4,16384),(5,8192),(12,16384),(13,8),(14,8),(15,16),(16,0)] 7 (by decide +kernel) (by decide +kernel)
theorem leaf127032_all : Bound (masked 127032) 7 := supportFee (em 127032) [(3,8192),(4,16384),(5,8192),(12,16384),(13,8),(14,8),(15,16),(16,32)] 7 (by decide +kernel) (by decide +kernel)
theorem leaf122936_3 : Bound (pin (masked 122936) 3 true) 5 := supportFee (ep (em 122936) 3 true) [(4,32768),(5,32768),(13,0),(14,0),(15,16),(16,32)] 5 (by decide +kernel) (by decide +kernel)
theorem leaf122920_all : Bound (masked 122920) 5 := supportFee (em 122920) [(3,8192),(5,8192),(13,8),(14,8),(15,32),(16,32)] 5 (by decide +kernel) (by decide +kernel)
theorem leaf122938_1 : Bound (pin (masked 122938) 1 true) 6 := supportFee (ep (em 122938) 1 true) [(3,8192),(4,16384),(5,8192),(13,8),(14,8),(15,16),(16,0)] 6 (by decide +kernel) (by decide +kernel)
theorem leaf57401_all : Bound (masked 57401) 6 := supportFee (em 57401) [(0,32768),(3,8192),(4,16384),(5,8192),(13,8),(14,8),(15,1)] 6 (by decide +kernel) (by decide +kernel)
theorem leaf389176_12 : Bound (pin (masked 389176) 12 true) 7 := supportFee (ep (em 389176) 12 true) [(3,8192),(4,32768),(5,8192),(13,8),(14,0),(15,16),(16,32),(18,8)] 7 (by decide +kernel) (by decide +kernel)
theorem leaf57405_all : Bound (masked 57405) 7 := supportFee (em 57405) [(0,32768),(2,8192),(3,8192),(4,16384),(5,8192),(13,4),(14,8),(15,1)] 7 (by decide +kernel) (by decide +kernel)
theorem leaf122937_0 : Bound (pin (masked 122937) 0 true) 6 := supportFee (ep (em 122937) 0 true) [(3,8192),(4,16384),(5,8192),(13,8),(14,8),(15,0),(16,32)] 6 (by decide +kernel) (by decide +kernel)
theorem leaf123066_1 : Bound (pin (masked 123066) 1 true) 7 := supportFee (ep (em 123066) 1 true) [(3,8192),(4,16384),(5,8192),(7,32768),(13,8),(14,8),(15,16),(16,0)] 7 (by decide +kernel) (by decide +kernel)
theorem leaf122937_all : Bound (masked 122937) 7 := supportFee (em 122937) [(0,32768),(3,8192),(4,16384),(5,8192),(13,8),(14,8),(15,1),(16,32)] 7 (by decide +kernel) (by decide +kernel)
theorem leaf57388_14 : Bound (pin (masked 57388) 14 true) 4 := supportFee (ep (em 57388) 14 true) [(2,8192),(3,0),(5,8192),(13,4),(15,32)] 4 (by decide +kernel) (by decide +kernel)
theorem leaf24620_all : Bound (masked 24620) 4 := supportFee (em 24620) [(2,8192),(3,8192),(5,8192),(13,4),(14,8)] 4 (by decide +kernel) (by decide +kernel)
theorem leaf960029_0 : Bound (pin (masked 960029) 0 true) 9 := supportFee (ep (em 960029) 0 true) [(2,8192),(3,8192),(4,524288),(9,131072),(10,262144),(13,4),(15,0),(17,4),(18,8),(19,16)] 9 (by decide +kernel) (by decide +kernel)
theorem leaf713321_all : Bound (masked 713321) 9 := supportFee (em 713321) [(0,32768),(3,8192),(5,8192),(6,16384),(9,131072),(13,8),(14,8),(15,1),(17,64),(19,512)] 9 (by decide +kernel) (by decide +kernel)
theorem leaf1303152_4 : Bound (pin (masked 1303152) 4 true) 8 := supportFee (ep (em 1303152) 4 true) [(5,8192),(6,65536),(9,131072),(13,32),(14,0),(15,0),(16,32),(17,64),(20,32)] 8 (by decide +kernel) (by decide +kernel)
theorem leaf1302640_all : Bound (masked 1302640) 8 := supportFee (em 1302640) [(4,16384),(5,8192),(6,16384),(13,32),(14,16),(15,16),(16,32),(17,64),(20,32)] 8 (by decide +kernel) (by decide +kernel)
theorem leaf1171514_3 : Bound (pin (masked 1171514) 3 true) 7 := supportFee (ep (em 1171514) 3 true) [(1,65536),(4,32768),(5,32768),(13,0),(14,0),(15,16),(16,2),(20,32)] 7 (by decide +kernel) (by decide +kernel)
theorem leaf1171498_all : Bound (masked 1171498) 7 := supportFee (em 1171498) [(1,65536),(3,8192),(5,8192),(13,8),(14,8),(15,32),(16,2),(20,32)] 7 (by decide +kernel) (by decide +kernel)
theorem leaf385336_4 : Bound (pin (masked 385336) 4 true) 7 := supportFee (ep (em 385336) 4 true) [(3,8192),(5,8192),(8,65536),(13,8),(14,0),(15,0),(16,32),(18,8)] 7 (by decide +kernel) (by decide +kernel)
theorem leaf127032_12 : Bound (pin (masked 127032) 12 true) 6 := supportFee (ep (em 127032) 12 true) [(3,8192),(4,32768),(5,8192),(13,8),(14,0),(15,16),(16,32)] 6 (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.FormReplay9829
