import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_555

namespace Inl
open PEqualNP PEqualNP.MetaComplexity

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

end Inl

namespace Inl
open PEqualNP PEqualNP.MetaComplexity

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

end Inl

namespace Inl
open PEqualNP PEqualNP.MetaComplexity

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

end Inl

namespace Inl
open PEqualNP PEqualNP.MetaComplexity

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

end Inl

namespace Inl.PermInputs
open PEqualNP PEqualNP.MetaComplexity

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

end Inl.PermInputs

namespace Inl.Forest
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.PermInputs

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
  have h' := Inl.gate_elim n _ b s hdep' hnc' hg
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

end Inl.Forest

namespace Inl.Forest
open PEqualNP PEqualNP.MetaComplexity

open SimpleGraph

theorem exists_longest_path {V : Type*} [Fintype V] (G : SimpleGraph V) [Nonempty V] :
    ∃ (a b : V) (P : G.Walk a b), P.IsPath ∧
      ∀ (c d : V) (Q : G.Walk c d), Q.IsPath → Q.length ≤ P.length := by
  by_contra hno
  push_neg at hno
  have hk : ∀ k : ℕ, ∃ (a b : V) (P : G.Walk a b), P.IsPath ∧ k ≤ P.length := by
    intro k
    induction k with
    | zero =>
      obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨v, v, Walk.nil, Walk.IsPath.nil, le_refl _⟩
    | succ k ih =>
      obtain ⟨a, b, P, hP, hk⟩ := ih
      obtain ⟨c, d, Q, hQ, hlt⟩ := hno a b P hP
      exact ⟨c, d, Q, hQ, by omega⟩
  obtain ⟨a, b, P, hP, hle⟩ := hk (Fintype.card V)
  have := hP.length_lt
  omega

theorem forest_good_leaf {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic)
    (he : ∃ u v : V, G.Adj u v) :
    ∃ l p : V, G.Adj l p ∧ (∀ w, G.Adj l w → w = p) ∧
      ((∃ q : V, ∀ w, G.Adj p w → w = l ∨ w = q) ∨
        (∃ l' : V, l' ≠ l ∧ G.Adj p l' ∧ ∀ w, G.Adj l' w → w = p)) := by
  classical
  obtain ⟨u0, v0, h0⟩ := he
  haveI : Nonempty V := ⟨u0⟩
  obtain ⟨l, z, P, hP, hmax⟩ := exists_longest_path G
  have h1 : 1 ≤ P.length := by
    have := hmax u0 v0 (Walk.cons h0 Walk.nil) (by simp [Walk.cons_isPath_iff, h0.ne])
    simpa using this
  cases P with
  | nil => simp at h1
  | @cons _ p _ hlp P' =>
    rw [Walk.cons_isPath_iff] at hP
    obtain ⟨hP', hlP'⟩ := hP
    have hmax' : ∀ (c d : V) (Q : G.Walk c d), Q.IsPath → Q.length ≤ P'.length + 1 := by
      intro c d Q hQ
      have := hmax c d Q hQ
      simpa using this
    have hPfull : (Walk.cons hlp P').IsPath := (Walk.cons_isPath_iff _ _).2 ⟨hP', hlP'⟩
    have hleaf : ∀ w, G.Adj l w → w = p := by
      intro w hw
      by_cases hm : w ∈ (Walk.cons hlp P').support
      · have := hG.eq_snd_of_adj_start hPfull hw hm
        simpa using this
      · exfalso
        have hQ : (Walk.cons hw.symm (Walk.cons hlp P')).IsPath :=
          (Walk.cons_isPath_iff _ _).2 ⟨hPfull, hm⟩
        have := hmax' _ _ _ hQ
        simp at this
    refine ⟨l, p, hlp, hleaf, ?_⟩

    have hoff : ∀ w, G.Adj p w → w ∉ (Walk.cons hlp P').support →
        ∀ u, G.Adj w u → u = p := by
      intro w hw hwm u hu
      have hwP' : w ∉ P'.support := by
        intro h; exact hwm (by simp [h])
      have hQ : (Walk.cons hw.symm P').IsPath := (Walk.cons_isPath_iff _ _).2 ⟨hP', hwP'⟩
      by_cases hm : u ∈ (Walk.cons hw.symm P').support
      · have := hG.eq_snd_of_adj_start hQ hu hm
        simpa using this
      · exfalso
        have hQ2 : (Walk.cons hu.symm (Walk.cons hw.symm P')).IsPath :=
          (Walk.cons_isPath_iff _ _).2 ⟨hQ, hm⟩
        have := hmax' _ _ _ hQ2
        simp at this
    by_cases hex : ∃ l' : V, l' ≠ l ∧ G.Adj p l' ∧ ∀ w, G.Adj l' w → w = p
    · exact Or.inr hex
    · left
      refine ⟨P'.snd, fun w hw => ?_⟩
      by_cases hwl : w = l
      · exact Or.inl hwl
      · right
        by_cases hm : w ∈ P'.support
        · exact hG.eq_snd_of_adj_start hP' hw hm
        · exfalso
          apply hex
          refine ⟨w, hwl, hw, hoff w hw ?_⟩
          simp [hwl, hm]

end Inl.Forest

namespace Inl.Forest
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.PermInputs
open SimpleGraph

noncomputable def F {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n → Bool) :
    Bool :=
  @decide ((∃ a ∈ A, x a = true) ∨ ∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true)
    (Classical.propDecidable _)

theorem F_true {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n → Bool) :
    F G A x = true ↔
      ((∃ a ∈ A, x a = true) ∨ ∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true) := by
  unfold F
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem F_eq {n : ℕ} (G G' : SimpleGraph (Fin n)) (A A' : Finset (Fin n)) (x y : Fin n → Bool)
    (h : ((∃ a ∈ A, x a = true) ∨ ∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true) ↔
      ((∃ a ∈ A', y a = true) ∨ ∃ i j : Fin n, G'.Adj i j ∧ y i = true ∧ y j = true)) :
    F G A x = F G' A' y := by
  rw [Bool.eq_iff_iff, F_true, F_true]
  exact h

theorem F_zero {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    F G A (fun _ => false) = false := by
  rw [Bool.eq_false_iff, ne_eq, F_true]
  simp

theorem F_nc {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (h : A.Nonempty ∨ ∃ i j : Fin n, G.Adj i j) :
    ∃ x y : Fin n → Bool, F G A x ≠ F G A y := by
  refine ⟨fun _ => true, fun _ => false, ?_⟩
  rw [F_zero]
  have : F G A (fun _ => true) = true := by
    rw [F_true]
    rcases h with ⟨a, ha⟩ | ⟨i, j, hij⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨i, j, hij, rfl, rfl⟩
  rw [this]
  simp

theorem F_dep {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u v : Fin n)
    (huv : G.Adj u v) (hv : v ∉ A) :
    ∃ x : Fin n → Bool, F G A (Function.update x u (!x u)) ≠ F G A x := by
  have hne : u ≠ v := huv.ne
  refine ⟨Function.update (fun _ => false) v true, ?_⟩
  have h1 : F G A (Function.update (Function.update (fun _ => false) v true) u
      (!(Function.update (fun _ => false) v true u))) = true := by
    rw [F_true]
    right
    refine ⟨u, v, huv, ?_, ?_⟩
    · simp [Function.update_of_ne hne]
    · simp [Function.update_of_ne hne.symm]
  have h2 : F G A (Function.update (fun _ => false) v true) = false := by
    rw [Bool.eq_false_iff, ne_eq, F_true]
    rintro (⟨a, ha, hx⟩ | ⟨i, j, hij, hi, hj⟩)
    · by_cases hav : a = v
      · exact hv (hav ▸ ha)
      · simp [Function.update_of_ne hav] at hx
    · have hiv : i = v := by
        by_contra h; simp [Function.update_of_ne h] at hi
      have hjv : j = v := by
        by_contra h; simp [Function.update_of_ne h] at hj
      exact hij.ne (hiv.trans hjv.symm)
  rw [h1, h2]
  simp

theorem F_dep_A {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (a : Fin n)
    (ha : a ∈ A) :
    ∃ x : Fin n → Bool, F G A (Function.update x a (!x a)) ≠ F G A x := by
  refine ⟨fun _ => false, ?_⟩
  rw [F_zero]
  have : F G A (Function.update (fun _ => false) a (!false)) = true := by
    rw [F_true]
    exact Or.inl ⟨a, ha, by simp⟩
  rw [this]
  simp

theorem restrict_false {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (l p : Fin n)
    (hlA : l ∉ A) (hleaf : ∀ w, G.Adj l w → w = p) (x : Fin n → Bool) :
    F G A (Function.update x l false) = F (G.deleteEdges {s(l, p)}) A x := by
  apply F_eq
  apply or_congr
  · constructor
    · rintro ⟨a, ha, h⟩
      have hal : a ≠ l := fun e => hlA (e ▸ ha)
      exact ⟨a, ha, by rwa [Function.update_of_ne hal] at h⟩
    · rintro ⟨a, ha, h⟩
      have hal : a ≠ l := fun e => hlA (e ▸ ha)
      exact ⟨a, ha, by rwa [Function.update_of_ne hal]⟩
  · constructor
    · rintro ⟨i, j, hij, hi, hj⟩
      have hil : i ≠ l := by rintro rfl; simp at hi
      have hjl : j ≠ l := by rintro rfl; simp at hj
      refine ⟨i, j, ?_, by rwa [Function.update_of_ne hil] at hi,
        by rwa [Function.update_of_ne hjl] at hj⟩
      rw [deleteEdges_adj]
      refine ⟨hij, ?_⟩
      simp [Sym2.eq_iff, hil, hjl]
    · rintro ⟨i, j, hij, hi, hj⟩
      rw [deleteEdges_adj] at hij
      obtain ⟨hij, hne⟩ := hij
      have hil : i ≠ l := by
        rintro rfl
        have := hleaf j hij
        subst this
        exact hne rfl
      have hjl : j ≠ l := by
        rintro rfl
        have := hleaf i hij.symm
        subst this
        exact hne (Sym2.eq_swap)
      exact ⟨i, j, hij, by rwa [Function.update_of_ne hil], by rwa [Function.update_of_ne hjl]⟩

theorem restrict_true {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (l p q : Fin n)
    (hlA : l ∉ A) (hlp : G.Adj l p) (hleaf : ∀ w, G.Adj l w → w = p)
    (hp : ∀ w, G.Adj p w → w = l ∨ w = q) (x : Fin n → Bool) :
    F G A (Function.update x l true) = F (G.deleteEdges {s(p, l), s(p, q)}) (insert p A) x := by
  have hpl : p ≠ l := hlp.ne.symm
  have hA : ∀ a ∈ A, Function.update x l true a = x a := fun a ha =>
    Function.update_of_ne (by rintro rfl; exact hlA ha) _ _

  have hG1 : ∀ i j, (G.deleteEdges {s(p, l), s(p, q)}).Adj i j → i ≠ p ∧ i ≠ l := by
    intro i j hij
    rw [deleteEdges_adj] at hij
    obtain ⟨hij, hne⟩ := hij
    constructor
    · rintro rfl
      rcases hp j hij with rfl | rfl
      · exact hne (by simp)
      · exact hne (by simp)
    · rintro rfl
      have := hleaf j hij
      subst this
      exact hne (by simp [Sym2.eq_swap])
  apply F_eq
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨i, j, hij, hi, hj⟩)
    · exact Or.inl ⟨a, Finset.mem_insert_of_mem ha, by rwa [hA a ha] at h⟩
    · by_cases hip : i = p
      · subst hip
        exact Or.inl ⟨i, Finset.mem_insert_self _ _, by rwa [Function.update_of_ne hpl] at hi⟩
      by_cases hjp : j = p
      · subst hjp
        exact Or.inl ⟨j, Finset.mem_insert_self _ _, by rwa [Function.update_of_ne hpl] at hj⟩
      have hil : i ≠ l := by
        rintro rfl; exact hjp (hleaf j hij)
      have hjl : j ≠ l := by
        rintro rfl; exact hip (hleaf i hij.symm)
      right
      refine ⟨i, j, ?_, by rwa [Function.update_of_ne hil] at hi,
        by rwa [Function.update_of_ne hjl] at hj⟩
      rw [deleteEdges_adj]
      refine ⟨hij, ?_⟩
      simp [Sym2.eq_iff, hip, hjp]
  · rintro (⟨a, ha, h⟩ | ⟨i, j, hij, hi, hj⟩)
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · right
        exact ⟨l, a, hlp, by simp, by rwa [Function.update_of_ne hpl]⟩
      · exact Or.inl ⟨a, ha, by rwa [hA a ha]⟩
    · right
      have hi' := hG1 i j hij
      have hj' := hG1 j i hij.symm
      rw [deleteEdges_adj] at hij
      exact ⟨i, j, hij.1, by rwa [Function.update_of_ne hi'.2],
        by rwa [Function.update_of_ne hj'.2]⟩

def Cov {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ i j, G.Adj i j → i ∈ T ∨ j ∈ T

theorem cov_insert {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Sym2 (Fin n))) (p : Fin n)
    (hS : ∀ e ∈ S, p ∈ e) (T : Finset (Fin n)) (hT : Cov (G.deleteEdges S) T) :
    Cov G (insert p T) := by
  intro i j hij
  by_cases he : s(i, j) ∈ S
  · have := hS _ he
    rcases Sym2.mem_iff.1 this with rfl | rfl
    · exact Or.inl (Finset.mem_insert_self _ _)
    · exact Or.inr (Finset.mem_insert_self _ _)
  · rcases hT i j ((deleteEdges_adj).2 ⟨hij, he⟩) with h | h
    · exact Or.inl (Finset.mem_insert_of_mem h)
    · exact Or.inr (Finset.mem_insert_of_mem h)

theorem cov_swap {n : ℕ} (G : SimpleGraph (Fin n)) (l p l' : Fin n) (k : ℕ)
    (hll' : l' ≠ l) (hl'p : G.Adj p l') (hleaf' : ∀ w, G.Adj l' w → w = p)
    (hk : ∀ T, Cov G T → k ≤ T.card) (T : Finset (Fin n))
    (hT : Cov (G.deleteEdges {s(l, p)}) T) : k ≤ T.card := by
  have hS : ∀ e ∈ ({s(l, p)} : Set (Sym2 (Fin n))), p ∈ e := by
    intro e he
    rw [Set.mem_singleton_iff] at he
    subst he
    exact Sym2.mem_mk_right _ _
  by_cases hpT : p ∈ T
  · have := hk _ (cov_insert G _ p hS T hT)
    rwa [Finset.insert_eq_of_mem hpT] at this
  · have hl'T : l' ∈ T := by
      have hpl' : p ≠ l' := hl'p.ne
      rcases hT p l' ((deleteEdges_adj).2 ⟨hl'p, by
          simp [Sym2.eq_iff, hll', hpl'.symm]⟩) with h | h
      · exact absurd h hpT
      · exact h
    have hcov : Cov G (insert p (T.erase l')) := by
      intro i j hij
      by_cases hip : i = p
      · exact Or.inl (hip ▸ Finset.mem_insert_self _ _)
      by_cases hjp : j = p
      · exact Or.inr (hjp ▸ Finset.mem_insert_self _ _)
      have h0 : (G.deleteEdges {s(l, p)}).Adj i j :=
        (deleteEdges_adj).2 ⟨hij, by simp [Sym2.eq_iff, hip, hjp]⟩
      rcases hT i j h0 with h | h
      · have hil' : i ≠ l' := by
          rintro rfl; exact hjp (hleaf' j hij)
        exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hil', h⟩))
      · have hjl' : j ≠ l' := by
          rintro rfl; exact hip (hleaf' i hij.symm)
        exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hjl', h⟩))
    have h1 := hk _ hcov
    have h2 := Finset.card_insert_le p (T.erase l')
    have h3 := Finset.card_erase_add_one hl'T
    omega

theorem ncard_del1 {n : ℕ} (G : SimpleGraph (Fin n)) (l p : Fin n) (h : G.Adj l p) :
    (G.deleteEdges {s(l, p)}).edgeSet.ncard + 1 = G.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]
  exact Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.2 h)

theorem ncard_del2 {n : ℕ} (G : SimpleGraph (Fin n)) (l p q : Fin n) (h : G.Adj l p) :
    G.edgeSet.ncard ≤ (G.deleteEdges {s(p, l), s(p, q)}).edgeSet.ncard + 2 ∧
      (G.deleteEdges {s(p, l), s(p, q)}).edgeSet.ncard < G.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]
  constructor
  · have h1 := Set.ncard_le_ncard_sdiff_add_ncard G.edgeSet ({s(p, l), s(p, q)} : Set (Sym2 (Fin n)))
    have h2 := Set.ncard_insert_le (s(p, l)) ({s(p, q)} : Set (Sym2 (Fin n)))
    rw [Set.ncard_singleton] at h2
    omega
  · have hmem : s(l, p) ∈ G.edgeSet := G.mem_edgeSet.2 h
    have hsub : G.edgeSet \ {s(p, l), s(p, q)} ⊆ G.edgeSet \ {s(l, p)} := by
      intro e he
      refine ⟨he.1, ?_⟩
      intro he'
      apply he.2
      rw [Set.mem_singleton_iff] at he'
      rw [he', Sym2.eq_swap]
      exact Set.mem_insert _ _
    have h1 := Set.ncard_le_ncard hsub
    have h2 := Set.ncard_sdiff_singleton_lt_of_mem hmem
    omega

theorem noedge_ncard {n : ℕ} (G : SimpleGraph (Fin n)) (h : ∀ i j, ¬ G.Adj i j) :
    G.edgeSet.ncard = 0 := by
  have : G.edgeSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro e
    induction e using Sym2.ind with
    | _ i j => exact fun he => h i j (G.mem_edgeSet.1 he)
  rw [this, Set.ncard_empty]

theorem del_p_adj {n : ℕ} (G : SimpleGraph (Fin n)) (l p q : Fin n)
    (hp : ∀ w, G.Adj p w → w = l ∨ w = q) (i j : Fin n)
    (hij : (G.deleteEdges {s(p, l), s(p, q)}).Adj i j) : i ≠ p := by
  rw [deleteEdges_adj] at hij
  obtain ⟨hij, hne⟩ := hij
  rintro rfl
  rcases hp j hij with rfl | rfl
  · exact hne (by simp)
  · exact hne (by simp)

theorem claimQ : ∀ (m n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (k s : ℕ),
    G.edgeSet.ncard = m → G.IsAcyclic → (∀ i j, G.Adj i j → i ∉ A) →
    (∀ T, Cov G T → k ≤ T.card) → (A.Nonempty ∨ ∃ i j, G.Adj i j) →
    HasCircuitSize n (F G A) s → A.card + m + k ≤ s + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n G A k s hm hac hinv hk hne hC
  by_cases hE : ∃ i j, G.Adj i j
  swap
  · push_neg at hE
    have hk0 : k ≤ (∅ : Finset (Fin n)).card := hk ∅ (fun i j h => absurd h (hE i j))
    have hm0 : m = 0 := by rw [← hm]; exact noedge_ncard G hE
    have := dep_lower_set n (F G A) A (fun a ha => F_dep_A G A a ha) s hC
    simp at hk0
    omega
  obtain ⟨l, p, hlp, hleaf, hcase⟩ := forest_good_leaf G hac hE
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := l.2; omega⟩
  have hlA : l ∉ A := hinv l p hlp
  have hpA : p ∉ A := hinv p l hlp.symm
  have hdepl := F_dep G A l p hlp hpA
  have hdepp := F_dep G A p l hlp.symm hlA
  have hs1 : 2 ≤ s + 1 := by
    have := dep_lower_set _ (F G A) {l, p} (by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hdepl
      · rw [Finset.mem_singleton] at hi
        subst hi
        exact hdepp) s hC
    rwa [Finset.card_pair hlp.ne] at this
  set G0 := G.deleteEdges {s(l, p)} with hG0
  have hm0 : G0.edgeSet.ncard + 1 = m := by rw [← hm]; exact ncard_del1 G l p hlp
  have hac0 : G0.IsAcyclic := hac.anti (deleteEdges_le _)
  have hinv0 : ∀ i j, G0.Adj i j → i ∉ A := fun i j h => hinv i j ((deleteEdges_adj).1 h).1
  have hS0 : ∀ e ∈ ({s(l, p)} : Set (Sym2 (Fin (n' + 1)))), p ∈ e := by
    intro e he
    rw [Set.mem_singleton_iff] at he
    subst he
    exact Sym2.mem_mk_right _ _
  have hrf : (fun x => F G A (Function.update x l false)) = F G0 A :=
    funext (restrict_false G A l p hlA hleaf)
  rcases hcase with ⟨q, hq⟩ | ⟨l', hl'l, hpl', hleaf'⟩
  · set G1 := G.deleteEdges {s(p, l), s(p, q)} with hG1
    by_cases h0 : A.Nonempty ∨ ∃ i j, G0.Adj i j
    · have hrt : (fun x => F G A (Function.update x l true)) = F G1 (insert p A) :=
        funext (restrict_true G A l p q hlA hlp hleaf hq)
      have hnc : ∀ b : Bool, ∃ x y : Fin (n' + 1) → Bool,
          F G A (Function.update x l b) ≠ F G A (Function.update y l b) := by
        intro b
        cases b
        · obtain ⟨x, y, hxy⟩ := F_nc G0 A h0
          refine ⟨x, y, ?_⟩
          have e1 := congrFun hrf x
          have e2 := congrFun hrf y
          rw [e1, e2]; exact hxy
        · obtain ⟨x, y, hxy⟩ := F_nc G1 (insert p A) (Or.inl (Finset.insert_nonempty _ _))
          refine ⟨x, y, ?_⟩
          have e1 := congrFun hrt x
          have e2 := congrFun hrt y
          rw [e1, e2]; exact hxy
      obtain ⟨b, s', hs', hC'⟩ := gate_elim_at n' (F G A) l s hdepl hnc hC
      cases b
      · rw [hrf] at hC'
        have hk0 : ∀ T, Cov G0 T → k - 1 ≤ T.card := fun T hT => by
          have := hk _ (cov_insert G _ p hS0 T hT)
          have := Finset.card_insert_le p T
          omega
        have := ih G0.edgeSet.ncard (by omega) _ G0 A (k - 1) s' rfl hac0 hinv0 hk0 h0 hC'
        omega
      · rw [hrt] at hC'
        have hS1 : ∀ e ∈ ({s(p, l), s(p, q)} : Set (Sym2 (Fin (n' + 1)))), p ∈ e := by
          intro e he
          rcases he with rfl | he
          · exact Sym2.mem_mk_left _ _
          · rw [Set.mem_singleton_iff] at he
            subst he
            exact Sym2.mem_mk_left _ _
        have hk1 : ∀ T, Cov G1 T → k - 1 ≤ T.card := fun T hT => by
          have := hk _ (cov_insert G _ p hS1 T hT)
          have := Finset.card_insert_le p T
          omega
        have hac1 : G1.IsAcyclic := hac.anti (deleteEdges_le _)
        have hinv1 : ∀ i j, G1.Adj i j → i ∉ insert p A := by
          intro i j h hi
          rcases Finset.mem_insert.1 hi with heq | hi
          · exact del_p_adj G l p q hq i j h heq
          · exact hinv i j ((deleteEdges_adj).1 h).1 hi
        obtain ⟨hc1, hc2⟩ := ncard_del2 G l p q hlp
        rw [← hG1] at hc1 hc2
        have := ih G1.edgeSet.ncard (by omega) _ G1 (insert p A) (k - 1) s' rfl hac1 hinv1
          hk1 (Or.inl (Finset.insert_nonempty _ _)) hC'
        rw [Finset.card_insert_of_notMem hpA] at this
        omega
    · push_neg at h0
      obtain ⟨hA0, hG00⟩ := h0
      have hm1 : m = 1 := by
        have := noedge_ncard G0 hG00
        omega
      have hk1 : k ≤ ({p} : Finset (Fin (n' + 1))).card := by
        apply hk
        intro i j hij
        have h1 := hG00 i j
        rw [deleteEdges_adj] at h1
        push_neg at h1
        have h2 := h1 hij
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at h2
        rcases h2 with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Or.inr (Finset.mem_singleton_self _)
        · exact Or.inl (Finset.mem_singleton_self _)
      rw [Finset.card_singleton] at hk1
      subst hA0
      simp only [Finset.card_empty]
      omega
  · obtain ⟨s0, rfl⟩ : ∃ s0, s = s0 + 1 := ⟨s - 1, by omega⟩
    have hpl'0 : G0.Adj p l' := (deleteEdges_adj).2 ⟨hpl', by
      simp [Sym2.eq_iff, hl'l, hpl'.ne.symm]⟩
    have hnc0 : ∃ x y : Fin (n' + 1) → Bool,
        F G A (Function.update x l false) ≠ F G A (Function.update y l false) := by
      obtain ⟨x, y, hxy⟩ := F_nc G0 A (Or.inr ⟨p, l', hpl'0⟩)
      refine ⟨x, y, ?_⟩
      have e1 := congrFun hrf x
      have e2 := congrFun hrf y
      rw [e1, e2]; exact hxy
    have hC' := one_gate_at n' (F G A) l false s0 hdepl hnc0 hC
    rw [hrf] at hC'
    have hk0 : ∀ T, Cov G0 T → k ≤ T.card := cov_swap G l p l' k hl'l hpl' hleaf' hk
    have := ih G0.edgeSet.ncard (by omega) _ G0 A k s0 rfl hac0 hinv0 hk0
      (Or.inr ⟨p, l', hpl'0⟩) hC'
    omega

theorem forest_bound : ∀ (n k s : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsAcyclic → (∃ i j : Fin n, G.Adj i j) →
    (∀ T : Finset (Fin n), (∀ i j : Fin n, G.Adj i j → i ∈ T ∨ j ∈ T) → k ≤ T.card) →
    HasCircuitSize n
      (fun x : Fin n → Bool => decide (∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true)) s →
    G.edgeFinset.card + k ≤ s + 1 := by
  intro n k s G _ hac hE hk hC
  have hf : (fun x : Fin n → Bool =>
      decide (∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true)) = F G ∅ := by
    funext x
    rw [Bool.eq_iff_iff, F_true, decide_eq_true_iff]
    simp
  rw [hf] at hC
  have := claimQ _ n G ∅ k s rfl hac (by simp) (fun T hT => hk T hT) (Or.inr hE) hC
  have he : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [Finset.card_empty] at this
  omega

end Inl.Forest

namespace Inl.PadOr
open PEqualNP PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.PermInputs

theorem fold_prefix (gs : List Gate) : ∀ w : List Bool, ∃ t : List Bool,
    gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w = w ++ t ∧
      t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨[g.op.eval (g.inputs.map fun i => w.getD i false)] ++ t, ?_, ?_⟩
    · simp only [List.foldl_cons]; rw [ht]; simp
    · simp [hl]

def addOr (C : Circuit) (n a : ℕ) : Circuit :=
  ⟨C.gates ++ [⟨GateOp.or, [a, C.output]⟩], n + C.gates.length⟩

theorem addOr_eval (C : Circuit) (x : List Bool) (a : ℕ) (ha : a < x.length) :
    (addOr C x.length a).eval x = (x.getD a false || C.eval x) := by
  obtain ⟨t, ht, hl⟩ := fold_prefix C.gates x
  have hw : C.wires x = x ++ t := ht
  have hw2 : (addOr C x.length a).wires x =
      C.wires x ++ [GateOp.or.eval ([a, C.output].map fun i => (C.wires x).getD i false)] := by
    simp [addOr, Circuit.wires, List.foldl_append]
  have hlen : (C.wires x).length = x.length + C.gates.length := by
    rw [hw, List.length_append, hl]
  unfold Circuit.eval
  rw [hw2]
  have hout : (addOr C x.length a).output = (C.wires x).length := by
    simp [addOr, hlen]
  rw [hout, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
  have hxa : (C.wires x).getD a false = x.getD a false := by
    rw [hw, List.getD_append _ _ _ _ ha]
  simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, hxa,
    Bool.or_false]
  rfl

theorem pad_up (n s : ℕ) (f : (Fin n → Bool) → Bool) (h : HasCircuitSize n f s) :
    HasCircuitSize (n + 1)
      (fun x : Fin (n + 1) → Bool => x (Fin.last n) || f (fun i : Fin n => x i.castSucc))
      (s + 1) := by
  obtain ⟨C, ok, hsz, hev⟩ := relabel_size (Fin.castSucc : Fin n → Fin (n + 1)) f s h
  refine ⟨addOr C (n + 1) n, ?_, ?_, ?_⟩
  · intro g hg
    simp only [addOr, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | hg
    · exact ok g hg
    · subst hg; simp
  · have : C.gates.length ≤ s := hsz
    simp [addOr, Circuit.size]; omega
  · intro x
    have hl : (List.ofFn x).length = n + 1 := List.length_ofFn
    have e := addOr_eval C (List.ofFn x) n (by rw [hl]; omega)
    rw [hl] at e
    rw [e, hev x]
    have : (List.ofFn x).getD n false = x (Fin.last n) := by
      rw [List.getD_eq_getElem _ _ (by rw [hl]; omega), List.getElem_ofFn]; rfl
    rw [this]; rfl

theorem pad_down (n s : ℕ) (f : (Fin n → Bool) → Bool) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (h : HasCircuitSize (n + 1)
      (fun x : Fin (n + 1) → Bool => x (Fin.last n) || f (fun i : Fin n => x i.castSucc))
      (s + 1)) : HasCircuitSize n f s := by
  obtain ⟨y, y', hyy⟩ := hnc
  set g : (Fin (n + 1) → Bool) → Bool :=
    fun x => x (Fin.last n) || f (fun i : Fin n => x i.castSucc) with hg
  have hupd : ∀ (x : Fin (n + 1) → Bool) (b : Bool),
      (fun i : Fin n => Function.update x (Fin.last n) b i.castSucc) = fun i => x i.castSucc := by
    intro x b; funext i
    exact Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _
  have hres : ∀ x : Fin (n + 1) → Bool,
      g (Function.update x (Fin.last n) false) = f (fun i : Fin n => x i.castSucc) := by
    intro x; simp only [hg]; rw [hupd]; simp
  have hsn : ∀ z : Fin n → Bool, ∀ b : Bool, (fun i : Fin n => (Fin.snoc z b : Fin (n + 1) → Bool) i.castSucc) = z := by
    intro z b; funext i; exact Fin.snoc_castSucc (α := fun _ => Bool) ..

  obtain ⟨z, hz⟩ : ∃ z : Fin n → Bool, f z = false := by
    cases h1 : f y
    · exact ⟨y, h1⟩
    · cases h2 : f y'
      · exact ⟨y', h2⟩
      · exact absurd (h1.trans h2.symm) hyy
  have hdep : ∃ x : Fin (n + 1) → Bool,
      g (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ g x := by
    refine ⟨Fin.snoc z false, ?_⟩
    simp only [hg, Function.update_self, Fin.snoc_last]
    rw [hupd, hsn, hz]; simp
  have hnc' : ∃ x x' : Fin (n + 1) → Bool,
      g (Function.update x (Fin.last n) false) ≠ g (Function.update x' (Fin.last n) false) := by
    refine ⟨Fin.snoc y false, Fin.snoc y' false, ?_⟩
    rw [hres, hres, hsn, hsn]; exact hyy
  have h1 := Inl.Forest.one_gate_at n g (Fin.last n) false s hdep hnc' h
  have h1' : HasCircuitSize (n + 1) (fun x : Fin (n + 1) → Bool => f (fun i : Fin n => x i.castSucc)) s := by
    have e : (fun x => g (Function.update x (Fin.last n) false))
        = (fun x : Fin (n + 1) → Bool => f (fun i : Fin n => x i.castSucc)) := by
      funext x; exact hres x
    rw [← e]; exact h1

  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    cases n with
    | zero => exact absurd (congrArg f (Subsingleton.elim y y')) hyy
    | succ m => exact ⟨m, rfl⟩
  let π : Fin (m + 1 + 1) → Fin (m + 1) := Fin.lastCases 0 id
  have h2 := relabel_size π _ s h1'
  have e : (fun x : Fin (m + 1) → Bool => f (fun i : Fin (m + 1) => (x ∘ π) i.castSucc)) = f := by
    funext x; congr 1; funext i; simp [π, Fin.lastCases_castSucc]
  rw [e] at h2; exact h2

theorem pad_or (n s : ℕ) (f : (Fin n → Bool) → Bool) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') :
    HasCircuitSize (n + 1)
      (fun x : Fin (n + 1) → Bool => x (Fin.last n) || f (fun i : Fin n => x i.castSucc))
      (s + 1) ↔ HasCircuitSize n f s :=
  ⟨pad_down n s f hnc, pad_up n s f⟩

end Inl.PadOr

namespace Aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.PermInputs

theorem size_mono {n : ℕ} {f : (Fin n → Bool) → Bool} {s t : ℕ} (h : HasCircuitSize n f s)
    (hst : s ≤ t) : HasCircuitSize n f t := by
  obtain ⟨C, ok, hs, hev⟩ := h
  exact ⟨C, ok, le_trans hs hst, hev⟩

theorem size_congr {n : ℕ} {f f' : (Fin n → Bool) → Bool} {s : ℕ} (h : HasCircuitSize n f s)
    (e : ∀ x, f x = f' x) : HasCircuitSize n f' s := by
  have : f = f' := funext e
  subst this; exact h

theorem size_zero {n : ℕ} {f : (Fin n → Bool) → Bool} (h : HasCircuitSize n f 0) :
    (∀ x, f x = false) ∨ ∃ i : Fin n, ∀ x, f x = x i := by
  obtain ⟨C, _, hs, hev⟩ := h
  have hg : C.gates = [] := List.eq_nil_of_length_eq_zero (by unfold Circuit.size at hs; omega)
  have hw : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = (List.ofFn x).getD C.output false := by
    intro x; unfold Circuit.eval Circuit.wires; rw [hg]; rfl
  by_cases ho : C.output < n
  · right
    refine ⟨⟨C.output, ho⟩, fun x => ?_⟩
    rw [← hev x, hw x, List.getD_eq_getElem _ _ (by simpa using ho), List.getElem_ofFn]
  · left
    intro x
    rw [← hev x, hw x, List.getD_eq_default _ _ (by simp; omega)]

theorem t1 {M : ℕ} (f : (Fin M → Bool) → Bool) (p : Fin M) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin M → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin M → Bool, f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize M f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize M (fun x => f (Function.update x p b)) s' := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by have := p.2; omega⟩
  cases s with
  | zero =>
    exfalso
    rcases size_zero h with h0 | ⟨i, hi⟩
    · obtain ⟨x, hx⟩ := hdep
      exact hx (by rw [h0, h0])
    · by_cases hip : i = p
      · subst hip
        obtain ⟨x, y, hxy⟩ := hnc
        exact hxy (by rw [hi, hi]; simp)
      · obtain ⟨x, hx⟩ := hdep
        exact hx (by rw [hi, hi, Function.update_of_ne hip])
  | succ s =>
    exact ⟨s, le_refl _, Inl.Forest.one_gate_at n f p b s hdep hnc h⟩

theorem t2 {M : ℕ} (f : (Fin M → Bool) → Bool) (p : Fin M) (s : ℕ)
    (hdep : ∃ x : Fin M → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∀ b : Bool, ∃ x y : Fin M → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize M f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize M (fun x => f (Function.update x p b)) s' := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by have := p.2; omega⟩
  exact gate_elim_at n f p s hdep hnc h

theorem pre_gate {M : ℕ} (H : (Fin (M + 1) → Bool) → Bool) (o : GateOp)
    (ho : o = GateOp.and ∨ o = GateOp.or) (i j : Fin M) (s : ℕ)
    (h : HasCircuitSize (M + 1) H s) :
    HasCircuitSize M (fun x => H (Fin.snoc x (o.eval [x i, x j]) : Fin (M + 1) → Bool))
      (s + 1) := by
  obtain ⟨C, ok, hs, hev⟩ := h
  refine ⟨⟨⟨o, [i.val, j.val]⟩ :: C.gates, C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · refine ⟨?_, by simp⟩
      rcases ho with rfl | rfl <;> simp
    · exact ok g hg
  · have : C.gates.length ≤ s := hs
    show (⟨o, [i.val, j.val]⟩ :: C.gates).length ≤ s + 1
    simp; omega
  · intro x
    show _ = H _
    rw [← hev]
    have hx : ∀ k : Fin M, (List.ofFn x).getD k.val false = x k := by
      intro k
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    have hsn : List.ofFn (Fin.snoc x (o.eval [x i, x j]) : Fin (M + 1) → Bool)
        = List.ofFn x ++ [o.eval [x i, x j]] := by
      rw [List.ofFn_succ']
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    unfold Circuit.eval Circuit.wires
    simp only [List.foldl_cons, List.map_cons, List.map_nil]
    rw [hx i, hx j, ← hsn]

theorem sub_or {M : ℕ} (H : (Fin M → Bool) → Bool) (j k : Fin M) (s : ℕ)
    (h : HasCircuitSize M H s) :
    HasCircuitSize M (fun x => H (Function.update x j (x j || x k))) (s + 1) := by
  let π : Fin M → Fin (M + 1) := fun i => if i = j then Fin.last M else i.castSucc
  have h1 := relabel_size π H s h
  have h2 := pre_gate (fun z => H (z ∘ π)) GateOp.or (Or.inr rfl) j k s h1
  refine size_congr h2 (fun x => ?_)
  show H _ = H _
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi
    simp [π, GateOp.eval]
  · simp [π, hi]

theorem or_last {M : ℕ} : ∀ (A : List (Fin M)) (H : (Fin (M + 1) → Bool) → Bool) (s : ℕ),
    A ≠ [] → HasCircuitSize (M + 1) H s →
    HasCircuitSize M (fun x => H (Fin.snoc x (A.any x) : Fin (M + 1) → Bool))
      (s + A.length - 1)
  | [], _, _, hA, _ => absurd rfl hA
  | [w], H, s, _, h => by
    have := relabel_size (Fin.lastCases w (fun i => i) : Fin (M + 1) → Fin M) H s h
    refine size_congr (size_mono this (by simp)) (fun x => ?_)
    show H _ = H _
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  | w :: w' :: A, H, s, _, h => by
    let π3 : Fin (M + 1) → Fin (M + 2) :=
      Fin.lastCases (Fin.last (M + 1)) (fun i => i.castSucc.castSucc)
    have h3 := relabel_size π3 H s h
    have h2 := pre_gate (fun z => H (z ∘ π3)) GateOp.or (Or.inr rfl) w.castSucc (Fin.last M)
      s h3
    have ih := or_last (w' :: A) _ (s + 1) (by simp) h2
    refine size_congr (size_mono ih (by simp; omega)) (fun x => ?_)
    show H _ = H _
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [π3, GateOp.eval]
    · simp [π3]

theorem any_toList {M : ℕ} (A : Finset (Fin M)) (x : Fin M → Bool) :
    A.toList.any x = decide (∃ w ∈ A, x w = true) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  simp

theorem add_star {M : ℕ} (H : (Fin M → Bool) → Bool) (v : Fin M) (A : Finset (Fin M))
    (hA : A.Nonempty) (s : ℕ) (h : HasCircuitSize M H s) :
    HasCircuitSize M (fun x => H x || (x v && decide (∃ w ∈ A, x w = true)))
      (s + A.card + 1) := by
  have h1 := Inl.PadOr.pad_up M s H h
  let π : Fin (M + 1) → Fin (M + 2) :=
    Fin.lastCases (Fin.last (M + 1)) (fun i => i.castSucc.castSucc)
  have h1' := relabel_size π _ (s + 1) h1
  have h2 := pre_gate _ GateOp.and (Or.inl rfl) v.castSucc (Fin.last M) (s + 1) h1'
  have hne : A.toList ≠ [] := by
    intro h0
    exact hA.ne_empty (Finset.toList_eq_nil.1 h0)
  have h3 := or_last A.toList _ (s + 1 + 1) hne h2
  refine size_congr (size_mono h3 (by rw [Finset.length_toList]; omega)) (fun x => ?_)
  simp only [π, Function.comp_def, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.snoc_last,
    Fin.snoc_castSucc, any_toList, GateOp.eval]
  cases H x <;> simp

end Aux

namespace Aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.Forest
open SimpleGraph

variable {N : ℕ}

def Ign (T : SimpleGraph (Fin N)) (R : Finset (Fin N)) (g : (Fin N → Bool) → Bool) : Prop :=
  ∀ x x' : Fin N → Bool, (∀ i : Fin N, (i ∈ R ∨ ∀ j : Fin N, ¬ T.Adj i j) → x i = x' i) →
    g x = g x'

def Sep (T : SimpleGraph (Fin N)) (R : Finset (Fin N)) : Prop :=
  ∀ r ∈ R, ∀ r' ∈ R, T.Reachable r r' → r = r'

def GH (g : (Fin N → Bool) → Bool) (R : Finset (Fin N)) : Prop :=
  (∃ x, g x = true) ∧ (∃ x, g x = false) ∧
    (∀ r ∈ R, ∃ x : Fin N → Bool, x r = true ∧ g x = false) ∧
    (∀ r ∈ R, ∃ x : Fin N → Bool, x r = false ∧ g x = false)

noncomputable def Fg (g : (Fin N → Bool) → Bool) (T : SimpleGraph (Fin N)) (x : Fin N → Bool) :
    Bool :=
  g x || F T ∅ x

noncomputable def P (N : ℕ) (g : (Fin N → Bool) → Bool) (S : Finset (Fin N))
    (z : Fin (N + N) → Bool) : Bool :=
  g (fun i => z (Fin.castAdd N i)) ||
    @decide (∃ r ∈ S, z (Fin.castAdd N r) = true ∧ z (Fin.natAdd N r) = true)
      (Classical.propDecidable _)

theorem P_true (g : (Fin N → Bool) → Bool) (S : Finset (Fin N)) (z : Fin (N + N) → Bool) :
    P N g S z = true ↔ (g (fun i => z (Fin.castAdd N i)) = true ∨
      ∃ r ∈ S, z (Fin.castAdd N r) = true ∧ z (Fin.natAdd N r) = true) := by
  unfold P
  rw [Bool.or_eq_true, @decide_eq_true_iff _ (Classical.propDecidable _)]

theorem Ign_mono {T T' : SimpleGraph (Fin N)} {R : Finset (Fin N)} {g : (Fin N → Bool) → Bool}
    (hle : T' ≤ T) (h : Ign T R g) : Ign T' R g := by
  intro x x' hx
  apply h
  intro i hi
  apply hx
  rcases hi with hi | hi
  · exact Or.inl hi
  · exact Or.inr (fun j hj => hi j (hle hj))

theorem Sep_mono {T T' : SimpleGraph (Fin N)} {R : Finset (Fin N)} (hle : T' ≤ T) (h : Sep T R) :
    Sep T' R := fun r hr r' hr' hrr => h r hr r' hr' (hrr.mono hle)

theorem Ign_upd {T : SimpleGraph (Fin N)} {R : Finset (Fin N)} {g : (Fin N → Bool) → Bool}
    (h : Ign T R g) {a w : Fin N} (haR : a ∉ R) (haw : T.Adj a w) (x : Fin N → Bool) (b : Bool) :
    g (Function.update x a b) = g x := by
  apply h
  intro i hi
  have hia : i ≠ a := by
    rintro rfl
    rcases hi with hi | hi
    · exact haR hi
    · exact hi w haw
  exact Function.update_of_ne hia _ _

theorem sep_adj {T : SimpleGraph (Fin N)} {R : Finset (Fin N)} (h : Sep T R) {i j : Fin N}
    (hij : T.Adj i j) (hi : i ∈ R) (hj : j ∈ R) : False :=
  hij.ne (h i hi j hj hij.reachable)

theorem F_false_iff (T : SimpleGraph (Fin N)) (x : Fin N → Bool) :
    F T ∅ x = false ↔ ∀ i j, T.Adj i j → x i = false ∨ x j = false := by
  rw [Bool.eq_false_iff, ne_eq, F_true]
  constructor
  · intro h i j hij
    by_contra hc
    push Not at hc
    exact h (Or.inr ⟨i, j, hij, by simpa using hc.1, by simpa using hc.2⟩)
  · rintro h (⟨a, ha, _⟩ | ⟨i, j, hij, hi, hj⟩)
    · simp at ha
    · rcases h i j hij with h' | h'
      · rw [h'] at hi; exact Bool.false_ne_true hi
      · rw [h'] at hj; exact Bool.false_ne_true hj

noncomputable def zf (T : SimpleGraph (Fin N)) (R : Finset (Fin N)) (x0 : Fin N → Bool) :
    Fin N → Bool :=
  fun i => @ite _ (i ∉ R ∧ ∃ j, T.Adj i j) (Classical.propDecidable _) false (x0 i)

theorem zf_fresh {T : SimpleGraph (Fin N)} {R : Finset (Fin N)} (x0 : Fin N → Bool) {i j : Fin N}
    (hi : i ∉ R) (hij : T.Adj i j) : zf T R x0 i = false := by
  unfold zf
  rw [@ite_eq_left _ (Classical.propDecidable _) ⟨hi, j, hij⟩]

theorem zf_root {T : SimpleGraph (Fin N)} {R : Finset (Fin N)} (x0 : Fin N → Bool) {i : Fin N}
    (hi : i ∈ R) : zf T R x0 i = x0 i := by
  unfold zf
  rw [@ite_eq_right _ (Classical.propDecidable _) (fun h => h.1 hi)]

theorem zf_g {T : SimpleGraph (Fin N)} {R : Finset (Fin N)} {g : (Fin N → Bool) → Bool}
    (h : Ign T R g) (x0 : Fin N → Bool) : g (zf T R x0) = g x0 := by
  apply h
  intro i hi
  unfold zf
  rw [@ite_eq_right _ (Classical.propDecidable _)]
  rintro ⟨hiR, j, hij⟩
  rcases hi with hi | hi
  · exact hiR hi
  · exact hi j hij

theorem F_zf {T T1 : SimpleGraph (Fin N)} {R : Finset (Fin N)} (hsep : Sep T R) (hle : T1 ≤ T)
    (x0 : Fin N → Bool) : F T1 ∅ (zf T R x0) = false := by
  rw [F_false_iff]
  intro i j hij
  have hij' := hle hij
  by_cases hi : i ∈ R
  · by_cases hj : j ∈ R
    · exact (sep_adj hsep hij' hi hj).elim
    · exact Or.inr (zf_fresh x0 hj hij'.symm)
  · exact Or.inl (zf_fresh x0 hi hij')

theorem Fg_nc {T : SimpleGraph (Fin N)} {R : Finset (Fin N)} {g : (Fin N → Bool) → Bool}
    (hG : GH g R) (hsep : Sep T R) (hign : Ign T R g) : ∃ x y, Fg g T x ≠ Fg g T y := by
  obtain ⟨x1, hx1⟩ := hG.1
  obtain ⟨x2, hx2⟩ := hG.2.1
  refine ⟨x1, zf T R x2, ?_⟩
  have e1 : Fg g T x1 = true := by unfold Fg; rw [hx1]; rfl
  have e2 : Fg g T (zf T R x2) = false := by
    unfold Fg; rw [zf_g hign, hx2, F_zf hsep le_rfl]; rfl
  rw [e1, e2]; simp

theorem Fg_ess {T : SimpleGraph (Fin N)} {R : Finset (Fin N)} {g : (Fin N → Bool) → Bool}
    (hG : GH g R) (hsep : Sep T R) (hign : Ign T R g) {a l : Fin N} (hl : l ∉ R)
    (hal : T.Adj a l) :
    ∃ x, Fg g T (Function.update x l (!x l)) ≠ Fg g T x := by
  have hla : l ≠ a := hal.ne.symm
  suffices hy : ∃ y : Fin N → Bool, g y = false ∧ y a = true ∧ y l = false ∧ F T ∅ y = false by
    obtain ⟨y, hgy, hya, hyl, hFy⟩ := hy
    refine ⟨y, ?_⟩
    have h1 : Fg g T (Function.update y l (!y l)) = true := by
      unfold Fg
      rw [Bool.or_eq_true, F_true]
      right; right
      refine ⟨a, l, hal, ?_, ?_⟩
      · rw [Function.update_of_ne hla.symm]; exact hya
      · rw [hyl]; simp
    have h2 : Fg g T y = false := by unfold Fg; rw [hgy, hFy]; rfl
    rw [h1, h2]; simp
  by_cases haR : a ∈ R
  · obtain ⟨x0, hx0a, hx0g⟩ := hG.2.2.1 a haR
    exact ⟨zf T R x0, by rw [zf_g hign]; exact hx0g, by rw [zf_root x0 haR]; exact hx0a,
      zf_fresh x0 hl hal.symm, F_zf hsep le_rfl x0⟩
  · obtain ⟨x0, hx0g, hx0p⟩ : ∃ x0 : Fin N → Bool, g x0 = false ∧
        ∀ p ∈ R, T.Adj a p → x0 p = false := by
      by_cases hp : ∃ p ∈ R, T.Adj a p
      · obtain ⟨p, hpR, hap⟩ := hp
        obtain ⟨x0, hx0p, hx0g⟩ := hG.2.2.2 p hpR
        refine ⟨x0, hx0g, fun p' hp'R hap' => ?_⟩
        have : p' = p := hsep p' hp'R p hpR (hap'.symm.reachable.trans hap.reachable)
        rw [this]; exact hx0p
      · push Not at hp
        obtain ⟨x0, hx0g⟩ := hG.2.1
        exact ⟨x0, hx0g, fun p hpR hap => absurd hap (hp p hpR)⟩
    refine ⟨Function.update (zf T R x0) a true, ?_, by simp, ?_, ?_⟩
    · rw [Ign_upd hign haR hal, zf_g hign]; exact hx0g
    · rw [Function.update_of_ne hla]; exact zf_fresh x0 hl hal.symm
    · rw [F_false_iff]
      intro i j hij
      by_cases hia : i = a
      · subst hia
        right
        rw [Function.update_of_ne hij.ne.symm]
        by_cases hj : j ∈ R
        · rw [zf_root x0 hj]; exact hx0p j hj hij
        · exact zf_fresh x0 hj hij.symm
      by_cases hja : j = a
      · subst hja
        left
        rw [Function.update_of_ne hij.ne]
        by_cases hi : i ∈ R
        · rw [zf_root x0 hi]; exact hx0p i hi hij.symm
        · exact zf_fresh x0 hi hij
      rw [Function.update_of_ne hia, Function.update_of_ne hja]
      by_cases hi : i ∈ R
      · by_cases hj : j ∈ R
        · exact (sep_adj hsep hij hi hj).elim
        · exact Or.inr (zf_fresh x0 hj hij.symm)
      · exact Or.inl (zf_fresh x0 hi hij)

theorem Fg_res0 {T : SimpleGraph (Fin N)} {R : Finset (Fin N)} {g : (Fin N → Bool) → Bool}
    (hign : Ign T R g) {l a : Fin N} (hl : l ∉ R) (hla : T.Adj l a)
    (hleaf : ∀ w, T.Adj l w → w = a) (x : Fin N → Bool) :
    Fg g T (Function.update x l false) = Fg g (T.deleteEdges {s(l, a)}) x := by
  unfold Fg
  rw [Ign_upd hign hl hla, restrict_false T ∅ l a (by simp) hleaf x]

theorem Fg_res1 {T : SimpleGraph (Fin N)} {R : Finset (Fin N)} {g : (Fin N → Bool) → Bool}
    (hign : Ign T R g) {l a q : Fin N} (hl : l ∉ R) (hla : T.Adj l a)
    (hleaf : ∀ w, T.Adj l w → w = a) (hq : ∀ w, T.Adj a w → w = l ∨ w = q)
    (x : Fin N → Bool) :
    Fg g T (Function.update x l true) =
      (g x || F (T.deleteEdges {s(a, l), s(a, q)}) (insert a ∅) x) := by
  unfold Fg
  rw [Ign_upd hign hl hla, restrict_true T ∅ l a q (by simp) hla hleaf hq x]

theorem F_resA (T : SimpleGraph (Fin N)) (a : Fin N) (ha : ∀ i j, T.Adj i j → i ≠ a)
    (x : Fin N → Bool) : F T (insert a ∅) (Function.update x a false) = F T ∅ x := by
  apply F_eq
  constructor
  · rintro (⟨b, hb, hx⟩ | ⟨i, j, hij, hi, hj⟩)
    · rw [Finset.mem_insert] at hb
      rcases hb with rfl | hb
      · simp at hx
      · simp at hb
    · right
      refine ⟨i, j, hij, ?_, ?_⟩
      · rwa [Function.update_of_ne (ha i j hij)] at hi
      · rwa [Function.update_of_ne (ha j i hij.symm)] at hj
  · rintro (⟨b, hb, _⟩ | ⟨i, j, hij, hi, hj⟩)
    · simp at hb
    · right
      refine ⟨i, j, hij, ?_, ?_⟩
      · rwa [Function.update_of_ne (ha i j hij)]
      · rwa [Function.update_of_ne (ha j i hij.symm)]

end Aux

namespace Aux

open SimpleGraph

variable {N : ℕ}

theorem longest_to {V : Type*} [Fintype V] (G : SimpleGraph V) (z : V) :
    ∃ (b : V) (P : G.Walk b z), P.IsPath ∧
      ∀ (d : V) (Q : G.Walk d z), Q.IsPath → Q.length ≤ P.length := by
  by_contra hno
  push Not at hno
  have hk : ∀ k : ℕ, ∃ (b : V) (P : G.Walk b z), P.IsPath ∧ k ≤ P.length := by
    intro k
    induction k with
    | zero => exact ⟨z, Walk.nil, Walk.IsPath.nil, le_refl _⟩
    | succ k ih =>
      obtain ⟨b, P, hP, hk⟩ := ih
      obtain ⟨d, Q, hQ, hlt⟩ := hno b P hP
      exact ⟨d, Q, hQ, by omega⟩
  obtain ⟨b, P, hP, hle⟩ := hk (Fintype.card V)
  have := hP.length_lt
  omega

theorem comp2 {T : SimpleGraph (Fin N)} {z l : Fin N} (hz : ∀ w, T.Adj z w → w = l)
    (hl : ∀ w, T.Adj l w → w = z) :
    ∀ {x y : Fin N} (_ : T.Walk x y), (x = z ∨ x = l) → (y = z ∨ y = l)
  | _, _, Walk.nil, h => h
  | _, _, Walk.cons hxy W', h => by
    refine comp2 hz hl W' ?_
    rcases h with rfl | rfl
    · exact Or.inr (hz _ hxy)
    · exact Or.inl (hl _ hxy)

def IsBase (T : SimpleGraph (Fin N)) (R : Finset (Fin N)) : Prop :=
  ∀ u v, T.Adj u v → (u ∈ R ∨ v ∈ R) ∧ (∀ w, T.Adj u w → w = v) ∧ (∀ w, T.Adj v w → w = u)

theorem config (T : SimpleGraph (Fin N)) (R : Finset (Fin N)) (hac : T.IsAcyclic)
    (hsep : Sep T R) (hnb : ¬ IsBase T R) :
    (∃ a l l' : Fin N, l' ≠ l ∧ T.Adj a l ∧ T.Adj a l' ∧ l ∉ R ∧ l' ∉ R ∧
      (∀ w, T.Adj l w → w = a) ∧ (∀ w, T.Adj l' w → w = a)) ∨
    (∃ a l q : Fin N, a ∉ R ∧ l ∉ R ∧ T.Adj a l ∧ (∀ w, T.Adj l w → w = a) ∧
      (∀ w, T.Adj a w → w = l ∨ w = q)) := by
  classical
  unfold IsBase at hnb
  push Not at hnb
  obtain ⟨u, v, huv, hbad⟩ := hnb
  obtain ⟨z, hzu, hzR⟩ : ∃ z, T.Reachable z u ∧ ∀ w, T.Reachable z w → w ∈ R → w = z := by
    by_cases hr : ∃ r ∈ R, T.Reachable u r
    · obtain ⟨r, hrR, hur⟩ := hr
      exact ⟨r, hur.symm, fun w hzw hwR => hsep w hwR r hrR hzw.symm⟩
    · push Not at hr
      exact ⟨u, Reachable.refl u, fun w huw hwR => absurd huw (hr w hwR)⟩
  obtain ⟨l, P, hP, hmax⟩ := longest_to T z
  have hlen : 1 ≤ P.length := by
    by_cases huz : u = z
    · subst huz
      have hQ : (Walk.cons huv.symm Walk.nil : T.Walk v u).IsPath := by
        simp only [Walk.cons_isPath_iff, Walk.support_nil, List.mem_singleton]
        exact ⟨Walk.IsPath.nil, fun h => huv.ne h.symm⟩
      have := hmax v _ hQ
      simpa using this
    · obtain ⟨W⟩ := hzu.symm
      have hQ := (W.toPath).2
      have h1 := hmax u _ hQ
      have h2 : (W.toPath : T.Walk u z).length ≠ 0 := by
        intro h0
        exact huz (Walk.eq_of_length_eq_zero h0)
      omega
  cases P with
  | nil => simp at hlen
  | @cons _ a _ hla P' =>
    have hP' : P'.IsPath := ((Walk.cons_isPath_iff _ _).1 hP).1
    have hlP' : l ∉ P'.support := ((Walk.cons_isPath_iff _ _).1 hP).2
    have hzl : l ≠ z := by
      rintro rfl
      exact hlP' P'.end_mem_support
    have hreach : ∀ w, w ∈ (Walk.cons hla P').support → T.Reachable z w := by
      intro w hw
      exact ⟨((Walk.cons hla P').dropUntil w hw).reverse⟩
    have hlR : l ∉ R := fun h => hzl (hzR l (hreach l (by simp)) h)
    have hleaf : ∀ w, T.Adj l w → w = a := by
      intro w hw
      by_cases hm : w ∈ (Walk.cons hla P').support
      · have := hac.eq_snd_of_adj_start hP hw hm
        simpa using this
      · exfalso
        have hQ : (Walk.cons hw.symm (Walk.cons hla P')).IsPath :=
          (Walk.cons_isPath_iff _ _).2 ⟨hP, hm⟩
        have := hmax _ _ hQ
        simp at this
    cases P' with
    | nil =>

      have hstar : ∀ w, T.Adj z w → ∀ u', T.Adj w u' → u' = z := by
        intro w hw u' hu'
        by_contra hne
        have hwa : w ≠ z := hw.ne.symm
        have hQ : (Walk.cons hu'.symm (Walk.cons hw.symm Walk.nil) : T.Walk u' z).IsPath := by
          simp [Walk.cons_isPath_iff, hwa, hne, hu'.ne.symm]
        have := hmax _ _ hQ
        simp at this
      by_cases hw : ∃ w, T.Adj z w ∧ w ≠ l
      · obtain ⟨w, haw, hwl⟩ := hw
        left
        have hwR : w ∉ R := fun h => haw.ne (hzR w haw.reachable h).symm
        exact ⟨z, l, w, hwl, hla.symm, haw, hlR, hwR, hleaf, hstar w haw⟩
      · push Not at hw
        by_cases haR : z ∈ R
        · exfalso
          have hc : ∀ {x y : Fin N} (_ : T.Walk x y), (x = z ∨ x = l) → (y = z ∨ y = l) :=
            comp2 hw hleaf
          obtain ⟨W⟩ := hzu
          have hu := hc W (Or.inl rfl)
          rcases hu with hu | hu
          · rw [hu] at huv hbad
            have hv : v = l := hw v huv
            obtain ⟨w, hvw, hwu⟩ := hbad (Or.inl haR) (fun w hw' => by rw [hw w hw', hv])
            rw [hv] at hvw
            exact hwu (hleaf w hvw)
          · rw [hu] at huv hbad
            have hv : v = z := hleaf v huv
            rw [hv] at hbad
            obtain ⟨w, hvw, hwu⟩ := hbad (Or.inr haR) (fun w hw' => hleaf w hw')
            exact hwu (hw w hvw)
        · right
          exact ⟨z, l, l, haR, hlR, hla.symm, hleaf, fun w hw' => Or.inl (hw w hw')⟩
    | @cons _ b _ hab P'' =>
      have hPab : (Walk.cons hab P'').IsPath := hP'
      have haP'' : a ∉ P''.support := ((Walk.cons_isPath_iff _ _).1 hPab).2
      have haz : a ≠ z := by
        rintro rfl
        exact haP'' P''.end_mem_support
      have haR : a ∉ R := fun h => haz (hzR a (hreach a (by simp)) h)
      have hreach_a : T.Reachable z a := hreach a (by simp)

      have hoff : ∀ w, T.Adj a w → w ∉ (Walk.cons hab P'').support →
          ∀ u', T.Adj w u' → u' = a := by
        intro w hw hwm u' hu'
        have hQ : (Walk.cons hw.symm (Walk.cons hab P'')).IsPath :=
          (Walk.cons_isPath_iff _ _).2 ⟨hPab, hwm⟩
        by_cases hm : u' ∈ (Walk.cons hw.symm (Walk.cons hab P'')).support
        · have := hac.eq_snd_of_adj_start hQ hu' hm
          simpa using this
        · exfalso
          have hQ2 : (Walk.cons hu'.symm (Walk.cons hw.symm (Walk.cons hab P''))).IsPath :=
            (Walk.cons_isPath_iff _ _).2 ⟨hQ, hm⟩
          have := hmax _ _ hQ2
          simp at this
      by_cases hw : ∃ w, T.Adj a w ∧ w ≠ l ∧ w ∉ (Walk.cons hab P'').support
      · obtain ⟨w, haw, hwl, hwm⟩ := hw
        left
        have hwz : w ≠ z := by
          rintro rfl
          exact hwm (Walk.end_mem_support _)
        have hwR : w ∉ R := fun h => hwz (hzR w (hreach_a.trans haw.reachable) h)
        exact ⟨a, l, w, hwl, hla.symm, haw, hlR, hwR, hleaf, hoff w haw hwm⟩
      · push Not at hw
        right
        refine ⟨a, l, b, haR, hlR, hla.symm, hleaf, fun w haw => ?_⟩
        by_cases hm : w ∈ (Walk.cons hab P'').support
        · right
          have := hac.eq_snd_of_adj_start hPab haw hm
          simpa using this
        · left
          by_contra hwl
          exact hm (hw w haw hwl)

end Aux

namespace Aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.PermInputs Inl.Forest
open SimpleGraph

variable {N : ℕ}

def LowOut (g : (Fin N → Bool) → Bool) (R : Finset (Fin N)) (T : SimpleGraph (Fin N))
    (m s : ℕ) : Prop :=
  ∃ (C S' : Finset (Fin N)) (s' : ℕ), Cov T C ∧ S' ⊆ C ∧ S' ⊆ R ∧
    HasCircuitSize (N + N) (P N g S') s' ∧ s' + m + C.card ≤ s + 2 * S'.card

theorem low_base {g : (Fin N → Bool) → Bool} {R : Finset (Fin N)} {T : SimpleGraph (Fin N)}
    (hsep : Sep T R) (hign : Ign T R g) (hb : IsBase T R) (s : ℕ)
    (h : HasCircuitSize N (Fg g T) s) : LowOut g R T T.edgeSet.ncard s := by
  classical
  set S' := R.filter (fun r => ∃ w, T.Adj r w) with hS'
  have huniq : ∀ i j, T.Adj i j → ∀ w, T.Adj i w → w = j := by
    intro i j hij w hw
    exact (hb i j hij).2.1 w hw
  let π : Fin N → Fin (N + N) := fun i =>
    if hi : i ∉ R ∧ ∃ j, T.Adj i j then Fin.natAdd N (Classical.choose hi.2)
    else Fin.castAdd N i
  have hπr : ∀ i, (i ∈ R ∨ ∀ j, ¬ T.Adj i j) → π i = Fin.castAdd N i := by
    intro i hi
    simp only [π]
    rw [dite_eq_right]
    rintro ⟨h1, j, hj⟩
    rcases hi with hi | hi
    · exact h1 hi
    · exact hi j hj
  have hπf : ∀ i j, i ∉ R → T.Adj i j → π i = Fin.natAdd N j := by
    intro i j hi hij
    simp only [π]
    rw [dite_eq_left ⟨hi, j, hij⟩]
    congr 1
    exact huniq i j hij _ (Classical.choose_spec (⟨j, hij⟩ : ∃ j, T.Adj i j))
  have hrel := relabel_size π (Fg g T) s h
  have heq : ∀ z, Fg g T (z ∘ π) = P N g S' z := by
    intro z
    unfold Fg P
    have hg : g (z ∘ π) = g (fun i => z (Fin.castAdd N i)) :=
      hign _ _ (fun i hi => by simp only [Function.comp]; rw [hπr i hi])
    rw [hg]
    congr 1
    rw [Bool.eq_iff_iff, F_true, @decide_eq_true_iff _ (Classical.propDecidable _)]
    constructor
    · rintro (⟨a, ha, _⟩ | ⟨i, j, hij, hi, hj⟩)
      · simp at ha
      · rcases (hb i j hij).1 with hiR | hjR
        · have hjR : j ∉ R := fun h => sep_adj hsep hij hiR h
          refine ⟨i, Finset.mem_filter.2 ⟨hiR, j, hij⟩, ?_, ?_⟩
          · simpa [Function.comp, hπr i (Or.inl hiR)] using hi
          · simpa [Function.comp, hπf j i hjR hij.symm] using hj
        · have hiR : i ∉ R := fun h => sep_adj hsep hij h hjR
          refine ⟨j, Finset.mem_filter.2 ⟨hjR, i, hij.symm⟩, ?_, ?_⟩
          · simpa [Function.comp, hπr j (Or.inl hjR)] using hj
          · simpa [Function.comp, hπf i j hiR hij] using hi
    · rintro ⟨r, hr, h1, h2⟩
      obtain ⟨hrR, w, hrw⟩ := Finset.mem_filter.1 hr
      have hwR : w ∉ R := fun h => sep_adj hsep hrw hrR h
      right
      refine ⟨r, w, hrw, ?_, ?_⟩
      · show z (π r) = true
        rw [hπr r (Or.inl hrR)]; exact h1
      · show z (π w) = true
        rw [hπf w r hwR hrw.symm]; exact h2
  have hcov : Cov T S' := by
    intro u v huv
    rcases (hb u v huv).1 with hu | hv
    · exact Or.inl (Finset.mem_filter.2 ⟨hu, v, huv⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨hv, u, huv.symm⟩)
  have hE : T.edgeSet.ncard ≤ S'.card := by
    let φ : Fin N → Sym2 (Fin N) := fun r =>
      if hr : ∃ w, T.Adj r w then s(r, Classical.choose hr) else s(r, r)
    have hφ : ∀ u v, T.Adj u v → φ u = s(u, v) := by
      intro u v huv
      simp only [φ]
      rw [dite_eq_left ⟨v, huv⟩]
      rw [huniq u v huv _ (Classical.choose_spec (⟨v, huv⟩ : ∃ w, T.Adj u w))]
    have hsub : T.edgeSet ⊆ ↑(S'.image φ) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgeSet] at he
        rw [Finset.coe_image]
        rcases (hb u v he).1 with hu | hv
        · exact ⟨u, Finset.mem_filter.2 ⟨hu, v, he⟩, hφ u v he⟩
        · refine ⟨v, Finset.mem_filter.2 ⟨hv, u, he.symm⟩, ?_⟩
          rw [hφ v u he.symm]
          exact Sym2.eq_swap
    calc T.edgeSet.ncard ≤ (↑(S'.image φ) : Set (Sym2 (Fin N))).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (S'.image φ).card := Set.ncard_coe_finset _
      _ ≤ S'.card := Finset.card_image_le
  refine ⟨S', S', s, hcov, subset_refl _, Finset.filter_subset _ _, size_congr hrel heq, ?_⟩
  omega

theorem not_mem_single {l a i j : Fin N} (he : ¬ s(i, j) = s(l, a)) :
    ¬ s(i, j) ∈ ({s(l, a)} : Set (Sym2 (Fin N))) := by
  rw [Set.mem_singleton_iff]; exact he

theorem lower (g : (Fin N → Bool) → Bool) (R : Finset (Fin N)) (hG : GH g R) :
    ∀ (m : ℕ) (T : SimpleGraph (Fin N)) (s : ℕ), T.edgeSet.ncard = m → T.IsAcyclic →
      Sep T R → Ign T R g → HasCircuitSize N (Fg g T) s → LowOut g R T m s := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro T s hm hac hsep hign h
  by_cases hb : IsBase T R
  · rw [← hm]; exact low_base hsep hign hb s h
  rcases config T R hac hsep hb with
    ⟨a, l, l', hll', hal, hal', hlR, hl'R, hleaf, hleaf'⟩ |
    ⟨a, l, q, haR, hlR, hal, hleaf, hq⟩
  ·
    set T0 := T.deleteEdges {s(l, a)} with hT0
    have hle0 : T0 ≤ T := deleteEdges_le _
    have hm0 : T0.edgeSet.ncard + 1 = m := by rw [← hm]; exact ncard_del1 T l a hal.symm
    have hres : ∀ x, Fg g T (Function.update x l false) = Fg g T0 x :=
      Fg_res0 hign hlR hal.symm hleaf
    obtain ⟨s0, hs0, h0⟩ := t1 (Fg g T) l false s (Fg_ess hG hsep hign hlR hal) (by
        obtain ⟨x, y, hxy⟩ := Fg_nc hG (Sep_mono hle0 hsep) (Ign_mono hle0 hign)
        exact ⟨x, y, by rw [hres, hres]; exact hxy⟩) h
    have h0' : HasCircuitSize N (Fg g T0) s0 := size_congr h0 hres
    obtain ⟨C', S', s', hC', hS'C, hS'R, hP', hineq⟩ := ih _ (by omega) T0 s0 rfl
      (hac.anti hle0) (Sep_mono hle0 hsep) (Ign_mono hle0 hign) h0'
    have hT0al' : T0.Adj a l' := by
      refine (deleteEdges_adj).2 ⟨hal', not_mem_single ?_⟩
      rw [Sym2.eq_iff]
      rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact hal.ne h1
      · exact hll' h2
    refine ⟨insert a (C'.erase l'), S', s', ?_, ?_, hS'R, hP', ?_⟩
    · intro i j hij
      by_cases he : s(i, j) = s(l, a)
      · rcases Sym2.eq_iff.1 he with ⟨_, hj⟩ | ⟨hi, _⟩
        · exact Or.inr (by rw [hj]; exact Finset.mem_insert_self _ _)
        · exact Or.inl (by rw [hi]; exact Finset.mem_insert_self _ _)
      · have hij0 : T0.Adj i j := (deleteEdges_adj).2 ⟨hij, not_mem_single he⟩
        by_cases hil' : i = l'
        · rw [hil'] at hij
          exact Or.inr (by rw [hleaf' j hij]; exact Finset.mem_insert_self _ _)
        by_cases hjl' : j = l'
        · rw [hjl'] at hij
          exact Or.inl (by rw [hleaf' i hij.symm]; exact Finset.mem_insert_self _ _)
        rcases hC' i j hij0 with hi | hj
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hil', hi⟩))
        · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hjl', hj⟩))
    · intro r hr
      have hrl' : r ≠ l' := fun e => hl'R (e ▸ hS'R hr)
      exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hrl', hS'C hr⟩)
    · have hcard : (insert a (C'.erase l')).card ≤ C'.card := by
        by_cases haC : a ∈ C'
        · have : a ∈ C'.erase l' := Finset.mem_erase.2 ⟨hal'.ne, haC⟩
          rw [Finset.insert_eq_of_mem this]
          exact Finset.card_erase_le
        · have hl'C : l' ∈ C' := by
            rcases hC' a l' hT0al' with h1 | h1
            · exact absurd h1 haC
            · exact h1
          have := Finset.card_insert_le a (C'.erase l')
          have := Finset.card_erase_add_one hl'C
          omega
      omega
  ·
    set T0 := T.deleteEdges {s(l, a)} with hT0
    set T1 := T.deleteEdges {s(a, l), s(a, q)} with hT1
    have hle0 : T0 ≤ T := deleteEdges_le _
    have hle1 : T1 ≤ T := deleteEdges_le _
    have hm0 : T0.edgeSet.ncard + 1 = m := by rw [← hm]; exact ncard_del1 T l a hal.symm
    obtain ⟨hm1a, hm1b⟩ := ncard_del2 T l a q hal.symm
    rw [← hT1, hm] at hm1a hm1b
    have hres0 : ∀ x, Fg g T (Function.update x l false) = Fg g T0 x :=
      Fg_res0 hign hlR hal.symm hleaf
    have hres1 : ∀ x, Fg g T (Function.update x l true) = (g x || F T1 (insert a ∅) x) :=
      Fg_res1 hign hlR hal.symm hleaf hq
    have hT1a : ∀ i j, T1.Adj i j → i ≠ a := del_p_adj T l a q hq
    obtain ⟨x1, hx1⟩ := hG.1
    obtain ⟨x2, hx2⟩ := hG.2.1
    have hza : zf T R x2 a = false := zf_fresh x2 haR hal
    have hzu : Function.update (zf T R x2) a false = zf T R x2 := by
      rw [← hza]; exact Function.update_eq_self a _
    have hFz : F T1 (insert a ∅) (zf T R x2) = false := by
      rw [← hzu, F_resA T1 a hT1a]
      exact F_zf hsep hle1 x2
    have hnc : ∀ b : Bool, ∃ x y : Fin N → Bool,
        Fg g T (Function.update x l b) ≠ Fg g T (Function.update y l b) := by
      intro b
      cases b
      · obtain ⟨x, y, hxy⟩ := Fg_nc hG (Sep_mono hle0 hsep) (Ign_mono hle0 hign) (T := T0)
        exact ⟨x, y, by rw [hres0, hres0]; exact hxy⟩
      · refine ⟨x1, zf T R x2, ?_⟩
        rw [hres1, hres1, hx1, zf_g hign, hx2, hFz]
        simp
    obtain ⟨b, s', hs', h'⟩ := t2 (Fg g T) l s (Fg_ess hG hsep hign hlR hal) hnc h
    cases b
    · have h0' : HasCircuitSize N (Fg g T0) s' := size_congr h' hres0
      obtain ⟨C', S', s'', hC', hS'C, hS'R, hP', hineq⟩ := ih _ (by omega) T0 s' rfl
        (hac.anti hle0) (Sep_mono hle0 hsep) (Ign_mono hle0 hign) h0'
      refine ⟨insert a C', S', s'', ?_, fun r hr => Finset.mem_insert_of_mem (hS'C hr),
        hS'R, hP', ?_⟩
      · refine cov_insert T _ a ?_ C' hC'
        intro e he
        rw [Set.mem_singleton_iff] at he
        rw [he]; exact Sym2.mem_mk_right _ _
      · have := Finset.card_insert_le a C'
        omega
    · let hA : (Fin N → Bool) → Bool := fun x => g x || F T1 (insert a ∅) x
      have h1 : HasCircuitSize N hA s' := size_congr h' hres1
      have hresA : ∀ x, hA (Function.update x a false) = Fg g T1 x := by
        intro x
        simp only [hA, Fg]
        rw [Ign_upd hign haR hal, F_resA T1 a hT1a]
      have hdepA : ∃ x, hA (Function.update x a (!x a)) ≠ hA x := by
        refine ⟨zf T R x2, ?_⟩
        rw [hza]
        simp only [hA, Bool.not_false]
        rw [Ign_upd hign haR hal, zf_g hign, hx2, hFz]
        have : F T1 (insert a ∅) (Function.update (zf T R x2) a true) = true := by
          rw [F_true]
          exact Or.inl ⟨a, Finset.mem_insert_self _ _, by simp⟩
        rw [this]; simp
      have hncA : ∃ x y : Fin N → Bool,
          hA (Function.update x a false) ≠ hA (Function.update y a false) := by
        obtain ⟨x, y, hxy⟩ := Fg_nc hG (Sep_mono hle1 hsep) (Ign_mono hle1 hign) (T := T1)
        exact ⟨x, y, by rw [hresA, hresA]; exact hxy⟩
      obtain ⟨s3, hs3, h3⟩ := t1 hA a false s' hdepA hncA h1
      have h3' : HasCircuitSize N (Fg g T1) s3 := size_congr h3 hresA
      obtain ⟨C', S', s4, hC', hS'C, hS'R, hP', hineq⟩ := ih _ hm1b T1 s3 rfl
        (hac.anti hle1) (Sep_mono hle1 hsep) (Ign_mono hle1 hign) h3'
      refine ⟨insert a C', S', s4, ?_, fun r hr => Finset.mem_insert_of_mem (hS'C hr),
        hS'R, hP', ?_⟩
      · refine cov_insert T _ a ?_ C' hC'
        intro e he
        rcases he with he | he
        · rw [he]; exact Sym2.mem_mk_left _ _
        · rw [Set.mem_singleton_iff] at he
          rw [he]; exact Sym2.mem_mk_left _ _
      · have := Finset.card_insert_le a C'
        omega

end Aux

namespace Aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.PermInputs Inl.Forest
open SimpleGraph

variable {N : ℕ}

theorem castAdd_ne_natAdd (i r : Fin N) : Fin.castAdd N i ≠ Fin.natAdd N r := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem natAdd_inj {r r' : Fin N} (h : Fin.natAdd N r = Fin.natAdd N r') : r = r' := by
  have := congrArg Fin.val h
  simp at this
  exact Fin.ext this

theorem P_erase (g : (Fin N → Bool) → Bool) (S : Finset (Fin N)) (r : Fin N)
    (z : Fin (N + N) → Bool) :
    P N g S (Function.update z (Fin.natAdd N r) false) = P N g (S.erase r) z := by
  rw [Bool.eq_iff_iff, P_true, P_true]
  have hx : (fun i => Function.update z (Fin.natAdd N r) false (Fin.castAdd N i))
      = fun i => z (Fin.castAdd N i) := by
    funext i; exact Function.update_of_ne (castAdd_ne_natAdd i r) _ _
  rw [hx]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨r', hr', h1, h2⟩
    have hne : r' ≠ r := by
      rintro rfl
      simp at h2
    refine ⟨r', Finset.mem_erase.2 ⟨hne, hr'⟩, ?_, ?_⟩
    · rwa [Function.update_of_ne (castAdd_ne_natAdd r' r)] at h1
    · rwa [Function.update_of_ne (fun e => hne (natAdd_inj e))] at h2
  · rintro ⟨r', hr', h1, h2⟩
    obtain ⟨hne, hr'⟩ := Finset.mem_erase.1 hr'
    refine ⟨r', hr', ?_, ?_⟩
    · rwa [Function.update_of_ne (castAdd_ne_natAdd r' r)]
    · rwa [Function.update_of_ne (fun e => hne (natAdd_inj e))]

theorem P_nc (g : (Fin N → Bool) → Bool) (R S : Finset (Fin N)) (hG : GH g R) :
    ∃ z z' : Fin (N + N) → Bool, P N g S z ≠ P N g S z' := by
  obtain ⟨x1, hx1⟩ := hG.1
  obtain ⟨x2, hx2⟩ := hG.2.1
  refine ⟨Fin.append x1 (fun _ => false), Fin.append x2 (fun _ => false), ?_⟩
  have e1 : P N g S (Fin.append x1 (fun _ => false)) = true := by
    rw [P_true]; left; simpa [Fin.append_left] using hx1
  have e2 : P N g S (Fin.append x2 (fun _ => false)) = false := by
    rw [Bool.eq_false_iff, ne_eq, P_true]
    rintro (h | ⟨r, _, _, h2⟩)
    · simp [Fin.append_left, hx2] at h
    · rw [Fin.append_right] at h2; simp at h2
  rw [e1, e2]; simp

theorem pend_down (g : (Fin N → Bool) → Bool) (R : Finset (Fin N)) (hG : GH g R)
    (A : Finset (Fin N)) : ∀ (D : Finset (Fin N)) (s : ℕ), D ⊆ R → Disjoint A D →
      HasCircuitSize (N + N) (P N g (A ∪ D)) s →
      ∃ s1, s1 + D.card ≤ s ∧ HasCircuitSize (N + N) (P N g A) s1 := by
  intro D
  induction D using Finset.induction_on with
  | empty => intro s _ _ h; exact ⟨s, by simp, by simpa using h⟩
  | insert r D hrD ih =>
    intro s hDR hdisj h
    have hrR : r ∈ R := hDR (Finset.mem_insert_self _ _)
    have hrA : r ∉ A := fun h => Finset.disjoint_left.1 hdisj h (Finset.mem_insert_self _ _)
    have hset : (A ∪ insert r D).erase r = A ∪ D := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨hx, h | h | h⟩
        · exact Or.inl h
        · exact absurd h hx
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨fun e => hrA (e ▸ h), Or.inl h⟩
        · exact ⟨fun e => hrD (e ▸ h), Or.inr (Or.inr h)⟩
    have hres : ∀ z, P N g (A ∪ insert r D) (Function.update z (Fin.natAdd N r) false)
        = P N g (A ∪ D) z := by
      intro z; rw [P_erase, hset]
    obtain ⟨x0, hx0r, hx0g⟩ := hG.2.2.1 r hrR
    have hdep : ∃ z : Fin (N + N) → Bool, P N g (A ∪ insert r D)
        (Function.update z (Fin.natAdd N r) (!z (Fin.natAdd N r))) ≠
          P N g (A ∪ insert r D) z := by
      refine ⟨Fin.append x0 (fun _ => false), ?_⟩
      have e0 : Fin.append x0 (fun _ => false) (Fin.natAdd N r) = false := by
        rw [Fin.append_right]
      rw [e0]
      have e1 : P N g (A ∪ insert r D) (Function.update (Fin.append x0 (fun _ => false))
          (Fin.natAdd N r) (!false)) = true := by
        rw [P_true]
        right
        refine ⟨r, by simp, ?_, by simp⟩
        rw [Function.update_of_ne (castAdd_ne_natAdd r r)]
        simpa [Fin.append_left] using hx0r
      have e2 : P N g (A ∪ insert r D) (Fin.append x0 (fun _ => false)) = false := by
        rw [Bool.eq_false_iff, ne_eq, P_true]
        rintro (h | ⟨r', _, _, h2⟩)
        · simp [Fin.append_left, hx0g] at h
        · rw [Fin.append_right] at h2; simp at h2
      rw [e1, e2]; simp
    have hnc : ∃ z z' : Fin (N + N) → Bool,
        P N g (A ∪ insert r D) (Function.update z (Fin.natAdd N r) false) ≠
          P N g (A ∪ insert r D) (Function.update z' (Fin.natAdd N r) false) := by
      obtain ⟨z, z', hzz⟩ := P_nc g R (A ∪ D) hG
      exact ⟨z, z', by rw [hres, hres]; exact hzz⟩
    obtain ⟨s0, hs0, h0⟩ := t1 _ (Fin.natAdd N r) false s hdep hnc h
    have h0' := size_congr h0 hres
    obtain ⟨s1, hs1, h1⟩ := ih s0 (fun x hx => hDR (Finset.mem_insert_of_mem hx))
      (Finset.disjoint_of_subset_right (Finset.subset_insert r D) hdisj) h0'
    refine ⟨s1, ?_, h1⟩
    rw [Finset.card_insert_of_notMem hrD]
    omega

theorem pend_up1 (g : (Fin N → Bool) → Bool) (S : Finset (Fin N)) (r : Fin N) (s : ℕ)
    (h : HasCircuitSize (N + N) (P N g S) s) :
    HasCircuitSize (N + N) (P N g (insert r S)) (s + 2) := by
  have := add_star (P N g S) (Fin.castAdd N r) {Fin.natAdd N r} (Finset.singleton_nonempty _)
    s h
  refine size_congr (size_mono this (by simp)) (fun z => ?_)
  rw [Bool.eq_iff_iff, Bool.or_eq_true, P_true, P_true]
  simp only [Bool.and_eq_true, decide_eq_true_iff, Finset.mem_singleton, exists_eq_left,
    Finset.mem_insert]
  constructor
  · rintro ((h | ⟨r', hr', h1, h2⟩) | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r', Or.inr hr', h1, h2⟩
    · exact Or.inr ⟨r, Or.inl rfl, h1, h2⟩
  · rintro (h | ⟨r', hr' | hr', h1, h2⟩)
    · exact Or.inl (Or.inl h)
    · subst hr'; exact Or.inr ⟨h1, h2⟩
    · exact Or.inl (Or.inr ⟨r', hr', h1, h2⟩)

theorem pend_up (g : (Fin N → Bool) → Bool) (A : Finset (Fin N)) (s : ℕ)
    (h : HasCircuitSize (N + N) (P N g A) s) :
    ∀ D : Finset (Fin N), HasCircuitSize (N + N) (P N g (A ∪ D)) (s + 2 * D.card) := by
  intro D
  induction D using Finset.induction_on with
  | empty => simpa using h
  | insert r D hrD ih =>
    have := pend_up1 g (A ∪ D) r _ ih
    rw [Finset.union_insert]
    refine size_mono this ?_
    rw [Finset.card_insert_of_notMem hrD]
    omega

def swp (C D K : Finset (Fin N)) : Finset (Fin N) :=
  C.filter (fun v => v ∉ K) ∪ D.filter (fun v => v ∈ K)

theorem swp_cov {T : SimpleGraph (Fin N)} {C D K : Finset (Fin N)} (hC : Cov T C)
    (hD : Cov T D) (hK : ∀ u v, T.Adj u v → u ∈ K → v ∈ K) : Cov T (swp C D K) := by
  intro u v huv
  unfold swp
  by_cases hu : u ∈ K
  · have hv : v ∈ K := hK u v huv hu
    rcases hD u v huv with h | h
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h, hu⟩))
    · exact Or.inr (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h, hv⟩))
  · have hv : v ∉ K := fun hv => hu (hK v u huv.symm hv)
    rcases hC u v huv with h | h
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h, hu⟩))
    · exact Or.inr (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h, hv⟩))

theorem swp_card (C D K : Finset (Fin N)) :
    (swp C D K).card + (C.filter (fun v => v ∈ K)).card =
      C.card + (D.filter (fun v => v ∈ K)).card := by
  unfold swp
  rw [Finset.card_union_of_disjoint]
  · have := Finset.card_filter_add_card_filter_not (s := C) (fun v => v ∈ K)
    omega
  · rw [Finset.disjoint_left]
    intro a h1 h2
    exact (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2

theorem swp_mem_out {C D K : Finset (Fin N)} {v : Fin N} (hv : v ∈ C) (hK : v ∉ K) :
    v ∈ swp C D K := Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hv, hK⟩)

theorem swp_mem_in {C D K : Finset (Fin N)} {v : Fin N} (hv : v ∈ D) (hK : v ∈ K) :
    v ∈ swp C D K := Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hv, hK⟩)

noncomputable def comp (T : SimpleGraph (Fin N)) (r : Fin N) : Finset (Fin N) :=
  @Finset.filter _ (fun v => T.Reachable r v) (Classical.decPred _) Finset.univ

theorem mem_comp {T : SimpleGraph (Fin N)} {r v : Fin N} : v ∈ comp T r ↔ T.Reachable r v := by
  unfold comp
  simp

theorem comp_closed (T : SimpleGraph (Fin N)) (r : Fin N) :
    ∀ u v, T.Adj u v → u ∈ comp T r → v ∈ comp T r := by
  intro u v huv hu
  rw [mem_comp] at hu ⊢
  exact hu.trans huv.reachable

structure CovData (T : SimpleGraph (Fin N)) (R S : Finset (Fin N)) (t : ℕ) : Prop where
  ex : ∃ C, Cov T C ∧ C.card = t
  min : ∀ C, Cov T C → t ≤ C.card
  S_iff : ∀ r, r ∈ S ↔ r ∈ R ∧ ∃ C, Cov T C ∧ C.card = t ∧ r ∈ C

theorem cov_excess {T : SimpleGraph (Fin N)} {R S : Finset (Fin N)} {t : ℕ} (hsep : Sep T R)
    (hd : CovData T R S t) : ∀ (B C : Finset (Fin N)), B ⊆ R → (∀ r ∈ B, r ∉ S) → B ⊆ C →
      Cov T C → t + B.card ≤ C.card := by
  intro B
  induction B using Finset.induction_on with
  | empty => intro C _ _ _ hC; simpa using hd.min C hC
  | insert r B hrB ih =>
    intro C hBR hBS hBC hC
    have hrR : r ∈ R := hBR (Finset.mem_insert_self _ _)
    have hrS : r ∉ S := hBS r (Finset.mem_insert_self _ _)
    have hrC : r ∈ C := hBC (Finset.mem_insert_self _ _)
    obtain ⟨C0, hC0, hC0t⟩ := hd.ex
    set K := comp T r with hK
    have hrK : r ∈ K := mem_comp.2 (Reachable.refl r)
    have hlt : (C0.filter (fun v => v ∈ K)).card + 1 ≤ (C.filter (fun v => v ∈ K)).card := by
      by_contra hcon
      have hD := swp_cov (K := K) hC0 hC (comp_closed T r)
      have h1 := swp_card C0 C K
      have h2 := hd.min _ hD
      have hrD : r ∈ swp C0 C K := swp_mem_in hrC hrK
      exact hrS ((hd.S_iff r).2 ⟨hrR, _, hD, by omega, hrD⟩)
    have hC1 := swp_cov (K := K) hC hC0 (comp_closed T r)
    have h1 := swp_card C C0 K
    have hB1 : B ⊆ swp C C0 K := by
      intro b hb
      have hbR : b ∈ R := hBR (Finset.mem_insert_of_mem hb)
      have hbK : b ∉ K := by
        intro h
        have := hsep r hrR b hbR (mem_comp.1 h)
        exact hrB (this ▸ hb)
      exact swp_mem_out (hBC (Finset.mem_insert_of_mem hb)) hbK
    have := ih (swp C C0 K) (fun x hx => hBR (Finset.mem_insert_of_mem hx))
      (fun x hx => hBS x (Finset.mem_insert_of_mem hx)) hB1 hC1
    rw [Finset.card_insert_of_notMem hrB]
    omega

theorem cov_through {T : SimpleGraph (Fin N)} {R S : Finset (Fin N)} {t : ℕ} (hsep : Sep T R)
    (hd : CovData T R S t) : ∀ B : Finset (Fin N), B ⊆ S →
      ∃ C, Cov T C ∧ C.card = t ∧ B ⊆ C := by
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨C, hC, hCt⟩ := hd.ex
    exact ⟨C, hC, hCt, Finset.empty_subset _⟩
  | insert r B hrB ih =>
    intro hBS
    obtain ⟨C, hC, hCt, hBC⟩ := ih (fun x hx => hBS (Finset.mem_insert_of_mem hx))
    obtain ⟨hrR, D, hD, hDt, hrD⟩ := (hd.S_iff r).1 (hBS (Finset.mem_insert_self _ _))
    set K := comp T r with hK
    have hrK : r ∈ K := mem_comp.2 (Reachable.refl r)
    have hle : (D.filter (fun v => v ∈ K)).card ≤ (C.filter (fun v => v ∈ K)).card := by
      by_contra hcon
      have h1 := swp_card D C K
      have h2 := hd.min _ (swp_cov (K := K) hD hC (comp_closed T r))
      omega
    have hC1 := swp_cov (K := K) hC hD (comp_closed T r)
    have h1 := swp_card C D K
    have h2 := hd.min _ hC1
    refine ⟨swp C D K, hC1, by omega, ?_⟩
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact swp_mem_in hrD hrK
    · have hbR : b ∈ R := ((hd.S_iff b).1 (hBS (Finset.mem_insert_of_mem hb))).1
      have hbK : b ∉ K := by
        intro h
        have := hsep r hrR b hbR (mem_comp.1 h)
        exact hrB (this ▸ hb)
      exact swp_mem_out (hBC hb) hbK

theorem least_adj {T : SimpleGraph (Fin N)} {t : ℕ} (hmin : ∀ C, Cov T C → t ≤ C.card)
    {C : Finset (Fin N)} (hC : Cov T C) (hCt : C.card = t) {r : Fin N} (hr : r ∈ C) :
    ∃ w, T.Adj r w := by
  by_contra hno
  push Not at hno
  have hC' : Cov T (C.erase r) := by
    intro u v huv
    rcases hC u v huv with h | h
    · have hur : u ≠ r := by rintro rfl; exact hno v huv
      exact Or.inl (Finset.mem_erase.2 ⟨hur, h⟩)
    · have hvr : v ≠ r := by rintro rfl; exact hno u huv.symm
      exact Or.inr (Finset.mem_erase.2 ⟨hvr, h⟩)
  have := hmin _ hC'
  have := Finset.card_erase_add_one hr
  omega

theorem lower_main (g : (Fin N → Bool) → Bool) (R S : Finset (Fin N)) (hG : GH g R)
    (T : SimpleGraph (Fin N)) (hac : T.IsAcyclic) (hsep : Sep T R) (hign : Ign T R g) (t : ℕ)
    (hd : CovData T R S t) (s : ℕ) (h : HasCircuitSize N (Fg g T) s) :
    ∃ q, HasCircuitSize (N + N) (P N g S) q ∧ T.edgeSet.ncard + t + q ≤ s + 2 * S.card := by
  obtain ⟨C, S', s', hC, hS'C, hS'R, hP', hineq⟩ := lower g R hG _ T s rfl hac hsep hign h
  have hSR : S ⊆ R := fun r hr => ((hd.S_iff r).1 hr).1
  set A := S' ∩ S with hA
  set D1 := S' \ S with hD1
  have hAD : A ∪ D1 = S' := by
    ext x; simp only [hA, hD1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint A D1 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
  rw [← hAD] at hP'
  obtain ⟨s1, hs1, h1⟩ := pend_down g R hG A D1 s'
    (fun x hx => hS'R (Finset.mem_sdiff.1 hx).1) hdisj hP'
  have h2 := pend_up g A s1 h1 (S \ A)
  rw [Finset.union_sdiff_of_subset Finset.inter_subset_right] at h2
  have hex := cov_excess hsep hd D1 C (fun x hx => hS'R (Finset.mem_sdiff.1 hx).1)
    (fun x hx => (Finset.mem_sdiff.1 hx).2) (fun x hx => hS'C (Finset.mem_sdiff.1 hx).1) hC
  refine ⟨s1 + 2 * (S \ A).card, h2, ?_⟩
  have e1 := Finset.card_inter_add_card_sdiff S' S
  rw [← hA, ← hD1] at e1
  have e2 : (S \ A).card + A.card = S.card :=
    Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
  omega

end Aux

namespace Aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.PermInputs Inl.Forest
open SimpleGraph

variable {N : ℕ}

noncomputable def KK (g : (Fin N → Bool) → Bool) (T : SimpleGraph (Fin N)) (S1 : Finset (Fin N))
    (z : Fin (N + N) → Bool) : Bool :=
  P N g S1 z || F T ∅ (fun i => z (Fin.castAdd N i))

theorem F_del (T : SimpleGraph (Fin N)) (Es : Set (Sym2 (Fin N)))
    (hEs : ∀ u v, s(u, v) ∈ Es → T.Adj u v) (x : Fin N → Bool) :
    F T ∅ x = true ↔ (F (T.deleteEdges Es) ∅ x = true ∨
      ∃ u v, s(u, v) ∈ Es ∧ x u = true ∧ x v = true) := by
  rw [F_true, F_true]
  constructor
  · rintro (⟨a, ha, _⟩ | ⟨i, j, hij, hi, hj⟩)
    · simp at ha
    · by_cases he : s(i, j) ∈ Es
      · exact Or.inr ⟨i, j, he, hi, hj⟩
      · exact Or.inl (Or.inr ⟨i, j, (deleteEdges_adj).2 ⟨hij, he⟩, hi, hj⟩)
  · rintro ((⟨a, ha, _⟩ | ⟨i, j, hij, hi, hj⟩) | ⟨u, v, he, hu, hv⟩)
    · simp at ha
    · exact Or.inr ⟨i, j, ((deleteEdges_adj).1 hij).1, hi, hj⟩
    · exact Or.inr ⟨u, v, hEs u v he, hu, hv⟩

theorem F_del1 (T : SimpleGraph (Fin N)) (r w : Fin N) (hrw : T.Adj r w) (x : Fin N → Bool) :
    F T ∅ x = (F (T.deleteEdges {s(r, w)}) ∅ x || (x r && x w)) := by
  rw [Bool.eq_iff_iff, F_del T {s(r, w)} (fun u v h => by
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hrw
    · exact hrw.symm) x]
  rw [Bool.or_eq_true, Bool.and_eq_true]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨u, v, he, hu, hv⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩
  · rintro ⟨h1, h2⟩
    exact ⟨r, w, rfl, h1, h2⟩

theorem castAdd_comp_update (z : Fin (N + N) → Bool) (r : Fin N) (b : Bool) :
    (fun i => Function.update z (Fin.natAdd N r) b (Fin.castAdd N i)) =
      fun i => z (Fin.castAdd N i) := by
  funext i
  exact Function.update_of_ne (castAdd_ne_natAdd i r) _ _

theorem KK_or (g : (Fin N → Bool) → Bool) (T : SimpleGraph (Fin N)) (S1 : Finset (Fin N))
    (r w : Fin N) (hrw : T.Adj r w) (hr1 : r ∈ S1) (z : Fin (N + N) → Bool) :
    KK g (T.deleteEdges {s(r, w)}) S1
        (Function.update z (Fin.natAdd N r) (z (Fin.natAdd N r) || z (Fin.castAdd N w))) =
      KK g T S1 z := by
  unfold KK
  rw [castAdd_comp_update, F_del1 T r w hrw, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, P_true, Bool.and_eq_true]
  rw [castAdd_comp_update]
  have hc : ∀ r', Function.update z (Fin.natAdd N r) (z (Fin.natAdd N r) || z (Fin.castAdd N w))
      (Fin.castAdd N r') = z (Fin.castAdd N r') := fun r' =>
    Function.update_of_ne (castAdd_ne_natAdd r' r) _ _
  simp only [hc]
  constructor
  · rintro ((hg | ⟨r', hr', h1, h2⟩) | hF)
    · exact Or.inl (Or.inl hg)
    · by_cases he : r' = r
      · subst he
        rw [Function.update_self, Bool.or_eq_true] at h2
        rcases h2 with h2 | h2
        · exact Or.inl (Or.inr ⟨r', hr', h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · rw [Function.update_of_ne (fun e => he (natAdd_inj e))] at h2
        exact Or.inl (Or.inr ⟨r', hr', h1, h2⟩)
    · exact Or.inr (Or.inl hF)
  · rintro ((hg | ⟨r', hr', h1, h2⟩) | (hF | ⟨h1, h2⟩))
    · exact Or.inl (Or.inl hg)
    · refine Or.inl (Or.inr ⟨r', hr', h1, ?_⟩)
      by_cases he : r' = r
      · subst he
        rw [Function.update_self, h2]; rfl
      · rw [Function.update_of_ne (fun e => he (natAdd_inj e))]; exact h2
    · exact Or.inr hF
    · refine Or.inl (Or.inr ⟨r, hr1, h1, ?_⟩)
      rw [Function.update_self, h2, Bool.or_true]

theorem KK_rel (g : (Fin N → Bool) → Bool) (T : SimpleGraph (Fin N)) (S1 : Finset (Fin N))
    (r w : Fin N) (hrw : T.Adj r w) (hr1 : r ∉ S1) (z : Fin (N + N) → Bool) :
    KK g (T.deleteEdges {s(r, w)}) (insert r S1)
        (z ∘ fun i => if i = Fin.natAdd N r then Fin.castAdd N w else i) =
      KK g T S1 z := by
  set π : Fin (N + N) → Fin (N + N) := fun i => if i = Fin.natAdd N r then Fin.castAdd N w
    else i with hπ
  have hc : ∀ i, (z ∘ π) (Fin.castAdd N i) = z (Fin.castAdd N i) := by
    intro i
    simp only [Function.comp, hπ]
    rw [ite_eq_right (castAdd_ne_natAdd i r)]
  have hn : ∀ r', r' ≠ r → (z ∘ π) (Fin.natAdd N r') = z (Fin.natAdd N r') := by
    intro r' hne
    simp only [Function.comp, hπ]
    rw [ite_eq_right (fun e => hne (natAdd_inj e))]
  have hnr : (z ∘ π) (Fin.natAdd N r) = z (Fin.castAdd N w) := by
    simp [hπ]
  unfold KK
  rw [F_del1 T r w hrw, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, P_true, Bool.and_eq_true, hc]
  constructor
  · rintro ((hg | ⟨r', hr', h1, h2⟩) | hF)
    · exact Or.inl (Or.inl hg)
    · rcases Finset.mem_insert.1 hr' with he | hr'
      · subst he
        rw [hnr] at h2
        exact Or.inr (Or.inr ⟨h1, h2⟩)
      · have hne : r' ≠ r := fun e => hr1 (e ▸ hr')
        rw [hn r' hne] at h2
        exact Or.inl (Or.inr ⟨r', hr', h1, h2⟩)
    · exact Or.inr (Or.inl hF)
  · rintro ((hg | ⟨r', hr', h1, h2⟩) | (hF | ⟨h1, h2⟩))
    · exact Or.inl (Or.inl hg)
    · have hne : r' ≠ r := fun e => hr1 (e ▸ hr')
      refine Or.inl (Or.inr ⟨r', Finset.mem_insert_of_mem hr', h1, ?_⟩)
      rw [hn r' hne]; exact h2
    · exact Or.inr hF
    · refine Or.inl (Or.inr ⟨r, Finset.mem_insert_self _ _, h1, ?_⟩)
      rw [hnr]; exact h2

theorem star_iff (v0 : Fin N) (A : Finset (Fin N)) (x : Fin N → Bool) :
    (∃ u v, s(u, v) ∈ (↑(A.image fun w => s(v0, w)) : Set (Sym2 (Fin N))) ∧ x u = true ∧
      x v = true) ↔ (x v0 = true ∧ ∃ w ∈ A, x w = true) := by
  constructor
  · rintro ⟨u, v, he, hu, hv⟩
    rw [Finset.mem_coe, Finset.mem_image] at he
    obtain ⟨w, hw, he⟩ := he
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]; exact ⟨hu, w, hw, by rw [h2]; exact hv⟩
    · exact ⟨by rw [h1]; exact hv, w, hw, by rw [h2]; exact hu⟩
  · rintro ⟨h1, w, hw, h2⟩
    exact ⟨v0, w, by rw [Finset.mem_coe, Finset.mem_image]; exact ⟨w, hw, rfl⟩, h1, h2⟩

theorem upper (g : (Fin N → Bool) → Bool) (R Sp : Finset (Fin N)) (hSpR : Sp ⊆ R) (c : ℕ)
    (hc : HasCircuitSize (N + N) (P N g Sp) c) :
    ∀ (m : ℕ) (T : SimpleGraph (Fin N)) (C S1 : Finset (Fin N)), T.edgeSet.ncard = m →
      Sep T R → Cov T C → Sp ⊆ C → S1 ⊆ Sp → (∀ r ∈ Sp, r ∉ S1 → ∃ w, T.Adj r w) →
      ∃ b, b + 2 * Sp.card ≤ c + m + C.card + S1.card ∧
        HasCircuitSize (N + N) (KK g T S1) b := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro T C S1 hm hsep hC hSpC hS1 hnb
  classical
  by_cases hE : ∃ u v, T.Adj u v
  swap
  · push Not at hE
    have hm0 : m = 0 := by rw [← hm]; exact noedge_ncard T hE
    have hS1e : S1 = Sp := by
      apply Finset.Subset.antisymm hS1
      intro r hr
      by_contra h
      obtain ⟨w, hw⟩ := hnb r hr h
      exact hE r w hw
    rw [hS1e]
    refine ⟨c, ?_, size_congr hc (fun z => ?_)⟩
    · have := Finset.card_le_card hSpC
      omega
    · unfold KK
      have : F T ∅ (fun i => z (Fin.castAdd N i)) = false := by
        rw [F_false_iff]; intro i j hij; exact absurd hij (hE i j)
      rw [this, Bool.or_false]
  by_cases hfree : ∃ u v, T.Adj u v ∧ u ∉ Sp ∧ v ∉ Sp
  · obtain ⟨v0, w0, hvw, hv0C, hv0S, hw0S⟩ :
        ∃ v0 w0, T.Adj v0 w0 ∧ v0 ∈ C ∧ v0 ∉ Sp ∧ w0 ∉ Sp := by
      obtain ⟨u, v, huv, hu, hv⟩ := hfree
      rcases hC u v huv with h | h
      · exact ⟨u, v, huv, h, hu, hv⟩
      · exact ⟨v, u, huv.symm, h, hv, hu⟩
    set A := Finset.univ.filter (fun w => T.Adj v0 w ∧ w ∉ Sp) with hA
    have hw0A : w0 ∈ A := by simp [hA, hvw, hw0S]
    set Es : Finset (Sym2 (Fin N)) := A.image (fun w => s(v0, w)) with hEs
    set T' := T.deleteEdges (↑Es : Set (Sym2 (Fin N))) with hT'
    have hle : T' ≤ T := deleteEdges_le _
    have hEsE : (↑Es : Set (Sym2 (Fin N))) ⊆ T.edgeSet := by
      intro e he
      rw [Finset.mem_coe, Finset.mem_image] at he
      obtain ⟨w, hw, rfl⟩ := he
      exact (mem_edgeSet T).2 (Finset.mem_filter.1 hw).2.1
    have hEscard : Es.card = A.card :=
      Finset.card_image_of_injective _ (fun w w' h => Sym2.congr_right.1 h)
    have hm' : T'.edgeSet.ncard + A.card = m := by
      have h1 := Set.ncard_le_ncard hEsE
      rw [Set.ncard_coe_finset, hEscard] at h1
      rw [← hm, hT', edgeSet_deleteEdges, Set.ncard_sdiff hEsE, Set.ncard_coe_finset, hEscard]
      omega
    have hAne : A.Nonempty := ⟨w0, hw0A⟩
    have hAc : 0 < A.card := Finset.card_pos.2 hAne
    have hcov' : Cov T' (C.erase v0) := by
      intro i j hij
      have hij' := (deleteEdges_adj).1 hij
      by_cases hi : i = v0
      · have hjS : j ∈ Sp := by
          by_contra hj
          apply hij'.2
          rw [Finset.mem_coe, Finset.mem_image]
          refine ⟨j, ?_, by rw [hi]⟩
          rw [hA, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [← hi]; exact hij'.1, hj⟩
        exact Or.inr (Finset.mem_erase.2 ⟨fun e => hv0S (e ▸ hjS), hSpC hjS⟩)
      by_cases hj : j = v0
      · have hiS : i ∈ Sp := by
          by_contra hi'
          apply hij'.2
          rw [Finset.mem_coe, Finset.mem_image]
          refine ⟨i, ?_, by rw [hj]; exact Sym2.eq_swap⟩
          rw [hA, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [← hj]; exact hij'.1.symm, hi'⟩
        exact Or.inl (Finset.mem_erase.2 ⟨fun e => hv0S (e ▸ hiS), hSpC hiS⟩)
      rcases hC i j hij'.1 with h | h
      · exact Or.inl (Finset.mem_erase.2 ⟨hi, h⟩)
      · exact Or.inr (Finset.mem_erase.2 ⟨hj, h⟩)
    have hnb' : ∀ r ∈ Sp, r ∉ S1 → ∃ w, T'.Adj r w := by
      intro r hr hr1
      obtain ⟨w, hw⟩ := hnb r hr hr1
      refine ⟨w, (deleteEdges_adj).2 ⟨hw, ?_⟩⟩
      rw [Finset.mem_coe, Finset.mem_image]
      rintro ⟨w', hw', he⟩
      rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hv0S (h1 ▸ hr)
      · exact (Finset.mem_filter.1 hw').2.2 (h2 ▸ hr)
    obtain ⟨b', hb', hB'⟩ := ih _ (by omega) T' (C.erase v0) S1 rfl (Sep_mono hle hsep) hcov'
      (fun r hr => Finset.mem_erase.2 ⟨fun e => hv0S (e ▸ hr), hSpC hr⟩) hS1 hnb'
    have hstar := add_star (KK g T' S1) (Fin.castAdd N v0) (A.image (Fin.castAdd N))
      (hAne.image _) b' hB'
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective N N)] at hstar
    refine ⟨b' + A.card + 1, ?_, size_congr hstar (fun z => ?_)⟩
    · have := Finset.card_erase_add_one hv0C
      omega
    · unfold KK
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
      rw [F_del T (↑Es) (fun u v h => hEsE h) (fun i => z (Fin.castAdd N i)), hEs, star_iff]
      simp only [Finset.mem_image, exists_exists_and_eq_and]
      tauto
  · push Not at hfree
    obtain ⟨u, v, huv⟩ := hE
    obtain ⟨r, w, hrw, hrSp⟩ : ∃ r w, T.Adj r w ∧ r ∈ Sp := by
      by_cases hu : u ∈ Sp
      · exact ⟨u, v, huv, hu⟩
      · exact ⟨v, u, huv.symm, hfree u v huv hu⟩
    have hrR := hSpR hrSp
    have hwR : w ∉ R := fun h => sep_adj hsep hrw hrR h
    have hwSp : w ∉ Sp := fun h => hwR (hSpR h)
    set T' := T.deleteEdges {s(r, w)} with hT'
    have hle : T' ≤ T := deleteEdges_le _
    have hm' : T'.edgeSet.ncard + 1 = m := by rw [← hm]; exact ncard_del1 T r w hrw
    have hcov' : Cov T' C := fun i j hij => hC i j (hle hij)
    have hkeep : ∀ r' ∈ Sp, r' ≠ r → ∀ w', T.Adj r' w' → T'.Adj r' w' := by
      intro r' hr' hne w' hw'
      refine (deleteEdges_adj).2 ⟨hw', ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hne h1
      · exact hwSp (h1 ▸ hr')
    by_cases hr1 : r ∈ S1
    · obtain ⟨b', hb', hB'⟩ := ih _ (by omega) T' C S1 rfl (Sep_mono hle hsep) hcov' hSpC hS1
        (fun r' hr' hr'1 => by
          obtain ⟨w', hw'⟩ := hnb r' hr' hr'1
          exact ⟨w', hkeep r' hr' (fun e => hr'1 (e ▸ hr1)) w' hw'⟩)
      have hsub := sub_or (KK g T' S1) (Fin.natAdd N r) (Fin.castAdd N w) b' hB'
      exact ⟨b' + 1, by omega, size_congr hsub (KK_or g T S1 r w hrw hr1)⟩
    · obtain ⟨b', hb', hB'⟩ := ih _ (by omega) T' C (insert r S1) rfl (Sep_mono hle hsep) hcov'
        hSpC (Finset.insert_subset hrSp hS1) (fun r' hr' hr'1 => by
          have hne : r' ≠ r := fun e => hr'1 (e ▸ Finset.mem_insert_self _ _)
          obtain ⟨w', hw'⟩ := hnb r' hr' (fun h => hr'1 (Finset.mem_insert_of_mem h))
          exact ⟨w', hkeep r' hr' hne w' hw'⟩)
      have hrel := relabel_size (fun i => if i = Fin.natAdd N r then Fin.castAdd N w else i)
        (KK g T' (insert r S1)) b' hB'
      refine ⟨b', ?_, size_congr hrel (KK_rel g T S1 r w hrw hr1)⟩
      rw [Finset.card_insert_of_notMem hr1] at hb'
      omega

theorem upper_main (g : (Fin N → Bool) → Bool) (R S : Finset (Fin N)) (T : SimpleGraph (Fin N))
    (hsep : Sep T R) (t : ℕ) (hd : CovData T R S t) (q : ℕ)
    (hq : HasCircuitSize (N + N) (P N g S) q) (s : ℕ)
    (hs : T.edgeSet.ncard + t + q ≤ s + 2 * S.card) : HasCircuitSize N (Fg g T) s := by
  have hSR : S ⊆ R := fun r hr => ((hd.S_iff r).1 hr).1
  obtain ⟨C, hC, hCt, hSC⟩ := cov_through hsep hd S (subset_refl _)
  obtain ⟨b, hb, hB⟩ := upper g R S hSR q hq _ T C ∅ rfl hsep hC hSC (Finset.empty_subset _)
    (fun r hr _ => least_adj hd.min hC hCt (hSC hr))
  have := relabel_size (Fin.append (fun i => i) (fun i => i) : Fin (N + N) → Fin N) _ b hB
  refine size_mono (size_congr this (fun x => ?_)) (by simp at hb; omega)
  have hx : (fun i => (x ∘ (Fin.append (fun i => i) (fun i => i) : Fin (N + N) → Fin N))
      (Fin.castAdd N i)) = x := by
    funext i; simp [Fin.append_left]
  unfold KK Fg
  rw [hx, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, P_true, hx]
  simp
end Aux

namespace Aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.PermInputs Inl.Forest
open SimpleGraph

variable {N : ℕ}

theorem main_core (T : SimpleGraph (Fin N)) (R S : Finset (Fin N)) (g : (Fin N → Bool) → Bool)
    (t : ℕ) (hac : T.IsAcyclic) (hsep : Sep T R) (hign : Ign T R g) (hG : GH g R)
    (hd : CovData T R S t) (s : ℕ) :
    HasCircuitSize N (Fg g T) s ↔
      ∃ q, HasCircuitSize (N + N) (P N g S) q ∧ T.edgeSet.ncard + t + q ≤ s + 2 * S.card :=
  ⟨lower_main g R S hG T hac hsep hign t hd s,
    fun ⟨q, hq, hs⟩ => upper_main g R S T hsep t hd q hq s hs⟩

theorem fg_eq (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] (g : (Fin N → Bool) → Bool) :
    (fun x : Fin N → Bool =>
      g x || decide (∃ u v : Fin N, T.Adj u v ∧ x u = true ∧ x v = true)) = Fg g T := by
  funext x
  unfold Fg
  rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_iff, F_true]
  simp

theorem p_eq (g : (Fin N → Bool) → Bool) (S : Finset (Fin N)) :
    (fun x : Fin (N + N) → Bool => g (fun i : Fin N => x (Fin.castAdd N i)) ||
      decide (∃ r ∈ S, x (Fin.castAdd N r) = true ∧ x (Fin.natAdd N r) = true)) = P N g S := by
  funext x
  rw [Bool.eq_iff_iff, Bool.or_eq_true, P_true, decide_eq_true_iff]

theorem edge_card (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] :
    T.edgeFinset.card = T.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset]

end Aux

namespace Aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Inl.PermInputs Inl.Forest

theorem row : ∀ (N : ℕ) (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] (r : Fin N) (g : (Fin N → Bool) → Bool) (a b c : ℕ), T.IsAcyclic → (∀ x x' : Fin N → Bool, (∀ i : Fin N, (i = r ∨ ∀ j : Fin N, ¬ T.Adj i j) → x i = x' i) → g x = g x') → (∃ x : Fin N → Bool, g x = true) → (∃ x : Fin N → Bool, x r = true ∧ g x = false) → (∃ x : Fin N → Bool, x r = false ∧ g x = false) → (∃ S : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T S ∧ r ∈ S ∧ S.card = a) → (∀ S : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T S → r ∈ S → a ≤ S.card) → (∃ S : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T S ∧ r ∉ S ∧ S.card = b) → (∀ S : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T S → r ∉ S → b ≤ S.card) → a ≤ b → (∀ q : ℕ, PEqualNP.MetaComplexity.HasCircuitSize (N + 1) (fun x : Fin (N + 1) → Bool => g (fun i : Fin N => x i.castSucc) || (x r.castSucc && x (Fin.last N))) q ↔ c ≤ q) → ∀ s : ℕ, (PEqualNP.MetaComplexity.HasCircuitSize N (fun x : Fin N → Bool => g x || decide (∃ u v : Fin N, T.Adj u v ∧ x u = true ∧ x v = true)) s ↔ T.edgeFinset.card + a + c ≤ s + 2) := by
  intro N T _ r g a b c hac hign h1 h3 h4 hexin hminin hexout hminout hab hc s
  have hsep : Sep T {r} := fun r1 hr1 r2 hr2 _ => by
    rw [Finset.mem_singleton] at hr1 hr2
    rw [hr1, hr2]
  have hign' : Ign T {r} g := fun x x' hx => hign x x' (fun i hi => hx i (by
    rcases hi with hi | hi
    · exact Or.inl (Finset.mem_singleton.2 hi)
    · exact Or.inr hi))
  have hG : GH g {r} := by
    obtain ⟨x3, hx3r, hx3g⟩ := h3
    refine ⟨h1, ⟨x3, hx3g⟩, fun r' hr' => ?_, fun r' hr' => ?_⟩
    · rw [Finset.mem_singleton.1 hr']; exact ⟨x3, hx3r, hx3g⟩
    · rw [Finset.mem_singleton.1 hr']; exact h4
  have hd : CovData T {r} {r} a := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨C, hC, _, hCa⟩ := hexin
      exact ⟨C, hC, hCa⟩
    · intro C hC
      by_cases hr : r ∈ C
      · exact hminin C hC hr
      · have := hminout C hC hr
        omega
    · intro r'
      constructor
      · intro hr'
        rw [Finset.mem_singleton.1 hr']
        obtain ⟨C, hC, hrC, hCa⟩ := hexin
        exact ⟨Finset.mem_singleton_self r, C, hC, hCa, hrC⟩
      · exact fun h => h.1
  have hP : ∀ q, HasCircuitSize (N + N) (P N g {r}) q ↔ c ≤ q := by
    intro q
    rw [← hc q]
    constructor
    · intro h
      have := relabel_size (Fin.append (fun i : Fin N => i.castSucc) (fun _ : Fin N => Fin.last N) :
        Fin (N + N) → Fin (N + 1)) _ q h
      refine size_congr this (fun x => ?_)
      have e1 : ∀ i : Fin N, (x ∘ (Fin.append (fun i : Fin N => i.castSucc)
          (fun _ : Fin N => Fin.last N) : Fin (N + N) → Fin (N + 1))) (Fin.castAdd N i)
          = x i.castSucc := by
        intro i; simp only [Function.comp_apply]; rw [Fin.append_left]
      have e2 : ∀ i : Fin N, (x ∘ (Fin.append (fun i : Fin N => i.castSucc)
          (fun _ : Fin N => Fin.last N) : Fin (N + N) → Fin (N + 1))) (Fin.natAdd N i)
          = x (Fin.last N) := by
        intro i; simp only [Function.comp_apply]; rw [Fin.append_right]
      rw [Bool.eq_iff_iff, P_true]
      simp only [e1, e2, Finset.mem_singleton, exists_eq_left, Bool.or_eq_true, Bool.and_eq_true]
    · intro h
      have := relabel_size (Fin.lastCases (Fin.natAdd N r) (fun i => Fin.castAdd N i) :
        Fin (N + 1) → Fin (N + N)) _ q h
      refine size_congr this (fun z => ?_)
      rw [Bool.eq_iff_iff, P_true]
      simp only [Function.comp_apply, Fin.lastCases_castSucc, Fin.lastCases_last, Bool.or_eq_true,
        Bool.and_eq_true, Finset.mem_singleton, exists_eq_left]
  rw [fg_eq, edge_card, main_core T {r} {r} g a hac hsep hign' hG hd s, Finset.card_singleton]
  constructor
  · rintro ⟨q, hq, hle⟩
    have := (hP q).1 hq
    omega
  · intro hle
    exact ⟨c, (hP c).2 le_rfl, by omega⟩

end Aux

end PEqualNP.Outside.L_meta_555

theorem PEqualNP.Outside.L_meta_555 : (∀ (N : ℕ) (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] (r : Fin N) (g : (Fin N → Bool) → Bool) (a b c : ℕ), T.IsAcyclic → (∀ x x' : Fin N → Bool, (∀ i : Fin N, (i = r ∨ ∀ j : Fin N, ¬ T.Adj i j) → x i = x' i) → g x = g x') → (∃ x : Fin N → Bool, g x = true) → (∃ x : Fin N → Bool, x r = true ∧ g x = false) → (∃ x : Fin N → Bool, x r = false ∧ g x = false) → (∃ S : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T S ∧ r ∈ S ∧ S.card = a) → (∀ S : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T S → r ∈ S → a ≤ S.card) → (∃ S : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T S ∧ r ∉ S ∧ S.card = b) → (∀ S : Finset (Fin N), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover T S → r ∉ S → b ≤ S.card) → a ≤ b → (∀ q : ℕ, PEqualNP.MetaComplexity.HasCircuitSize (N + 1) (fun x : Fin (N + 1) → Bool => g (fun i : Fin N => x i.castSucc) || (x r.castSucc && x (Fin.last N))) q ↔ c ≤ q) → ∀ s : ℕ, (PEqualNP.MetaComplexity.HasCircuitSize N (fun x : Fin N → Bool => g x || decide (∃ u v : Fin N, T.Adj u v ∧ x u = true ∧ x v = true)) s ↔ T.edgeFinset.card + a + c ≤ s + 2)) :=
  PEqualNP.Outside.L_meta_555.Aux.row
