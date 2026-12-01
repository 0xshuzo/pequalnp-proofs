import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17681.ForestSource

open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
open SimpleGraph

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

abbrev Stat : Type := Bool ⊕ ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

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
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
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
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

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
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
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
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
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
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (wiresFrom acc.2 y) = w.getD i false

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
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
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
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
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
  List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat)) ++ [(Sum.inl b : Stat)]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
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
      (acc.1.getD C.output (Sum.inl false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Sum.inl false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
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
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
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
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Sum.inl b ∈ ins) : ∃ c, (simplify op m ins).2 = Sum.inl c := by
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
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Sum.inl false) = Sum.inl c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Sum.inl false) = Sum.inl (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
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
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c) :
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
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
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
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Sum.inl false)
      = Sum.inl b := by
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
      ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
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
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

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
  have h' := PEqualNP.Outside.L_meta_17681.ForestSource.gate_elim n _ b s hdep' hnc' hg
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

def MG (g : Gate) := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2
def Price (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) := ∃ C : Circuit, Monotone2 C ∧
  C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = f x
theorem simplify_mono (op : GateOp) (h : op=.and ∨ op=.or) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, MG g := by
  intro g hg
  rcases h with rfl|rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify,simpAnd] at hg <;> (subst hg; simp [MG])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify,simpOr] at hg <;> (subst hg; simp [MG])
theorem elim_mono (n : ℕ) (gs : List Gate) (hgs : ∀ g∈gs, MG g) : ∀ acc : List Stat × List Gate,
    (∀ g∈acc.2, MG g) → ∀ g∈(elim n gs acc).2, MG g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (fun j hj => hgs j (List.mem_cons_of_mem _ hj)) (elimStep n acc g)
    intro j hj
    rcases List.mem_append.mp hj with hh|hh
    · exact h j hh
    · exact simplify_mono _ (hgs g List.mem_cons_self).1 _ _ j (by simpa using hh)
theorem mono_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : Price (n + 1) f s) :
    ∃ t<s, Price n (fun y : Fin n → Bool => f (Fin.snoc y b)) t := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  let gs := C.gates
  have hgs : gs=C.gates := rfl
  have mono : ∀ g∈gs, MG g := ok
  have hl : gs.length=C.gates.length := rfl
  have hnok (g) (hg : g∈gs) : NOk g := by
    obtain ⟨op,len⟩ := mono g hg
    refine ⟨⟨op.imp_right Or.inl,len⟩,?_⟩
    rcases op with h|h <;> simp [h]
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    exact hev x
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Sum.inl false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Sum.inl false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length < s := by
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
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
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
    refine ⟨_,hlen,⟨acc.2, j⟩, elim_mono n gs mono _ (by simp),le_rfl,?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

theorem mono_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : Price (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      Price n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  let gs := C.gates
  have hgs : gs=C.gates := rfl
  have mono : ∀ g∈gs, MG g := ok
  have hl : gs.length=C.gates.length := rfl
  have hnok (g) (hg : g∈gs) : NOk g := by
    obtain ⟨op,len⟩ := mono g hg
    refine ⟨⟨op.imp_right Or.inl,len⟩,?_⟩
    rcases op with h|h <;> simp [h]
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    exact hev x
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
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
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_mono n gs mono _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

theorem relabel_mono_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : Price n h s) : Price m (fun x => h (x ∘ π)) s := by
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

theorem mono_two_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : Price (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      Price (n + 1) (fun x => f (Function.update x p b)) s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : Price (n + 1) (fun x => f (x ∘ σ)) s := relabel_mono_size (⇑σ) f s h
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
  obtain ⟨b, s', hs, h'⟩ := mono_two n _ s hdep' hnc' hg
  refine ⟨b, s', hs, ?_⟩
  have h'' := relabel_mono_size (fun j : Fin n => σ j.castSucc) _ s' h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''

theorem mono_one_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool)
    (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : Price (n + 1) f s) :
    ∃ t<s, Price (n + 1) (fun x => f (Function.update x p b)) t := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : Price (n + 1) (fun x => f (x ∘ σ)) s := relabel_mono_size (⇑σ) f _ h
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
  obtain ⟨t,lt,h'⟩ := PEqualNP.Outside.L_meta_17681.ForestSource.mono_one n _ b s hdep' hnc' hg
  have h'' := relabel_mono_size (fun j : Fin n => σ j.castSucc) _ t h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact ⟨t,lt,h''⟩


end PEqualNP.Outside.L_meta_17681.ForestSource
namespace PEqualNP.Outside.L_meta_17681.ForestSource
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
abbrev Bits (N : Nat) := Fin N → Bool
def fixFun {N : Nat} (f : Bits N → Bool) (p : Fin N) (b : Bool) (x : Bits N) :=
  f (Function.update x p b)
def NC {N : Nat} (f : Bits N → Bool) := ∃ x y, f x ≠ f y
def Influences {N : Nat} (f : Bits N → Bool) (p : Fin N) :=
  ∃ x, f (Function.update x p (!x p)) ≠ f x

theorem private_lower {N : Nat} (U : Finset (Fin N)) (p : Fin N) (F : Finset (Fin N) → Bits N → Bool)
    (R : Bits N → Bool) (nc : NC R)
    (slices : ∀ S ⊆ U, ∀ l∈S, ∀ b, fixFun (fixFun (F S) l b) p false = R)
    (erase : ∀ S ⊆ U, ∀ l∈S, fixFun (F S) l false = F (S.erase l))
    (depLeaf : ∀ S ⊆ U, ∀ l∈S, Influences (F S) l)
    (depHub : ∀ l∈U, ∀ b, Influences (fixFun (F {l}) l b) p)
    (non : U.Nonempty) (s : Nat) (cost : Price N (F U) s) :
    ∃ r, Price N R r ∧ r+U.card+2 ≤ s := by
  cases N with
  | zero => exact Fin.elim0 p
  | succ n =>
    have sliceNC (S : Finset (Fin (n+1))) (sub : S ⊆ U) (l) (hl : l∈S) (b) :
        NC (fixFun (F S) l b) := by
      obtain ⟨x,y,ne⟩ := nc
      exact ⟨Function.update x p false,Function.update y p false,fun eq => ne <|
        (congrFun (slices S sub l hl b) x).symm.trans (eq.trans (congrFun (slices S sub l hl b) y))⟩
    have go : ∀ (k : Nat) (S : Finset (Fin (n+1))), S ⊆ U → S.card=k → S.Nonempty →
        ∀ t, Price (n+1) (F S) t → ∃ r, Price (n+1) R r ∧ r+S.card+2 ≤ t := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro S sub card ne t tree
        obtain ⟨l,hl⟩ := ne
        by_cases only : S={l}
        · subst S
          have mem : l∈U := sub (Finset.mem_singleton_self l)
          obtain ⟨b,j,bound,tr⟩ := mono_two_at n _ l t (depLeaf _ sub l hl)
            (sliceNC _ sub l hl) tree
          have next : NC (fixFun (fixFun (F {l}) l b) p false) := (slices _ sub l hl b).symm ▸ nc
          obtain ⟨r,lt,rr⟩ := mono_one_at n (fixFun (F {l}) l b) p false j
            (depHub l mem b) next tr
          change Price (n+1) (fixFun (fixFun (F {l}) l b) p false) r at rr
          rw [slices _ sub l hl b] at rr
          refine ⟨r,rr,?_⟩
          simp only [Finset.card_singleton]
          omega
        · have smaller := Finset.card_erase_add_one hl
          have nonErase : (S.erase l).Nonempty := by
            by_contra neg
            have e := Finset.not_nonempty_iff_eq_empty.mp neg
            apply only
            ext q
            by_cases ql : q=l
            · simp [ql,hl]
            · have miss : q ∉ S := fun hq => by
                have hmem := Finset.mem_erase.mpr ⟨ql,hq⟩
                rw [e] at hmem
                exact Finset.notMem_empty _ hmem
              simp [miss,ql]
          obtain ⟨j,bound,tr⟩ := mono_one_at n (F S) l false t (depLeaf S sub l hl)
            (sliceNC S sub l hl false) tree
          change Price _ (fixFun (F S) l false) j at tr
          rw [erase S sub l hl] at tr
          obtain ⟨r,rr,sz⟩ := ih _ (by omega : (S.erase l).card<k) (S.erase l)
            ((Finset.erase_subset _ _).trans sub) rfl nonErase j tr
          exact ⟨r,rr,by omega⟩
    exact go _ U (by intro i hi;exact hi) rfl non s cost
end PEqualNP.Outside.L_meta_17681.ForestSource
namespace PEqualNP.Outside.L_meta_17681.ForestSource
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def single {N} (j : Fin N) (i : Fin N) := decide (i=j)
def decorated {N} (R : Bits N → Bool) (H S : Finset (Fin N)) (p : Fin N) (x : Bits N) :=
  decide (R x = true ∨ x p=true ∧ ∃ i∈S∪H, x i=true)

theorem decorated_cost {N} (U H : Finset (Fin N)) (p : Fin N) (R : Bits N → Bool)
    (non : U.Nonempty) (other : H.Nonempty) (disj : Disjoint U H)
    (pu : p ∉ U) (ph : p ∉ H) (nc : NC R)
    (free : ∀ q, q=p ∨ q∈U → ∀ x b, R (Function.update x q b)=R x)
    (one : ∀ q, R (single q)=false)
    (s : Nat) (cost : Price N (decorated R H U p) s) :
    ∃ r, Price N R r ∧ r+U.card+2 ≤ s := by
  classical
  have eq (a b : Bool) : (a=b) ↔ (a=true ↔ b=true) := by cases a <;> cases b <;> decide
  have on (S : Finset (Fin N)) (x : Bits N) : decorated R H S p x = true ↔
      R x=true ∨ x p=true ∧ ∃ i∈S∪H,x i=true := by simp [decorated]
  apply private_lower U p (fun S => decorated R H S p) R nc _ _ _ _ non s cost
  · intro S sub l hl b
    funext x
    have lp : p≠l := fun h => pu (h.symm ▸ sub hl)
    change decorated R H S p (Function.update (Function.update x p false) l b) = R x
    apply (eq _ _).mpr
    rw [on,free l (Or.inr (sub hl)),free p (Or.inl rfl),Function.update_of_ne lp,Function.update_self]
    simp
  · intro S sub l hl
    funext x
    have lp : p≠l := fun h => pu (h.symm ▸ sub hl)
    have lh : l ∉ H := Finset.disjoint_left.mp disj (sub hl)
    change decorated R H S p (Function.update x l false) = decorated R H (S.erase l) p x
    apply (eq _ _).mpr
    rw [on,on,free l (Or.inr (sub hl)),Function.update_of_ne lp]
    apply or_congr Iff.rfl
    apply and_congr Iff.rfl
    constructor
    · rintro ⟨i,hi,v⟩
      have ne : i≠l := by rintro rfl; simp at v
      rw [Function.update_of_ne ne] at v
      exact ⟨i,Finset.mem_union.mpr ((Finset.mem_union.mp hi).imp
        (fun h => Finset.mem_erase.mpr ⟨ne,h⟩) id),v⟩
    · rintro ⟨i,hi,v⟩
      rcases Finset.mem_union.mp hi with hi|hi
      · obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
        exact ⟨i,Finset.mem_union_left _ mem,by rwa [Function.update_of_ne ne]⟩
      · have ne : i≠l := fun h => lh (h ▸ hi)
        exact ⟨i,Finset.mem_union_right _ hi,by rwa [Function.update_of_ne ne]⟩
  · intro S sub l hl
    have lp : l≠p := fun h => pu (h ▸ sub hl)
    have initial : decorated R H S p (single p)=false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have val := (on _ _).mp yes
      rcases val with no | ⟨_,i,hi,eq⟩
      · simp [one p] at no
      have ei : i=p := of_decide_eq_true eq
      subst i
      exact (Finset.mem_union.mp hi).elim (fun mem => pu (sub mem)) ph
    have hit : decorated R H S p (Function.update (single p) l true)=true := by
      apply (on _ _).mpr
      exact Or.inr ⟨by simp [Function.update_of_ne lp.symm,single],l,Finset.mem_union_left _ hl,by simp⟩
    refine ⟨single p,?_⟩
    have v : single p l=false := by simp [single,lp]
    change decorated R H S p (Function.update (single p) l (Bool.not (single p l))) ≠ _
    rw [v]
    change decorated R H S p (Function.update (single p) l true) ≠ _
    rw [hit,initial]
    decide
  · intro l hl b
    obtain ⟨r,hr⟩ := other
    have rp : r≠p := fun h => ph (h ▸ hr)
    have rl : r≠l := fun h => Finset.disjoint_left.mp disj hl (h ▸ hr)
    have pl : p≠l := fun h => pu (h.symm ▸ hl)
    let x := single r
    have xp : x p=false := by simp [x,single,rp.symm]
    have low : decorated R H {l} p (Function.update x l b)=false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have val := (on _ _).mp yes
      rw [free l (Or.inr hl),Function.update_of_ne pl,xp,one r] at val
      simp at val
    have high : decorated R H {l} p (Function.update (Function.update x p true) l b)=true := by
      apply (on _ _).mpr
      exact Or.inr ⟨by simp [Function.update_of_ne pl],r,Finset.mem_union_right _ hr,
        by simp [Function.update_of_ne rl,Function.update_of_ne rp,x,single]⟩
    refine ⟨x,?_⟩
    change decorated R H {l} p (Function.update (Function.update x p (!x p)) l b) ≠
      decorated R H {l} p (Function.update x l b)
    rw [xp]
    change decorated R H {l} p (Function.update (Function.update x p true) l b) ≠ _
    rw [high,low]
    decide
end PEqualNP.Outside.L_meta_17681.ForestSource
namespace PEqualNP.Outside.L_meta_17681.Rake
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
open PEqualNP.Outside.L_meta_17681.ForestSource
abbrev L {n m : ℕ} (i : Fin n) : Fin (n+m) := Fin.castAdd m i
abbrev J {n m : ℕ} (j : Fin m) : Fin (n+m) := Fin.natAdd n j
theorem sep {n m : ℕ} (i : Fin n) (j : Fin m) : (L (m:=m) i) ≠ J j := by
  intro eq
  have h := congrArg Fin.val eq
  simp only [L,J,Fin.val_castAdd,Fin.val_natAdd] at h
  have := i.isLt
  omega
theorem linj {n m : ℕ} : Function.Injective (L (n:=n) (m:=m)) := by
  intro a b h
  have e := congrArg Fin.val h
  exact Fin.ext (by simpa [L] using e)
theorem rinj {n m : ℕ} : Function.Injective (J (n:=n) (m:=m)) := by
  intro a b e
  have h := congrArg Fin.val e
  simp only [J,Fin.val_natAdd] at h
  exact Fin.ext (by omega)
def board {n m} (E : Finset (Fin n × Fin m)) (x : Bits (n+m)) :=
  decide (∃ e∈E, x (L e.1)=true ∧ x (J e.2)=true)
theorem board_on {n m} (E : Finset (Fin n × Fin m)) (x : Bits (n+m)) : board E x=true ↔
    ∃ i j, (i,j)∈E ∧ x (L i)=true ∧ x (J j)=true := by
  rw [board,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,j⟩,mem,hi,hj⟩
    exact ⟨i,j,mem,hi,hj⟩
  · rintro ⟨i,j,mem,hi,hj⟩
    exact ⟨(i,j),mem,hi,hj⟩
theorem finite_star {n m} (E : Finset (Fin n × Fin m)) (a : Fin n) (v : Fin m)
    (N : Finset (Fin m)) (adj : ∀ j, j∈N ↔ (a,j)∈E) (vN : v∈N)
    (plural : (N.erase v).Nonempty)
    (priv : ∀ j∈N.erase v, ∀ i, (i,j)∈E → i=a)
    (rem : (E.filter (fun e => e.1≠a)).Nonempty)
    (C : Circuit) (mono : Monotone2 C) (rep : circuitFun (n+m) C = board E) :
    ∃ D : Circuit, Monotone2 D ∧ circuitFun (n+m) D = board (E.filter (fun e => e.1≠a)) ∧
      D.size+N.card+1 ≤ C.size := by
  classical
  let G := E.filter (fun e => e.1≠a)
  let U := (N.erase v).image (J (n:=n))
  let H := ({J (n:=n) v} : Finset (Fin (n+m)))
  let p := L (m:=m) a
  have special : ∀ j, J (n:=n) j ∈ U∪H ↔ j∈N := by
    intro j
    constructor
    · intro hj
      rcases Finset.mem_union.mp hj with hu|hv
      · obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp hu
        exact rinj eq ▸ (Finset.mem_erase.mp hz).2
      · exact (rinj (Finset.mem_singleton.mp hv)).symm ▸ vN
    · intro hj
      by_cases h : j=v
      · exact Finset.mem_union_right _ (h.symm ▸ Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h,hj⟩))
  have spec : decorated (board G) H U p = board E := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [decorated,decide_eq_true_eq,board_on,board_on]
    constructor
    · rintro (⟨i,j,mem,hi,hj⟩ | ⟨hp,q,hq,hval⟩)
      · exact ⟨i,j,(Finset.mem_filter.mp mem).1,hi,hj⟩
      · obtain ⟨j,eq⟩ : ∃ j, J (n:=n) j=q := by
          rcases Finset.mem_union.mp hq with h|h
          · obtain ⟨j,_,ej⟩ := Finset.mem_image.mp h
            exact ⟨j,ej⟩
          · exact ⟨v,(Finset.mem_singleton.mp h).symm⟩
        subst q
        exact ⟨a,j,(adj j).mp ((special j).mp hq),hp,hval⟩
    · rintro ⟨i,j,mem,hi,hj⟩
      by_cases h : i=a
      · subst i
        exact Or.inr ⟨hi,J j,(special j).mpr ((adj j).mpr mem),hj⟩
      · exact Or.inl ⟨i,j,Finset.mem_filter.mpr ⟨mem,h⟩,hi,hj⟩
  have independent : ∀ q, q=p ∨ q∈U → ∀ i j, (i,j)∈G → L i≠q ∧ J j≠q := by
    rintro q h i j mem
    obtain ⟨orig,diff⟩ := Finset.mem_filter.mp mem
    rcases h with rfl|u
    · exact ⟨fun eq => diff (linj eq), (sep a j).symm⟩
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp u
      exact ⟨sep i z,fun eq => diff (priv z hz i ((rinj eq) ▸ orig))⟩
  have free : ∀ q, q=p ∨ q∈U → ∀ x b, board G (Function.update x q b)=board G x := by
    intro q h x b
    apply Bool.eq_iff_iff.mpr
    rw [board_on,board_on]
    constructor <;> rintro ⟨i,j,mem,hi,hj⟩ <;>
      obtain ⟨li,rj⟩ := independent q h i j mem <;>
      exact ⟨i,j,mem,by simpa only [Function.update_of_ne li] using hi,
        by simpa only [Function.update_of_ne rj] using hj⟩
  have one (q : Fin (n+m)) : board G (single q)=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨i,j,_,hi,hj⟩ := (board_on _ _).mp yes
    have hi' : L i=q := by simpa [single] using hi
    have hj' : J j=q := by simpa [single] using hj
    exact sep i j (hi'.trans hj'.symm)
  have nc : NC (board G) := by
    obtain ⟨e,he⟩ := rem
    refine ⟨fun _ => true,single p,?_⟩
    have t : board G (fun _ => true)=true := by
      exact (board_on _ _).mpr ⟨e.1,e.2,he,rfl,rfl⟩
    rw [t,one p]
    decide
  have xu : U.Nonempty := by obtain ⟨j,hj⟩ := plural;exact ⟨J j,Finset.mem_image_of_mem _ hj⟩
  have uh : Disjoint U H := by
    rw [Finset.disjoint_left]
    intro q h eq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp hj).1 (rinj (Finset.mem_singleton.mp eq))
  have pu : p∉U := by
    rintro hp
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hp
    exact sep a j eq.symm
  have ph : p∉H := fun hp => sep a v (Finset.mem_singleton.mp hp)
  have hc : Price (n+m) (decorated (board G) H U p) C.size := by
    rw [spec]
    exact ⟨C,mono,le_rfl,fun x => congrFun rep x⟩
  obtain ⟨s,⟨D,md,sd,dsem⟩,budget⟩ :=
    decorated_cost U H p (board G) xu ⟨_,Finset.mem_singleton_self _⟩ uh pu ph nc free one _ hc
  have eq : U.card=(N.erase v).card := Finset.card_image_of_injective _ rinj
  have := Finset.card_erase_add_one vN
  exact ⟨D,md,funext dsem,by omega⟩

theorem board_on_rev {n m} (E : Finset (Fin n × Fin m)) (x : Bits (n+m)) : board E x=true ↔
    ∃ i j, (j,i)∈E ∧ x (J i)=true ∧ x (L j)=true := by
  rw [board_on]
  constructor <;> rintro ⟨i,j,h,hi,hj⟩ <;> exact ⟨j,i,h,hj,hi⟩

theorem sep_rev {n m} (i : Fin m) (j : Fin n) : J (n:=n) i ≠ L j := (sep j i).symm
theorem finite_col_star {n m} (E : Finset (Fin n × Fin m)) (a : Fin m) (v : Fin n)
    (N : Finset (Fin n)) (adj : ∀ j, j∈N ↔ (j,a)∈E) (vN : v∈N)
    (plural : (N.erase v).Nonempty)
    (priv : ∀ j∈N.erase v, ∀ i, (j,i)∈E → i=a)
    (rem : (E.filter (fun e => e.2≠a)).Nonempty)
    (C : Circuit) (mono : Monotone2 C) (rep : circuitFun (n+m) C = board E) :
    ∃ D : Circuit, Monotone2 D ∧ circuitFun (n+m) D = board (E.filter (fun e => e.2≠a)) ∧
      D.size+N.card+1 ≤ C.size := by
  classical
  let G := E.filter (fun e => e.2≠a)
  let U := (N.erase v).image (L (m:=m))
  let H := ({L (m:=m) v} : Finset (Fin (n+m)))
  let p := J (n:=n) a
  have special : ∀ j, L (m:=m) j ∈ U∪H ↔ j∈N := by
    intro j
    constructor
    · intro hj
      rcases Finset.mem_union.mp hj with hu|hv
      · obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp hu
        exact linj eq ▸ (Finset.mem_erase.mp hz).2
      · exact (linj (Finset.mem_singleton.mp hv)).symm ▸ vN
    · intro hj
      by_cases h : j=v
      · exact Finset.mem_union_right _ (h.symm ▸ Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h,hj⟩))
  have spec : decorated (board G) H U p = board E := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [decorated,decide_eq_true_eq,board_on_rev,board_on_rev]
    constructor
    · rintro (⟨i,j,mem,hi,hj⟩ | ⟨hp,q,hq,hval⟩)
      · exact ⟨i,j,(Finset.mem_filter.mp mem).1,hi,hj⟩
      · obtain ⟨j,eq⟩ : ∃ j, L (m:=m) j=q := by
          rcases Finset.mem_union.mp hq with h|h
          · obtain ⟨j,_,ej⟩ := Finset.mem_image.mp h
            exact ⟨j,ej⟩
          · exact ⟨v,(Finset.mem_singleton.mp h).symm⟩
        subst q
        exact ⟨a,j,(adj j).mp ((special j).mp hq),hp,hval⟩
    · rintro ⟨i,j,mem,hi,hj⟩
      by_cases h : i=a
      · subst i
        exact Or.inr ⟨hi,L j,(special j).mpr ((adj j).mpr mem),hj⟩
      · exact Or.inl ⟨i,j,Finset.mem_filter.mpr ⟨mem,h⟩,hi,hj⟩
  have independent : ∀ q, q=p ∨ q∈U → ∀ i j, (j,i)∈G → J i≠q ∧ L j≠q := by
    rintro q h i j mem
    obtain ⟨orig,diff⟩ := Finset.mem_filter.mp mem
    rcases h with rfl|u
    · exact ⟨fun eq => diff (rinj eq), (sep_rev a j).symm⟩
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp u
      exact ⟨sep_rev i z,fun eq => diff (priv z hz i ((linj eq) ▸ orig))⟩
  have free : ∀ q, q=p ∨ q∈U → ∀ x b, board G (Function.update x q b)=board G x := by
    intro q h x b
    apply Bool.eq_iff_iff.mpr
    rw [board_on_rev,board_on_rev]
    constructor <;> rintro ⟨i,j,mem,hi,hj⟩ <;>
      obtain ⟨li,rj⟩ := independent q h i j mem <;>
      exact ⟨i,j,mem,by simpa only [Function.update_of_ne li] using hi,
        by simpa only [Function.update_of_ne rj] using hj⟩
  have one (q : Fin (n+m)) : board G (single q)=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨i,j,_,hi,hj⟩ := (board_on_rev _ _).mp yes
    have hi' : J i=q := by simpa [single] using hi
    have hj' : L j=q := by simpa [single] using hj
    exact sep_rev i j (hi'.trans hj'.symm)
  have nc : NC (board G) := by
    obtain ⟨e,he⟩ := rem
    refine ⟨fun _ => true,single p,?_⟩
    have t : board G (fun _ => true)=true := by
      exact (board_on_rev _ _).mpr ⟨e.2,e.1,he,rfl,rfl⟩
    rw [t,one p]
    decide
  have xu : U.Nonempty := by obtain ⟨j,hj⟩ := plural;exact ⟨L j,Finset.mem_image_of_mem _ hj⟩
  have uh : Disjoint U H := by
    rw [Finset.disjoint_left]
    intro q h eq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp hj).1 (linj (Finset.mem_singleton.mp eq))
  have pu : p∉U := by
    rintro hp
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hp
    exact sep_rev a j eq.symm
  have ph : p∉H := fun hp => sep_rev a v (Finset.mem_singleton.mp hp)
  have hc : Price (n+m) (decorated (board G) H U p) C.size := by
    rw [spec]
    exact ⟨C,mono,le_rfl,fun x => congrFun rep x⟩
  obtain ⟨s,⟨D,md,sd,dsem⟩,budget⟩ :=
    decorated_cost U H p (board G) xu ⟨_,Finset.mem_singleton_self _⟩ uh pu ph nc free one _ hc
  have eq : U.card=(N.erase v).card := Finset.card_image_of_injective _ linj
  have := Finset.card_erase_add_one vN
  exact ⟨D,md,funext dsem,by omega⟩

def rowN {n m} (E : Finset (Fin n × Fin m)) (a : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun j => (a,j)∈E)
def colN {n m} (E : Finset (Fin n × Fin m)) (b : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (i,b)∈E)
@[simp] theorem rowN_iff {n m} (E : Finset (Fin n × Fin m)) (a : Fin n) (b : Fin m) : b∈rowN E a ↔ (a,b)∈E := by simp [rowN]
@[simp] theorem colN_iff {n m} (E : Finset (Fin n × Fin m)) (a : Fin n) (b : Fin m) : a∈colN E b ↔ (a,b)∈E := by simp [colN]

def internal {n m} (E : Finset (Fin n × Fin m)) :=
  E.filter (fun e => 2 ≤ (rowN E e.1).card ∧ 2 ≤ (colN E e.2).card)
def incident {n m} (p : Fin (n+m)) (e : Fin n × Fin m) := L e.1=p ∨ J e.2=p
instance {n m} (p : Fin (n+m)) : DecidablePred (incident (n:=n) (m:=m) p) := fun e => inferInstanceAs (Decidable (L e.1=p ∨ J e.2=p))
def Paid {n m} (E : Finset (Fin n × Fin m)) (C : Circuit) :=
  ∃ p : Fin (n+m), (E.filter (incident p)).Nonempty ∧ ∃ D : Circuit, Monotone2 D ∧
  circuitFun (n+m) D = board (E.filter (fun e => ¬incident p e)) ∧ D.size+(E.filter (incident p)).card+1 ≤ C.size

private theorem keep_one {α : Type} [DecidableEq α] (N K : Finset α) (hN : 2 ≤ N.card)
    (sub : K ⊆ N) (small : K.card ≤ 1) : ∃ v∈N, (N.erase v).Nonempty ∧ ∀ j∈N.erase v, j∉K := by
  classical
  have choose : ∃ v∈N, ∀ j∈K, j=v := by
    by_cases h : K.Nonempty
    · obtain ⟨v,hv⟩ := h
      exact ⟨v, sub hv, fun j hj => Finset.card_le_one.mp small j hj v hv⟩
    · obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<N.card by omega)
      exact ⟨v,hv,fun j hj => (h ⟨j,hj⟩).elim⟩
  obtain ⟨v,hv,unique⟩ := choose
  have he := Finset.card_erase_add_one hv
  exact ⟨v,hv,Finset.card_pos.mp (by omega),fun j hj h => (Finset.mem_erase.mp hj).1 (unique j h)⟩

private theorem inc_row {n m} (a : Fin n) (e : Fin n × Fin m) : incident (L a) e ↔ e.1=a := by
  constructor
  · rintro (eq|eq)
    · exact linj eq
    · exact ((sep a e.2) eq.symm).elim
  · exact fun eq => Or.inl (congrArg (L (m:=m)) eq)
private theorem inc_col {n m} (b : Fin m) (e : Fin n × Fin m) : incident (J b) e ↔ e.2=b := by
  constructor
  · rintro (eq|eq)
    · exact ((sep e.1 b) eq).elim
    · exact rinj eq
  · exact fun eq => Or.inr (congrArg (J (n:=n)) eq)

private theorem paid_low_row {n m} (E : Finset (Fin n × Fin m)) (C : Circuit)
    (mono : Monotone2 C) (rep : circuitFun (n+m) C = board E)
    (rem : ∀ p : Fin (n+m), (E.filter (fun e => ¬incident p e)).Nonempty)
    (a : Fin n) (hi : 2 ≤ (rowN E a).card) (lo : (rowN (internal E) a).card ≤ 1) : Paid E C := by
  classical
  have part (j : Fin m) : j∈rowN (internal E) a ↔ (a,j)∈E ∧ 2≤(colN E j).card := by simp [internal, hi]
  obtain ⟨v,hv,pl,priv⟩ := keep_one (rowN E a) (rowN (internal E) a) hi
    (fun j hj => (rowN_iff E a j).mpr ((part j).mp hj).1) lo
  have away : E.filter (fun e => ¬incident (L a) e) = E.filter (fun e => e.1≠a) := by ext e; simp only [Finset.mem_filter,inc_row]
  have dis : (E.filter (fun e => e.1≠a)).Nonempty := away ▸ rem (L a)
  obtain ⟨D,md,hD,price⟩ := finite_star E a v (rowN E a) (rowN_iff E a) hv pl (by
    intro j hj i mem
    have aj := (rowN_iff E a j).mp (Finset.mem_erase.mp hj).2
    have bound : (colN E j).card ≤ 1 := by
      by_contra! h
      exact priv j hj ((part j).mpr ⟨aj, by omega⟩)
    exact Finset.card_le_one.mp bound i ((colN_iff E i j).mpr mem) a ((colN_iff E a j).mpr aj)) dis C mono rep
  have image : E.filter (incident (L a)) = (rowN E a).image (fun j => (a,j)) := by
    ext ⟨i,j⟩
    simp only [Finset.mem_filter,inc_row,Finset.mem_image,rowN_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨h,rfl⟩; exact ⟨j,h,rfl,rfl⟩
    · rintro ⟨k,h,rfl,rfl⟩; exact ⟨h,rfl⟩
  have card : (E.filter (incident (L a))).card = (rowN E a).card := by
    rw [image]; exact Finset.card_image_of_injective _ (fun j k h => congrArg Prod.snd h)
  have nz : 0 < (E.filter (incident (L a))).card := by omega
  exact ⟨L a,Finset.card_pos.mp nz,D,md,away.symm ▸ hD,card.symm ▸ price⟩

private theorem paid_low_col {n m} (E : Finset (Fin n × Fin m)) (C : Circuit)
    (mono : Monotone2 C) (rep : circuitFun (n+m) C = board E)
    (rem : ∀ p : Fin (n+m), (E.filter (fun e => ¬incident p e)).Nonempty)
    (a : Fin m) (hi : 2 ≤ (colN E a).card) (lo : (colN (internal E) a).card ≤ 1) : Paid E C := by
  classical
  have part (j : Fin n) : j∈colN (internal E) a ↔ (j,a)∈E ∧ 2≤(rowN E j).card := by simp [internal, hi]
  obtain ⟨v,hv,pl,priv⟩ := keep_one (colN E a) (colN (internal E) a) hi
    (fun j hj => (colN_iff E j a).mpr ((part j).mp hj).1) lo
  have away : E.filter (fun e => ¬incident (J a) e) = E.filter (fun e => e.2≠a) := by ext e; simp only [Finset.mem_filter,inc_col]
  have dis : (E.filter (fun e => e.2≠a)).Nonempty := away ▸ rem (J a)
  obtain ⟨D,md,hD,price⟩ := finite_col_star E a v (colN E a) (fun j => colN_iff E j a) hv pl (by
    intro j hj i mem
    have aj := (colN_iff E j a).mp (Finset.mem_erase.mp hj).2
    have bound : (rowN E j).card ≤ 1 := by
      by_contra! h
      exact priv j hj ((part j).mpr ⟨aj, by omega⟩)
    exact Finset.card_le_one.mp bound i ((rowN_iff E j i).mpr mem) a ((rowN_iff E j a).mpr aj)) dis C mono rep
  have image : E.filter (incident (J a)) = (colN E a).image (fun j => (j,a)) := by
    ext ⟨j,i⟩
    simp only [Finset.mem_filter,inc_col,Finset.mem_image,colN_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨h,rfl⟩; exact ⟨j,h,rfl,rfl⟩
    · rintro ⟨k,h,rfl,rfl⟩; exact ⟨h,rfl⟩
  have card : (E.filter (incident (J a))).card = (colN E a).card := by
    rw [image]; exact Finset.card_image_of_injective _ (fun j k h => congrArg Prod.fst h)
  have nz : 0 < (E.filter (incident (J a))).card := by omega
  exact ⟨J a,Finset.card_pos.mp nz,D,md,away.symm ▸ hD,card.symm ▸ price⟩

theorem internal_min_degree {n m} (E : Finset (Fin n × Fin m)) (C : Circuit)
    (mono : Monotone2 C) (rep : circuitFun (n+m) C = board E)
    (rem : ∀ p : Fin (n+m), (E.filter (fun e => ¬incident p e)).Nonempty)
    (bad : ¬Paid E C) :
    (∀ a, 2≤(rowN E a).card → 2≤(rowN (internal E) a).card) ∧
    (∀ b, 2≤(colN E b).card → 2≤(colN (internal E) b).card) := by
  constructor
  · intro a ha
    by_contra! h
    exact bad (paid_low_row E C mono rep rem a ha (by omega))
  · intro b hb
    by_contra! h
    exact bad (paid_low_col E C mono rep rem b hb (by omega))

def EverySubboardHasLeaf {n m} (E : Finset (Fin n × Fin m)) :=
  ∀ F ⊆ E, F.Nonempty → (∃ a, (rowN F a).card=1) ∨ ∃ b, (colN F b).card=1

theorem forest_deletion {n m} (E : Finset (Fin n × Fin m)) (C : Circuit)
    (mono : Monotone2 C) (rep : circuitFun (n+m) C = board E)
    (rem : ∀ p : Fin (n+m), (E.filter (fun e => ¬incident p e)).Nonempty)
    (hub : (∃ a, 2≤(rowN E a).card) ∨ ∃ b, 2≤(colN E b).card)
    (forest : EverySubboardHasLeaf E) : Paid E C := by
  classical
  by_contra bad
  obtain ⟨rows,cols⟩ := internal_min_degree E C mono rep rem bad
  have sub : internal E ⊆ E := Finset.filter_subset _ _
  have alive : (internal E).Nonempty := by
    rcases hub with ⟨a,ha⟩ | ⟨b,hb⟩
    · have h := rows a ha
      obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<(rowN (internal E) a).card by omega)
      exact ⟨(a,b),(rowN_iff _ a b).mp hb⟩
    · have h := cols b hb
      obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<(colN (internal E) b).card by omega)
      exact ⟨(a,b),(colN_iff _ a b).mp ha⟩
  rcases forest (internal E) sub alive with ⟨a,ha⟩ | ⟨b,hb⟩
  · obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<(rowN (internal E) a).card by omega)
    have he := (rowN_iff _ a b).mp hb
    have big : 2≤(rowN E a).card := (Finset.mem_filter.mp he).2.1
    have := rows a big
    omega
  · obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<(colN (internal E) b).card by omega)
    have he := (colN_iff _ a b).mp ha
    have big : 2≤(colN E b).card := (Finset.mem_filter.mp he).2.2
    have := cols b big
    omega
end PEqualNP.Outside.L_meta_17681.Rake
namespace PEqualNP.Outside.L_meta_17681.Rake
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
open PEqualNP.Outside.L_meta_17681.ForestSource

private theorem board_support {n m} (E : Finset (Fin n × Fin m)) (C : Circuit)
    (mono : Monotone2 C) (rep : circuitFun (n+m) C = board E) :
    (E.image Prod.fst).card+(E.image Prod.snd).card ≤ C.size+1 := by
  classical
  let A := (E.image Prod.fst).image (L (m:=m))
  let B := (E.image Prod.snd).image (J (n:=n))
  have one (q : Fin (n+m)) : board E (single q)=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨i,j,_,hi,hj⟩ := (board_on _ _).mp yes
    have hi' : L i=q := by simpa [single] using hi
    have hj' : J j=q := by simpa [single] using hj
    exact sep i j (hi'.trans hj'.symm)
  have fs : HasCircuitSize (n+m) (board E) C.size := by
    refine ⟨C,?_,le_rfl,fun x => congrFun rep x⟩
    intro g hg
    obtain ⟨op,len⟩ := mono g hg
    exact ⟨op.imp_right Or.inl,len⟩
  have dep := dep_lower_set (n+m) (board E) (A∪B) (by
    intro q hq
    rcases Finset.mem_union.mp hq with mem|mem
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
      obtain ⟨⟨a,b⟩,he,rfl⟩ := Finset.mem_image.mp hi
      refine ⟨single (J b),?_⟩
      have on : board E (Function.update (single (J b)) (L a) (!(single (J b) (L a))))=true :=
        (board_on _ _).mpr ⟨a,b,he,by simp [single,sep],by simp [single,Function.update_of_ne (sep a b).symm]⟩
      rw [on,one]
      decide
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
      obtain ⟨⟨a,b⟩,he,rfl⟩ := Finset.mem_image.mp hj
      refine ⟨single (L a),?_⟩
      have on : board E (Function.update (single (L a)) (J b) (!(single (L a) (J b))))=true :=
        (board_on _ _).mpr ⟨a,b,he,by simp [single,Function.update_of_ne (sep a b)],by simp [single,(sep a b).symm]⟩
      rw [on,one]
      decide) C.size fs
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro q hq hq'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hq'
    exact sep i j eq.symm
  simpa only [Finset.card_union_of_disjoint dis,A,B,Finset.card_image_of_injective _ linj,
    Finset.card_image_of_injective _ rinj] using dep

def forestPrice {n m} (E : Finset (Fin n × Fin m)) := ∀ C : Circuit, Monotone2 C →
  circuitFun (n+m) C = board E → ∃ (P : Finset (Fin n)) (Q : Finset (Fin m)),
    (∀ e∈E, e.1∈P ∨ e.2∈Q) ∧ E.card+P.card+Q.card ≤ C.size+1

private theorem lift_cover {n m} (F : Finset (Fin n × Fin m)) (p : Fin (n+m))
    (P : Finset (Fin n)) (Q : Finset (Fin m))
    (cover : ∀ e∈F.filter (fun e => ¬incident p e), e.1∈P ∨ e.2∈Q) :
    ∃ (P' : Finset (Fin n)) (Q' : Finset (Fin m)), (∀ e∈F, e.1∈P' ∨ e.2∈Q') ∧
      P'.card+Q'.card ≤ P.card+Q.card+1 := by
  classical
  revert cover
  induction p using Fin.addCases with
  | left a =>
    intro cv
    refine ⟨insert a P,Q,?_,?_⟩
    · intro e he
      by_cases eq : e.1=a
      · exact Or.inl (Finset.mem_insert.mpr (Or.inl eq))
      · exact (cv e (Finset.mem_filter.mpr ⟨he,fun h => eq ((inc_row a e).mp h)⟩)).imp Finset.mem_insert_of_mem id
    · have h := Finset.card_insert_le a P; omega
  | right b =>
    intro cv
    refine ⟨P,insert b Q,?_,?_⟩
    · intro e he
      by_cases eq : e.2=b
      · exact Or.inr (Finset.mem_insert.mpr (Or.inl eq))
      · exact (cv e (Finset.mem_filter.mpr ⟨he,fun h => eq ((inc_col b e).mp h)⟩)).imp id Finset.mem_insert_of_mem
    · have h := Finset.card_insert_le b Q; omega

theorem forest_price {n m} (E : Finset (Fin n × Fin m)) (forest : EverySubboardHasLeaf E) :
    forestPrice E := by
  classical
  have aux (k : ℕ) : ∀ F ⊆ E, F.card=k → forestPrice F := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro F sub sz C ao rep
      have supp := board_support F C ao rep
      by_cases row : Set.InjOn Prod.fst (F : Set (Fin n × Fin m))
      · have rowcount := Finset.card_image_iff.mpr row
        exact ⟨∅,F.image Prod.snd, fun e he => Or.inr (Finset.mem_image_of_mem _ he), by simp only [Finset.card_empty]; omega⟩
      by_cases col : Set.InjOn Prod.snd (F : Set (Fin n × Fin m))
      · have colcount := Finset.card_image_iff.mpr col
        exact ⟨F.image Prod.fst,∅, fun e he => Or.inl (Finset.mem_image_of_mem _ he), by simp only [Finset.card_empty]; omega⟩
      have rem (p : Fin (n+m)) : (F.filter (fun e => ¬incident p e)).Nonempty := by
        induction p using Fin.addCases with
        | left a =>
          by_contra h
          have all (e) (mem : e∈F) : e.1=a := by
            by_contra ne
            exact h ⟨e,Finset.mem_filter.mpr ⟨mem,fun h => ne ((inc_row a e).mp h)⟩⟩
          apply col
          intro e he f hf eq
          exact Prod.ext ((all e he).trans (all f hf).symm) eq
        | right b =>
          by_contra h
          have all (e) (mem : e∈F) : e.2=b := by
            by_contra ne
            exact h ⟨e,Finset.mem_filter.mpr ⟨mem,fun h => ne ((inc_col b e).mp h)⟩⟩
          apply row
          intro e he f hf eq
          exact Prod.ext eq ((all e he).trans (all f hf).symm)
      have hub : ∃ a, 2≤(rowN F a).card := by
        by_contra! h
        apply row
        rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
        change a=c at eq
        subst c
        have eq := Finset.card_le_one.mp (by have := h a;omega : (rowN F a).card≤1)
          b ((rowN_iff F a b).mpr hab) d ((rowN_iff F a d).mpr hcd)
        exact Prod.ext rfl eq
      obtain ⟨p,hit,D,md,vd,price⟩ := forest_deletion F C ao rep rem (Or.inl hub)
        (fun H hs => forest H (hs.trans sub))
      let R := F.filter (fun e => ¬incident p e)
      have split : (F.filter (incident p)).card+R.card=F.card := by
        have dis : Disjoint (F.filter (incident p)) R := by
          rw [Finset.disjoint_left]
          intro e he hr
          exact (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp he).2
        have eq : F.filter (incident p) ∪ R=F := by ext e; simp only [R,Finset.mem_union,Finset.mem_filter];tauto
        rw [←Finset.card_union_of_disjoint dis,eq]
      have pos := Finset.card_pos.mpr hit
      obtain ⟨P,Q,cv,budget⟩ := ih R.card (by omega) R ((Finset.filter_subset _ _).trans sub) rfl D md vd
      obtain ⟨P',Q',cv',cost⟩ := lift_cover F p P Q cv
      exact ⟨P',Q',cv',by omega⟩
  exact aux E.card E (fun _ h => h) rfl

end PEqualNP.Outside.L_meta_17681.Rake

namespace PEqualNP.Outside.L_meta_17681.Rake
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm PEqualNP.Outside.L_meta_17681.ForestSource
theorem divided_star {n m} (E : Finset (Fin n × Fin m)) (a : Fin n)
    (U₀ H₀ : Finset (Fin m)) (adj : ∀ j, j∈U₀∪H₀ ↔ (a,j)∈E)
    (plural : U₀.Nonempty) (other : H₀.Nonempty) (separate : Disjoint U₀ H₀)
    (priv : ∀ j∈U₀, ∀ i, (i,j)∈E → i=a)
    (rem : (E.filter (fun e => e.1≠a)).Nonempty)
    (C : Circuit) (mono : Monotone2 C) (rep : circuitFun (n+m) C = board E) :
    ∃ D : Circuit, Monotone2 D ∧ circuitFun (n+m) D = board (E.filter (fun e => e.1≠a)) ∧
      D.size+U₀.card+2 ≤ C.size := by
  classical
  let G := E.filter (fun e => e.1≠a)
  let U := U₀.image (J (n:=n))
  let H := H₀.image (J (n:=n))
  let p := L (m:=m) a
  have special : ∀ j, J (n:=n) j ∈ U∪H ↔ j∈U₀∪H₀ := by
    intro j
    simp only [U,H,Finset.mem_union,Finset.mem_image]
    constructor
    · rintro (⟨k,hk,eq⟩|⟨k,hk,eq⟩)
      · exact Or.inl (rinj eq ▸ hk)
      · exact Or.inr (rinj eq ▸ hk)
    · rintro (hj|hj)
      · exact Or.inl ⟨j,hj,rfl⟩
      · exact Or.inr ⟨j,hj,rfl⟩
  have spec : decorated (board G) H U p = board E := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [decorated,decide_eq_true_eq,board_on,board_on]
    constructor
    · rintro (⟨i,j,mem,hi,hj⟩ | ⟨hp,q,hq,hval⟩)
      · exact ⟨i,j,(Finset.mem_filter.mp mem).1,hi,hj⟩
      · obtain ⟨j,eq⟩ : ∃ j, J (n:=n) j=q := by
          rcases Finset.mem_union.mp hq with h|h
          · obtain ⟨j,_,ej⟩ := Finset.mem_image.mp h
            exact ⟨j,ej⟩
          · obtain ⟨j,_,ej⟩ := Finset.mem_image.mp h
            exact ⟨j,ej⟩
        subst q
        exact ⟨a,j,(adj j).mp ((special j).mp hq),hp,hval⟩
    · rintro ⟨i,j,mem,hi,hj⟩
      by_cases h : i=a
      · subst i
        exact Or.inr ⟨hi,J j,(special j).mpr ((adj j).mpr mem),hj⟩
      · exact Or.inl ⟨i,j,Finset.mem_filter.mpr ⟨mem,h⟩,hi,hj⟩
  have independent : ∀ q, q=p ∨ q∈U → ∀ i j, (i,j)∈G → L i≠q ∧ J j≠q := by
    rintro q h i j mem
    obtain ⟨orig,diff⟩ := Finset.mem_filter.mp mem
    rcases h with rfl|u
    · exact ⟨fun eq => diff (linj eq), (sep a j).symm⟩
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp u
      exact ⟨sep i z,fun eq => diff (priv z hz i ((rinj eq) ▸ orig))⟩
  have free : ∀ q, q=p ∨ q∈U → ∀ x b, board G (Function.update x q b)=board G x := by
    intro q h x b
    apply Bool.eq_iff_iff.mpr
    rw [board_on,board_on]
    constructor <;> rintro ⟨i,j,mem,hi,hj⟩ <;>
      obtain ⟨li,rj⟩ := independent q h i j mem <;>
      exact ⟨i,j,mem,by simpa only [Function.update_of_ne li] using hi,
        by simpa only [Function.update_of_ne rj] using hj⟩
  have one (q : Fin (n+m)) : board G (single q)=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨i,j,_,hi,hj⟩ := (board_on _ _).mp yes
    have hi' : L i=q := by simpa [single] using hi
    have hj' : J j=q := by simpa [single] using hj
    exact sep i j (hi'.trans hj'.symm)
  have nc : NC (board G) := by
    obtain ⟨e,he⟩ := rem
    refine ⟨fun _ => true,single p,?_⟩
    have t : board G (fun _ => true)=true := by
      exact (board_on _ _).mpr ⟨e.1,e.2,he,rfl,rfl⟩
    rw [t,one p]
    decide
  have xu : U.Nonempty := by obtain ⟨j,hj⟩ := plural;exact ⟨J j,Finset.mem_image_of_mem _ hj⟩
  have uh : Disjoint U H := by
    rw [Finset.disjoint_left]
    intro q h eq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp eq
    exact Finset.disjoint_left.mp separate hj (rinj eq ▸ hk)
  have pu : p∉U := by
    rintro hp
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hp
    exact sep a j eq.symm
  have ph : p∉H := by
    rintro hp
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hp
    exact sep a j eq.symm
  have xh : H.Nonempty := by obtain ⟨j,hj⟩ := other;exact ⟨J j,Finset.mem_image_of_mem _ hj⟩
  have hc : Price (n+m) (decorated (board G) H U p) C.size := by
    rw [spec]
    exact ⟨C,mono,le_rfl,fun x => congrFun rep x⟩
  obtain ⟨s,⟨D,md,sd,dsem⟩,budget⟩ :=
    decorated_cost U H p (board G) xu xh uh pu ph nc free one _ hc
  have eq : U.card=U₀.card := Finset.card_image_of_injective _ rinj
  exact ⟨D,md,funext dsem,by omega⟩
theorem divided_col_star {n m} (E : Finset (Fin n × Fin m)) (a : Fin m)
    (U₀ H₀ : Finset (Fin n)) (adj : ∀ j, j∈U₀∪H₀ ↔ (j,a)∈E)
    (plural : U₀.Nonempty) (other : H₀.Nonempty) (separate : Disjoint U₀ H₀)
    (priv : ∀ j∈U₀, ∀ i, (j,i)∈E → i=a)
    (rem : (E.filter (fun e => e.2≠a)).Nonempty)
    (C : Circuit) (mono : Monotone2 C) (rep : circuitFun (n+m) C = board E) :
    ∃ D : Circuit, Monotone2 D ∧ circuitFun (n+m) D = board (E.filter (fun e => e.2≠a)) ∧
      D.size+U₀.card+2 ≤ C.size := by
  classical
  let G := E.filter (fun e => e.2≠a)
  let U := U₀.image (L (m:=m))
  let H := H₀.image (L (m:=m))
  let p := J (n:=n) a
  have special : ∀ j, L (m:=m) j ∈ U∪H ↔ j∈U₀∪H₀ := by
    intro j
    simp only [U,H,Finset.mem_union,Finset.mem_image]
    constructor
    · rintro (⟨k,hk,eq⟩|⟨k,hk,eq⟩)
      · exact Or.inl (linj eq ▸ hk)
      · exact Or.inr (linj eq ▸ hk)
    · rintro (hj|hj)
      · exact Or.inl ⟨j,hj,rfl⟩
      · exact Or.inr ⟨j,hj,rfl⟩
  have spec : decorated (board G) H U p = board E := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [decorated,decide_eq_true_eq,board_on_rev,board_on_rev]
    constructor
    · rintro (⟨i,j,mem,hi,hj⟩ | ⟨hp,q,hq,hval⟩)
      · exact ⟨i,j,(Finset.mem_filter.mp mem).1,hi,hj⟩
      · obtain ⟨j,eq⟩ : ∃ j, L (m:=m) j=q := by
          rcases Finset.mem_union.mp hq with h|h
          · obtain ⟨j,_,ej⟩ := Finset.mem_image.mp h
            exact ⟨j,ej⟩
          · obtain ⟨j,_,ej⟩ := Finset.mem_image.mp h
            exact ⟨j,ej⟩
        subst q
        exact ⟨a,j,(adj j).mp ((special j).mp hq),hp,hval⟩
    · rintro ⟨i,j,mem,hi,hj⟩
      by_cases h : i=a
      · subst i
        exact Or.inr ⟨hi,L j,(special j).mpr ((adj j).mpr mem),hj⟩
      · exact Or.inl ⟨i,j,Finset.mem_filter.mpr ⟨mem,h⟩,hi,hj⟩
  have independent : ∀ q, q=p ∨ q∈U → ∀ i j, (j,i)∈G → J i≠q ∧ L j≠q := by
    rintro q h i j mem
    obtain ⟨orig,diff⟩ := Finset.mem_filter.mp mem
    rcases h with rfl|u
    · exact ⟨fun eq => diff (rinj eq), (sep_rev a j).symm⟩
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp u
      exact ⟨sep_rev i z,fun eq => diff (priv z hz i ((linj eq) ▸ orig))⟩
  have free : ∀ q, q=p ∨ q∈U → ∀ x b, board G (Function.update x q b)=board G x := by
    intro q h x b
    apply Bool.eq_iff_iff.mpr
    rw [board_on_rev,board_on_rev]
    constructor <;> rintro ⟨i,j,mem,hi,hj⟩ <;>
      obtain ⟨li,rj⟩ := independent q h i j mem <;>
      exact ⟨i,j,mem,by simpa only [Function.update_of_ne li] using hi,
        by simpa only [Function.update_of_ne rj] using hj⟩
  have one (q : Fin (n+m)) : board G (single q)=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨i,j,_,hi,hj⟩ := (board_on_rev _ _).mp yes
    have hi' : J i=q := by simpa [single] using hi
    have hj' : L j=q := by simpa [single] using hj
    exact sep_rev i j (hi'.trans hj'.symm)
  have nc : NC (board G) := by
    obtain ⟨e,he⟩ := rem
    refine ⟨fun _ => true,single p,?_⟩
    have t : board G (fun _ => true)=true := by
      exact (board_on_rev _ _).mpr ⟨e.2,e.1,he,rfl,rfl⟩
    rw [t,one p]
    decide
  have xu : U.Nonempty := by obtain ⟨j,hj⟩ := plural;exact ⟨L j,Finset.mem_image_of_mem _ hj⟩
  have uh : Disjoint U H := by
    rw [Finset.disjoint_left]
    intro q h eq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp eq
    exact Finset.disjoint_left.mp separate hj (linj eq ▸ hk)
  have pu : p∉U := by
    rintro hp
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hp
    exact sep_rev a j eq.symm
  have ph : p∉H := by
    rintro hp
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hp
    exact sep_rev a j eq.symm
  have xh : H.Nonempty := by obtain ⟨j,hj⟩ := other;exact ⟨L j,Finset.mem_image_of_mem _ hj⟩
  have hc : Price (n+m) (decorated (board G) H U p) C.size := by
    rw [spec]
    exact ⟨C,mono,le_rfl,fun x => congrFun rep x⟩
  obtain ⟨s,⟨D,md,sd,dsem⟩,budget⟩ :=
    decorated_cost U H p (board G) xu xh uh pu ph nc free one _ hc
  have eq : U.card=U₀.card := Finset.card_image_of_injective _ linj
  exact ⟨D,md,funext dsem,by omega⟩

private theorem cut_price {n m} (E : Finset (Fin n × Fin m)) (p : Fin (n+m)) (C D : Circuit) (k : ℕ)
    (md : Monotone2 D) (ev : circuitFun (n+m) D=board (E.filter (fun e => ¬incident p e)))
    (forest : EverySubboardHasLeaf (E.filter (fun e => ¬incident p e)))
    (budget : D.size+(E.filter (incident p)).card+2≤C.size+k) :
    ∃ (P : Finset (Fin n)) (Q : Finset (Fin m)), (∀ e∈E,e.1∈P ∨ e.2∈Q) ∧ E.card+P.card+Q.card≤C.size+k := by
  classical
  let R := E.filter (fun e => ¬incident p e)
  obtain ⟨P,Q,cv,b⟩ := forest_price R forest D md ev
  obtain ⟨A,B,cov,price⟩ := lift_cover E p P Q cv
  have split : (E.filter (incident p)).card+R.card=E.card := by
    have d : Disjoint (E.filter (incident p)) R := by
      rw [Finset.disjoint_left];intro e he hr;exact (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp he).2
    have eq : E.filter (incident p)∪R=E := by ext e;simp only [R,Finset.mem_union,Finset.mem_filter];tauto
    rw [←Finset.card_union_of_disjoint d,eq]
  exact ⟨A,B,cov,by omega⟩


theorem row_forest_gap {n m} (E : Finset (Fin n × Fin m)) (a : Fin n) (U H : Finset (Fin m))
    (adj : ∀ j, j∈U∪H ↔ (a,j)∈E) (hu : U.Nonempty) (hh : H.Nonempty)
    (sep : Disjoint U H) (pr : ∀ j∈U, ∀ i, (i,j)∈E → i=a)
    (rem : (E.filter (fun e => e.1≠a)).Nonempty)
    (forest : EverySubboardHasLeaf (E.filter (fun e => e.1≠a)))
    (C : Circuit) (md : Monotone2 C) (ev : circuitFun (n+m) C = board E) :
    ∃ (P : Finset (Fin n)) (Q : Finset (Fin m)), (∀ e∈E,e.1∈P ∨ e.2∈Q) ∧ E.card+P.card+Q.card≤C.size+H.card := by
  classical
  obtain ⟨D,dm,ds,price⟩ := divided_star E a U H adj hu hh sep pr rem C md ev
  have away : E.filter (fun e => ¬incident (L a) e) = E.filter (fun e => e.1≠a) := by
    ext e;simp only [Finset.mem_filter,inc_row]
  have groups : E.filter (incident (L a)) = (U∪H).image (fun j => (a,j)) := by
    ext ⟨i,j⟩
    simp only [Finset.mem_filter,inc_row,Finset.mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨h,rfl⟩;exact ⟨j,(adj j).mpr h,rfl,rfl⟩
    · rintro ⟨k,h,rfl,rfl⟩;exact ⟨(adj k).mp h,rfl⟩
  have dg : (E.filter (incident (L a))).card=U.card+H.card := by
    rw [groups,Finset.card_image_of_injective _ (fun j k h => congrArg Prod.snd h),Finset.card_union_of_disjoint sep]
  exact cut_price E (L a) C D H.card dm (away.symm ▸ ds) (away.symm ▸ forest) (by omega)

theorem col_forest_gap {n m} (E : Finset (Fin n × Fin m)) (a : Fin m) (U H : Finset (Fin n))
    (adj : ∀ j, j∈U∪H ↔ (j,a)∈E) (hu : U.Nonempty) (hh : H.Nonempty)
    (sep : Disjoint U H) (pr : ∀ j∈U, ∀ i, (j,i)∈E → i=a)
    (rem : (E.filter (fun e => e.2≠a)).Nonempty)
    (forest : EverySubboardHasLeaf (E.filter (fun e => e.2≠a)))
    (C : Circuit) (md : Monotone2 C) (ev : circuitFun (n+m) C = board E) :
    ∃ (P : Finset (Fin n)) (Q : Finset (Fin m)), (∀ e∈E,e.1∈P ∨ e.2∈Q) ∧ E.card+P.card+Q.card≤C.size+H.card := by
  classical
  obtain ⟨D,dm,ds,price⟩ := divided_col_star E a U H adj hu hh sep pr rem C md ev
  have away : E.filter (fun e => ¬incident (J a) e) = E.filter (fun e => e.2≠a) := by
    ext e;simp only [Finset.mem_filter,inc_col]
  have groups : E.filter (incident (J a)) = (U∪H).image (fun j => (j,a)) := by
    ext ⟨j,i⟩
    simp only [Finset.mem_filter,inc_col,Finset.mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨h,rfl⟩;exact ⟨j,(adj j).mpr h,rfl,rfl⟩
    · rintro ⟨k,h,rfl,rfl⟩;exact ⟨(adj k).mp h,rfl⟩
  have dg : (E.filter (incident (J a))).card=U.card+H.card := by
    rw [groups,Finset.card_image_of_injective _ (fun j k h => congrArg Prod.fst h),Finset.card_union_of_disjoint sep]
  exact cut_price E (J a) C D H.card dm (away.symm ▸ ds) (away.symm ▸ forest) (by omega)

end PEqualNP.Outside.L_meta_17681.Rake
