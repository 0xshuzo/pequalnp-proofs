import PEqualNP.Outside.L_meta_9752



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
private def j0 : V → V := ![0,0,0,3,6,5,4,8,0,0,0,0,0,13,14,16,15,19,18,17,0,0,0,0]
private def j1 : V → V := ![0,0,0,18,15,14,17,19,16,0,0,13,0,3,0,4,6,0,8,5,0,0,0,0]
private def j2 : V → V := ![0,0,18,13,15,14,16,19,17,0,0,0,0,3,5,4,6,8,0,0,0,0,0,0]
private def j3 : V → V := ![0,0,0,16,14,13,0,18,0,0,0,15,0,5,6,3,0,10,8,4,2,0,0,0]
private def j4 : V → V := ![0,0,0,3,2,6,5,7,8,0,0,12,11,14,13,0,16,0,18,0,0,0,22,0]
private def j5 : V → V := ![0,0,0,19,13,17,0,0,16,15,0,0,0,9,11,2,6,0,8,5,7,0,0,0]
private def j6 : V → V := ![0,0,2,0,0,5,6,7,8,9,0,11,0,13,0,15,16,17,0,19,0,0,0,0]
private def j7 : V → V := ![0,0,5,3,12,2,6,8,7,0,0,11,0,13,14,0,0,16,18,22,0,0,0,0]
private def j8 : V → V := ![4,0,0,5,6,0,8,3,0,7,0,9,0,20,0,14,0,18,13,17,0,19,0,0]
private def j9 : V → V := ![0,1,3,2,9,5,6,0,0,4,0,0,0,13,17,0,16,14,0,19,15,0,0,0]
private def j10 : V → V := ![0,0,0,15,13,17,16,0,0,19,0,0,0,7,5,2,6,8,0,11,9,0,0,0]
private def j11 : V → V := ![0,0,0,14,18,0,13,16,0,0,0,22,0,12,3,8,2,5,6,7,0,11,0,0]
private def j12 : V → V := ![0,0,0,0,8,3,5,7,11,4,0,0,6,0,16,18,13,15,0,19,0,0,17,0]
private def j13 : V → V := ![0,0,0,3,4,5,6,7,8,0,0,11,0,13,0,15,16,17,18,19,0,0,0,0]
private def j14 : V → V := ![0,0,0,3,5,7,0,4,6,0,0,0,0,18,13,15,17,0,14,16,22,0,19,0]
private def j15 : V → V := ![0,0,2,3,4,5,6,7,8,0,0,0,0,13,14,15,16,17,0,0,0,0,22,0]
private def j16 : V → V := ![0,0,0,5,3,4,0,6,0,0,0,7,0,15,13,14,19,0,16,18,0,22,17,0]
private def j17 : V → V := ![0,0,0,0,3,0,5,7,6,4,0,0,0,0,13,18,16,15,17,14,19,0,0,0]
private def j18 : V → V := ![0,0,0,0,5,0,3,4,8,6,0,0,0,0,13,15,18,14,19,16,17,0,0,0]
private def j19 : V → V := ![0,0,15,19,0,0,20,16,18,13,0,14,17,4,9,0,0,5,8,3,2,0,0,0]
private def j20 : V → V := ![0,0,0,0,9,6,5,0,8,4,3,0,0,21,20,17,0,15,18,19,14,13,0,0]
private def j21 : V → V := ![0,0,0,3,4,5,6,0,8,9,0,0,0,13,14,15,0,17,18,19,20,21,0,0]
private def j22 : V → V := ![0,0,8,9,5,4,0,0,0,3,6,0,0,19,20,15,0,18,17,13,14,21,0,0]
private def j23 : V → V := ![14,0,16,0,0,18,15,13,17,20,0,19,0,8,0,3,0,5,2,9,0,4,0,0]
private def j24 : V → V := ![0,0,0,12,3,7,6,8,2,5,0,11,4,22,14,18,0,16,0,13,0,0,0,0]
private def j25 : V → V := ![0,0,0,0,3,11,7,5,0,4,0,6,0,21,18,13,0,15,20,14,19,17,0,0]
private def j26 : V → V := ![0,0,4,3,2,0,11,8,7,0,0,6,5,14,13,0,0,19,18,17,20,0,0,0]
private def j27 : V → V := ![0,0,9,11,5,8,2,6,0,7,0,0,3,19,13,16,0,17,0,15,0,0,0,0]
private def j28 : V → V := ![0,1,4,9,2,0,6,0,5,3,0,0,0,19,17,0,16,14,20,13,18,0,0,0]
private def j29 : V → V := ![0,0,0,7,0,4,6,0,3,11,0,0,9,15,17,0,0,21,18,13,19,16,0,0]
private def j30 : V → V := ![0,0,0,9,4,7,0,5,12,0,0,6,8,17,19,15,22,13,0,14,0,0,16,0]
private def j31 : V → V := ![0,0,0,3,4,5,6,0,8,0,0,0,0,13,14,15,16,17,18,19,0,0,0,0]
private def j32 : V → V := ![0,0,0,4,3,8,6,7,5,2,0,11,0,19,0,18,16,17,15,13,0,0,0,0]
private def j33 : V → V := ![0,0,0,0,3,8,5,7,0,4,0,0,0,0,13,18,16,15,17,14,19,20,22,0]
private def j34 : V → V := ![0,0,0,8,9,12,4,5,6,7,0,0,0,0,19,0,14,15,16,17,22,0,13,0]
private def j35 : V → V := ![0,0,0,3,4,0,6,7,0,9,0,11,0,13,0,15,16,17,18,19,0,21,0,0]
private def j36 : V → V := ![0,0,0,4,9,5,0,0,6,2,3,0,0,15,19,20,16,0,14,17,13,18,0,0]
private def j37 : V → V := ![0,0,0,13,19,17,0,0,16,0,15,0,0,2,11,9,6,0,5,8,7,0,0,0]
private def j38 : V → V := ![0,0,0,4,5,3,7,11,0,0,0,0,0,14,15,13,18,22,19,16,0,17,21,0]
private def j39 : V → V := ![0,0,0,3,4,0,6,11,0,0,0,7,0,18,14,19,16,21,13,15,0,17,0,0]
private def j40 : V → V := ![0,0,0,5,4,0,7,11,3,0,0,0,0,16,15,19,18,22,13,14,0,17,21,0]
private def j41 : V → V := ![0,0,2,0,4,0,6,7,8,9,0,0,0,13,14,15,16,17,18,19,20,0,0,0]
private def j42 : V → V := ![0,18,0,21,13,0,19,15,0,0,0,17,0,6,11,5,8,4,0,2,0,9,7,0]
private def j43 : V → V := ![0,0,0,3,2,8,5,12,6,9,0,7,11,18,13,0,0,20,14,17,19,0,0,0]
private def j44 : V → V := ![0,0,2,3,4,5,6,7,8,9,0,11,12,13,14,15,0,17,0,19,0,0,0,0]
private def j45 : V → V := ![0,0,0,0,2,11,8,5,9,6,0,7,0,0,0,13,19,16,0,17,0,0,15,0]
private def j46 : V → V := ![6,0,2,0,0,8,3,5,7,11,0,12,0,0,0,16,18,13,0,22,0,14,0,0]
private def j47 : V → V := ![0,0,8,3,6,10,4,0,0,9,5,0,0,18,14,21,0,19,13,17,20,15,0,0]
private def j48 : V → V := ![8,0,0,6,3,10,4,0,0,5,9,0,0,21,14,18,0,15,17,13,20,19,0,0]
private def j49 : V → V := ![2,0,8,0,5,3,9,0,0,4,6,0,0,18,20,13,0,19,21,15,14,17,0,0]
private def j50 : V → V := ![8,0,2,5,0,3,9,0,0,6,4,0,0,13,20,18,0,17,15,21,14,19,0,0]
private def j51 : V → V := ![0,0,2,9,10,0,5,0,0,3,4,0,0,17,20,21,0,13,19,18,14,15,0,0]
private def j52 : V → V := ![0,0,2,3,4,5,0,0,0,9,10,0,0,13,14,15,0,17,18,19,20,21,0,0]
private def j53 : V → V := ![2,0,8,4,6,9,3,0,0,0,5,0,0,19,14,17,0,18,15,21,20,13,0,0]
private def j54 : V → V := ![8,0,2,6,4,9,3,0,0,5,0,0,0,17,14,19,0,13,21,15,20,18,0,0]
private def j55 : V → V := ![15,0,21,18,13,20,14,0,0,17,19,0,0,0,3,5,0,6,8,2,9,4,0,0]
private def j56 : V → V := ![19,0,18,21,17,20,14,0,0,13,15,0,0,10,0,9,0,3,0,2,5,4,0,0]
private def j57 : V → V := ![21,0,15,13,18,20,14,0,0,19,17,0,0,5,3,0,0,4,2,8,9,6,0,0]
private def j58 : V → V := ![15,0,21,17,19,14,20,0,0,18,13,0,0,6,9,4,0,0,2,8,3,5,0,0]
private def j59 : V → V := ![17,0,13,15,19,20,14,0,0,18,21,0,0,5,4,9,0,3,0,8,10,6,0,0]
private def j60 : V → V := ![17,0,13,18,21,14,20,0,0,15,19,0,0,3,10,6,0,5,8,0,4,9,0,0]
private def j61 : V → V := ![19,0,18,13,15,14,20,0,0,21,17,0,0,3,5,4,0,10,2,0,0,9,0,0]
private def j62 : V → V := ![21,0,15,19,17,14,20,0,0,13,18,0,0,4,9,6,0,5,8,2,3,0,0,0]
private def j63 : V → V := ![0,0,0,3,2,8,5,12,6,0,4,7,11,18,13,0,0,20,14,17,19,0,0,0]
private def j64 : V → V := ![0,0,0,5,3,7,0,0,6,0,0,4,0,15,13,18,17,0,16,14,22,0,19,0]
private def j65 : V → V := ![0,0,0,0,4,7,11,5,12,3,0,6,8,17,19,15,22,13,0,14,0,0,16,0]
private def j66 : V → V := ![0,0,0,0,5,3,9,11,0,4,6,7,0,18,20,13,0,19,21,15,14,17,0,0]
private def j67 : V → V := ![0,0,0,3,0,11,7,6,0,9,4,5,0,13,18,21,0,17,14,20,19,15,0,0]
private def j68 : V → V := ![0,0,0,3,6,0,4,11,0,9,5,7,0,18,14,21,0,19,13,17,20,15,0,0]
private def j69 : V → V := ![0,0,0,3,7,4,0,5,0,9,11,6,0,14,18,15,0,20,13,17,19,21,0,0]
private def j70 : V → V := ![0,0,0,5,3,7,11,0,0,6,9,4,0,15,13,18,0,21,20,14,17,19,0,0]
private def j71 : V → V := ![0,0,0,4,6,9,3,7,0,0,5,11,0,19,14,17,0,18,15,21,20,13,0,0]
private def j72 : V → V := ![0,0,0,3,4,5,6,7,0,9,0,11,0,13,14,15,0,17,18,19,20,21,0,0]
private def j73 : V → V := ![0,0,0,3,5,7,11,4,0,9,6,0,0,18,13,15,0,19,14,20,17,21,0,0]
private def j74 : V → V := ![0,0,0,18,13,20,14,15,0,19,17,21,0,0,3,5,0,4,7,11,9,6,0,0]
private def j75 : V → V := ![0,0,0,18,20,15,21,13,0,19,14,17,0,7,0,5,0,11,3,9,4,6,0,0]
private def j76 : V → V := ![0,0,0,13,18,20,14,21,0,17,19,15,0,5,3,0,0,6,11,7,9,4,0,0]
private def j77 : V → V := ![0,0,0,15,17,19,18,20,0,21,13,14,0,4,7,9,0,0,5,6,11,3,0,0]
private def j78 : V → V := ![0,0,0,18,15,13,17,20,0,19,21,14,0,3,7,5,0,9,0,4,11,6,0,0]
private def j79 : V → V := ![0,0,0,14,18,17,13,15,0,20,19,21,0,6,3,7,0,5,4,0,9,11,0,0]
private def j80 : V → V := ![0,0,0,14,15,18,19,17,0,20,21,13,0,3,4,7,0,9,6,5,0,11,0,0]
private def j81 : V → V := ![0,0,0,13,14,19,18,15,0,17,20,21,0,11,3,4,0,7,5,6,9,0,0,0]
private def j82 : V → V := ![0,0,0,3,7,12,8,11,2,9,5,6,0,14,18,0,0,19,13,17,20,0,0,0]
private def j83 : V → V := ![0,0,2,0,12,7,5,11,4,3,8,6,0,17,20,0,0,13,19,14,18,0,0,0]
private def j84 : V → V := ![0,0,4,7,0,0,8,9,2,11,6,5,0,15,18,0,0,19,17,13,21,0,0,0]
private def j85 : V → V := ![0,0,0,11,2,0,5,4,9,7,8,6,0,21,13,0,0,15,19,17,18,0,0,0]
private def j86 : V → V := ![0,0,0,7,8,5,0,6,9,11,2,4,0,15,18,0,0,21,17,19,13,0,0,0]
private def j87 : V → V := ![0,0,5,3,6,11,12,0,7,9,8,2,0,13,14,0,0,20,18,17,19,0,0,0]
private def j88 : V → V := ![0,0,2,3,8,5,7,6,0,9,12,11,0,13,18,0,0,17,14,19,20,0,0,0]
private def j89 : V → V := ![0,0,2,3,8,5,7,6,4,0,12,11,0,13,18,0,0,17,14,19,20,0,0,0]
private def j90 : V → V := ![0,0,4,11,6,8,0,5,2,7,0,9,0,19,21,0,0,15,13,17,18,0,0,0]
private def j91 : V → V := ![0,0,5,9,8,12,11,2,7,3,6,0,0,20,19,0,0,13,17,18,14,0,0,0]
private def j92 : V → V := ![0,0,0,2,3,8,5,7,6,4,9,12,0,0,13,0,0,15,17,14,19,0,0,0]
private def j93 : V → V := ![0,0,9,2,12,7,8,11,3,4,5,6,0,17,0,0,0,19,13,14,15,0,0,0]
private def j94 : V → V := ![0,0,0,4,9,5,8,12,6,2,3,7,0,15,19,0,0,0,14,17,13,0,0,0]
private def j95 : V → V := ![0,0,7,2,3,9,5,0,12,4,8,6,0,17,13,0,0,15,0,14,19,0,0,0]
private def j96 : V → V := ![0,0,6,4,8,3,9,7,0,2,5,12,0,14,19,0,0,17,15,0,13,0,0,0]
private def j97 : V → V := ![0,0,6,4,5,12,7,9,11,2,8,3,0,14,15,0,0,17,19,13,0,0,0,0]
private def j98 : V → V := ![0,0,0,0,4,5,6,7,0,9,0,0,0,13,14,15,16,17,18,19,20,21,22,0]
private def j99 : V → V := ![0,0,0,15,16,0,13,17,18,0,0,19,0,4,5,6,3,2,7,8,0,11,9,0]
private def j100 : V → V := ![0,0,0,3,4,5,6,7,8,9,0,0,0,13,14,0,16,17,18,19,20,0,22,0]
private def j101 : V → V := ![0,1,0,3,4,0,6,7,0,9,0,11,0,13,0,15,16,17,18,19,0,21,0,0]
private def j102 : V → V := ![0,1,0,9,4,5,8,0,6,3,2,0,0,20,19,0,16,18,17,14,13,0,0,0]
private def j103 : V → V := ![0,2,0,12,7,5,11,0,3,8,6,0,0,0,22,0,13,0,14,18,16,0,0,0]
private def j104 : V → V := ![3,0,4,9,10,8,5,0,0,0,0,0,0,19,20,18,16,15,17,21,0,13,0,14]
private def j105 : V → V := ![0,0,0,3,4,5,6,7,0,0,0,0,0,13,14,15,16,17,18,19,20,21,22,0]
private def j106 : V → V := ![0,0,0,7,3,4,0,6,0,11,9,0,0,15,18,14,0,21,17,13,19,20,16,0]
private def j107 : V → V := ![0,0,2,3,4,0,6,7,8,0,0,0,0,13,14,15,16,17,18,19,0,21,22,0]
private def j108 : V → V := ![0,0,2,3,0,5,6,0,8,9,0,0,12,13,14,15,0,17,18,19,20,21,0,0]
private def j109 : V → V := ![0,0,4,3,0,6,8,0,5,9,0,0,7,14,18,0,0,19,13,20,17,0,0,0]
private def j110 : V → V := ![0,0,0,0,3,8,5,7,6,4,0,12,0,0,13,18,16,15,17,14,19,0,22,0]
private def j111 : V → V := ![0,0,0,0,3,0,5,7,6,4,0,0,0,0,13,18,16,15,17,14,19,0,22,0]
private def j112 : V → V := ![0,0,0,9,4,0,8,7,6,0,2,0,0,20,19,15,16,18,17,14,13,0,22,0]
private def j113 : V → V := ![0,0,0,0,3,0,5,7,0,4,9,0,0,0,13,18,16,15,17,14,19,20,22,0]
private def j114 : V → V := ![0,0,2,3,4,5,0,0,8,9,0,0,0,13,14,15,16,17,18,19,20,0,0,0]
private def j115 : V → V := ![0,1,0,4,3,0,6,11,0,0,0,7,0,15,14,13,16,21,19,18,0,17,22,0]
private def j116 : V → V := ![0,1,0,0,3,0,5,4,0,7,9,0,0,0,13,14,16,15,19,18,17,20,0,0]
private def j117 : V → V := ![0,0,0,2,9,0,7,5,11,0,0,8,6,0,17,0,0,15,13,19,0,0,16,0]
private def j118 : V → V := ![0,0,0,3,4,7,12,5,11,9,2,8,6,18,14,0,0,20,13,19,17,0,0,0]
private def j119 : V → V := ![2,4,8,0,0,5,0,3,0,10,0,6,0,16,0,13,15,18,0,0,0,0,14,0]
private def j120 : V → V := ![0,0,10,0,4,5,8,0,6,3,2,0,0,0,0,15,16,18,0,14,13,0,0,0]
private def j121 : V → V := ![0,0,0,0,16,0,13,14,0,18,22,0,0,0,5,6,2,3,12,8,7,11,0,0]
private def j122 : V → V := ![0,0,2,3,4,5,6,0,0,9,10,0,0,13,14,15,0,17,18,19,20,21,0,0]
private def j123 : V → V := ![0,0,0,0,3,8,5,7,6,4,0,0,11,0,13,18,16,15,17,14,19,20,22,0]
private def j124 : V → V := ![3,0,0,0,2,5,8,11,6,9,0,7,0,15,0,13,16,19,21,17,0,18,0,0]
private def j125 : V → V := ![9,0,0,0,2,6,8,7,5,3,0,11,0,0,0,17,16,0,15,13,0,19,0,0]
private def j126 : V → V := ![0,0,0,0,9,6,5,7,0,4,3,0,0,21,20,17,16,15,18,19,14,13,22,0]
private def j127 : V → V := ![0,0,0,4,3,0,6,11,8,0,0,7,0,15,14,13,16,21,19,18,0,17,22,0]
private def j128 : V → V := ![2,0,8,4,5,11,7,3,0,10,6,9,0,19,0,13,0,18,14,20,0,17,0,0]
private def j129 : V → V := ![0,0,0,9,4,5,8,7,6,3,2,0,0,20,19,0,16,18,17,14,13,0,22,0]
private def j130 : V → V := ![0,1,9,2,0,6,0,11,0,4,3,7,0,17,0,21,16,19,13,15,0,18,0,0]
private def j131 : V → V := ![3,0,4,0,0,5,8,0,6,9,0,0,0,15,0,13,16,19,21,17,20,18,0,14]
private def j132 : V → V := ![15,0,16,0,0,17,0,0,13,19,0,0,0,6,0,7,2,8,3,11,9,0,0,5]
private def j133 : V → V := ![0,0,3,4,0,6,5,0,0,2,0,0,0,14,15,21,16,13,19,23,17,20,0,18]
private def j134 : V → V := ![8,0,0,0,3,0,5,7,0,4,0,6,2,0,13,0,0,15,22,14,0,16,17,0]
private def j135 : V → V := ![0,0,0,3,4,5,6,7,0,9,0,0,0,13,14,15,16,17,18,19,20,21,22,0]
private def j136 : V → V := ![0,0,0,3,4,5,6,7,0,0,10,0,0,13,14,15,16,17,18,19,20,21,22,0]
private def j137 : V → V := ![0,0,0,3,4,5,0,7,0,9,10,0,0,13,14,15,16,17,18,19,20,21,22,0]
private def j138 : V → V := ![0,1,2,3,4,0,6,7,8,0,0,0,0,13,14,15,16,17,18,19,0,21,22,0]
private def j139 : V → V := ![0,0,0,13,17,16,0,14,0,19,18,20,0,5,2,6,1,4,3,9,8,10,0,0]
private def j140 : V → V := ![0,0,2,0,4,7,11,5,12,3,10,6,8,17,19,0,0,13,20,14,18,0,0,0]
private def j141 : V → V := ![0,0,2,3,0,11,7,6,12,9,4,5,8,13,18,0,0,17,14,20,19,0,0,0]
private def j142 : V → V := ![0,0,7,3,4,0,6,2,11,9,5,8,12,18,14,0,0,17,13,19,20,0,0,0]
private def j143 : V → V := ![0,0,12,3,7,4,0,5,2,9,11,6,8,14,18,0,0,20,13,17,19,0,0,0]
private def j144 : V → V := ![0,0,12,3,2,4,5,0,7,9,8,6,11,14,13,0,0,20,18,17,19,0,0,0]
private def j145 : V → V := ![0,0,2,3,12,11,6,7,0,9,8,5,4,13,14,0,0,17,18,20,19,0,0,0]
private def j146 : V → V := ![0,0,2,3,4,5,6,7,8,0,10,11,12,13,14,0,0,17,18,19,20,0,0,0]
private def j147 : V → V := ![0,0,2,3,4,5,6,7,8,9,0,11,12,13,14,0,0,17,18,19,20,0,0,0]
private def j148 : V → V := ![0,0,7,3,12,8,6,2,5,9,11,0,4,18,14,0,0,17,13,20,19,0,0,0]
private def j149 : V → V := ![0,0,4,3,7,12,8,11,2,9,5,6,0,14,18,0,0,19,13,17,20,0,0,0]
private def j150 : V → V := ![0,0,0,2,3,8,5,7,6,4,9,12,11,0,13,0,0,15,17,14,19,0,0,0]
private def j151 : V → V := ![0,0,3,2,0,11,12,6,7,4,9,5,8,13,0,0,0,14,17,15,19,0,0,0]
private def j152 : V → V := ![0,0,0,4,3,7,12,8,11,2,9,5,6,15,14,0,0,0,19,13,17,0,0,0]
private def j153 : V → V := ![0,0,3,2,7,11,6,12,0,4,8,5,9,13,17,0,0,14,0,15,19,0,0,0]
private def j154 : V → V := ![0,0,3,4,0,6,5,11,8,2,9,12,7,14,15,0,0,13,19,0,17,0,0,0]
private def j155 : V → V := ![0,0,3,4,7,12,5,11,9,2,8,6,0,14,15,0,0,13,19,17,0,0,0,0]
private def j156 : V → V := ![0,0,0,9,4,5,8,7,6,0,0,0,11,20,19,15,16,18,17,14,13,0,22,0]
private def j157 : V → V := ![0,0,8,9,0,4,5,6,7,0,0,11,0,19,20,14,15,16,17,22,0,13,0,18]
private def j158 : V → V := ![10,0,0,4,3,8,6,7,0,0,0,0,0,19,14,18,16,17,15,13,0,21,22,20]
private def j159 : V → V := ![2,6,0,0,0,5,0,3,8,0,10,4,0,15,0,13,16,0,18,0,0,0,14,0]
private def j160 : V → V := ![9,0,0,0,4,0,5,0,6,3,0,0,0,0,15,19,16,13,21,14,18,20,0,17]
private def j161 : V → V := ![0,0,0,0,3,0,8,5,4,6,0,0,0,0,18,13,19,16,15,14,17,0,20,0]
private def j162 : V → V := ![0,0,2,0,4,7,11,5,12,3,0,6,8,17,19,0,22,13,20,14,18,0,16,0]
private def j163 : V → V := ![0,0,16,0,22,14,13,20,18,15,0,17,19,0,0,0,3,5,0,7,4,0,9,0]
private def j164 : V → V := ![0,0,2,0,4,8,5,11,6,3,0,12,7,0,0,0,16,13,0,14,18,0,22,0]
private def j165 : V → V := ![0,1,2,9,0,7,11,5,12,3,0,6,8,17,0,15,22,13,0,14,0,0,16,0]
private def j166 : V → V := ![20,19,18,0,0,13,0,15,21,17,0,14,0,3,0,5,11,7,0,6,0,0,4,0]
private def j167 : V → V := ![0,2,0,4,8,6,9,5,7,0,0,3,11,14,19,16,17,20,15,18,0,0,13,0]
private def j168 : V → V := ![0,0,9,2,0,6,8,11,5,4,3,7,0,17,0,21,16,19,13,15,0,18,0,0]
private def j169 : V → V := ![2,0,0,10,9,6,5,0,8,4,3,0,0,0,20,17,16,15,18,19,14,13,0,0]
private def j170 : V → V := ![2,0,0,0,9,0,5,0,4,8,3,0,0,0,20,17,15,16,14,19,18,13,0,0]
private def j171 : V → V := ![0,0,0,11,4,7,8,5,3,6,2,12,0,22,19,0,18,16,13,14,17,0,20,0]
private def j172 : V → V := ![0,0,0,2,6,8,7,5,3,4,11,12,0,0,17,0,18,0,13,14,19,0,20,0]
private def j173 : V → V := ![0,0,2,3,4,5,6,7,8,9,10,0,0,13,14,0,16,17,18,19,20,0,22,0]
private def j174 : V → V := ![3,0,0,9,2,5,6,0,8,0,0,0,0,20,17,13,16,21,19,23,15,14,0,18]
private def j175 : V → V := ![0,0,3,2,9,5,6,0,0,4,0,0,0,13,17,20,16,14,23,19,15,21,0,18]
private def j176 : V → V := ![0,0,17,14,15,21,19,0,13,20,18,0,0,6,4,0,0,9,3,5,10,8,0,2]
private def j177 : V → V := ![17,0,0,15,14,21,19,0,13,18,20,0,0,0,4,6,0,8,5,3,10,9,0,2]
private def j178 : V → V := ![14,0,15,0,17,21,13,0,19,20,18,0,0,0,2,6,0,5,8,9,10,3,0,4]
private def j179 : V → V := ![18,0,14,15,0,19,21,0,13,17,20,0,0,4,0,8,0,6,5,2,9,10,0,3]
private def j180 : V → V := ![13,0,15,21,17,0,14,0,20,19,18,0,0,0,6,2,0,4,10,9,8,3,0,5]
private def j181 : V → V := ![17,0,19,15,21,14,0,0,20,18,13,0,0,4,0,6,0,8,5,10,3,2,0,9]
private def j182 : V → V := ![18,0,19,15,13,14,20,0,0,17,21,0,0,4,5,3,0,9,0,2,6,10,0,8]
private def j183 : V → V := ![20,0,15,14,17,19,21,0,13,0,18,0,0,4,6,9,0,0,3,2,8,10,0,5]
private def j184 : V → V := ![17,0,14,15,20,19,13,0,21,18,0,0,0,4,5,9,0,3,0,10,8,2,0,6]
private def j185 : V → V := ![10,0,0,2,3,8,5,0,6,4,9,0,0,0,13,18,0,15,17,14,19,20,0,21]
private def j186 : V → V := ![3,0,4,0,2,5,8,0,6,9,10,0,0,15,0,13,0,19,21,17,20,18,0,14]
private def j187 : V → V := ![0,0,10,3,2,8,5,0,6,9,4,0,0,18,13,0,0,20,14,17,19,15,0,21]
private def j188 : V → V := ![6,0,0,5,3,4,2,0,10,8,9,0,0,15,13,14,0,0,20,18,19,17,0,21]
private def j189 : V → V := ![3,0,5,0,6,4,10,0,2,9,8,0,0,15,21,14,0,20,0,17,19,18,0,13]
private def j190 : V → V := ![6,0,9,5,0,10,4,0,2,8,3,0,0,20,15,21,0,19,13,0,18,14,0,17]
private def j191 : V → V := ![10,0,5,4,6,0,3,0,9,2,8,0,0,15,14,21,0,13,19,17,0,18,0,20]
private def j192 : V → V := ![0,0,6,3,5,4,2,0,10,9,8,0,0,14,13,15,0,17,18,20,19,0,0,21]
private def j193 : V → V := ![0,0,2,3,4,5,6,0,8,9,10,0,0,13,14,15,0,17,18,19,20,21,0,0]
private def j194 : V → V := ![0,0,2,3,8,0,7,6,4,0,0,11,0,13,18,16,15,17,14,19,0,22,21,0]
private def j195 : V → V := ![18,0,0,17,16,0,14,19,20,15,0,13,0,2,6,8,0,4,9,5,0,3,0,10]
private def j196 : V → V := ![4,0,0,7,3,0,8,6,2,5,0,11,0,0,18,14,0,0,17,13,20,19,0,0]
private def j197 : V → V := ![0,0,0,4,9,7,0,6,12,0,0,5,8,15,19,17,22,21,14,20,18,13,16,0]
private def j198 : V → V := ![0,0,0,3,4,7,0,5,11,0,0,8,6,18,0,15,0,0,13,19,17,0,16,0]
private def j199 : V → V := ![0,0,0,12,4,7,6,5,0,8,0,0,3,22,14,15,17,16,20,19,18,21,13,0]
private def j200 : V → V := ![0,0,4,3,0,6,5,7,8,0,0,12,0,14,13,17,16,15,18,0,21,20,22,19]
private def j201 : V → V := ![3,0,2,0,0,6,8,0,5,0,0,7,11,17,19,14,16,23,20,15,21,18,0,13]
private def j202 : V → V := ![0,0,0,0,18,17,13,15,0,16,21,19,0,9,3,7,2,5,0,8,6,11,4,0]
private def j203 : V → V := ![0,0,0,18,0,17,13,19,0,21,16,15,0,7,3,9,2,11,8,0,6,5,4,0]
private def j204 : V → V := ![0,0,0,10,3,0,7,5,0,4,9,6,0,21,18,13,22,15,20,14,19,17,16,0]
private def j205 : V → V := ![0,0,0,9,4,7,0,5,0,3,10,6,0,17,19,15,22,13,20,14,18,21,16,0]
private def j206 : V → V := ![0,0,0,4,3,5,6,0,0,10,9,7,0,15,14,13,16,21,19,18,20,17,22,0]
private def j207 : V → V := ![0,0,0,16,21,13,17,19,0,0,18,15,0,5,6,11,2,9,8,0,3,7,4,0]
private def j208 : V → V := ![0,0,0,21,16,13,17,15,0,18,0,19,0,11,6,5,2,7,0,8,3,9,4,0]
private def j209 : V → V := ![0,0,0,3,4,5,6,7,0,9,10,0,0,13,14,15,16,17,18,19,20,21,22,0]
private def j210 : V → V := ![0,0,0,20,16,17,13,14,0,18,22,19,0,0,5,6,2,3,12,8,7,11,4,0]
private def j211 : V → V := ![0,0,0,0,2,6,8,7,0,3,4,11,0,21,0,17,16,18,15,13,14,19,22,0]
private def j212 : V → V := ![0,0,0,16,20,17,13,19,0,22,18,14,0,6,5,0,2,11,8,12,7,3,4,0]
private def j213 : V → V := ![0,0,0,3,0,0,5,0,0,9,4,7,0,18,13,0,16,20,14,17,19,15,22,0]
private def j214 : V → V := ![0,0,0,3,7,4,10,5,0,9,11,6,0,14,18,15,0,20,13,17,19,21,16,0]
private def j215 : V → V := ![0,0,0,18,19,0,0,13,0,20,14,17,0,7,8,11,0,5,3,9,12,6,2,0]
private def j216 : V → V := ![0,0,0,18,22,13,17,19,0,20,16,14,0,3,7,11,2,0,8,12,5,6,4,0]
private def j217 : V → V := ![0,0,0,4,3,5,0,0,0,0,9,7,0,15,14,13,16,0,19,18,20,17,22,0]
private def j218 : V → V := ![0,0,0,2,3,7,11,8,0,4,0,6,0,17,13,18,22,19,0,14,15,21,16,0]
private def j219 : V → V := ![0,0,0,3,2,7,11,6,0,0,4,8,0,18,13,17,22,21,14,0,15,19,16,0]
private def j220 : V → V := ![0,0,0,4,3,8,6,7,0,2,0,11,0,19,14,18,16,17,15,13,0,21,22,0]
private def j221 : V → V := ![0,0,0,22,18,13,17,14,0,16,20,19,0,11,7,3,2,6,12,8,5,0,4,0]
private def j222 : V → V := ![0,0,0,3,4,5,0,7,0,9,0,0,0,13,14,15,16,17,18,19,20,0,22,0]
private def j223 : V → V := ![0,0,0,3,4,5,6,7,0,9,10,11,0,13,14,15,16,17,18,19,20,21,0,0]
private def j224 : V → V := ![0,0,0,20,19,13,17,0,0,18,14,0,0,5,9,11,2,7,12,8,3,6,0,0]
private def j225 : V → V := ![8,0,4,12,0,6,7,5,0,0,0,3,0,14,22,16,17,15,20,0,21,18,13,19]
private def j226 : V → V := ![0,0,2,3,4,5,6,7,0,9,10,11,0,13,0,15,16,17,18,19,0,21,0,0]
private def j227 : V → V := ![3,0,8,0,12,4,5,6,7,0,0,0,0,19,20,14,15,16,17,22,0,13,21,18]
private def j228 : V → V := ![0,0,4,3,0,6,5,7,0,0,0,0,0,14,13,17,16,15,18,23,21,20,22,19]
private def j229 : V → V := ![0,0,0,0,4,5,6,7,0,9,0,11,12,13,14,15,16,17,18,19,0,21,22,0]
private def j230 : V → V := ![2,0,0,0,3,11,7,5,0,4,0,6,8,0,0,13,22,15,0,14,0,17,16,0]
private def j231 : V → V := ![4,0,2,6,8,9,5,11,0,3,0,7,0,17,16,19,0,13,21,18,0,15,0,0]
private def j232 : V → V := ![0,1,0,0,9,6,5,7,0,4,3,0,0,21,20,17,16,15,18,19,14,13,22,0]
private def j233 : V → V := ![0,1,0,10,0,6,5,7,0,4,3,0,0,21,20,17,16,15,18,19,14,13,22,0]
private def j234 : V → V := ![0,1,0,10,9,0,5,7,0,4,3,0,0,21,20,17,16,15,18,19,14,13,22,0]
private def j235 : V → V := ![0,1,0,3,4,5,0,7,0,9,10,0,0,13,14,15,16,17,18,19,20,21,22,0]
private def j236 : V → V := ![0,16,0,18,17,13,15,0,0,19,21,0,0,3,7,2,5,4,10,9,11,0,1,0]
private def j237 : V → V := ![0,1,0,3,4,5,6,7,0,0,10,0,0,13,14,15,16,17,18,19,20,21,22,0]
private def j238 : V → V := ![0,1,0,3,4,5,6,7,0,9,0,0,0,13,14,15,16,17,18,19,20,21,22,0]
private def j239 : V → V := ![0,1,0,2,3,8,5,7,0,4,9,0,0,0,13,18,16,15,17,14,19,20,22,0]
private def j240 : V → V := ![0,20,0,0,17,0,13,14,0,18,19,0,0,0,2,6,5,3,4,7,8,11,12,0]
private def j241 : V → V := ![0,1,0,0,2,6,8,7,0,3,4,0,0,21,0,17,16,18,15,13,14,19,22,0]
private def j242 : V → V := ![0,21,0,13,18,17,14,15,0,19,20,0,0,2,3,0,6,4,5,8,9,12,0,0]
private def j243 : V → V := ![0,1,0,7,10,9,3,5,0,11,4,0,0,17,18,20,0,13,15,21,19,14,16,0]
private def j244 : V → V := ![0,18,0,20,15,14,13,19,0,21,17,0,0,12,5,4,3,0,9,0,6,2,8,0]
private def j245 : V → V := ![0,2,0,0,4,6,7,3,0,8,1,0,0,21,15,14,17,18,0,19,16,22,13,0]
private def j246 : V → V := ![0,1,0,3,2,7,11,6,0,0,4,0,0,18,13,17,22,21,14,0,15,19,16,0]
private def j247 : V → V := ![0,18,0,21,0,15,17,19,0,0,13,0,0,0,6,4,7,9,11,0,5,2,8,0]
private def j248 : V → V := ![0,1,0,4,3,8,6,7,0,2,0,0,0,19,14,18,16,17,15,13,0,21,22,0]
private def j249 : V → V := ![0,1,0,9,4,5,8,7,0,3,2,0,0,20,19,15,16,18,17,14,13,0,22,0]
private def j250 : V → V := ![0,20,0,17,18,13,0,14,0,19,0,0,0,2,7,3,5,4,6,8,11,0,12,0]
private def j251 : V → V := ![0,1,0,3,4,5,6,7,0,9,10,0,0,13,14,15,16,17,18,19,20,21,0,0]
private def j252 : V → V := ![0,0,22,15,16,18,13,19,14,0,0,17,20,7,5,8,3,11,4,6,0,2,9,0]
private def j253 : V → V := ![0,6,2,10,7,4,3,5,12,11,0,1,8,0,18,15,14,13,0,22,0,0,16,0]
private def j254 : V → V := ![20,17,0,0,13,0,14,15,21,19,0,0,18,0,3,5,6,4,0,11,0,0,7,0]
private def j255 : V → V := ![0,0,0,3,2,8,5,12,6,9,4,7,11,18,13,0,16,20,14,17,19,0,22,0]
private def j256 : V → V := ![0,1,0,2,3,8,5,7,6,0,9,12,11,0,13,0,16,15,17,14,19,0,22,0]
private def j257 : V → V := ![0,0,0,0,15,16,14,13,17,18,0,22,19,1,4,5,6,3,2,7,8,12,11,0]
private def j258 : V → V := ![10,0,0,2,3,8,5,0,6,4,9,0,0,0,13,18,16,15,17,14,19,20,0,21]
private def j259 : V → V := ![0,0,2,3,4,5,6,0,8,9,0,0,0,13,14,15,16,17,18,19,20,21,0,23]
private def j260 : V → V := ![0,0,0,0,4,7,11,5,12,3,0,6,8,17,19,15,22,13,20,14,18,21,16,0]
private def j261 : V → V := ![0,0,0,0,9,6,5,7,8,4,3,0,12,21,20,17,16,15,18,19,14,13,22,0]
private def j262 : V → V := ![0,0,2,0,0,6,5,11,8,3,0,7,0,17,20,21,16,13,19,18,14,15,22,23]
private def j263 : V → V := ![0,0,0,2,0,8,5,7,6,0,0,12,11,23,13,18,16,15,17,14,19,20,0,21]
private def j264 : V → V := ![9,0,11,3,6,2,12,7,8,0,0,5,4,13,14,17,0,22,18,16,0,20,0,19]
private def j265 : V → V := ![3,0,6,9,5,0,10,11,4,0,0,7,0,17,20,13,0,21,19,15,0,18,0,14]
private def j266 : V → V := ![0,0,2,3,4,5,6,7,8,9,10,11,0,13,14,0,16,17,18,19,20,0,22,0]
private def j267 : V → V := ![0,0,2,3,4,5,6,7,8,9,10,11,0,13,14,0,0,17,18,19,20,0,0,0]
private def j268 : V → V := ![2,0,0,0,3,5,6,11,0,0,0,7,0,15,14,13,16,21,19,18,20,17,22,23]
private def j269 : V → V := ![4,0,0,2,0,5,8,7,6,0,0,0,0,13,23,15,16,18,17,21,20,19,22,14]
private def j270 : V → V := ![9,0,0,0,2,6,0,7,5,3,0,0,0,21,23,17,16,18,15,13,14,19,22,20]
private def j271 : V → V := ![0,0,3,2,9,5,6,0,8,4,0,0,0,13,17,20,16,14,23,19,15,21,0,18]
private def j272 : V → V := ![0,0,18,13,20,14,15,0,19,17,21,0,0,3,5,0,4,7,11,9,6,0,0,0]
private def j273 : V → V := ![3,0,0,9,2,5,6,0,8,0,4,0,0,20,17,13,16,21,19,23,15,14,0,18]
private def j274 : V → V := ![18,0,0,20,13,14,15,0,19,21,17,0,0,0,5,3,4,0,9,11,6,7,0,0]
private def j275 : V → V := ![4,0,9,0,0,5,6,0,8,2,3,0,0,20,21,15,16,17,18,23,13,14,0,19]
private def j276 : V → V := ![17,0,18,0,20,19,14,0,15,13,21,0,0,0,0,9,4,3,0,5,11,6,0,7]
private def j277 : V → V := ![9,0,4,0,0,5,6,0,8,3,2,0,0,15,21,20,16,14,23,18,13,17,0,19]
private def j278 : V → V := ![18,0,17,20,0,19,14,0,15,21,13,0,0,9,0,0,4,6,5,0,11,3,0,7]
private def j279 : V → V := ![2,0,9,4,0,0,5,0,6,10,3,0,0,19,15,23,16,20,14,21,18,13,0,17]
private def j280 : V → V := ![9,0,2,3,10,5,0,0,6,0,4,0,0,13,18,20,16,23,14,21,15,19,0,17]
private def j281 : V → V := ![0,0,2,3,4,5,6,0,0,9,10,0,0,13,14,15,16,17,18,19,20,21,0,23]
private def j282 : V → V := ![2,0,0,4,3,5,6,0,8,0,9,0,0,15,14,13,16,21,19,18,20,17,0,23]
private def j283 : V → V := ![13,0,18,17,20,15,19,0,14,0,21,0,0,7,9,5,4,0,6,0,0,11,0,3]
private def j284 : V → V := ![18,0,13,20,17,15,19,0,14,21,0,0,0,5,9,7,4,11,0,6,0,0,0,3]
private def j285 : V → V := ![3,0,4,0,2,5,8,0,6,9,10,0,0,15,0,13,16,19,21,17,20,18,0,14]
private def j286 : V → V := ![0,0,10,3,2,8,5,0,6,9,4,0,0,18,13,0,16,20,14,17,19,15,0,21]
private def j287 : V → V := ![0,0,2,3,4,5,6,0,8,9,10,0,0,13,14,15,0,17,18,19,20,21,0,23]
private def j288 : V → V := ![10,0,0,4,9,5,8,0,6,2,3,0,0,15,19,20,16,0,14,17,13,18,0,21]
private def j289 : V → V := ![9,0,4,0,10,5,6,0,8,3,2,0,0,15,21,20,16,14,0,18,13,17,0,19]
private def j290 : V → V := ![4,0,9,10,0,5,6,0,8,2,3,0,0,20,21,15,16,17,18,0,13,14,0,19]
private def j291 : V → V := ![3,0,4,9,10,8,5,0,6,0,2,0,0,19,20,18,16,15,17,21,0,13,0,14]
private def j292 : V → V := ![0,0,10,9,4,5,8,0,6,3,2,0,0,20,19,15,16,18,17,14,13,0,0,21]
private def j293 : V → V := ![0,0,2,3,4,5,6,0,8,9,10,0,0,13,14,15,16,17,18,19,20,21,0,0]
private def j294 : V → V := ![9,0,0,3,4,0,6,11,5,0,0,7,12,18,14,19,16,21,13,15,0,17,22,0]
private def j295 : V → V := ![2,0,4,12,5,3,9,11,0,8,7,6,0,14,20,13,0,19,22,16,18,17,0,0]
private def j296 : V → V := ![7,0,11,5,10,3,9,8,0,4,6,2,0,13,20,18,0,19,0,0,14,17,0,0]
private def j297 : V → V := ![0,0,0,22,18,13,17,14,0,16,20,19,0,11,7,3,2,6,12,8,5,9,4,0]
private def j298 : V → V := ![0,0,0,3,4,5,6,7,0,9,10,11,0,13,14,15,0,17,18,19,20,21,0,0]
private def j299 : V → V := ![0,22,0,0,14,13,19,18,0,16,20,17,0,2,4,3,11,8,10,6,5,9,7,0]
private def j300 : V → V := ![0,18,0,0,20,13,14,15,0,19,21,17,0,0,0,5,3,4,0,9,11,6,7,0]
private def j301 : V → V := ![0,22,0,14,0,13,19,17,0,20,16,18,0,3,4,2,11,9,6,10,5,8,7,0]
private def j302 : V → V := ![0,18,0,20,0,13,14,17,0,21,19,15,0,5,0,0,3,6,9,0,11,4,7,0]
private def j303 : V → V := ![0,22,0,20,13,0,16,17,0,14,19,18,0,10,5,2,1,6,9,3,4,8,7,0]
private def j304 : V → V := ![0,20,0,21,17,0,14,13,0,18,19,15,0,0,6,0,0,3,11,7,0,4,5,0]
private def j305 : V → V := ![0,22,0,19,14,16,0,17,0,13,20,18,0,8,4,6,1,2,9,3,5,10,7,0]
private def j306 : V → V := ![0,20,0,19,18,14,0,13,0,17,21,15,0,4,0,3,0,0,11,7,6,0,5,0]
private def j307 : V → V := ![0,22,0,14,13,17,18,0,0,20,19,16,0,6,3,2,7,10,4,5,9,8,1,0]
private def j308 : V → V := ![0,20,0,18,17,13,15,0,0,21,19,14,0,3,7,0,5,0,0,6,11,4,0,0]
private def j309 : V → V := ![0,22,0,16,20,19,13,17,0,0,14,18,0,8,5,9,11,2,6,10,4,3,7,0]
private def j310 : V → V := ![0,18,0,19,20,15,17,13,0,0,21,14,0,4,9,5,7,0,11,0,0,6,3,0]
private def j311 : V → V := ![0,22,0,20,16,19,13,18,0,14,0,17,0,9,5,8,11,3,10,6,4,2,7,0]
private def j312 : V → V := ![0,18,0,20,19,15,17,14,0,21,0,13,0,5,9,4,7,6,0,11,0,0,3,0]
private def j313 : V → V := ![0,22,0,13,14,17,18,16,0,19,20,0,0,2,3,6,7,8,5,4,9,10,1,0]
private def j314 : V → V := ![0,20,0,17,18,13,15,14,0,19,21,0,0,0,7,3,5,4,6,0,11,0,0,0]
private def j315 : V → V := ![0,0,0,2,3,4,5,6,0,8,9,10,0,0,13,14,15,16,17,18,19,20,21,0]
private def j316 : V → V := ![0,0,0,1,2,7,4,6,0,3,8,11,0,22,0,17,15,14,16,13,18,19,21,0]
private def j317 : V → V := ![0,18,0,0,0,19,0,15,0,21,13,17,0,9,0,4,8,0,5,6,11,2,7,0]
private def j318 : V → V := ![0,0,0,3,2,4,5,10,0,9,8,6,0,14,13,0,15,20,18,17,19,16,21,0]
private def j319 : V → V := ![0,20,0,17,0,0,13,0,0,19,18,14,0,6,2,0,5,11,7,4,8,3,12,0]
private def j320 : V → V := ![0,20,0,13,14,21,18,17,0,15,23,19,0,11,3,6,0,7,2,4,0,8,9,0]
private def j321 : V → V := ![0,0,0,8,9,5,4,10,0,2,3,6,0,16,19,20,15,0,18,17,13,14,21,0]
private def j322 : V → V := ![0,20,0,18,17,13,0,0,0,0,19,14,0,3,7,2,5,0,8,6,11,4,12,0]
private def j323 : V → V := ![0,0,0,1,8,11,6,4,0,3,2,7,0,22,16,19,21,14,0,18,13,17,15,0]
private def j324 : V → V := ![0,18,0,0,21,15,17,0,0,13,0,19,0,4,6,0,7,2,0,11,5,9,8,0]
private def j325 : V → V := ![0,0,0,8,1,11,6,7,0,2,3,4,0,19,16,22,21,17,18,0,13,14,15,0]
private def j326 : V → V := ![0,0,0,3,8,4,7,11,0,1,2,6,0,14,18,19,15,22,13,16,0,17,21,0]
private def j327 : V → V := ![0,0,0,9,8,5,4,6,0,3,2,10,0,20,19,16,15,14,17,18,13,0,21,0]
private def j328 : V → V := ![0,20,0,13,21,17,19,14,0,15,18,23,0,2,11,6,9,4,3,0,7,8,0,0]
private def j329 : V → V := ![9,0,0,12,6,2,4,7,1,5,11,8,3,0,14,17,0,15,22,16,13,19,0,0]
private def j330 : V → V := ![0,0,3,0,9,8,5,11,6,2,0,7,0,18,20,19,16,13,21,17,23,15,22,14]
private def j331 : V → V := ![0,0,0,2,3,8,5,7,6,0,0,12,11,23,13,18,16,15,17,14,19,20,0,21]
private def j332 : V → V := ![0,0,4,3,2,6,5,7,8,0,0,12,11,14,13,17,0,15,18,23,21,20,0,19]
private def j333 : V → V := ![0,0,2,0,4,7,11,5,0,3,0,6,0,17,19,15,22,13,20,14,18,21,16,23]
private def j334 : V → V := ![0,0,2,3,4,5,6,7,8,0,0,0,0,13,14,15,16,17,18,19,20,21,22,23]
private def j335 : V → V := ![0,0,0,2,3,8,5,7,6,4,0,0,0,23,13,18,16,15,17,14,19,20,22,21]
private def j336 : V → V := ![0,0,2,3,4,5,0,7,8,9,0,0,0,13,14,15,16,17,18,19,20,21,22,23]
private def j337 : V → V := ![0,1,3,2,9,5,6,0,8,4,0,0,0,13,17,20,16,14,23,19,15,21,0,18]
private def j338 : V → V := ![0,1,2,3,4,5,6,0,8,9,10,0,0,13,14,0,16,17,18,19,20,0,0,0]
private def j339 : V → V := ![0,0,9,4,3,8,6,7,0,2,0,11,12,19,14,18,16,17,15,13,0,21,22,0]
private def j340 : V → V := ![0,0,0,3,8,5,7,6,4,9,12,11,0,13,18,16,15,17,14,19,20,22,21,0]
private def j341 : V → V := ![0,0,2,3,4,5,6,7,8,9,10,11,12,13,14,0,16,17,18,19,20,0,22,0]
private def j342 : V → V := ![0,2,0,8,4,5,11,7,3,12,10,6,9,16,19,0,13,22,18,14,20,0,17,0]
private def j343 : V → V := ![0,1,2,0,10,6,5,11,8,3,4,7,12,17,20,0,16,13,19,18,14,0,22,0]
private def j344 : V → V := ![0,2,4,8,0,9,6,3,7,12,10,11,5,19,16,0,17,14,18,22,20,0,13,0]
private def j345 : V → V := ![0,2,4,8,1,0,6,3,7,12,10,11,5,19,16,0,17,14,18,22,20,0,13,0]
private def j346 : V → V := ![0,2,4,12,10,6,0,11,7,8,1,3,5,14,20,0,17,19,22,18,16,0,13,0]
private def j347 : V → V := ![0,2,4,12,1,3,11,0,5,8,10,6,7,14,22,0,13,19,20,16,18,0,17,0]
private def j348 : V → V := ![0,2,1,8,10,6,7,11,0,12,4,5,3,16,18,0,17,22,19,20,14,0,13,0]
private def j349 : V → V := ![0,1,2,3,4,5,6,7,8,0,10,11,12,13,14,0,16,17,18,19,20,0,22,0]
private def j350 : V → V := ![0,2,4,8,10,11,3,6,5,12,0,9,7,19,18,0,13,14,16,20,22,0,17,0]
private def j351 : V → V := ![0,2,4,8,10,11,3,6,5,12,1,0,7,19,18,0,13,14,16,20,22,0,17,0]
private def j352 : V → V := ![0,2,1,12,10,11,5,6,3,8,4,7,0,22,20,0,13,16,14,18,19,0,17,0]
private def j353 : V → V := ![0,12,0,9,8,3,4,7,6,5,2,1,11,0,19,0,14,15,17,16,13,0,22,0]
private def j354 : V → V := ![0,12,2,9,0,6,3,11,4,5,8,7,1,17,0,0,14,13,19,15,16,0,22,0]
private def j355 : V → V := ![0,0,9,6,1,2,8,4,12,11,3,7,5,17,16,0,0,19,14,22,13,0,15,0]
private def j356 : V → V := ![0,1,0,4,9,5,8,12,6,2,3,7,11,15,19,0,16,0,14,17,13,0,22,0]
private def j357 : V → V := ![0,12,8,9,2,4,6,1,3,5,0,11,7,19,17,0,14,16,0,13,15,0,22,0]
private def j358 : V → V := ![0,1,3,4,0,6,5,11,8,2,9,12,7,14,15,0,16,13,19,0,17,0,22,0]
private def j359 : V → V := ![0,1,9,4,3,8,6,7,5,2,0,11,12,19,14,0,16,17,15,13,0,0,22,0]
private def j360 : V → V := ![0,0,12,6,2,4,7,1,5,11,8,3,9,14,17,0,15,22,16,13,19,0,0,0]
private def j361 : V → V := ![0,0,2,3,4,5,6,7,8,9,10,11,12,13,14,0,0,17,18,19,20,0,0,0]
private def j362 : V → V := ![0,5,0,6,7,11,2,12,3,8,4,10,9,0,17,0,13,0,14,18,19,0,20,0]
private def j363 : V → V := ![0,2,0,0,8,3,5,7,11,4,12,9,6,0,0,0,13,15,0,19,14,0,17,0]
private def j364 : V → V := ![0,4,2,5,0,3,6,9,12,7,10,11,8,13,0,0,14,17,20,0,18,0,19,0]
private def j365 : V → V := ![0,0,8,3,2,0,11,4,6,9,12,7,5,0,13,0,0,19,14,17,0,0,15,0]
private def j366 : V → V := ![0,0,8,11,12,9,0,5,3,6,2,4,7,19,0,0,0,0,13,14,17,0,15,0]
private def j367 : V → V := ![0,0,8,11,2,4,5,0,7,6,12,9,3,19,13,0,15,0,0,17,14,0,0,0]
private def j368 : V → V := ![0,0,2,3,12,11,6,7,0,9,8,5,4,13,14,0,0,17,0,0,19,0,15,0]
private def j369 : V → V := ![0,2,0,4,8,5,11,6,3,0,12,7,9,15,19,0,13,0,14,0,0,0,17,0]
private def j370 : V → V := ![0,5,6,7,8,2,3,12,11,4,0,9,10,17,18,0,13,14,0,19,0,0,20,0]
private def j371 : V → V := ![0,0,8,3,12,7,4,11,5,9,2,0,6,0,14,0,15,19,13,0,17,0,0,0]
private def j372 : V → V := ![0,0,2,3,8,5,7,6,4,9,12,11,0,13,0,0,15,17,14,19,0,0,0,0]
private def j373 : V → V := ![0,18,0,0,20,0,15,14,17,19,21,0,13,0,5,0,7,4,6,9,11,0,3,0]
private def j374 : V → V := ![0,18,20,0,0,13,0,17,14,19,21,15,0,5,0,0,3,9,6,4,11,0,7,0]
private def j375 : V → V := ![0,0,18,17,20,0,0,14,0,13,21,15,19,7,9,0,0,3,6,5,11,0,4,0]
private def j376 : V → V := ![0,18,0,19,20,14,0,0,13,0,21,15,17,4,9,0,3,0,11,5,6,0,7,0]
private def j377 : V → V := ![0,18,20,0,21,15,17,0,0,19,0,13,14,5,6,0,7,9,0,11,4,0,3,0]
private def j378 : V → V := ![0,18,20,19,0,17,15,13,0,0,21,0,14,9,4,0,7,5,11,0,6,0,3,0]
private def j379 : V → V := ![0,18,20,19,21,0,13,15,14,0,0,17,0,9,11,0,3,5,4,6,0,0,7,0]
private def j380 : V → V := ![0,0,0,0,9,6,5,7,8,4,3,11,12,21,20,17,16,15,18,19,14,13,22,0]
private def j381 : V → V := ![0,0,0,0,3,11,7,5,12,4,9,6,8,0,0,13,22,15,0,14,19,17,16,0]
private def j382 : V → V := ![0,0,0,9,0,6,5,11,8,3,4,7,12,17,20,21,16,13,19,18,14,15,22,0]
private def j383 : V → V := ![0,0,0,3,0,11,7,6,12,9,4,5,8,13,0,0,22,17,14,0,19,15,16,0]
private def j384 : V → V := ![0,0,0,21,22,0,13,14,17,18,16,15,19,0,11,12,2,3,6,7,8,5,4,0]
private def j385 : V → V := ![0,0,0,2,11,0,5,7,9,4,6,8,3,0,13,0,0,15,17,19,0,16,18,0]
private def j386 : V → V := ![0,0,0,19,16,15,0,13,21,17,22,14,18,4,8,5,0,2,11,6,7,12,3,0]
private def j387 : V → V := ![0,0,0,3,4,7,0,5,11,9,2,8,6,18,0,15,0,0,13,19,17,0,16,0]
private def j388 : V → V := ![0,0,0,19,21,15,13,0,16,17,18,14,22,4,11,0,5,2,8,6,7,3,12,0]
private def j389 : V → V := ![0,0,0,3,11,7,5,0,4,9,6,8,2,18,13,0,15,0,0,19,17,16,0,0]
private def j390 : V → V := ![0,0,0,9,8,6,11,5,0,3,12,7,4,17,19,16,21,13,20,18,14,22,15,0]
private def j391 : V → V := ![0,0,0,3,12,11,6,7,0,9,8,5,4,13,14,22,0,17,0,0,19,16,15,0]
private def j392 : V → V := ![0,0,0,4,3,5,6,11,8,0,9,7,12,15,14,13,16,21,19,18,20,17,22,0]
private def j393 : V → V := ![0,0,0,4,3,5,6,11,8,0,9,7,12,15,14,13,16,0,19,0,0,17,22,0]
private def j394 : V → V := ![0,0,0,3,4,5,6,7,8,9,0,11,12,13,14,15,16,17,18,19,20,21,22,0]
private def j395 : V → V := ![0,0,0,3,4,5,6,7,8,9,0,11,12,13,14,15,16,17,0,19,0,0,22,0]
private def j396 : V → V := ![0,0,0,21,19,15,13,14,16,18,17,0,22,0,11,4,5,3,6,8,7,2,12,0]
private def j397 : V → V := ![0,0,0,11,3,7,5,8,4,6,9,0,2,0,13,18,15,16,19,0,17,0,0,0]
private def j398 : V → V := ![0,0,0,3,8,5,7,6,4,9,12,11,0,13,0,16,15,17,14,19,0,22,0,0]
private def j399 : V → V := ![0,0,0,21,17,20,14,19,22,15,13,18,16,0,6,9,12,4,11,7,5,3,8,0]
private def j400 : V → V := ![0,0,0,0,17,0,14,19,22,15,13,0,16,0,6,9,12,4,11,7,5,3,8,0]
private def j401 : V → V := ![0,0,0,0,2,6,8,7,5,3,4,11,12,21,0,17,16,18,15,13,14,19,22,0]
private def j402 : V → V := ![0,0,0,0,0,13,0,17,18,16,15,19,0,11,0,2,3,6,7,8,5,4,9,0]
private def j403 : V → V := ![0,0,0,17,21,20,14,18,22,13,15,19,16,9,6,0,12,3,7,11,5,4,8,0]
private def j404 : V → V := ![0,0,0,17,0,0,14,0,22,13,15,19,16,9,6,0,12,3,7,11,5,4,8,0]
private def j405 : V → V := ![0,0,0,17,22,20,18,14,21,13,16,19,15,9,7,12,0,3,6,11,5,8,4,0]
private def j406 : V → V := ![0,0,0,17,22,0,0,14,0,13,16,19,15,9,7,12,0,3,6,11,5,8,4,0]
private def j407 : V → V := ![0,0,0,15,17,19,18,20,16,21,13,14,22,4,7,9,8,0,5,6,11,3,12,0]
private def j408 : V → V := ![0,0,0,15,13,14,0,0,22,0,17,19,16,4,5,3,12,0,7,11,6,9,8,0]
private def j409 : V → V := ![0,0,0,0,4,11,7,8,12,3,2,6,5,21,15,19,22,18,0,14,13,17,16,0]
private def j410 : V → V := ![0,0,0,0,18,13,17,0,0,16,0,19,15,11,7,3,2,6,0,8,5,9,4,0]
private def j411 : V → V := ![0,0,0,4,0,11,7,6,12,2,3,8,5,19,15,21,22,17,14,0,13,18,16,0]
private def j412 : V → V := ![0,0,0,18,0,13,17,19,0,0,16,0,15,3,7,11,2,9,8,0,5,6,4,0]
private def j413 : V → V := ![0,0,0,3,4,8,6,11,5,0,2,7,12,18,14,19,16,21,13,15,0,17,22,0]
private def j414 : V → V := ![0,0,0,17,15,19,18,14,16,13,21,20,22,9,7,4,8,3,6,5,11,0,12,0]
private def j415 : V → V := ![0,0,0,13,15,14,0,19,22,17,0,0,16,3,5,4,12,9,11,7,6,0,8,0]
private def j416 : V → V := ![0,0,0,17,16,19,14,18,15,13,22,20,21,9,6,8,4,3,7,5,11,12,0,0]
private def j417 : V → V := ![0,0,0,13,22,14,19,0,15,17,16,0,0,3,11,12,4,9,5,7,6,8,0,0]
private def j418 : V → V := ![3,0,8,9,12,4,5,6,7,0,0,11,0,19,20,14,15,16,17,22,0,13,21,18]
private def j419 : V → V := ![3,0,4,9,10,0,5,7,6,0,0,11,0,19,20,18,16,15,17,21,0,13,22,14]
private def j420 : V → V := ![0,0,5,3,8,11,7,4,12,0,6,2,0,13,18,19,0,15,14,23,21,17,0,20]
private def j421 : V → V := ![5,0,0,6,2,11,7,3,12,8,4,0,0,21,17,13,0,18,14,23,19,15,0,20]
private def j422 : V → V := ![2,0,6,0,5,11,12,3,7,4,8,0,0,21,20,13,0,14,18,15,19,23,0,17]
private def j423 : V → V := ![8,0,3,5,0,11,12,4,7,6,0,2,0,13,20,19,0,14,15,17,21,23,0,18]
private def j424 : V → V := ![8,0,11,6,7,0,2,3,4,5,12,0,0,21,17,18,0,13,14,15,20,23,0,19]
private def j425 : V → V := ![6,0,11,5,12,3,0,4,0,8,7,2,0,13,20,14,0,19,15,23,18,17,0,21]
private def j426 : V → V := ![19,0,20,13,14,15,18,0,17,21,23,16,0,5,3,4,0,10,2,6,0,8,0,9]
private def j427 : V → V := ![7,0,2,5,12,11,10,0,6,4,8,3,0,13,20,0,0,0,0,14,19,18,0,17]
private def j428 : V → V := ![5,0,12,6,11,3,0,2,0,8,7,4,0,14,21,13,0,23,17,19,18,15,0,20]
private def j429 : V → V := ![0,0,11,3,7,5,8,4,6,0,12,2,0,13,18,15,0,19,14,17,20,23,0,21]
private def j430 : V → V := ![7,0,3,11,0,5,6,4,8,12,0,2,0,13,21,15,0,14,19,23,20,17,0,18]
private def j431 : V → V := ![13,0,14,19,20,15,17,16,18,21,23,0,0,4,9,5,0,6,8,10,0,2,0,3]
private def j432 : V → V := ![2,0,6,8,11,5,4,3,7,12,10,0,0,0,19,13,0,14,18,0,20,0,0,17]
private def j433 : V → V := ![6,0,2,10,12,4,5,3,7,11,8,1,0,0,20,14,0,13,18,22,19,16,0,17]
private def j434 : V → V := ![6,0,0,0,3,0,7,4,11,5,9,0,0,0,18,14,0,15,19,13,20,17,0,21]
private def j435 : V → V := ![8,0,5,2,4,11,10,9,6,12,7,3,0,13,0,19,0,20,17,14,22,18,0,16]
private def j436 : V → V := ![3,0,4,0,0,5,0,11,6,9,10,7,0,15,0,13,0,19,21,17,20,18,0,14]
private def j437 : V → V := ![2,0,6,12,10,4,5,1,7,8,11,3,0,14,20,0,0,16,22,18,19,13,0,17]
private def j438 : V → V := ![0,0,6,3,0,0,7,0,11,9,5,4,0,14,18,0,0,17,13,19,20,15,0,21]
private def j439 : V → V := ![6,0,2,11,8,5,4,1,7,10,12,3,0,13,19,16,0,0,22,18,20,14,0,17]
private def j440 : V → V := ![9,0,0,3,7,6,0,0,5,0,11,4,0,14,18,17,0,0,13,15,21,19,0,20]
private def j441 : V → V := ![8,0,11,2,6,5,7,1,4,12,10,3,0,13,17,16,0,22,0,14,20,18,0,19]
private def j442 : V → V := ![5,0,9,0,3,11,7,0,0,6,0,4,0,19,18,13,0,17,0,14,21,15,0,20]
private def j443 : V → V := ![11,0,8,6,2,5,7,3,4,10,12,1,0,16,17,13,0,18,14,0,20,22,0,19]
private def j444 : V → V := ![9,0,5,3,0,11,7,4,0,0,6,0,0,13,18,19,0,15,14,0,21,17,0,20]
private def j445 : V → V := ![7,0,11,5,6,2,8,9,12,4,10,3,0,13,16,17,0,19,20,14,0,18,0,22]
private def j446 : V → V := ![2,0,6,8,11,5,4,3,7,12,10,1,0,16,19,13,0,14,18,22,20,0,0,17]
private def j447 : V → V := ![0,0,11,3,7,5,0,4,6,9,0,0,0,13,18,15,0,19,14,17,20,0,0,21]
private def j448 : V → V := ![2,0,4,8,5,11,6,3,10,12,7,9,0,19,16,13,0,14,18,20,22,17,0,0]
private def j449 : V → V := ![0,0,0,3,12,0,6,7,10,9,8,5,4,13,14,22,21,17,18,20,19,16,15,0]
private def j450 : V → V := ![0,0,0,4,8,5,0,6,3,10,12,7,9,15,19,16,13,21,14,18,20,22,17,0]
private def j451 : V → V := ![0,0,0,4,3,5,6,0,8,10,9,7,12,15,14,13,16,21,19,18,20,17,22,0]
private def j452 : V → V := ![0,0,0,3,4,5,6,7,8,9,10,0,12,13,14,15,16,17,18,19,20,21,22,0]
private def j453 : V → V := ![0,0,0,13,21,18,19,20,16,17,15,14,22,3,0,10,8,9,5,6,7,4,12,0]
private def j454 : V → V := ![0,0,0,13,15,14,20,19,22,17,21,18,16,3,5,4,12,9,0,7,6,10,8,0]
private def j455 : V → V := ![0,0,0,15,13,14,20,18,22,21,17,19,16,4,5,3,12,10,7,0,6,9,8,0]
private def j456 : V → V := ![0,0,0,17,15,19,18,14,16,13,21,20,22,9,7,4,8,3,6,5,0,10,12,0]
private def j457 : V → V := ![0,0,9,2,0,6,8,11,5,4,0,7,0,17,23,21,16,19,13,15,14,18,22,20]
private def j458 : V → V := ![0,0,4,3,2,6,5,7,8,0,0,12,11,14,13,17,16,15,18,23,21,20,0,19]
private def j459 : V → V := ![2,0,0,0,3,11,7,5,0,4,9,6,0,21,18,13,22,15,20,14,19,17,16,23]
private def j460 : V → V := ![0,1,0,2,3,8,5,7,6,4,0,0,0,23,13,18,16,15,17,14,19,20,22,21]
private def j461 : V → V := ![0,0,0,2,3,8,5,7,6,4,9,0,0,23,13,18,16,15,17,14,19,20,22,21]
private def j462 : V → V := ![0,1,0,2,3,8,5,7,0,4,9,0,0,23,13,18,16,15,17,14,19,20,22,21]
private def j463 : V → V := ![0,0,0,10,9,6,5,7,8,4,3,11,0,21,20,17,16,15,18,19,14,13,22,0]
private def j464 : V → V := ![0,0,0,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,0]
private def j465 : V → V := ![0,0,11,2,7,3,9,8,0,4,12,5,6,13,17,18,0,19,23,15,14,20,0,21]
private def j466 : V → V := ![12,0,0,11,2,0,3,8,9,7,4,6,5,21,13,23,0,18,19,17,15,14,0,20]
private def j467 : V → V := ![2,0,0,0,3,11,7,5,12,4,9,6,8,21,18,13,0,15,20,14,19,17,0,23]
private def j468 : V → V := ![0,0,2,3,0,11,7,6,12,9,4,5,8,13,18,21,0,17,14,20,19,15,0,23]
private def j469 : V → V := ![7,0,0,11,3,0,2,8,4,12,9,6,5,21,13,18,0,23,19,14,20,17,0,15]
private def j470 : V → V := ![8,0,11,5,12,2,0,0,4,6,7,3,9,13,20,23,0,21,15,14,17,18,0,19]
private def j471 : V → V := ![8,0,11,5,7,3,0,0,9,6,12,2,4,13,15,18,0,21,20,17,14,23,0,19]
private def j472 : V → V := ![0,0,11,3,12,2,4,8,0,9,7,5,6,13,14,23,0,19,18,20,17,15,0,21]
private def j473 : V → V := ![4,0,11,2,12,3,0,6,9,0,7,5,8,13,23,14,0,21,17,20,18,15,0,19]
private def j474 : V → V := ![0,0,2,3,4,5,6,7,8,9,0,11,12,13,14,15,0,17,18,19,20,21,0,23]
private def j475 : V → V := ![12,0,0,11,3,6,5,4,8,7,9,0,2,21,13,14,0,15,19,18,17,20,0,23]
private def j476 : V → V := ![0,0,11,3,7,5,8,4,6,9,12,2,0,13,18,15,0,19,14,17,20,23,0,21]
private def j477 : V → V := ![6,0,0,8,3,12,7,4,11,5,9,2,10,0,18,14,0,15,19,13,20,17,0,21]
private def j478 : V → V := ![3,0,0,0,5,0,4,11,10,9,6,0,7,0,15,13,0,19,21,20,17,14,0,18]
private def j479 : V → V := ![3,0,4,0,2,5,8,11,6,9,10,7,12,15,0,13,0,19,21,17,20,18,0,14]
private def j480 : V → V := ![0,0,6,3,8,12,7,2,11,9,5,4,10,14,18,0,0,17,13,19,20,15,0,21]
private def j481 : V → V := ![0,0,3,5,0,0,4,0,10,6,9,11,7,13,15,0,0,14,20,21,17,19,0,18]
private def j482 : V → V := ![6,0,0,5,3,4,2,12,10,8,9,7,11,15,13,14,0,0,20,18,19,17,0,21]
private def j483 : V → V := ![3,0,0,9,5,11,0,0,7,0,6,4,10,19,20,13,0,0,17,15,21,14,0,18]
private def j484 : V → V := ![3,0,4,0,10,7,11,8,12,9,2,5,6,15,21,18,0,19,0,20,17,13,0,14]
private def j485 : V → V := ![3,0,6,0,5,11,7,0,0,9,0,10,4,21,15,13,0,17,0,20,19,18,0,14]
private def j486 : V → V := ![6,0,3,5,0,11,7,10,12,8,9,2,4,13,15,21,0,18,20,0,19,17,0,14]
private def j487 : V → V := ![3,0,10,9,0,5,6,11,0,0,4,0,7,20,17,13,0,21,19,0,15,14,0,18]
private def j488 : V → V := ![6,0,7,5,11,0,3,10,9,8,12,4,2,15,13,21,0,18,20,19,0,14,0,17]
private def j489 : V → V := ![0,0,6,3,5,4,2,7,10,9,8,12,11,14,13,15,0,17,18,20,19,0,0,21]
private def j490 : V → V := ![0,0,3,5,9,11,0,4,7,6,0,0,10,13,20,19,0,14,15,17,21,0,0,18]
private def j491 : V → V := ![0,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,0,17,18,19,20,21,0,0]
private def j492 : V → V := ![0,0,2,3,4,5,6,7,8,0,0,11,0,13,14,15,16,17,18,19,20,21,22,23]
private def j493 : V → V := ![0,1,2,3,4,5,6,0,8,9,10,0,0,13,14,15,16,17,18,19,20,21,0,23]
private def j494 : V → V := ![0,0,2,3,4,5,6,0,8,9,10,0,0,13,14,15,16,17,18,19,20,21,0,23]
private def j495 : V → V := ![0,0,2,3,4,5,6,7,0,9,10,11,12,13,14,15,16,17,18,19,0,21,22,0]
private def j496 : V → V := ![0,0,2,3,4,5,6,7,0,9,10,11,12,13,14,15,0,17,18,19,0,21,0,0]
private def j497 : V → V := ![0,0,2,3,10,11,7,6,0,9,4,5,8,13,18,21,0,17,14,20,19,15,0,23]
private def j498 : V → V := ![11,0,4,7,2,5,6,3,8,12,0,0,0,15,17,13,16,14,18,23,20,21,0,19]
private def j499 : V → V := ![4,0,0,2,3,12,11,6,7,10,9,8,5,0,13,14,0,0,17,18,20,19,0,0]
private def j500 : V → V := ![3,0,7,0,5,11,6,2,10,9,4,12,8,0,0,13,0,17,0,20,19,14,0,18]
private def j501 : V → V := ![7,0,3,5,0,11,6,12,10,4,9,2,8,13,0,0,0,14,20,0,19,17,0,18]
private def j502 : V → V := ![7,0,6,5,11,0,3,12,9,4,10,8,2,0,13,0,0,14,20,19,0,18,0,17]
private def j503 : V → V := ![4,0,11,2,12,3,0,6,9,10,7,5,8,13,0,14,0,0,17,20,18,0,0,19]
private def j504 : V → V := ![7,0,2,5,12,11,10,0,6,4,8,3,9,13,20,0,0,0,0,14,19,18,0,17]
private def j505 : V → V := ![4,0,2,5,12,3,9,6,0,7,8,11,10,13,20,14,0,17,0,0,18,19,0,0]
private def j506 : V → V := ![3,0,2,9,4,6,8,12,5,0,10,7,11,17,19,14,0,0,20,0,0,18,0,13]
private def j507 : V → V := ![7,0,3,5,9,2,12,6,8,4,0,11,10,13,20,17,0,14,0,19,0,0,0,18]
private def j508 : V → V := ![5,0,10,6,2,11,7,3,12,8,4,0,9,0,17,13,0,18,14,0,19,0,0,20]
private def j509 : V → V := ![5,0,6,7,11,2,12,3,8,4,10,9,0,17,0,13,0,14,18,19,0,20,0,0]
private def j510 : V → V := ![7,0,1,4,3,10,6,8,11,5,9,2,12,0,14,18,0,16,19,13,20,17,0,22]
private def j511 : V → V := ![3,0,8,1,2,5,4,11,7,9,12,6,10,16,0,13,0,19,22,17,20,14,0,18]
private def j512 : V → V := ![1,0,7,3,4,10,6,2,11,9,5,8,12,18,14,0,0,17,13,19,20,16,0,22]
private def j513 : V → V := ![7,0,1,5,3,8,2,10,12,4,9,6,11,16,13,18,0,0,20,14,19,17,0,22]
private def j514 : V → V := ![3,0,8,1,12,6,11,4,10,9,2,5,7,16,22,14,0,19,0,20,17,13,0,18]
private def j515 : V → V := ![7,0,3,5,1,11,6,12,10,4,9,2,8,13,16,22,0,14,20,0,19,17,0,18]
private def j516 : V → V := ![7,0,6,5,11,1,3,12,9,4,10,8,2,16,13,22,0,14,20,19,0,18,0,17]
private def j517 : V → V := ![1,0,7,3,5,8,2,6,12,9,4,10,11,18,13,16,0,17,14,20,19,0,0,22]
private def j518 : V → V := ![1,0,2,3,8,5,7,6,4,9,12,11,10,13,18,16,0,17,14,19,20,22,0,0]
private def j519 : V → V := ![0,0,9,2,0,6,8,11,5,4,3,7,0,17,23,21,16,19,13,15,14,18,22,20]
private def j520 : V → V := ![0,0,11,2,12,5,8,9,6,4,7,3,0,13,23,20,16,19,17,14,15,18,0,21]
private def j521 : V → V := ![0,0,16,17,22,14,15,20,19,13,0,21,18,6,7,12,4,5,9,11,3,0,10,8]
private def j522 : V → V := ![0,0,0,4,3,5,6,11,8,10,9,7,12,15,14,13,16,21,19,18,20,17,22,0]
private def j523 : V → V := ![0,0,2,3,4,5,6,7,8,9,0,11,0,13,14,15,16,17,18,19,20,21,22,23]
private def j524 : V → V := ![0,0,2,3,4,5,6,7,0,9,10,11,0,13,14,15,16,17,18,19,20,21,22,23]
private def j525 : V → V := ![1,9,10,3,12,7,6,11,2,0,5,0,4,18,14,22,17,21,13,0,15,16,19,0]
private def j526 : V → V := ![0,0,2,3,4,5,6,7,8,9,10,11,0,13,14,15,16,17,18,19,20,21,22,0]
private def j527 : V → V := ![0,0,2,3,4,5,6,7,8,9,10,11,0,13,14,15,0,17,18,19,20,21,0,0]
private def j528 : V → V := ![0,1,9,2,0,6,8,11,5,4,3,7,0,17,23,21,16,19,13,15,14,18,0,20]
private def j529 : V → V := ![13,0,22,17,16,15,14,20,19,0,0,18,21,7,6,5,4,12,9,8,0,3,10,11]
private def j530 : V → V := ![0,1,0,2,3,8,5,7,6,4,9,0,0,23,13,18,16,15,17,14,19,20,22,21]
private def j531 : V → V := ![0,1,2,3,4,5,6,7,8,9,10,0,0,13,14,0,16,17,18,19,20,0,22,0]
private def j532 : V → V := ![0,0,2,3,4,5,6,7,8,9,10,0,0,13,14,15,16,17,18,19,20,21,22,23]
private def j533 : V → V := ![0,1,0,9,4,5,8,7,6,3,2,0,0,20,19,15,16,18,17,14,13,23,22,21]
private def j534 : V → V := ![2,1,0,10,9,6,5,7,8,4,3,0,0,0,20,17,16,0,18,19,14,13,22,0]
private def j535 : V → V := ![4,1,9,0,0,5,6,7,8,2,3,0,0,20,21,15,16,17,18,23,13,14,22,19]
private def j536 : V → V := ![9,1,10,0,2,6,8,7,5,3,4,0,0,0,0,17,16,18,0,13,14,19,22,20]
private def j537 : V → V := ![3,1,4,9,0,8,5,7,6,0,2,0,0,19,20,18,16,15,17,21,23,13,22,14]
private def j538 : V → V := ![4,1,9,10,0,5,6,7,8,2,3,0,0,20,0,0,16,17,18,0,13,14,22,19]
private def j539 : V → V := ![3,1,4,9,10,0,5,7,6,0,2,0,0,19,20,18,16,15,17,21,23,13,22,14]
private def j540 : V → V := ![9,1,2,0,10,0,11,5,7,3,4,0,0,0,21,0,0,13,15,18,0,19,16,17]
private def j541 : V → V := ![4,1,3,2,0,5,0,7,6,10,9,0,0,13,23,15,16,18,17,21,20,19,22,14]
private def j542 : V → V := ![3,1,10,0,2,11,0,5,7,9,4,0,0,21,0,13,0,0,15,17,19,0,16,18]
private def j543 : V → V := ![0,1,2,3,4,5,6,0,8,9,10,0,0,13,14,15,16,17,18,19,20,21,22,23]
private def j544 : V → V := ![0,1,2,3,4,5,6,7,0,9,10,0,0,13,14,15,16,17,18,19,20,21,22,23]
private def j545 : V → V := ![3,1,4,9,2,11,7,5,0,0,10,0,0,19,17,13,0,15,0,0,21,18,16,0]
private def j546 : V → V := ![4,1,3,2,0,5,8,7,6,0,9,0,0,13,23,15,16,18,17,21,20,19,22,14]
private def j547 : V → V := ![9,1,4,3,2,6,5,7,8,0,10,0,0,14,13,17,16,0,18,0,0,20,22,19]
private def j548 : V → V := ![0,1,2,3,4,5,6,7,8,9,0,0,0,13,14,15,16,17,18,19,20,21,22,23]
private def j549 : V → V := ![2,1,3,4,9,6,8,7,5,10,0,0,0,14,19,17,16,18,0,20,0,0,22,13]
private def j550 : V → V := ![23,22,21,20,19,18,17,16,15,14,13,0,0,0,9,8,7,6,5,4,3,2,1,0]
private def j551 : V → V := ![20,22,0,0,13,0,17,16,18,14,19,0,0,0,2,5,7,6,8,3,4,9,1,10]
private def j552 : V → V := ![13,22,23,21,20,15,18,16,17,19,14,0,0,0,0,5,7,8,6,9,4,3,1,2]
private def j553 : V → V := ![14,22,13,0,0,17,0,16,18,20,19,0,0,2,0,6,7,5,8,10,9,4,1,3]
private def j554 : V → V := ![19,22,14,13,23,18,17,16,15,21,20,0,0,3,2,0,7,6,5,0,10,9,1,4]
private def j555 : V → V := ![0,16,19,17,0,0,13,0,15,21,18,0,0,9,2,0,5,11,7,0,10,3,1,4]
private def j556 : V → V := ![13,22,14,19,20,15,17,16,18,21,23,0,0,4,9,5,0,6,8,10,0,2,1,3]
private def j557 : V → V := ![14,22,19,20,21,17,18,16,15,23,13,0,0,9,10,6,7,0,5,0,2,3,1,4]
private def j558 : V → V := ![19,16,0,18,21,13,0,0,15,0,17,0,0,3,10,11,5,0,7,0,2,9,1,4]
private def j559 : V → V := ![21,22,20,19,14,17,15,16,18,13,23,0,0,9,4,6,7,5,0,3,2,0,1,10]
private def j560 : V → V := ![19,16,17,0,21,13,15,0,0,18,0,0,0,2,0,11,5,7,0,10,3,4,1,9]
private def j561 : V → V := ![13,22,14,19,20,15,17,16,18,21,23,0,0,4,9,5,7,6,8,0,0,2,1,3]
private def j562 : V → V := ![14,22,19,20,0,17,18,16,0,0,13,0,0,9,10,6,7,8,5,0,2,3,1,4]
private def j563 : V → V := ![23,22,13,14,19,18,15,16,17,20,21,0,0,3,4,8,7,5,6,9,0,0,1,2]
private def j564 : V → V := ![13,22,14,19,20,0,17,16,18,0,0,0,0,4,9,5,7,6,8,10,0,2,1,3]
private def j565 : V → V := ![20,22,19,14,13,15,18,16,17,23,21,0,0,4,3,5,7,8,6,2,0,0,1,9]
private def j566 : V → V := ![0,22,20,19,14,17,0,16,18,13,0,0,0,9,4,6,7,5,8,3,2,0,1,10]
private def j567 : V → V := ![20,22,21,23,13,15,17,16,18,14,19,0,0,0,2,5,7,6,8,3,4,9,0,10]
private def j568 : V → V := ![20,22,21,23,13,15,17,16,18,14,19,0,0,0,2,5,7,6,8,3,4,9,1,0]
private def j569 : V → V := ![0,0,2,3,4,5,6,7,0,9,10,11,12,13,14,15,16,17,18,19,20,21,0,23]
private def j570 : V → V := ![0,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,0,17,18,19,20,21,0,23]
private def j571 : V → V := ![0,1,3,4,0,6,5,11,8,2,0,12,7,14,15,21,16,13,19,23,17,20,22,18]
private def j572 : V → V := ![0,0,0,4,9,5,8,12,6,2,3,7,11,15,19,20,16,23,14,17,13,18,22,21]
private def j573 : V → V := ![0,0,0,9,4,5,8,7,6,3,2,12,11,20,19,15,16,18,17,14,13,23,22,21]
private def j574 : V → V := ![2,0,9,0,3,5,8,11,6,4,0,12,7,20,18,13,16,19,21,14,15,23,22,17]
private def j575 : V → V := ![0,0,2,9,0,6,5,11,8,3,4,7,12,17,20,21,16,13,19,18,14,15,22,23]
private def j576 : V → V := ![10,0,0,2,9,0,7,5,11,4,3,8,6,23,17,20,22,15,13,19,14,18,16,21]
private def j577 : V → V := ![0,0,10,9,2,0,7,8,11,3,4,5,6,0,17,0,0,18,19,13,0,15,16,21]
private def j578 : V → V := ![0,0,10,3,4,7,0,5,11,9,2,8,6,18,14,15,22,20,13,19,17,23,16,21]
private def j579 : V → V := ![0,0,10,3,4,7,0,5,11,9,2,8,6,18,0,15,0,0,13,19,17,0,16,21]
private def j580 : V → V := ![10,0,0,4,9,5,8,0,6,2,3,7,11,15,19,20,16,23,14,17,13,18,22,21]
private def j581 : V → V := ![0,0,10,3,2,8,5,0,6,9,4,7,11,18,13,0,16,0,0,17,19,15,0,21]
private def j582 : V → V := ![0,0,2,9,4,7,11,5,0,3,10,6,8,17,19,15,22,13,20,14,18,21,16,23]
private def j583 : V → V := ![0,0,2,9,4,7,11,5,0,3,10,6,8,17,19,15,0,13,0,0,18,21,16,0]
private def j584 : V → V := ![2,0,0,4,3,5,6,11,8,0,9,7,12,15,14,13,16,21,19,18,20,17,22,23]
private def j585 : V → V := ![0,0,2,3,4,5,6,7,8,9,0,11,12,13,14,15,16,17,18,19,20,21,22,23]
private def j586 : V → V := ![0,0,10,9,4,5,8,7,6,3,2,0,11,20,19,15,16,18,17,14,13,23,22,21]
private def j587 : V → V := ![0,0,10,9,4,5,8,7,6,3,2,0,11,0,19,15,16,18,17,0,13,0,0,21]
private def j588 : V → V := ![0,0,2,3,4,5,6,7,8,9,10,11,0,13,14,15,16,17,18,19,20,21,22,23]
private def j589 : V → V := ![0,0,2,3,4,5,6,7,8,9,10,11,0,13,0,15,16,17,18,19,0,21,0,0]
private def j590 : V → V := ![10,0,0,2,3,8,5,7,6,4,9,12,11,0,13,18,16,15,17,14,19,20,22,21]
private def j591 : V → V := ![3,0,4,0,2,5,8,11,6,9,10,7,12,15,0,13,16,19,21,17,20,18,22,14]
private def j592 : V → V := ![0,0,10,3,2,8,5,12,6,9,4,7,11,18,13,0,16,20,14,17,19,15,22,21]
private def j593 : V → V := ![0,0,2,9,4,7,11,5,12,3,10,6,8,17,19,15,0,13,20,14,18,21,16,23]
private def j594 : V → V := ![9,0,4,3,10,0,0,5,0,0,2,6,8,14,18,20,0,15,13,21,23,17,16,19]
private def j595 : V → V := ![10,0,0,4,9,5,8,12,6,2,3,7,11,15,19,20,16,0,14,17,13,18,22,21]
private def j596 : V → V := ![9,0,4,0,10,5,6,12,8,3,2,7,11,15,21,20,16,14,0,18,13,17,22,19]
private def j597 : V → V := ![10,0,9,4,0,11,7,6,12,2,3,8,5,19,15,21,22,17,14,0,13,18,16,20]
private def j598 : V → V := ![3,0,4,9,10,8,5,7,6,0,2,11,12,19,20,18,16,15,17,21,0,13,22,14]
private def j599 : V → V := ![0,0,10,9,4,5,8,7,6,3,2,12,11,20,19,15,16,18,17,14,13,0,22,21]
private def j600 : V → V := ![0,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,0,23]
private def j601 : V → V := ![0,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,0]
private def j602 : V → V := ![0,0,2,3,8,5,7,6,4,9,12,11,10,13,18,16,15,17,14,19,20,22,21,0]
private def j603 : V → V := ![0,1,9,2,0,6,8,11,5,4,3,7,0,17,23,21,16,19,13,15,14,18,22,20]
private def j604 : V → V := ![0,1,2,3,4,5,6,7,8,9,10,11,0,13,14,0,16,17,18,19,20,0,22,0]
private def j605 : V → V := ![9,1,0,0,2,6,8,7,5,3,4,11,0,21,23,17,16,18,15,13,14,19,22,20]
private def j606 : V → V := ![2,1,0,10,9,6,5,7,8,4,3,11,0,0,20,17,16,0,18,19,14,13,22,0]
private def j607 : V → V := ![2,1,0,0,9,6,5,7,8,4,3,11,0,21,20,17,16,15,18,19,14,13,22,23]
private def j608 : V → V := ![9,1,10,0,2,6,8,7,5,3,4,11,0,0,0,17,16,18,0,13,14,19,22,20]
private def j609 : V → V := ![0,1,2,9,0,6,5,11,8,3,4,7,0,17,20,21,16,13,19,18,14,15,22,23]
private def j610 : V → V := ![1,4,7,2,0,9,8,3,11,10,5,6,0,17,0,0,19,18,13,0,20,16,14,22]
private def j611 : V → V := ![3,1,4,9,10,0,5,7,6,0,2,11,0,19,20,18,16,15,17,21,23,13,22,14]
private def j612 : V → V := ![10,1,3,4,9,0,11,5,7,2,0,6,0,0,19,0,0,13,15,17,0,21,16,18]
private def j613 : V → V := ![3,1,4,0,2,5,0,11,6,9,10,7,0,15,23,13,16,19,21,17,20,18,22,14]
private def j614 : V → V := ![3,1,10,0,2,11,0,5,7,9,4,6,0,21,0,13,0,0,15,17,19,0,16,18]
private def j615 : V → V := ![2,1,0,4,3,5,6,0,8,10,9,7,0,15,14,13,16,21,19,18,20,17,22,23]
private def j616 : V → V := ![0,1,2,3,4,5,6,7,0,9,10,11,0,13,14,15,16,17,18,19,20,21,22,23]
private def j617 : V → V := ![2,1,0,10,3,11,7,5,0,4,9,6,0,21,18,13,0,15,0,0,19,17,16,0]
private def j618 : V → V := ![2,1,0,4,3,5,6,11,8,0,9,7,0,15,14,13,16,21,19,18,20,17,22,23]
private def j619 : V → V := ![3,1,4,9,10,8,5,7,6,0,2,11,0,19,20,18,16,0,17,0,0,13,22,14]
private def j620 : V → V := ![0,1,2,3,4,5,6,7,8,9,0,11,0,13,14,15,16,17,18,19,20,21,22,23]
private def j621 : V → V := ![1,4,7,10,5,8,9,6,11,2,0,3,0,18,20,16,19,17,0,13,0,0,14,22]
private def j622 : V → V := ![0,1,2,3,4,5,6,7,8,9,10,0,0,13,14,15,16,17,18,19,20,21,22,23]
private def j623 : V → V := ![3,0,2,1,12,4,7,6,5,9,8,10,0,0,22,14,15,17,16,20,19,18,21,13]
private def j624 : V → V := ![10,1,0,0,3,0,5,7,6,4,9,0,0,0,13,18,16,15,17,14,19,20,22,21]
private def j625 : V → V := ![3,1,4,0,2,5,8,11,6,9,10,7,0,15,0,13,16,19,21,17,20,18,22,14]
private def j626 : V → V := ![18,20,17,0,0,13,0,14,15,21,19,23,0,2,0,3,5,6,4,0,11,8,12,7]
private def j627 : V → V := ![0,1,10,3,2,8,5,12,6,9,4,7,0,18,13,0,16,20,14,17,19,15,22,21]
private def j628 : V → V := ![0,1,10,3,0,0,5,0,6,9,4,7,0,18,13,0,16,20,14,17,19,15,22,21]
private def j629 : V → V := ![0,1,12,3,7,4,10,5,2,9,11,6,0,14,18,15,0,20,13,17,19,21,16,23]
private def j630 : V → V := ![3,0,2,9,8,7,4,10,5,1,12,6,0,17,19,18,15,0,20,16,22,14,21,13]
private def j631 : V → V := ![10,1,0,4,9,5,0,0,6,0,3,7,0,15,19,20,16,0,14,17,13,18,22,21]
private def j632 : V → V := ![8,0,9,2,3,7,5,10,4,12,1,6,0,17,13,18,15,20,0,14,22,16,21,19]
private def j633 : V → V := ![9,1,4,0,10,5,6,0,0,3,0,7,0,15,21,20,16,14,0,18,13,17,22,19]
private def j634 : V → V := ![8,0,9,12,1,5,7,6,4,2,3,10,0,20,22,16,15,17,14,0,13,18,21,19]
private def j635 : V → V := ![4,1,9,10,0,5,6,7,0,0,3,0,0,20,21,15,16,17,18,0,13,14,22,19]
private def j636 : V → V := ![3,1,4,9,10,8,5,7,6,0,2,11,0,19,20,18,16,15,17,21,0,13,22,14]
private def j637 : V → V := ![17,20,18,19,21,0,13,14,15,0,0,23,0,8,11,6,5,3,4,0,0,2,12,7]
private def j638 : V → V := ![0,1,10,9,4,5,8,7,6,3,2,12,0,20,19,15,16,18,17,14,13,0,22,21]
private def j639 : V → V := ![0,1,10,9,4,5,0,7,6,3,0,0,0,20,19,15,16,18,17,14,13,0,22,21]
private def j640 : V → V := ![0,1,2,3,4,5,6,7,8,9,10,11,0,13,14,15,16,17,18,19,20,21,0,23]
private def j641 : V → V := ![0,1,2,3,4,5,6,7,8,9,10,11,0,13,14,15,16,17,18,19,20,21,22,0]
private def j642 : V → V := ![0,20,0,17,18,13,15,14,0,19,21,23,0,2,7,3,5,4,6,8,11,0,12,0]
private def j643 : V → V := ![0,1,3,2,9,5,6,12,8,4,0,11,7,13,17,20,16,14,23,19,15,21,22,18]
private def j644 : V → V := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,0,16,17,18,19,20,0,22,0]
private def j645 : V → V := ![0,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
private def j646 : V → V := ![3,1,0,9,2,5,6,11,8,0,4,12,7,20,17,13,16,21,19,23,15,14,22,18]
private def j647 : V → V := ![1,2,0,4,8,5,11,6,3,10,12,7,9,0,19,16,13,0,14,18,20,22,17,0]
private def j648 : V → V := ![4,1,9,0,0,5,6,7,8,2,3,12,11,20,21,15,16,17,18,23,13,14,22,19]
private def j649 : V → V := ![3,1,2,0,10,8,6,7,5,9,4,12,11,0,0,18,16,17,0,20,19,14,22,13]
private def j650 : V → V := ![9,1,4,0,0,5,6,12,8,3,2,7,11,15,21,20,16,14,23,18,13,17,22,19]
private def j651 : V → V := ![1,2,12,4,0,3,5,9,11,10,8,6,7,14,0,0,13,20,19,0,18,16,17,22]
private def j652 : V → V := ![9,1,4,3,10,0,7,5,11,0,2,6,8,14,18,20,22,15,13,21,23,17,16,19]
private def j653 : V → V := ![0,1,10,3,4,7,0,5,11,9,2,8,6,18,14,15,22,20,13,19,17,23,16,21]
private def j654 : V → V := ![9,1,4,0,10,5,6,0,8,3,2,7,11,15,21,20,16,14,23,18,13,17,22,19]
private def j655 : V → V := ![0,1,2,9,4,7,11,5,0,3,10,6,8,17,19,15,22,13,20,14,18,21,16,23]
private def j656 : V → V := ![2,1,0,4,3,5,6,11,8,0,9,7,12,15,14,13,16,21,19,18,20,17,22,23]
private def j657 : V → V := ![3,1,2,9,4,6,8,12,5,0,10,7,11,17,19,14,16,0,20,0,0,18,22,13]
private def j658 : V → V := ![0,1,2,3,4,5,6,7,8,9,0,11,12,13,14,15,16,17,18,19,20,21,22,23]
private def j659 : V → V := ![1,2,12,10,8,5,3,6,11,4,0,9,7,20,18,16,13,14,0,19,0,0,17,22]
private def j660 : V → V := ![0,1,10,9,4,5,8,7,6,3,2,0,11,20,19,15,16,18,17,14,13,23,22,21]
private def j661 : V → V := ![0,1,2,3,4,5,6,7,8,9,10,11,0,13,14,15,16,17,18,19,20,21,22,23]
private def j662 : V → V := ![12,0,1,2,3,4,5,6,7,8,9,10,11,0,13,14,15,16,17,18,19,20,21,22]
private def j663 : V → V := ![10,1,0,0,3,0,5,7,6,4,9,0,11,0,13,18,16,15,17,14,19,20,22,21]
private def j664 : V → V := ![3,0,8,1,2,5,4,11,7,9,12,6,10,16,0,13,15,19,22,17,20,14,21,18]
private def j665 : V → V := ![4,1,3,0,0,5,0,7,6,10,9,11,0,13,0,15,16,18,17,21,20,19,22,14]
private def j666 : V → V := ![0,1,10,3,2,8,5,12,6,9,4,7,11,18,13,0,16,20,14,17,19,15,22,21]
private def j667 : V → V := ![0,1,10,3,0,0,5,0,6,9,4,7,11,18,13,0,16,20,14,17,19,15,22,21]
private def j668 : V → V := ![0,1,12,3,7,4,10,5,2,9,11,6,8,14,18,15,0,20,13,17,19,21,16,23]
private def j669 : V → V := ![12,0,1,8,9,5,4,10,7,2,3,6,11,16,19,20,15,0,18,17,13,14,21,22]
private def j670 : V → V := ![10,1,0,4,9,5,0,0,6,0,3,7,11,15,19,20,16,0,14,17,13,18,22,21]
private def j671 : V → V := ![9,0,8,1,12,5,7,10,4,3,2,6,11,16,22,20,15,18,0,14,13,17,21,19]
private def j672 : V → V := ![9,1,4,0,10,5,6,0,0,3,0,7,11,15,21,20,16,14,0,18,13,17,22,19]
private def j673 : V → V := ![12,0,3,8,1,7,5,11,4,2,9,10,6,18,16,22,15,13,19,0,17,20,21,14]
private def j674 : V → V := ![4,1,9,10,0,5,6,7,0,0,3,0,11,20,21,15,16,17,18,0,13,14,22,19]
private def j675 : V → V := ![3,0,8,9,12,4,5,6,7,1,2,11,10,19,20,14,15,16,17,22,0,13,21,18]
private def j676 : V → V := ![3,1,4,9,10,0,5,7,6,0,0,11,0,19,20,18,16,15,17,21,0,13,22,14]
private def j677 : V → V := ![0,1,10,9,4,5,8,7,6,3,2,12,11,20,19,15,16,18,17,14,13,0,22,21]
private def j678 : V → V := ![0,1,10,9,4,5,0,7,6,3,0,0,11,20,19,15,16,18,17,14,13,0,22,21]
private def j679 : V → V := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,0,23]
private def j680 : V → V := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,0]
private def j681 : V → V := ![0,1,0,3,4,5,6,7,0,9,10,11,0,13,14,15,16,17,18,19,20,21,22,0]
private theorem z1040760_19 : Bound g1040760 19 := rel _ _ ![0,0,0,4,5,3,7,0,8,0,0,0,0,14,15,13,18,22,19,16,0,0,0,0] 19 (by decide +kernel) start19
private theorem z386429_18 : Bound g386429 18 := fun s h => Nat.le_trans (by decide : 18 ≤ 19) (rel g386429 g5104056 ![13,0,22,15,14,18,19,0,16,0,13,0,0,7,4,3,8,0,5,0,0,0,0,0] 19 (by decide +kernel) start19 s h)
private theorem z764901_18 : Bound g764901 18 := fun s h => Nat.le_trans (by decide : 18 ≤ 19) (rel g764901 g5104056 ![22,0,19,0,0,15,16,18,13,18,0,14,0,4,0,7,5,8,0,3,0,0,0,0] 19 (by decide +kernel) start19 s h)
private theorem z764901_19 : Bound g764901 19 := rel _ _ ![22,0,19,0,0,15,16,18,13,18,0,14,0,4,0,7,5,8,0,3,0,0,0,0] 19 (by decide +kernel) start19
private theorem z4553196_19 : Bound g4553196 19 := rel _ _ ![0,0,22,15,0,18,19,13,16,0,0,18,14,7,4,0,8,0,5,0,0,0,3,0] 19 (by decide +kernel) start19
private theorem z386429_19 : Bound g386429 19 := rel _ _ ![13,0,22,15,14,18,19,0,16,0,13,0,0,7,4,3,8,0,5,0,0,0,0,0] 19 (by decide +kernel) start19
private theorem z2089336_19 : Bound g2089336 19 := rel _ _ ![0,0,0,4,5,3,7,0,8,0,0,0,0,14,15,13,18,22,19,16,14,0,0,0] 19 (by decide +kernel) start19
private theorem z1991672_19 : Bound g1991672 19 := rel _ _ ![0,0,0,15,19,22,14,13,16,18,0,0,0,7,4,0,0,3,5,8,7,0,0,0] 19 (by decide +kernel) start19
private theorem z778878_19 : Bound g778878 19 := rel _ _ ![0,22,19,14,13,15,18,0,0,16,0,0,0,4,3,5,7,8,0,5,0,0,0,0] 19 (by decide +kernel) start19
private theorem z5234936_20 : Bound g5234936 20 := one g5234936 22 false 18 128 8200 (by decide +kernel) (by decide +kernel) (low g5234936 22 j0 z1040760_19 (by decide +kernel))
private theorem z1026552_20 : Bound g1026552 20 := one g1026552 17 false 18 64 8200 (by decide +kernel) (by decide +kernel) (low g1026552 17 j1 z1040760_19 (by decide +kernel))
private theorem z1040633_20 : Bound g1040633 20 := one g1040633 0 false 18 32768 8200 (by decide +kernel) (by decide +kernel) (low g1040633 0 j0 z1040760_19 (by decide +kernel))
private theorem z4448764_20 : Bound g4448764 20 := one g4448764 22 false 18 128 8196 (by decide +kernel) (by decide +kernel) (low g4448764 22 j2 z1040760_19 (by decide +kernel))
private theorem z4122872_19 : Bound g4122872 19 := one g4122872 6 false 17 16384 8200 (by decide +kernel) (by decide +kernel) (low g4122872 6 j3 z386429_18 (by decide +kernel))
private theorem z6283960_19 : Bound g6283960 19 := rel _ _ ![0,0,0,4,3,8,0,7,0,5,0,0,0,19,14,18,19,15,15,13,16,0,22,0] 19 (by decide +kernel) start19
private theorem z2089788_19 : Bound g2089788 19 := rel _ _ ![0,0,7,5,3,4,0,0,8,7,0,0,0,15,13,14,19,22,16,18,15,0,0,0] 19 (by decide +kernel) start19
private theorem z4186744_19 : Bound g4186744 19 := rel _ _ ![0,0,0,7,8,4,3,0,0,5,0,0,0,15,18,19,14,13,22,16,15,13,0,0] 19 (by decide +kernel) start19
private theorem z4121464_19 : Bound g4121464 19 := rel _ _ ![0,0,0,3,8,5,7,0,4,4,0,0,0,13,18,16,0,15,14,19,15,22,0,0] 19 (by decide +kernel) start19
private theorem z2089658_19 : Bound g2089658 19 := rel _ _ ![0,7,0,4,3,7,0,8,0,5,0,0,0,15,14,18,22,16,19,13,15,0,0,0] 19 (by decide +kernel) start19
private theorem z4553212_20 : Bound g4553212 20 := one g4553212 2 false 18 8192 8200 (by decide +kernel) (by decide +kernel) (low g4553212 2 j4 z4553196_19 (by decide +kernel))
private theorem z2089788_20 : Bound g2089788 20 := one g2089788 2 false 18 8192 8200 (by decide +kernel) (by decide +kernel) (low g2089788 2 j5 z764901_19 (by decide +kernel))
private theorem z4122872_20 : Bound g4122872 20 := one g4122872 6 false 18 16384 8200 (by decide +kernel) (by decide +kernel) (low g4122872 6 j3 z386429_19 (by decide +kernel))
private theorem z764909_20 : Bound g764909 20 := one g764909 3 false 18 8192 32769 (by decide +kernel) (by decide +kernel) (low g764909 3 j6 z764901_19 (by decide +kernel))
private theorem z1993212_20 : Bound g1993212 20 := one g1993212 20 false 18 32 8196 (by decide +kernel) (by decide +kernel) (low g1993212 20 j7 z4553196_19 (by decide +kernel))
private theorem z3123929_20 : Bound g3123929 20 := one g3123929 16 false 18 64 32769 (by decide +kernel) (by decide +kernel) (low g3123929 16 j8 z1991672_19 (by decide +kernel))
private theorem z2056830_20 : Bound g2056830 20 := one g2056830 18 false 18 8 65538 (by decide +kernel) (by decide +kernel) (low g2056830 18 j9 z778878_19 (by decide +kernel))
private theorem z2089596_20 : Bound g2089596 20 := one g2089596 2 false 18 8192 8200 (by decide +kernel) (by decide +kernel) (low g2089596 2 j10 z764901_19 (by decide +kernel))
private theorem z3139801_20 : Bound g3139801 20 := one g3139801 0 false 18 32768 8200 (by decide +kernel) (by decide +kernel) (low g3139801 0 j11 z4553196_19 (by decide +kernel))
private theorem z4977648_21 : Bound g4977648 21 := one g4977648 13 false 19 32 16400 (by decide +kernel) (by decide +kernel) (low g4977648 13 j12 z1026552_20 (by decide +kernel))
private theorem z1026556_21 : Bound g1026556 21 := one g1026556 2 false 19 8192 8200 (by decide +kernel) (by decide +kernel) (low g1026556 2 j13 z1026552_20 (by decide +kernel))
private theorem z6283704_21 : Bound g6283704 21 := one g6283704 17 false 19 128 8200 (by decide +kernel) (by decide +kernel) (low g6283704 17 j14 z5234936_20 (by decide +kernel))
private theorem z4450812_21 : Bound g4450812 21 := one g4450812 11 false 19 8192 8196 (by decide +kernel) (by decide +kernel) (low g4450812 11 j15 z4448764_20 (by decide +kernel))
private theorem z7334072_21 : Bound g7334072 21 := one g7334072 17 false 19 128 8200 (by decide +kernel) (by decide +kernel) (low g7334072 17 j16 z5234936_20 (by decide +kernel))
private theorem z2089940_22 : Bound g2089940 22 := by
  apply two g2089940 13 20 4 131076 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g2089940 13 j17 z1040633_20 (by decide +kernel))
  · exact (high g2089940 13 [2] 16400 j18 z1040760_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z1997804_20 : Bound g1997804 20 := one g1997804 5 false 18 8192 8196 (by decide +kernel) (by decide +kernel) (low g1997804 5 j19 z2089788_19 (by decide +kernel))
private theorem z4122488_20 : Bound g4122488 20 := one g4122488 3 false 18 8192 16400 (by decide +kernel) (by decide +kernel) (low g4122488 3 j20 z4121464_19 (by decide +kernel))
private theorem z4121468_20 : Bound g4121468 20 := one g4121468 2 false 18 8192 8200 (by decide +kernel) (by decide +kernel) (low g4121468 2 j21 z4121464_19 (by decide +kernel))
private theorem z4122173_20 : Bound g4122173 20 := one g4122173 0 false 18 32768 8196 (by decide +kernel) (by decide +kernel) (low g4122173 0 j22 z4121464_19 (by decide +kernel))
private theorem z3058677_20 : Bound g3058677 20 := one g3058677 4 false 18 32768 32769 (by decide +kernel) (by decide +kernel) (low g3058677 4 j23 z2089788_19 (by decide +kernel))
private theorem z1997804_21 : Bound g1997804 21 := one g1997804 5 false 19 8192 8196 (by decide +kernel) (by decide +kernel) (low g1997804 5 j19 z2089788_20 (by decide +kernel))
private theorem z719868_21 : Bound g719868 21 := one g719868 2 false 19 8192 8200 (by decide +kernel) (by decide +kernel) (low g719868 2 j24 z4553212_20 (by decide +kernel))
private theorem z4123384_21 : Bound g4123384 21 := one g4123384 3 false 19 8192 16400 (by decide +kernel) (by decide +kernel) (low g4123384 3 j25 z4122872_20 (by decide +kernel))
private theorem z1997308_21 : Bound g1997308 21 := one g1997308 5 false 19 8192 8196 (by decide +kernel) (by decide +kernel) (low g1997308 5 j26 z1993212_20 (by decide +kernel))
private theorem z3058677_21 : Bound g3058677 21 := one g3058677 4 false 19 32768 32769 (by decide +kernel) (by decide +kernel) (low g3058677 4 j23 z2089788_20 (by decide +kernel))
private theorem z717821_21 : Bound g717821 21 := one g717821 0 false 19 32768 8196 (by decide +kernel) (by decide +kernel) (low g717821 0 j27 z764909_20 (by decide +kernel))
private theorem z2057086_21 : Bound g2057086 21 := one g2057086 5 false 19 8192 65538 (by decide +kernel) (by decide +kernel) (low g2057086 5 j28 z2056830_20 (by decide +kernel))
private theorem z4125548_21 : Bound g4125548 21 := one g4125548 15 false 19 32 8196 (by decide +kernel) (by decide +kernel) (low g4125548 15 j29 z3123929_20 (by decide +kernel))
private theorem z4979192_22 : Bound g4979192 22 := one g4979192 6 false 20 16384 8200 (by decide +kernel) (by decide +kernel) (low g4979192 6 j30 z4977648_21 (by decide +kernel))
private theorem z5239288_22 : Bound g5239288 22 := one g5239288 22 true 20 128 8200 (by decide +kernel) (by decide +kernel) (high g5239288 22 [7,12] 8200 j31 z1040760_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z1027068_22 : Bound g1027068 22 := one g1027068 2 false 20 8192 8200 (by decide +kernel) (by decide +kernel) (low g1027068 2 j32 z1026556_21 (by decide +kernel))
private theorem z8381168_22 : Bound g8381168 22 := one g8381168 13 false 20 32 16400 (by decide +kernel) (by decide +kernel) (low g8381168 13 j33 z6283704_21 (by decide +kernel))
private theorem z6251512_22 : Bound g6251512 22 := one g6251512 13 false 20 8 16392 (by decide +kernel) (by decide +kernel) (low g6251512 13 j34 z4977648_21 (by decide +kernel))
private theorem z3123931_22 : Bound g3123931 22 := by
  apply two g3123931 1 20 65536 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g3123931 1 j35 z3123929_20 (by decide +kernel))
  · exact (high g3123931 1 [16] 32769 j8 z1991672_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z4187960_22 : Bound g4187960 22 := by
  apply two g4187960 17 20 512 8200 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g4187960 17 j36 z2089596_20 (by decide +kernel))
  · exact (high g4187960 17 [9] 8200 j37 z764901_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8380664_22 : Bound g8380664 22 := one g8380664 20 false 20 32 8200 (by decide +kernel) (by decide +kernel) (low g8380664 20 j38 z7334072_21 (by decide +kernel))
private theorem z4188888_22 : Bound g4188888 22 := by
  apply two g4188888 20 20 512 8200 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g4188888 20 j39 z3139801_20 (by decide +kernel))
  · exact (high g4188888 20 [9] 8200 j11 z4553196_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z7332316_22 : Bound g7332316 22 := one g7332316 2 false 20 8192 8200 (by decide +kernel) (by decide +kernel) (low g7332316 2 j40 z7334072_21 (by decide +kernel))
private theorem z6284244_23 : Bound g6284244 23 := one g6284244 22 false 21 128 8196 (by decide +kernel) (by decide +kernel) (low g6284244 22 j41 z2089940_22 (by decide +kernel))
private theorem z7334107_21 : Bound g7334107 21 := one g7334107 0 false 19 32768 65538 (by decide +kernel) (by decide +kernel) (low g7334107 0 j42 z3058677_20 (by decide +kernel))
private theorem z1997820_22 : Bound g1997820 22 := one g1997820 2 false 20 8192 8200 (by decide +kernel) (by decide +kernel) (low g1997820 2 j43 z1997804_21 (by decide +kernel))
private theorem z719869_22 : Bound g719869 22 := one g719869 0 false 20 32768 8196 (by decide +kernel) (by decide +kernel) (low g719869 0 j44 z719868_21 (by decide +kernel))
private theorem z4979704_22 : Bound g4979704 22 := one g4979704 3 true 20 8192 16400 (by decide +kernel) (by decide +kernel) (high g4979704 3 [13,14] 32784 j45 z764901_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z3124205_22 : Bound g3124205 22 := one g3124205 3 true 20 8192 32769 (by decide +kernel) (by decide +kernel) (high g3124205 3 [13,18] 32769 j46 z4553196_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z4187001_22 : Bound g4187001 22 := one g4187001 21 true 20 1 32769 (by decide +kernel) (by decide +kernel) (high g4187001 21 [0,6] 8200 j5 z764901_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem a4122237_22_0 : ∀ s, Pays (ev g4122237) 0 s → 22 ≤ s := arms g4122237 0 22 20 0 (low g4122237 0 j47 z4122488_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_2 : ∀ s, Pays (ev g4122237) 2 s → 22 ≤ s := arms g4122237 2 22 20 0 (low g4122237 2 j48 z4122488_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_3 : ∀ s, Pays (ev g4122237) 3 s → 22 ≤ s := arms g4122237 3 22 20 0 (low g4122237 3 j49 z4121468_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_4 : ∀ s, Pays (ev g4122237) 4 s → 22 ≤ s := arms g4122237 4 22 20 0 (low g4122237 4 j50 z4121468_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_5 : ∀ s, Pays (ev g4122237) 5 s → 22 ≤ s := arms g4122237 5 22 20 0 (low g4122237 5 j51 z4122173_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_6 : ∀ s, Pays (ev g4122237) 6 s → 22 ≤ s := arms g4122237 6 22 20 0 (low g4122237 6 j52 z4122173_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_9 : ∀ s, Pays (ev g4122237) 9 s → 22 ≤ s := arms g4122237 9 22 20 0 (low g4122237 9 j53 z4121468_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_10 : ∀ s, Pays (ev g4122237) 10 s → 22 ≤ s := arms g4122237 10 22 20 0 (low g4122237 10 j54 z4121468_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_13 : ∀ s, Pays (ev g4122237) 13 s → 22 ≤ s := arms g4122237 13 22 20 0 (low g4122237 13 j55 z4121468_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_14 : ∀ s, Pays (ev g4122237) 14 s → 22 ≤ s := arms g4122237 14 22 20 0 (low g4122237 14 j56 z4122173_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_15 : ∀ s, Pays (ev g4122237) 15 s → 22 ≤ s := arms g4122237 15 22 20 0 (low g4122237 15 j57 z4121468_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_17 : ∀ s, Pays (ev g4122237) 17 s → 22 ≤ s := arms g4122237 17 22 20 0 (low g4122237 17 j58 z4121468_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_18 : ∀ s, Pays (ev g4122237) 18 s → 22 ≤ s := arms g4122237 18 22 20 0 (low g4122237 18 j59 z4122488_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_19 : ∀ s, Pays (ev g4122237) 19 s → 22 ≤ s := arms g4122237 19 22 20 0 (low g4122237 19 j60 z4122488_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_20 : ∀ s, Pays (ev g4122237) 20 s → 22 ≤ s := arms g4122237 20 22 20 0 (low g4122237 20 j61 z4122173_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4122237_22_21 : ∀ s, Pays (ev g4122237) 21 s → 22 ≤ s := arms g4122237 21 22 20 0 (low g4122237 21 j62 z4121468_20 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem z4122237_22 : Bound g4122237 22 := by
  apply fan g4122237 22 ⟨0,depOf _ 0 32768 (by decide +kernel)⟩ ?_ nf4122237 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 8196 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g4122237) (active _ _ dep))
    · exact ncOf _ 2 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (7 : V) ∉ raw g4122237) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (8 : V) ∉ raw g4122237) (active _ _ dep))
    · exact ncOf _ 9 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (11 : V) ∉ raw g4122237) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g4122237) (active _ _ dep))
    · exact ncOf _ 13 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 2097153 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g4122237) (active _ _ dep))
    · exact ncOf _ 17 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g4122237) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g4122237) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact a4122237_22_0
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g4122237) mem)
    · exact a4122237_22_2
    · exact a4122237_22_3
    · exact a4122237_22_4
    · exact a4122237_22_5
    · exact a4122237_22_6
    · exact False.elim ((by decide +kernel : (7 : V) ∉ raw g4122237) mem)
    · exact False.elim ((by decide +kernel : (8 : V) ∉ raw g4122237) mem)
    · exact a4122237_22_9
    · exact a4122237_22_10
    · exact False.elim ((by decide +kernel : (11 : V) ∉ raw g4122237) mem)
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g4122237) mem)
    · exact a4122237_22_13
    · exact a4122237_22_14
    · exact a4122237_22_15
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g4122237) mem)
    · exact a4122237_22_17
    · exact a4122237_22_18
    · exact a4122237_22_19
    · exact a4122237_22_20
    · exact a4122237_22_21
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g4122237) mem)
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g4122237) mem)
private theorem z1998332_22 : Bound g1998332 22 := one g1998332 2 false 20 8192 8200 (by decide +kernel) (by decide +kernel) (low g1998332 2 j63 z1997308_21 (by decide +kernel))
private theorem z6285816_23 : Bound g6285816 23 := one g6285816 17 true 21 64 8200 (by decide +kernel) (by decide +kernel) (high g6285816 17 [6,7] 8200 j64 z5234936_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z4979704_23 : Bound g4979704 23 := one g4979704 3 false 21 8192 16400 (by decide +kernel) (by decide +kernel) (low g4979704 3 j65 z4979192_22 (by decide +kernel))
private theorem a4124408_23_3 : ∀ s, Pays (ev g4124408) 3 s → 23 ≤ s := arms g4124408 3 23 21 0 (low g4124408 3 j66 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_4 : ∀ s, Pays (ev g4124408) 4 s → 23 ≤ s := arms g4124408 4 23 21 0 (low g4124408 4 j67 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_5 : ∀ s, Pays (ev g4124408) 5 s → 23 ≤ s := arms g4124408 5 23 21 0 (low g4124408 5 j68 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_6 : ∀ s, Pays (ev g4124408) 6 s → 23 ≤ s := arms g4124408 6 23 21 0 (low g4124408 6 j69 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_7 : ∀ s, Pays (ev g4124408) 7 s → 23 ≤ s := arms g4124408 7 23 21 0 (low g4124408 7 j70 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_9 : ∀ s, Pays (ev g4124408) 9 s → 23 ≤ s := arms g4124408 9 23 21 0 (low g4124408 9 j71 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_10 : ∀ s, Pays (ev g4124408) 10 s → 23 ≤ s := arms g4124408 10 23 21 0 (low g4124408 10 j72 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_11 : ∀ s, Pays (ev g4124408) 11 s → 23 ≤ s := arms g4124408 11 23 21 0 (low g4124408 11 j73 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_13 : ∀ s, Pays (ev g4124408) 13 s → 23 ≤ s := arms g4124408 13 23 21 0 (low g4124408 13 j74 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_14 : ∀ s, Pays (ev g4124408) 14 s → 23 ≤ s := arms g4124408 14 23 21 0 (low g4124408 14 j75 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_15 : ∀ s, Pays (ev g4124408) 15 s → 23 ≤ s := arms g4124408 15 23 21 0 (low g4124408 15 j76 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_17 : ∀ s, Pays (ev g4124408) 17 s → 23 ≤ s := arms g4124408 17 23 21 0 (low g4124408 17 j77 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_18 : ∀ s, Pays (ev g4124408) 18 s → 23 ≤ s := arms g4124408 18 23 21 0 (low g4124408 18 j78 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_19 : ∀ s, Pays (ev g4124408) 19 s → 23 ≤ s := arms g4124408 19 23 21 0 (low g4124408 19 j79 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_20 : ∀ s, Pays (ev g4124408) 20 s → 23 ≤ s := arms g4124408 20 23 21 0 (low g4124408 20 j80 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a4124408_23_21 : ∀ s, Pays (ev g4124408) 21 s → 23 ≤ s := arms g4124408 21 23 21 0 (low g4124408 21 j81 z4123384_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem z4124408_23 : Bound g4124408 23 := by
  apply fan g4124408 23 ⟨3,depOf _ 3 8192 (by decide +kernel)⟩ ?_ nf4124408 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g4124408) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g4124408) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (2 : V) ∉ raw g4124408) (active _ _ dep))
    · exact ncOf _ 3 b 16400 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 8200 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (8 : V) ∉ raw g4124408) (active _ _ dep))
    · exact ncOf _ 9 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 8200 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g4124408) (active _ _ dep))
    · exact ncOf _ 13 b 16392 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 8200 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g4124408) (active _ _ dep))
    · exact ncOf _ 17 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 8200 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g4124408) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g4124408) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g4124408) mem)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g4124408) mem)
    · exact False.elim ((by decide +kernel : (2 : V) ∉ raw g4124408) mem)
    · exact a4124408_23_3
    · exact a4124408_23_4
    · exact a4124408_23_5
    · exact a4124408_23_6
    · exact a4124408_23_7
    · exact False.elim ((by decide +kernel : (8 : V) ∉ raw g4124408) mem)
    · exact a4124408_23_9
    · exact a4124408_23_10
    · exact a4124408_23_11
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g4124408) mem)
    · exact a4124408_23_13
    · exact a4124408_23_14
    · exact a4124408_23_15
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g4124408) mem)
    · exact a4124408_23_17
    · exact a4124408_23_18
    · exact a4124408_23_19
    · exact a4124408_23_20
    · exact a4124408_23_21
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g4124408) mem)
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g4124408) mem)
private theorem a1994748_23_2 : ∀ s, Pays (ev g1994748) 2 s → 23 ≤ s := arms g1994748 2 23 21 0 (low g1994748 2 j82 z1997804_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_3 : ∀ s, Pays (ev g1994748) 3 s → 23 ≤ s := arms g1994748 3 23 21 0 (low g1994748 3 j83 z1997308_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_4 : ∀ s, Pays (ev g1994748) 4 s → 23 ≤ s := arms g1994748 4 23 21 0 (low g1994748 4 j84 z3058677_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_5 : ∀ s, Pays (ev g1994748) 5 s → 23 ≤ s := arms g1994748 5 23 21 0 (low g1994748 5 j85 z3058677_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_6 : ∀ s, Pays (ev g1994748) 6 s → 23 ≤ s := arms g1994748 6 23 21 0 (low g1994748 6 j86 z3058677_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_7 : ∀ s, Pays (ev g1994748) 7 s → 23 ≤ s := arms g1994748 7 23 21 0 (low g1994748 7 j87 z1997804_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_8 : ∀ s, Pays (ev g1994748) 8 s → 23 ≤ s := arms g1994748 8 23 21 0 (low g1994748 8 j88 z1997804_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_9 : ∀ s, Pays (ev g1994748) 9 s → 23 ≤ s := arms g1994748 9 23 21 0 (low g1994748 9 j89 z1997308_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_10 : ∀ s, Pays (ev g1994748) 10 s → 23 ≤ s := arms g1994748 10 23 21 0 (low g1994748 10 j90 z3058677_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_11 : ∀ s, Pays (ev g1994748) 11 s → 23 ≤ s := arms g1994748 11 23 21 0 (low g1994748 11 j91 z1997804_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_13 : ∀ s, Pays (ev g1994748) 13 s → 23 ≤ s := arms g1994748 13 23 21 0 (low g1994748 13 j92 z717821_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_14 : ∀ s, Pays (ev g1994748) 14 s → 23 ≤ s := arms g1994748 14 23 21 0 (low g1994748 14 j93 z719868_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_17 : ∀ s, Pays (ev g1994748) 17 s → 23 ≤ s := arms g1994748 17 23 21 0 (low g1994748 17 j94 z717821_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_18 : ∀ s, Pays (ev g1994748) 18 s → 23 ≤ s := arms g1994748 18 23 21 0 (low g1994748 18 j95 z717821_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_19 : ∀ s, Pays (ev g1994748) 19 s → 23 ≤ s := arms g1994748 19 23 21 0 (low g1994748 19 j96 z717821_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1994748_23_20 : ∀ s, Pays (ev g1994748) 20 s → 23 ≤ s := arms g1994748 20 23 21 0 (low g1994748 20 j97 z719868_21 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem z1994748_23 : Bound g1994748 23 := by
  apply fan g1994748 23 ⟨2,depOf _ 2 8192 (by decide +kernel)⟩ ?_ nf1994748 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g1994748) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g1994748) (active _ _ dep))
    · exact ncOf _ 2 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 8196 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g1994748) (active _ _ dep))
    · exact ncOf _ 13 b 131076 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 8196 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (15 : V) ∉ raw g1994748) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g1994748) (active _ _ dep))
    · exact ncOf _ 17 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 8196 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (21 : V) ∉ raw g1994748) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g1994748) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g1994748) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g1994748) mem)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g1994748) mem)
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
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g1994748) mem)
    · exact a1994748_23_13
    · exact a1994748_23_14
    · exact False.elim ((by decide +kernel : (15 : V) ∉ raw g1994748) mem)
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g1994748) mem)
    · exact a1994748_23_17
    · exact a1994748_23_18
    · exact a1994748_23_19
    · exact a1994748_23_20
    · exact False.elim ((by decide +kernel : (21 : V) ∉ raw g1994748) mem)
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g1994748) mem)
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g1994748) mem)
private theorem z8381176_23 : Bound g8381176 23 := one g8381176 3 false 21 8192 16400 (by decide +kernel) (by decide +kernel) (low g8381176 3 j98 z8381168_22 (by decide +kernel))
private theorem z7334361_23 : Bound g7334361 23 := one g7334361 0 false 21 32768 8200 (by decide +kernel) (by decide +kernel) (low g7334361 0 j99 z1027068_22 (by decide +kernel))
private theorem z6251516_23 : Bound g6251516 23 := one g6251516 2 false 21 8192 8200 (by decide +kernel) (by decide +kernel) (low g6251516 2 j100 z6251512_22 (by decide +kernel))
private theorem z3123935_23 : Bound g3123935 23 := one g3123935 2 false 21 8192 32769 (by decide +kernel) (by decide +kernel) (low g3123935 2 j101 z3123931_22 (by decide +kernel))
private theorem z2058110_23 : Bound g2058110 23 := by
  apply two g2058110 2 21 8192 65538 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g2058110 2 j102 z2057086_21 (by decide +kernel))
  · exact (high g2058110 2 [13,17] 65538 j103 z4553196_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z12574845_23 : Bound g12574845 23 := one g12574845 20 false 21 32 32769 (by decide +kernel) (by decide +kernel) (low g12574845 20 j104 z4187960_22 (by decide +kernel))
private theorem z8381688_23 : Bound g8381688 23 := one g8381688 10 false 21 262144 8200 (by decide +kernel) (by decide +kernel) (low g8381688 10 j105 z8380664_22 (by decide +kernel))
private theorem z8382136_23 : Bound g8382136 23 := one g8382136 16 false 21 32 8200 (by decide +kernel) (by decide +kernel) (low g8382136 16 j106 z4188888_22 (by decide +kernel))
private theorem z7332318_23 : Bound g7332318 23 := one g7332318 1 false 21 65536 8196 (by decide +kernel) (by decide +kernel) (low g7332318 1 j107 z7332316_22 (by decide +kernel))
private theorem z4125549_23 : Bound g4125549 23 := by
  apply two g4125549 0 21 32768 8196 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g4125549 0 j108 z4125548_21 (by decide +kernel))
  · exact (high g4125549 0 [15,21] 8196 j109 z1991672_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6286320_24 : Bound g6286320 24 := by
  apply two g6286320 13 22 32 16400 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g6286320 13 j110 z5239288_22 (by decide +kernel))
  · exact (high g6286320 13 [5,11] 16400 j111 z5234936_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8381912_24 : Bound g8381912 24 := one g8381912 21 false 22 64 8200 (by decide +kernel) (by decide +kernel) (low g8381912 21 j112 z6284244_23 (by decide +kernel))
private theorem z8382200_22 : Bound g8382200 22 := one g8382200 13 true 20 8 16392 (by decide +kernel) (by decide +kernel) (high g8382200 13 [3,5] 16400 j113 z6283960_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6284222_22 : Bound g6284222 22 := one g6284222 22 true 20 2 65538 (by decide +kernel) (by decide +kernel) (high g6284222 22 [1,7] 8196 j114 z2089788_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z7334111_22 : Bound g7334111 22 := one g7334111 0 false 20 32768 65538 (by decide +kernel) (by decide +kernel) (low g7334111 0 j115 z7334107_21 (by decide +kernel))
private theorem z4187898_22 : Bound g4187898 22 := one g4187898 13 true 20 8 65538 (by decide +kernel) (by decide +kernel) (high g4187898 13 [3,5] 65538 j116 z2089658_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6257148_22 : Bound g6257148 22 := one g6257148 5 true 20 8192 8196 (by decide +kernel) (by decide +kernel) (high g6257148 5 [13,16,20] 131076 j117 z764901_18 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6257148_23 : Bound g6257148 23 := one g6257148 5 true 21 8192 8196 (by decide +kernel) (by decide +kernel) (high g6257148 5 [13,16,20] 131076 j117 z764901_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z1998844_23 : Bound g1998844 23 := one g1998844 2 false 21 8192 8200 (by decide +kernel) (by decide +kernel) (low g1998844 2 j118 z1997820_22 (by decide +kernel))
private theorem z4455407_23 : Bound g4455407 23 := one g4455407 14 true 21 8 32769 (by decide +kernel) (by decide +kernel) (high g4455407 14 [3,6,12] 32769 j119 z386429_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z2090877_23 : Bound g2090877 23 := one g2090877 3 true 21 8192 32769 (by decide +kernel) (by decide +kernel) (high g2090877 3 [13,14,18] 32769 j120 z386429_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z4189944_23 : Bound g4189944 23 := one g4189944 13 true 21 8 16392 (by decide +kernel) (by decide +kernel) (high g4189944 13 [3,5,11] 16400 j121 z4553196_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z4122493_23 : Bound g4122493 23 := one g4122493 8 false 21 262144 32769 (by decide +kernel) (by decide +kernel) (low g4122493 8 j122 z4122237_22 (by decide +kernel))
private theorem z8385520_24 : Bound g8385520 24 := one g8385520 13 false 22 32 16400 (by decide +kernel) (by decide +kernel) (low g8385520 13 j123 z6285816_23 (by decide +kernel))
private theorem z2092028_24 : Bound g2092028 24 := one g2092028 13 true 22 4 131076 (by decide +kernel) (by decide +kernel) (high g2092028 13 [2,3,5,11] 16400 j18 z1040760_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z3124221_24 : Bound g3124221 24 := by
  apply two g3124221 2 22 8192 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g3124221 2 j124 z3124205_22 (by decide +kernel))
  · exact (high g3124221 2 [13,17] 32769 j125 z764909_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8382200_24 : Bound g8382200 24 := one g8382200 3 false 22 8192 16400 (by decide +kernel) (by decide +kernel) (low g8382200 3 j126 z8381176_23 (by decide +kernel))
private theorem z7334365_24 : Bound g7334365 24 := one g7334365 0 false 22 32768 8196 (by decide +kernel) (by decide +kernel) (low g7334365 0 j127 z7334361_23 (by decide +kernel))
private theorem z3124989_24 : Bound g3124989 24 := one g3124989 16 false 22 32 32769 (by decide +kernel) (by decide +kernel) (low g3124989 16 j128 z1994748_23 (by decide +kernel))
private theorem z6252540_24 : Bound g6252540 24 := one g6252540 2 false 22 8192 8200 (by decide +kernel) (by decide +kernel) (low g6252540 2 j129 z6251516_23 (by decide +kernel))
private theorem z3124927_24 : Bound g3124927 24 := one g3124927 0 false 22 32768 65538 (by decide +kernel) (by decide +kernel) (low g3124927 0 j130 z3123935_23 (by decide +kernel))
private theorem z12575597_24 : Bound g12575597 24 := by
  apply two g12575597 14 22 8 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g12575597 14 j131 z4187001_22 (by decide +kernel))
  · exact (high g12575597 14 [3,6] 32769 j132 z764909_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z12575357_24 : Bound g12575357 24 := one g12575357 0 false 22 32768 8196 (by decide +kernel) (by decide +kernel) (low g12575357 0 j133 z12574845_23 (by decide +kernel))
private theorem z7338737_24 : Bound g7338737 24 := one g7338737 5 true 22 8192 32769 (by decide +kernel) (by decide +kernel) (high g7338737 5 [13,15,16] 2097153 j134 z4448764_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8381178_24 : Bound g8381178 24 := one g8381178 1 false 22 65536 8200 (by decide +kernel) (by decide +kernel) (low g8381178 1 j135 z8381176_23 (by decide +kernel))
private theorem z8381690_24 : Bound g8381690 24 := one g8381690 1 false 22 65536 8200 (by decide +kernel) (by decide +kernel) (low g8381690 1 j136 z8381688_23 (by decide +kernel))
private theorem z8382138_24 : Bound g8382138 24 := one g8382138 1 false 22 65536 8200 (by decide +kernel) (by decide +kernel) (low g8382138 1 j137 z8382136_23 (by decide +kernel))
private theorem z7332319_24 : Bound g7332319 24 := one g7332319 0 false 22 32768 65538 (by decide +kernel) (by decide +kernel) (low g7332319 0 j138 z7332318_23 (by decide +kernel))
private theorem z4125565_24 : Bound g4125565 24 := one g4125565 4 false 22 16384 32769 (by decide +kernel) (by decide +kernel) (low g4125565 4 j108 z4125549_23 (by decide +kernel))
private theorem z4189882_24 : Bound g4189882 24 := one g4189882 1 false 22 65536 8200 (by decide +kernel) (by decide +kernel) (low g4189882 1 j139 z2058110_23 (by decide +kernel))
private theorem a1998844_24_2 : ∀ s, Pays (ev g1998844) 2 s → 24 ≤ s := arms g1998844 2 24 22 0 (low g1998844 2 j118 z1997820_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_3 : ∀ s, Pays (ev g1998844) 3 s → 24 ≤ s := arms g1998844 3 24 22 0 (low g1998844 3 j140 z1998332_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_4 : ∀ s, Pays (ev g1998844) 4 s → 24 ≤ s := arms g1998844 4 24 22 0 (low g1998844 4 j141 z1997820_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_5 : ∀ s, Pays (ev g1998844) 5 s → 24 ≤ s := arms g1998844 5 24 22 0 (low g1998844 5 j142 z1997820_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_6 : ∀ s, Pays (ev g1998844) 6 s → 24 ≤ s := arms g1998844 6 24 22 0 (low g1998844 6 j143 z1997820_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_7 : ∀ s, Pays (ev g1998844) 7 s → 24 ≤ s := arms g1998844 7 24 22 0 (low g1998844 7 j144 z1997820_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_8 : ∀ s, Pays (ev g1998844) 8 s → 24 ≤ s := arms g1998844 8 24 22 0 (low g1998844 8 j145 z1997820_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_9 : ∀ s, Pays (ev g1998844) 9 s → 24 ≤ s := arms g1998844 9 24 22 0 (low g1998844 9 j146 z1998332_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_10 : ∀ s, Pays (ev g1998844) 10 s → 24 ≤ s := arms g1998844 10 24 22 0 (low g1998844 10 j147 z1997820_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_11 : ∀ s, Pays (ev g1998844) 11 s → 24 ≤ s := arms g1998844 11 24 22 0 (low g1998844 11 j148 z1997820_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_12 : ∀ s, Pays (ev g1998844) 12 s → 24 ≤ s := arms g1998844 12 24 22 0 (low g1998844 12 j149 z1997820_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_13 : ∀ s, Pays (ev g1998844) 13 s → 24 ≤ s := arms g1998844 13 24 22 0 (low g1998844 13 j150 z719869_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_14 : ∀ s, Pays (ev g1998844) 14 s → 24 ≤ s := arms g1998844 14 24 22 0 (low g1998844 14 j151 z719869_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_17 : ∀ s, Pays (ev g1998844) 17 s → 24 ≤ s := arms g1998844 17 24 22 0 (low g1998844 17 j152 z719869_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_18 : ∀ s, Pays (ev g1998844) 18 s → 24 ≤ s := arms g1998844 18 24 22 0 (low g1998844 18 j153 z719869_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_19 : ∀ s, Pays (ev g1998844) 19 s → 24 ≤ s := arms g1998844 19 24 22 0 (low g1998844 19 j154 z719869_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a1998844_24_20 : ∀ s, Pays (ev g1998844) 20 s → 24 ≤ s := arms g1998844 20 24 22 0 (low g1998844 20 j155 z719869_22 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem z1998844_24 : Bound g1998844 24 := by
  apply fan g1998844 24 ⟨2,depOf _ 2 8192 (by decide +kernel)⟩ ?_ nf1998844 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g1998844) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g1998844) (active _ _ dep))
    · exact ncOf _ 2 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 12 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 13 b 131076 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 8196 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (15 : V) ∉ raw g1998844) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g1998844) (active _ _ dep))
    · exact ncOf _ 17 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 8196 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (21 : V) ∉ raw g1998844) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g1998844) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g1998844) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g1998844) mem)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g1998844) mem)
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
    · exact False.elim ((by decide +kernel : (15 : V) ∉ raw g1998844) mem)
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g1998844) mem)
    · exact a1998844_24_17
    · exact a1998844_24_18
    · exact a1998844_24_19
    · exact a1998844_24_20
    · exact False.elim ((by decide +kernel : (21 : V) ∉ raw g1998844) mem)
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g1998844) mem)
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g1998844) mem)
private theorem z8385016_25 : Bound g8385016 25 := one g8385016 21 false 23 64 8200 (by decide +kernel) (by decide +kernel) (low g8385016 21 j156 z6286320_24 (by decide +kernel))
private theorem z12577260_25 : Bound g12577260 25 := one g12577260 20 false 23 32 8196 (by decide +kernel) (by decide +kernel) (low g12577260 20 j157 z6286320_24 (by decide +kernel))
private theorem z16769273_25 : Bound g16769273 25 := one g16769273 20 false 23 32 32769 (by decide +kernel) (by decide +kernel) (low g16769273 20 j158 z8381912_24 (by decide +kernel))
private theorem z4587007_23 : Bound g4587007 23 := one g4587007 14 true 21 8 32769 (by decide +kernel) (by decide +kernel) (high g4587007 14 [3,4,6,12] 32769 j159 z386429_18 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z12575613_23 : Bound g12575613 23 := one g12575613 13 true 21 4 32769 (by decide +kernel) (by decide +kernel) (high g12575613 13 [2,3,5] 32769 j160 z4186744_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z4587007_24 : Bound g4587007 24 := one g4587007 14 true 22 8 32769 (by decide +kernel) (by decide +kernel) (high g4587007 14 [3,4,6,12] 32769 j159 z386429_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6286332_24 : Bound g6286332 24 := one g6286332 13 true 22 4 131076 (by decide +kernel) (by decide +kernel) (high g6286332 13 [2,3,5,11] 16400 j161 z2089336_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6257660_24 : Bound g6257660 24 := by
  apply two g6257660 3 22 8192 8196 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g6257660 3 j162 z6257148_22 (by decide +kernel))
  · exact (high g6257660 3 [13,14,18] 131076 j163 z6283960_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6257660_25 : Bound g6257660 25 := by
  apply two g6257660 3 23 8192 8196 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g6257660 3 j162 z6257148_23 (by decide +kernel))
  · exact (high g6257660 3 [13,14,18] 131076 j164 z4553212_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z4979695_25 : Bound g4979695 25 := by
  apply two g4979695 14 23 8 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g4979695 14 j165 z4455407_23 (by decide +kernel))
  · exact (high g4979695 14 [3,6,12] 32769 j166 z4122872_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z5241342_25 : Bound g5241342 25 := one g5241342 2 false 23 8192 65538 (by decide +kernel) (by decide +kernel) (low g5241342 2 j167 z2092028_24 (by decide +kernel))
private theorem z3125245_25 : Bound g3125245 25 := one g3125245 0 false 23 32768 8196 (by decide +kernel) (by decide +kernel) (low g3125245 0 j168 z3124221_24 (by decide +kernel))
private theorem z4188029_25 : Bound g4188029 25 := by
  apply two g4188029 13 23 4 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g4188029 13 j169 z2090877_23 (by decide +kernel))
  · exact (high g4188029 13 [2,3,5] 32769 j170 z2089788_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6254588_25 : Bound g6254588 25 := by
  apply two g6254588 2 23 8192 8200 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g6254588 2 j171 z6257148_23 (by decide +kernel))
  · exact (high g6254588 2 [13,17] 16392 j172 z1997308_21 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6252542_25 : Bound g6252542 25 := one g6252542 1 false 23 65536 8196 (by decide +kernel) (by decide +kernel) (low g6252542 1 j173 z6252540_24 (by decide +kernel))
private theorem z12575613_25 : Bound g12575613 25 := one g12575613 2 false 23 8192 32769 (by decide +kernel) (by decide +kernel) (low g12575613 2 j174 z12575597_24 (by decide +kernel))
private theorem z12576381_25 : Bound g12576381 25 := one g12576381 0 false 23 32768 8196 (by decide +kernel) (by decide +kernel) (low g12576381 0 j175 z12575357_24 (by decide +kernel))
private theorem a12511101_25_0 : ∀ s, Pays (ev g12511101) 0 s → 25 ≤ s := arms g12511101 0 25 23 0 (low g12511101 0 j176 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_2 : ∀ s, Pays (ev g12511101) 2 s → 25 ≤ s := arms g12511101 2 25 23 0 (low g12511101 2 j177 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_3 : ∀ s, Pays (ev g12511101) 3 s → 25 ≤ s := arms g12511101 3 25 23 0 (low g12511101 3 j178 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_4 : ∀ s, Pays (ev g12511101) 4 s → 25 ≤ s := arms g12511101 4 25 23 0 (low g12511101 4 j179 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_5 : ∀ s, Pays (ev g12511101) 5 s → 25 ≤ s := arms g12511101 5 25 23 0 (low g12511101 5 j180 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_6 : ∀ s, Pays (ev g12511101) 6 s → 25 ≤ s := arms g12511101 6 25 23 0 (low g12511101 6 j181 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_8 : ∀ s, Pays (ev g12511101) 8 s → 25 ≤ s := arms g12511101 8 25 23 0 (low g12511101 8 j182 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_9 : ∀ s, Pays (ev g12511101) 9 s → 25 ≤ s := arms g12511101 9 25 23 0 (low g12511101 9 j183 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_10 : ∀ s, Pays (ev g12511101) 10 s → 25 ≤ s := arms g12511101 10 25 23 0 (low g12511101 10 j184 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_13 : ∀ s, Pays (ev g12511101) 13 s → 25 ≤ s := arms g12511101 13 25 23 0 (low g12511101 13 j185 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_14 : ∀ s, Pays (ev g12511101) 14 s → 25 ≤ s := arms g12511101 14 25 23 0 (low g12511101 14 j186 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_15 : ∀ s, Pays (ev g12511101) 15 s → 25 ≤ s := arms g12511101 15 25 23 0 (low g12511101 15 j187 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_17 : ∀ s, Pays (ev g12511101) 17 s → 25 ≤ s := arms g12511101 17 25 23 0 (low g12511101 17 j188 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_18 : ∀ s, Pays (ev g12511101) 18 s → 25 ≤ s := arms g12511101 18 25 23 0 (low g12511101 18 j189 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_19 : ∀ s, Pays (ev g12511101) 19 s → 25 ≤ s := arms g12511101 19 25 23 0 (low g12511101 19 j190 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_20 : ∀ s, Pays (ev g12511101) 20 s → 25 ≤ s := arms g12511101 20 25 23 0 (low g12511101 20 j191 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_21 : ∀ s, Pays (ev g12511101) 21 s → 25 ≤ s := arms g12511101 21 25 23 0 (low g12511101 21 j192 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12511101_25_23 : ∀ s, Pays (ev g12511101) 23 s → 25 ≤ s := arms g12511101 23 25 23 0 (low g12511101 23 j193 z4122493_23 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem z12511101_25 : Bound g12511101 25 := by
  apply fan g12511101 25 ⟨0,depOf _ 0 32768 (by decide +kernel)⟩ ?_ nf12511101 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 8196 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g12511101) (active _ _ dep))
    · exact ncOf _ 2 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (7 : V) ∉ raw g12511101) (active _ _ dep))
    · exact ncOf _ 8 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (11 : V) ∉ raw g12511101) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g12511101) (active _ _ dep))
    · exact ncOf _ 13 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 2097153 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g12511101) (active _ _ dep))
    · exact ncOf _ 17 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g12511101) (active _ _ dep))
    · exact ncOf _ 23 b 32769 (by cases b <;> decide +kernel)
  · intro p mem
    fin_cases p
    · exact a12511101_25_0
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g12511101) mem)
    · exact a12511101_25_2
    · exact a12511101_25_3
    · exact a12511101_25_4
    · exact a12511101_25_5
    · exact a12511101_25_6
    · exact False.elim ((by decide +kernel : (7 : V) ∉ raw g12511101) mem)
    · exact a12511101_25_8
    · exact a12511101_25_9
    · exact a12511101_25_10
    · exact False.elim ((by decide +kernel : (11 : V) ∉ raw g12511101) mem)
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g12511101) mem)
    · exact a12511101_25_13
    · exact a12511101_25_14
    · exact a12511101_25_15
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g12511101) mem)
    · exact a12511101_25_17
    · exact a12511101_25_18
    · exact a12511101_25_19
    · exact a12511101_25_20
    · exact a12511101_25_21
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g12511101) mem)
    · exact a12511101_25_23
private theorem z7334367_25 : Bound g7334367 25 := one g7334367 0 false 23 32768 65538 (by decide +kernel) (by decide +kernel) (low g7334367 0 j194 z7334365_24 (by decide +kernel))
private theorem z12512221_25 : Bound g12512221 25 := by
  apply two g12512221 2 23 8192 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g12512221 2 j195 z2090877_23 (by decide +kernel))
  · exact (high g12512221 2 [13,17,23] 32769 j196 z1993212_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8387064_26 : Bound g8387064 26 := by
  apply two g8387064 6 24 16384 8200 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g8387064 6 j197 z8385520_24 (by decide +kernel))
  · exact (high g8387064 6 [14,16,17,21] 8200 j198 z1026552_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8385528_26 : Bound g8385528 26 := one g8385528 8 false 24 65536 8200 (by decide +kernel) (by decide +kernel) (low g8385528 8 j199 z8385016_25 (by decide +kernel))
private theorem z16771564_26 : Bound g16771564 26 := one g16771564 19 false 24 256 8196 (by decide +kernel) (by decide +kernel) (low g16771564 19 j200 z8385016_25 (by decide +kernel))
private theorem z12581349_26 : Bound g12581349 26 := one g12581349 7 false 24 32768 32769 (by decide +kernel) (by decide +kernel) (low g12581349 7 j201 z12577260_25 (by decide +kernel))
private theorem a8384248_26_3 : ∀ s, Pays (ev g8384248) 3 s → 26 ≤ s := arms g8384248 3 26 24 0 (low g8384248 3 j202 z3124221_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_4 : ∀ s, Pays (ev g8384248) 4 s → 26 ≤ s := arms g8384248 4 26 24 0 (low g8384248 4 j203 z3124221_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_5 : ∀ s, Pays (ev g8384248) 5 s → 26 ≤ s := arms g8384248 5 26 24 0 (low g8384248 5 j204 z8382200_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_6 : ∀ s, Pays (ev g8384248) 6 s → 26 ≤ s := arms g8384248 6 26 24 0 (low g8384248 6 j205 z8382200_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_7 : ∀ s, Pays (ev g8384248) 7 s → 26 ≤ s := arms g8384248 7 26 24 0 (low g8384248 7 j206 z8382200_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_9 : ∀ s, Pays (ev g8384248) 9 s → 26 ≤ s := arms g8384248 9 26 24 0 (low g8384248 9 j207 z3124221_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_10 : ∀ s, Pays (ev g8384248) 10 s → 26 ≤ s := arms g8384248 10 26 24 0 (low g8384248 10 j208 z3124221_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_11 : ∀ s, Pays (ev g8384248) 11 s → 26 ≤ s := arms g8384248 11 26 24 0 (low g8384248 11 j209 z8382200_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_13 : ∀ s, Pays (ev g8384248) 13 s → 26 ≤ s := arms g8384248 13 26 23 22 (low g8384248 13 j210 z6257148_23 (by decide +kernel)) (high g8384248 13 [3,5,11] 16400 j113 z6283960_19 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384248_26_14 : ∀ s, Pays (ev g8384248) 14 s → 26 ≤ s := arms g8384248 14 26 24 0 (low g8384248 14 j211 z7334365_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_15 : ∀ s, Pays (ev g8384248) 15 s → 26 ≤ s := arms g8384248 15 26 23 22 (low g8384248 15 j212 z6257148_23 (by decide +kernel)) (high g8384248 15 [4,5,7] 8200 j213 z6283960_19 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384248_26_16 : ∀ s, Pays (ev g8384248) 16 s → 26 ≤ s := arms g8384248 16 26 23 22 (low g8384248 16 j214 z4189944_23 (by decide +kernel)) (high g8384248 16 [5,6] 8200 j215 z1997804_20 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384248_26_17 : ∀ s, Pays (ev g8384248) 17 s → 26 ≤ s := arms g8384248 17 26 23 22 (low g8384248 17 j216 z6257148_23 (by decide +kernel)) (high g8384248 17 [6,7,9] 8200 j217 z6283960_19 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384248_26_18 : ∀ s, Pays (ev g8384248) 18 s → 26 ≤ s := arms g8384248 18 26 24 0 (low g8384248 18 j218 z7334365_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_19 : ∀ s, Pays (ev g8384248) 19 s → 26 ≤ s := arms g8384248 19 26 24 0 (low g8384248 19 j219 z7334365_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_20 : ∀ s, Pays (ev g8384248) 20 s → 26 ≤ s := arms g8384248 20 26 24 0 (low g8384248 20 j220 z7334365_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8384248_26_21 : ∀ s, Pays (ev g8384248) 21 s → 26 ≤ s := arms g8384248 21 26 23 22 (low g8384248 21 j221 z6257148_23 (by decide +kernel)) (high g8384248 21 [6,10,11] 8200 j222 z6283960_19 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384248_26_22 : ∀ s, Pays (ev g8384248) 22 s → 26 ≤ s := arms g8384248 22 26 23 22 (low g8384248 22 j223 z4189944_23 (by decide +kernel)) (high g8384248 22 [7,11] 8200 j224 z1997804_20 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z8384248_26 : Bound g8384248 26 := by
  apply fan g8384248 26 ⟨3,depOf _ 3 8192 (by decide +kernel)⟩ ?_ nf8384248 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g8384248) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g8384248) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (2 : V) ∉ raw g8384248) (active _ _ dep))
    · exact ncOf _ 3 b 16400 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 8200 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (8 : V) ∉ raw g8384248) (active _ _ dep))
    · exact ncOf _ 9 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 8200 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g8384248) (active _ _ dep))
    · exact ncOf _ 13 b 16392 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 16 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 17 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 22 b 8200 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g8384248) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g8384248) mem)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g8384248) mem)
    · exact False.elim ((by decide +kernel : (2 : V) ∉ raw g8384248) mem)
    · exact a8384248_26_3
    · exact a8384248_26_4
    · exact a8384248_26_5
    · exact a8384248_26_6
    · exact a8384248_26_7
    · exact False.elim ((by decide +kernel : (8 : V) ∉ raw g8384248) mem)
    · exact a8384248_26_9
    · exact a8384248_26_10
    · exact a8384248_26_11
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g8384248) mem)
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
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g8384248) mem)
private theorem z16771309_26 : Bound g16771309 26 := one g16771309 19 false 24 2048 32769 (by decide +kernel) (by decide +kernel) (low g16771309 19 j225 z8385016_25 (by decide +kernel))
private theorem z3124991_26 : Bound g3124991 26 := by
  apply two g3124991 1 24 65536 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g3124991 1 j226 z3124989_24 (by decide +kernel))
  · exact (high g3124991 1 [16] 32769 j128 z1994748_23 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z16769525_26 : Bound g16769525 26 := one g16769525 20 false 24 32 32769 (by decide +kernel) (by decide +kernel) (low g16769525 20 j227 z8385016_25 (by decide +kernel))
private theorem z16769773_26 : Bound g16769773 26 := one g16769773 0 false 24 32768 8196 (by decide +kernel) (by decide +kernel) (low g16769773 0 j228 z16769273_25 (by decide +kernel))
private theorem z7338745_26 : Bound g7338745 26 := by
  apply two g7338745 3 24 8192 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g7338745 3 j229 z7338737_24 (by decide +kernel))
  · exact (high g7338745 3 [13,14,18] 32769 j230 z4450812_21 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z3079933_26 : Bound g3079933 26 := by
  apply two g3079933 12 24 16384 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g3079933 12 j231 z3124221_24 (by decide +kernel))
  · exact (high g3079933 12 [14] 32769 j128 z1994748_23 (by decide) (by decide +kernel) (by decide +kernel))
private theorem a8382202_26_1 : ∀ s, Pays (ev g8382202) 1 s → 26 ≤ s := arms g8382202 1 26 22 23 (low g8382202 1 j209 z8382200_22 (by decide +kernel)) (high g8382202 1 [16,22] 8200 j73 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8382202_26_3 : ∀ s, Pays (ev g8382202) 3 s → 26 ≤ s := arms g8382202 3 26 24 0 (low g8382202 3 j232 z8381178_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_4 : ∀ s, Pays (ev g8382202) 4 s → 26 ≤ s := arms g8382202 4 26 24 0 (low g8382202 4 j233 z8381690_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_5 : ∀ s, Pays (ev g8382202) 5 s → 26 ≤ s := arms g8382202 5 26 24 0 (low g8382202 5 j234 z8382138_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_6 : ∀ s, Pays (ev g8382202) 6 s → 26 ≤ s := arms g8382202 6 26 24 0 (low g8382202 6 j235 z8382138_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_7 : ∀ s, Pays (ev g8382202) 7 s → 26 ≤ s := arms g8382202 7 26 24 0 (low g8382202 7 j236 z3124927_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_9 : ∀ s, Pays (ev g8382202) 9 s → 26 ≤ s := arms g8382202 9 26 24 0 (low g8382202 9 j237 z8381690_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_10 : ∀ s, Pays (ev g8382202) 10 s → 26 ≤ s := arms g8382202 10 26 24 0 (low g8382202 10 j238 z8381178_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_13 : ∀ s, Pays (ev g8382202) 13 s → 26 ≤ s := arms g8382202 13 26 22 23 (low g8382202 13 j239 z6284222_22 (by decide +kernel)) (high g8382202 13 [3,5] 65538 j240 z1997308_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8382202_26_14 : ∀ s, Pays (ev g8382202) 14 s → 26 ≤ s := arms g8382202 14 26 24 0 (low g8382202 14 j241 z7332319_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_15 : ∀ s, Pays (ev g8382202) 15 s → 26 ≤ s := arms g8382202 15 26 24 0 (low g8382202 15 j242 z4125565_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_16 : ∀ s, Pays (ev g8382202) 16 s → 26 ≤ s := arms g8382202 16 26 24 0 (low g8382202 16 j243 z4189882_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_17 : ∀ s, Pays (ev g8382202) 17 s → 26 ≤ s := arms g8382202 17 26 24 0 (low g8382202 17 j244 z4125565_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_18 : ∀ s, Pays (ev g8382202) 18 s → 26 ≤ s := arms g8382202 18 26 24 0 (low g8382202 18 j245 z7332319_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_19 : ∀ s, Pays (ev g8382202) 19 s → 26 ≤ s := arms g8382202 19 26 22 23 (low g8382202 19 j246 z7334111_22 (by decide +kernel)) (high g8382202 19 [4,9] 65538 j247 z3058677_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8382202_26_20 : ∀ s, Pays (ev g8382202) 20 s → 26 ≤ s := arms g8382202 20 26 24 0 (low g8382202 20 j248 z7332319_24 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a8382202_26_21 : ∀ s, Pays (ev g8382202) 21 s → 26 ≤ s := arms g8382202 21 26 22 23 (low g8382202 21 j249 z6284222_22 (by decide +kernel)) (high g8382202 21 [6,10] 65538 j250 z1997308_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8382202_26_22 : ∀ s, Pays (ev g8382202) 22 s → 26 ≤ s := arms g8382202 22 26 22 23 (low g8382202 22 j251 z4187898_22 (by decide +kernel)) (high g8382202 22 [1,7] 8200 j224 z1997804_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z8382202_26 : Bound g8382202 26 := by
  apply fan g8382202 26 ⟨1,depOf _ 1 65536 (by decide +kernel)⟩ ?_ nf8382202 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g8382202) (active _ _ dep))
    · exact ncOf _ 1 b 8200 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (2 : V) ∉ raw g8382202) (active _ _ dep))
    · exact ncOf _ 3 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 65538 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (8 : V) ∉ raw g8382202) (active _ _ dep))
    · exact ncOf _ 9 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 65538 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (11 : V) ∉ raw g8382202) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g8382202) (active _ _ dep))
    · exact ncOf _ 13 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 16 b 4194306 (by cases b <;> decide +kernel)
    · exact ncOf _ 17 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 22 b 65538 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g8382202) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g8382202) mem)
    · exact a8382202_26_1
    · exact False.elim ((by decide +kernel : (2 : V) ∉ raw g8382202) mem)
    · exact a8382202_26_3
    · exact a8382202_26_4
    · exact a8382202_26_5
    · exact a8382202_26_6
    · exact a8382202_26_7
    · exact False.elim ((by decide +kernel : (8 : V) ∉ raw g8382202) mem)
    · exact a8382202_26_9
    · exact a8382202_26_10
    · exact False.elim ((by decide +kernel : (11 : V) ∉ raw g8382202) mem)
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g8382202) mem)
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
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g8382202) mem)
private theorem z7338493_25 : Bound g7338493 25 := one g7338493 0 false 23 32768 8196 (by decide +kernel) (by decide +kernel) (low g7338493 0 j252 z6286332_24 (by decide +kernel))
private theorem z4979711_25 : Bound g4979711 25 := by
  apply two g4979711 13 23 4 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g4979711 13 j253 z4587007_23 (by decide +kernel))
  · exact (high g4979711 13 [2,3,5,11] 32769 j254 z4122872_19 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6258684_25 : Bound g6258684 25 := one g6258684 2 false 23 8192 8200 (by decide +kernel) (by decide +kernel) (low g6258684 2 j255 z6257660_24 (by decide +kernel))
private theorem z6258684_26 : Bound g6258684 26 := one g6258684 2 false 24 8192 8200 (by decide +kernel) (by decide +kernel) (low g6258684 2 j255 z6257660_25 (by decide +kernel))
private theorem z6258174_26 : Bound g6258174 26 := one g6258174 13 false 24 4 65538 (by decide +kernel) (by decide +kernel) (low g6258174 13 j256 z4979695_25 (by decide +kernel))
private theorem z4979711_26 : Bound g4979711 26 := by
  apply two g4979711 13 24 4 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g4979711 13 j253 z4587007_24 (by decide +kernel))
  · exact (high g4979711 13 [2,3,5,11] 32769 j254 z4122872_20 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8387576_26 : Bound g8387576 26 := one g8387576 3 false 24 8192 16400 (by decide +kernel) (by decide +kernel) (low g8387576 3 j257 z5241342_25 (by decide +kernel))
private theorem z12576637_26 : Bound g12576637 26 := one g12576637 13 false 24 4 32769 (by decide +kernel) (by decide +kernel) (low g12576637 13 j258 z4188029_25 (by decide +kernel))
private theorem z12575615_26 : Bound g12575615 26 := one g12575615 1 false 24 65536 32769 (by decide +kernel) (by decide +kernel) (low g12575615 1 j259 z12575613_25 (by decide +kernel))
private theorem z8387576_27 : Bound g8387576 27 := one g8387576 3 false 25 8192 16400 (by decide +kernel) (by decide +kernel) (low g8387576 3 j260 z8387064_26 (by decide +kernel))
private theorem z8386552_27 : Bound g8386552 27 := one g8386552 3 false 25 8192 16400 (by decide +kernel) (by decide +kernel) (low g8386552 3 j261 z8385528_26 (by decide +kernel))
private theorem z16772076_27 : Bound g16772076 27 := one g16772076 3 false 25 8192 8196 (by decide +kernel) (by decide +kernel) (low g16772076 3 j262 z16771564_26 (by decide +kernel))
private theorem z12581357_27 : Bound g12581357 27 := one g12581357 0 false 25 32768 8196 (by decide +kernel) (by decide +kernel) (low g12581357 0 j263 z12581349_26 (by decide +kernel))
private theorem z12515837_27 : Bound g12515837 27 := by
  apply two g12515837 20 25 32 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g12515837 20 j264 z6257660_25 (by decide +kernel))
  · exact (high g12515837 20 [5,12] 32769 j265 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z6254590_27 : Bound g6254590 27 := by
  apply two g6254590 1 25 65536 8196 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g6254590 1 j266 z6254588_25 (by decide +kernel))
  · exact (high g6254590 1 [16,22] 8196 j267 z1994748_23 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z16771325_27 : Bound g16771325 27 := one g16771325 3 false 25 8192 32769 (by decide +kernel) (by decide +kernel) (low g16771325 3 j268 z16771309_26 (by decide +kernel))
private theorem z16769533_27 : Bound g16769533 27 := one g16769533 2 false 25 8192 32769 (by decide +kernel) (by decide +kernel) (low g16769533 2 j269 z16769525_26 (by decide +kernel))
private theorem z16769981_27 : Bound g16769981 27 := one g16769981 2 false 25 8192 32769 (by decide +kernel) (by decide +kernel) (low g16769981 2 j270 z16769773_26 (by decide +kernel))
private theorem a12576637_27_0 : ∀ s, Pays (ev g12576637) 0 s → 27 ≤ s := arms g12576637 0 27 23 24 (low g12576637 0 j271 z12575613_23 (by decide +kernel)) (high g12576637 0 [15,21,23] 8196 j272 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12576637_27_2 : ∀ s, Pays (ev g12576637) 2 s → 27 ≤ s := arms g12576637 2 27 23 24 (low g12576637 2 j273 z12575613_23 (by decide +kernel)) (high g12576637 2 [13,17,23] 32769 j274 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12576637_27_3 : ∀ s, Pays (ev g12576637) 3 s → 27 ≤ s := arms g12576637 3 27 23 24 (low g12576637 3 j275 z12575613_23 (by decide +kernel)) (high g12576637 3 [13,14,18] 32769 j276 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12576637_27_4 : ∀ s, Pays (ev g12576637) 4 s → 27 ≤ s := arms g12576637 4 27 23 24 (low g12576637 4 j277 z12575613_23 (by decide +kernel)) (high g12576637 4 [14,15,19] 2097153 j278 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12576637_27_5 : ∀ s, Pays (ev g12576637) 5 s → 27 ≤ s := arms g12576637 5 27 25 0 (low g12576637 5 j279 z12576381_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_6 : ∀ s, Pays (ev g12576637) 6 s → 27 ≤ s := arms g12576637 6 27 25 0 (low g12576637 6 j280 z12576381_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_8 : ∀ s, Pays (ev g12576637) 8 s → 27 ≤ s := arms g12576637 8 27 25 0 (low g12576637 8 j281 z12576381_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_9 : ∀ s, Pays (ev g12576637) 9 s → 27 ≤ s := arms g12576637 9 27 23 24 (low g12576637 9 j282 z12575613_23 (by decide +kernel)) (high g12576637 9 [17,19,20] 32769 j283 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12576637_27_10 : ∀ s, Pays (ev g12576637) 10 s → 27 ≤ s := arms g12576637 10 27 23 24 (low g12576637 10 j259 z12575613_23 (by decide +kernel)) (high g12576637 10 [18,20,21] 32769 j284 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12576637_27_13 : ∀ s, Pays (ev g12576637) 13 s → 27 ≤ s := arms g12576637 13 27 25 0 (low g12576637 13 j258 z4188029_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_14 : ∀ s, Pays (ev g12576637) 14 s → 27 ≤ s := arms g12576637 14 27 25 0 (low g12576637 14 j285 z4188029_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_15 : ∀ s, Pays (ev g12576637) 15 s → 27 ≤ s := arms g12576637 15 27 25 0 (low g12576637 15 j286 z4188029_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_16 : ∀ s, Pays (ev g12576637) 16 s → 27 ≤ s := arms g12576637 16 27 25 0 (low g12576637 16 j287 z12511101_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_17 : ∀ s, Pays (ev g12576637) 17 s → 27 ≤ s := arms g12576637 17 27 25 0 (low g12576637 17 j288 z4188029_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_18 : ∀ s, Pays (ev g12576637) 18 s → 27 ≤ s := arms g12576637 18 27 25 0 (low g12576637 18 j289 z4188029_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_19 : ∀ s, Pays (ev g12576637) 19 s → 27 ≤ s := arms g12576637 19 27 25 0 (low g12576637 19 j290 z4188029_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_20 : ∀ s, Pays (ev g12576637) 20 s → 27 ≤ s := arms g12576637 20 27 25 0 (low g12576637 20 j291 z4188029_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_21 : ∀ s, Pays (ev g12576637) 21 s → 27 ≤ s := arms g12576637 21 27 25 0 (low g12576637 21 j292 z4188029_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12576637_27_23 : ∀ s, Pays (ev g12576637) 23 s → 27 ≤ s := arms g12576637 23 27 25 0 (low g12576637 23 j293 z4188029_25 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem z12576637_27 : Bound g12576637 27 := by
  apply fan g12576637 27 ⟨0,depOf _ 0 32768 (by decide +kernel)⟩ ?_ nf12576637 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 8196 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g12576637) (active _ _ dep))
    · exact ncOf _ 2 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (7 : V) ∉ raw g12576637) (active _ _ dep))
    · exact ncOf _ 8 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (11 : V) ∉ raw g12576637) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g12576637) (active _ _ dep))
    · exact ncOf _ 13 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 2097153 (by cases b <;> decide +kernel)
    · exact ncOf _ 16 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 17 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g12576637) (active _ _ dep))
    · exact ncOf _ 23 b 32769 (by cases b <;> decide +kernel)
  · intro p mem
    fin_cases p
    · exact a12576637_27_0
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g12576637) mem)
    · exact a12576637_27_2
    · exact a12576637_27_3
    · exact a12576637_27_4
    · exact a12576637_27_5
    · exact a12576637_27_6
    · exact False.elim ((by decide +kernel : (7 : V) ∉ raw g12576637) mem)
    · exact a12576637_27_8
    · exact a12576637_27_9
    · exact a12576637_27_10
    · exact False.elim ((by decide +kernel : (11 : V) ∉ raw g12576637) mem)
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g12576637) mem)
    · exact a12576637_27_13
    · exact a12576637_27_14
    · exact a12576637_27_15
    · exact a12576637_27_16
    · exact a12576637_27_17
    · exact a12576637_27_18
    · exact a12576637_27_19
    · exact a12576637_27_20
    · exact a12576637_27_21
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g12576637) mem)
    · exact a12576637_27_23
private theorem z7338973_27 : Bound g7338973 27 := one g7338973 2 false 25 8192 32769 (by decide +kernel) (by decide +kernel) (low g7338973 2 j294 z7338745_26 (by decide +kernel))
private theorem z4124669_27 : Bound g4124669 27 := by
  apply two g4124669 8 25 262144 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g4124669 8 j295 z6257660_25 (by decide +kernel))
  · exact (high g4124669 8 [18,19] 32769 j296 z1994748_23 (by decide) (by decide +kernel) (by decide +kernel))
private theorem a8384250_28_1 : ∀ s, Pays (ev g8384250) 1 s → 28 ≤ s := arms g8384250 1 28 24 25 (low g8384250 1 j297 z6257660_24 (by decide +kernel)) (high g8384250 1 [16,22] 8200 j298 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_3 : ∀ s, Pays (ev g8384250) 3 s → 28 ≤ s := arms g8384250 3 28 25 24 (low g8384250 3 j299 z6254588_25 (by decide +kernel)) (high g8384250 3 [13,14,18] 65538 j300 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_4 : ∀ s, Pays (ev g8384250) 4 s → 28 ≤ s := arms g8384250 4 28 25 24 (low g8384250 4 j301 z6254588_25 (by decide +kernel)) (high g8384250 4 [14,15,19] 65538 j302 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_5 : ∀ s, Pays (ev g8384250) 5 s → 28 ≤ s := arms g8384250 5 28 25 24 (low g8384250 5 j303 z6252542_25 (by decide +kernel)) (high g8384250 5 [13,15,16,20] 4194306 j304 z4122872_20 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_6 : ∀ s, Pays (ev g8384250) 6 s → 28 ≤ s := arms g8384250 6 28 25 24 (low g8384250 6 j305 z6252542_25 (by decide +kernel)) (high g8384250 6 [14,16,17,21] 4194306 j306 z4122872_20 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_7 : ∀ s, Pays (ev g8384250) 7 s → 28 ≤ s := arms g8384250 7 28 25 24 (low g8384250 7 j307 z6252542_25 (by decide +kernel)) (high g8384250 7 [15,17,18,22] 65538 j308 z4122872_20 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_9 : ∀ s, Pays (ev g8384250) 9 s → 28 ≤ s := arms g8384250 9 28 25 24 (low g8384250 9 j309 z6254588_25 (by decide +kernel)) (high g8384250 9 [17,19,20] 65538 j310 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_10 : ∀ s, Pays (ev g8384250) 10 s → 28 ≤ s := arms g8384250 10 28 25 24 (low g8384250 10 j311 z6254588_25 (by decide +kernel)) (high g8384250 10 [18,20,21] 65538 j312 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_11 : ∀ s, Pays (ev g8384250) 11 s → 28 ≤ s := arms g8384250 11 28 25 24 (low g8384250 11 j313 z6252542_25 (by decide +kernel)) (high g8384250 11 [13,19,21,22] 65538 j314 z4122872_20 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_13 : ∀ s, Pays (ev g8384250) 13 s → 28 ≤ s := arms g8384250 13 28 25 24 (low g8384250 13 j315 z4188029_25 (by decide +kernel)) (high g8384250 13 [3,5,11] 65538 j240 z1997308_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_14 : ∀ s, Pays (ev g8384250) 14 s → 28 ≤ s := arms g8384250 14 28 25 24 (low g8384250 14 j316 z7334367_25 (by decide +kernel)) (high g8384250 14 [3,4,6] 65538 j317 z3058677_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_15 : ∀ s, Pays (ev g8384250) 15 s → 28 ≤ s := arms g8384250 15 28 25 24 (low g8384250 15 j318 z4188029_25 (by decide +kernel)) (high g8384250 15 [4,5,7] 65538 j319 z1997308_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_16 : ∀ s, Pays (ev g8384250) 16 s → 28 ≤ s := arms g8384250 16 28 25 24 (low g8384250 16 j320 z12512221_25 (by decide +kernel)) (high g8384250 16 [1,5,6] 8200 j215 z1997804_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_17 : ∀ s, Pays (ev g8384250) 17 s → 28 ≤ s := arms g8384250 17 28 25 24 (low g8384250 17 j321 z4188029_25 (by decide +kernel)) (high g8384250 17 [6,7,9] 65538 j322 z1997308_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_18 : ∀ s, Pays (ev g8384250) 18 s → 28 ≤ s := arms g8384250 18 28 25 24 (low g8384250 18 j323 z7334367_25 (by decide +kernel)) (high g8384250 18 [3,7,10] 65538 j324 z3058677_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_19 : ∀ s, Pays (ev g8384250) 19 s → 28 ≤ s := arms g8384250 19 28 25 24 (low g8384250 19 j325 z7334367_25 (by decide +kernel)) (high g8384250 19 [4,9,11] 65538 j247 z3058677_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_20 : ∀ s, Pays (ev g8384250) 20 s → 28 ≤ s := arms g8384250 20 28 25 24 (low g8384250 20 j326 z7334367_25 (by decide +kernel)) (high g8384250 20 [5,9,10] 65538 j42 z3058677_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_21 : ∀ s, Pays (ev g8384250) 21 s → 28 ≤ s := arms g8384250 21 28 25 24 (low g8384250 21 j327 z4188029_25 (by decide +kernel)) (high g8384250 21 [6,10,11] 65538 j250 z1997308_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8384250_28_22 : ∀ s, Pays (ev g8384250) 22 s → 28 ≤ s := arms g8384250 22 28 25 24 (low g8384250 22 j328 z12512221_25 (by decide +kernel)) (high g8384250 22 [1,7,11] 8200 j224 z1997804_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z8384250_28 : Bound g8384250 28 := by
  apply fan g8384250 28 ⟨1,depOf _ 1 65536 (by decide +kernel)⟩ ?_ nf8384250 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g8384250) (active _ _ dep))
    · exact ncOf _ 1 b 8200 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (2 : V) ∉ raw g8384250) (active _ _ dep))
    · exact ncOf _ 3 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 65538 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (8 : V) ∉ raw g8384250) (active _ _ dep))
    · exact ncOf _ 9 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 65538 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g8384250) (active _ _ dep))
    · exact ncOf _ 13 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 16 b 4194306 (by cases b <;> decide +kernel)
    · exact ncOf _ 17 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 22 b 65538 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g8384250) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g8384250) mem)
    · exact a8384250_28_1
    · exact False.elim ((by decide +kernel : (2 : V) ∉ raw g8384250) mem)
    · exact a8384250_28_3
    · exact a8384250_28_4
    · exact a8384250_28_5
    · exact a8384250_28_6
    · exact a8384250_28_7
    · exact False.elim ((by decide +kernel : (8 : V) ∉ raw g8384250) mem)
    · exact a8384250_28_9
    · exact a8384250_28_10
    · exact a8384250_28_11
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g8384250) mem)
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
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g8384250) mem)
private theorem z4128765_26 : Bound g4128765 26 := one g4128765 13 false 24 4 32769 (by decide +kernel) (by decide +kernel) (low g4128765 13 j329 z4979711_25 (by decide +kernel))
private theorem z16772085_28 : Bound g16772085 28 := one g16772085 0 false 26 32768 8196 (by decide +kernel) (by decide +kernel) (low g16772085 0 j330 z16772076_27 (by decide +kernel))
private theorem z12581373_28 : Bound g12581373 28 := one g12581373 0 false 26 32768 8196 (by decide +kernel) (by decide +kernel) (low g12581373 0 j331 z12581357_27 (by decide +kernel))
private theorem z12516349_28 : Bound g12516349 28 := one g12516349 0 false 26 32768 8196 (by decide +kernel) (by decide +kernel) (low g12516349 0 j332 z12515837_27 (by decide +kernel))
private theorem z16771837_28 : Bound g16771837 28 := one g16771837 3 false 26 8192 32769 (by decide +kernel) (by decide +kernel) (low g16771837 3 j333 z16771325_27 (by decide +kernel))
private theorem z16769535_28 : Bound g16769535 28 := one g16769535 1 false 26 65536 32769 (by decide +kernel) (by decide +kernel) (low g16769535 1 j334 z16769533_27 (by decide +kernel))
private theorem z16770045_28 : Bound g16770045 28 := one g16770045 0 false 26 32768 8196 (by decide +kernel) (by decide +kernel) (low g16770045 0 j335 z16769533_27 (by decide +kernel))
private theorem z16769983_28 : Bound g16769983 28 := one g16769983 1 false 26 65536 32769 (by decide +kernel) (by decide +kernel) (low g16769983 1 j336 z16769981_27 (by decide +kernel))
private theorem z12576639_28 : Bound g12576639 28 := by
  apply two g12576639 0 26 32768 65538 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g12576639 0 j337 z12575615_26 (by decide +kernel))
  · exact (high g12576639 0 [15,21,23] 65538 j338 z2058110_23 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z7339773_28 : Bound g7339773 28 := one g7339773 0 false 26 32768 8196 (by decide +kernel) (by decide +kernel) (low g7339773 0 j339 z7338973_27 (by decide +kernel))
private theorem z8384505_28 : Bound g8384505 28 := one g8384505 0 false 26 32768 8200 (by decide +kernel) (by decide +kernel) (low g8384505 0 j340 z8387576_27 (by decide +kernel))
private theorem a6258686_28_1 : ∀ s, Pays (ev g6258686) 1 s → 28 ≤ s := arms g6258686 1 28 26 0 (low g6258686 1 j341 z6258684_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_2 : ∀ s, Pays (ev g6258686) 2 s → 28 ≤ s := arms g6258686 2 28 26 0 (low g6258686 2 j342 z6258684_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_3 : ∀ s, Pays (ev g6258686) 3 s → 28 ≤ s := arms g6258686 3 28 26 0 (low g6258686 3 j343 z6258174_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_4 : ∀ s, Pays (ev g6258686) 4 s → 28 ≤ s := arms g6258686 4 28 26 0 (low g6258686 4 j344 z6258684_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_5 : ∀ s, Pays (ev g6258686) 5 s → 28 ≤ s := arms g6258686 5 28 26 0 (low g6258686 5 j345 z6258174_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_6 : ∀ s, Pays (ev g6258686) 6 s → 28 ≤ s := arms g6258686 6 28 26 0 (low g6258686 6 j346 z6258174_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_7 : ∀ s, Pays (ev g6258686) 7 s → 28 ≤ s := arms g6258686 7 28 26 0 (low g6258686 7 j347 z6258174_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_8 : ∀ s, Pays (ev g6258686) 8 s → 28 ≤ s := arms g6258686 8 28 26 0 (low g6258686 8 j348 z6258174_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_9 : ∀ s, Pays (ev g6258686) 9 s → 28 ≤ s := arms g6258686 9 28 26 0 (low g6258686 9 j349 z6258174_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_10 : ∀ s, Pays (ev g6258686) 10 s → 28 ≤ s := arms g6258686 10 28 26 0 (low g6258686 10 j350 z6258684_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_11 : ∀ s, Pays (ev g6258686) 11 s → 28 ≤ s := arms g6258686 11 28 26 0 (low g6258686 11 j351 z6258174_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_12 : ∀ s, Pays (ev g6258686) 12 s → 28 ≤ s := arms g6258686 12 28 26 0 (low g6258686 12 j352 z6258174_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_13 : ∀ s, Pays (ev g6258686) 13 s → 28 ≤ s := arms g6258686 13 28 26 0 (low g6258686 13 j353 z4979711_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_14 : ∀ s, Pays (ev g6258686) 14 s → 28 ≤ s := arms g6258686 14 28 26 0 (low g6258686 14 j354 z4979711_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_16 : ∀ s, Pays (ev g6258686) 16 s → 28 ≤ s := arms g6258686 16 28 26 0 (low g6258686 16 j355 z4979711_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_17 : ∀ s, Pays (ev g6258686) 17 s → 28 ≤ s := arms g6258686 17 28 26 0 (low g6258686 17 j356 z4979711_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_18 : ∀ s, Pays (ev g6258686) 18 s → 28 ≤ s := arms g6258686 18 28 26 0 (low g6258686 18 j357 z4979711_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_19 : ∀ s, Pays (ev g6258686) 19 s → 28 ≤ s := arms g6258686 19 28 26 0 (low g6258686 19 j358 z4979711_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_20 : ∀ s, Pays (ev g6258686) 20 s → 28 ≤ s := arms g6258686 20 28 26 0 (low g6258686 20 j359 z4979711_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a6258686_28_22 : ∀ s, Pays (ev g6258686) 22 s → 28 ≤ s := arms g6258686 22 28 26 0 (low g6258686 22 j360 z4979711_26 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem z6258686_28 : Bound g6258686 28 := by
  apply fan g6258686 28 ⟨1,depOf _ 1 65536 (by decide +kernel)⟩ ?_ nf6258686 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g6258686) (active _ _ dep))
    · exact ncOf _ 1 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 2 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 12 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 13 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 65538 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (15 : V) ∉ raw g6258686) (active _ _ dep))
    · exact ncOf _ 16 b 4194306 (by cases b <;> decide +kernel)
    · exact ncOf _ 17 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 65538 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (21 : V) ∉ raw g6258686) (active _ _ dep))
    · exact ncOf _ 22 b 65538 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g6258686) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g6258686) mem)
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
    · exact False.elim ((by decide +kernel : (15 : V) ∉ raw g6258686) mem)
    · exact a6258686_28_16
    · exact a6258686_28_17
    · exact a6258686_28_18
    · exact a6258686_28_19
    · exact a6258686_28_20
    · exact False.elim ((by decide +kernel : (21 : V) ∉ raw g6258686) mem)
    · exact a6258686_28_22
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g6258686) mem)
private theorem a6258686_29_1 : ∀ s, Pays (ev g6258686) 1 s → 29 ≤ s := arms g6258686 1 29 26 25 (low g6258686 1 j341 z6258684_26 (by decide +kernel)) (high g6258686 1 [16,22] 8196 j361 z1998844_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_2 : ∀ s, Pays (ev g6258686) 2 s → 29 ≤ s := arms g6258686 2 29 26 25 (low g6258686 2 j342 z6258684_26 (by decide +kernel)) (high g6258686 2 [13,17] 65538 j362 z1998844_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_3 : ∀ s, Pays (ev g6258686) 3 s → 29 ≤ s := arms g6258686 3 29 26 25 (low g6258686 3 j343 z6258174_26 (by decide +kernel)) (high g6258686 3 [13,14,18] 65538 j363 z719869_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_4 : ∀ s, Pays (ev g6258686) 4 s → 29 ≤ s := arms g6258686 4 29 26 25 (low g6258686 4 j344 z6258684_26 (by decide +kernel)) (high g6258686 4 [14,19] 65538 j364 z1998844_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_5 : ∀ s, Pays (ev g6258686) 5 s → 29 ≤ s := arms g6258686 5 29 26 25 (low g6258686 5 j345 z6258174_26 (by decide +kernel)) (high g6258686 5 [13,16,20] 4194306 j365 z719869_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_6 : ∀ s, Pays (ev g6258686) 6 s → 29 ≤ s := arms g6258686 6 29 26 25 (low g6258686 6 j346 z6258174_26 (by decide +kernel)) (high g6258686 6 [14,16,17] 4194306 j366 z719869_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_7 : ∀ s, Pays (ev g6258686) 7 s → 29 ≤ s := arms g6258686 7 29 26 25 (low g6258686 7 j347 z6258174_26 (by decide +kernel)) (high g6258686 7 [17,18,22] 65538 j367 z719869_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_8 : ∀ s, Pays (ev g6258686) 8 s → 29 ≤ s := arms g6258686 8 29 26 25 (low g6258686 8 j348 z6258174_26 (by decide +kernel)) (high g6258686 8 [16,18,19] 4194306 j368 z719869_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_9 : ∀ s, Pays (ev g6258686) 9 s → 29 ≤ s := arms g6258686 9 29 26 25 (low g6258686 9 j349 z6258174_26 (by decide +kernel)) (high g6258686 9 [17,19,20] 65538 j369 z719869_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_10 : ∀ s, Pays (ev g6258686) 10 s → 29 ≤ s := arms g6258686 10 29 26 25 (low g6258686 10 j350 z6258684_26 (by decide +kernel)) (high g6258686 10 [18,20] 65538 j370 z1998844_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_11 : ∀ s, Pays (ev g6258686) 11 s → 29 ≤ s := arms g6258686 11 29 26 25 (low g6258686 11 j351 z6258174_26 (by decide +kernel)) (high g6258686 11 [13,19,22] 65538 j371 z719869_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_12 : ∀ s, Pays (ev g6258686) 12 s → 29 ≤ s := arms g6258686 12 29 26 25 (low g6258686 12 j352 z6258174_26 (by decide +kernel)) (high g6258686 12 [14,20,22] 65538 j372 z719869_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_13 : ∀ s, Pays (ev g6258686) 13 s → 29 ≤ s := arms g6258686 13 29 26 25 (low g6258686 13 j353 z4979711_26 (by decide +kernel)) (high g6258686 13 [2,3,5,11] 65538 j373 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_14 : ∀ s, Pays (ev g6258686) 14 s → 29 ≤ s := arms g6258686 14 29 26 25 (low g6258686 14 j354 z4979711_26 (by decide +kernel)) (high g6258686 14 [3,4,6,12] 65538 j374 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_16 : ∀ s, Pays (ev g6258686) 16 s → 29 ≤ s := arms g6258686 16 29 26 25 (low g6258686 16 j355 z4979711_26 (by decide +kernel)) (high g6258686 16 [1,5,6,8] 8196 j375 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_17 : ∀ s, Pays (ev g6258686) 17 s → 29 ≤ s := arms g6258686 17 29 26 25 (low g6258686 17 j356 z4979711_26 (by decide +kernel)) (high g6258686 17 [2,6,7,9] 65538 j376 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_18 : ∀ s, Pays (ev g6258686) 18 s → 29 ≤ s := arms g6258686 18 29 26 25 (low g6258686 18 j357 z4979711_26 (by decide +kernel)) (high g6258686 18 [3,7,8,10] 65538 j377 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_19 : ∀ s, Pays (ev g6258686) 19 s → 29 ≤ s := arms g6258686 19 29 26 25 (low g6258686 19 j358 z4979711_26 (by decide +kernel)) (high g6258686 19 [4,8,9,11] 65538 j378 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_20 : ∀ s, Pays (ev g6258686) 20 s → 29 ≤ s := arms g6258686 20 29 26 25 (low g6258686 20 j359 z4979711_26 (by decide +kernel)) (high g6258686 20 [5,9,10,12] 65538 j379 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a6258686_29_22 : ∀ s, Pays (ev g6258686) 22 s → 29 ≤ s := arms g6258686 22 29 26 25 (low g6258686 22 j360 z4979711_26 (by decide +kernel)) (high g6258686 22 [1,7,11,12] 8196 j272 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z6258686_29 : Bound g6258686 29 := by
  apply fan g6258686 29 ⟨1,depOf _ 1 65536 (by decide +kernel)⟩ ?_ nf6258686 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g6258686) (active _ _ dep))
    · exact ncOf _ 1 b 8196 (by cases b <;> decide +kernel)
    · exact ncOf _ 2 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 12 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 13 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 65538 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (15 : V) ∉ raw g6258686) (active _ _ dep))
    · exact ncOf _ 16 b 4194306 (by cases b <;> decide +kernel)
    · exact ncOf _ 17 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 65538 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (21 : V) ∉ raw g6258686) (active _ _ dep))
    · exact ncOf _ 22 b 65538 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g6258686) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g6258686) mem)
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
    · exact False.elim ((by decide +kernel : (15 : V) ∉ raw g6258686) mem)
    · exact a6258686_29_16
    · exact a6258686_29_17
    · exact a6258686_29_18
    · exact a6258686_29_19
    · exact a6258686_29_20
    · exact False.elim ((by decide +kernel : (21 : V) ∉ raw g6258686) mem)
    · exact a6258686_29_22
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g6258686) mem)
private theorem a8388600_29_3 : ∀ s, Pays (ev g8388600) 3 s → 29 ≤ s := arms g8388600 3 29 26 25 (low g8388600 3 j380 z8387576_26 (by decide +kernel)) (high g8388600 3 [13,14,18] 32784 j381 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_4 : ∀ s, Pays (ev g8388600) 4 s → 29 ≤ s := arms g8388600 4 29 26 25 (low g8388600 4 j382 z8387576_26 (by decide +kernel)) (high g8388600 4 [14,15,19] 8200 j383 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_5 : ∀ s, Pays (ev g8388600) 5 s → 29 ≤ s := arms g8388600 5 29 25 26 (low g8388600 5 j384 z7338493_25 (by decide +kernel)) (high g8388600 5 [13,15,16,20] 16392 j385 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_6 : ∀ s, Pays (ev g8388600) 6 s → 29 ≤ s := arms g8388600 6 29 25 26 (low g8388600 6 j386 z7338493_25 (by decide +kernel)) (high g8388600 6 [14,16,17,21] 8200 j387 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_7 : ∀ s, Pays (ev g8388600) 7 s → 29 ≤ s := arms g8388600 7 29 25 26 (low g8388600 7 j388 z7338493_25 (by decide +kernel)) (high g8388600 7 [15,17,18,22] 8200 j389 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_8 : ∀ s, Pays (ev g8388600) 8 s → 29 ≤ s := arms g8388600 8 29 26 25 (low g8388600 8 j390 z8387576_26 (by decide +kernel)) (high g8388600 8 [16,18,19] 8200 j391 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_9 : ∀ s, Pays (ev g8388600) 9 s → 29 ≤ s := arms g8388600 9 29 26 25 (low g8388600 9 j392 z8387576_26 (by decide +kernel)) (high g8388600 9 [17,19,20] 8200 j393 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_10 : ∀ s, Pays (ev g8388600) 10 s → 29 ≤ s := arms g8388600 10 29 26 25 (low g8388600 10 j394 z8387576_26 (by decide +kernel)) (high g8388600 10 [18,20,21] 8200 j395 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_11 : ∀ s, Pays (ev g8388600) 11 s → 29 ≤ s := arms g8388600 11 29 25 26 (low g8388600 11 j396 z7338493_25 (by decide +kernel)) (high g8388600 11 [13,19,21,22] 16392 j397 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_12 : ∀ s, Pays (ev g8388600) 12 s → 29 ≤ s := arms g8388600 12 29 26 25 (low g8388600 12 j340 z8387576_26 (by decide +kernel)) (high g8388600 12 [14,20,22] 8200 j398 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_13 : ∀ s, Pays (ev g8388600) 13 s → 29 ≤ s := arms g8388600 13 29 26 25 (low g8388600 13 j399 z8387576_26 (by decide +kernel)) (high g8388600 13 [3,5,11] 16400 j400 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_14 : ∀ s, Pays (ev g8388600) 14 s → 29 ≤ s := arms g8388600 14 29 25 26 (low g8388600 14 j401 z7338493_25 (by decide +kernel)) (high g8388600 14 [3,4,6,12] 8224 j402 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_15 : ∀ s, Pays (ev g8388600) 15 s → 29 ≤ s := arms g8388600 15 29 26 25 (low g8388600 15 j403 z8387576_26 (by decide +kernel)) (high g8388600 15 [4,5,7] 8200 j404 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_16 : ∀ s, Pays (ev g8388600) 16 s → 29 ≤ s := arms g8388600 16 29 26 25 (low g8388600 16 j405 z8387576_26 (by decide +kernel)) (high g8388600 16 [5,6,8] 8200 j406 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_17 : ∀ s, Pays (ev g8388600) 17 s → 29 ≤ s := arms g8388600 17 29 26 25 (low g8388600 17 j407 z8387576_26 (by decide +kernel)) (high g8388600 17 [6,7,9] 8200 j408 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_18 : ∀ s, Pays (ev g8388600) 18 s → 29 ≤ s := arms g8388600 18 29 25 26 (low g8388600 18 j409 z7338493_25 (by decide +kernel)) (high g8388600 18 [3,7,8,10] 16400 j410 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_19 : ∀ s, Pays (ev g8388600) 19 s → 29 ≤ s := arms g8388600 19 29 25 26 (low g8388600 19 j411 z7338493_25 (by decide +kernel)) (high g8388600 19 [4,8,9,11] 8200 j412 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_20 : ∀ s, Pays (ev g8388600) 20 s → 29 ≤ s := arms g8388600 20 29 25 26 (low g8388600 20 j413 z7338493_25 (by decide +kernel)) (high g8388600 20 [5,9,10,12] 8200 j99 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_21 : ∀ s, Pays (ev g8388600) 21 s → 29 ≤ s := arms g8388600 21 29 26 25 (low g8388600 21 j414 z8387576_26 (by decide +kernel)) (high g8388600 21 [6,10,11] 8200 j415 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_29_22 : ∀ s, Pays (ev g8388600) 22 s → 29 ≤ s := arms g8388600 22 29 26 25 (low g8388600 22 j416 z8387576_26 (by decide +kernel)) (high g8388600 22 [7,11,12] 8200 j417 z4979704_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z8388600_29 : Bound g8388600 29 := by
  apply fan g8388600 29 ⟨3,depOf _ 3 8192 (by decide +kernel)⟩ ?_ nf8388600 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g8388600) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g8388600) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (2 : V) ∉ raw g8388600) (active _ _ dep))
    · exact ncOf _ 3 b 16400 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 12 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 13 b 16392 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 16 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 17 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 22 b 8200 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g8388600) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g8388600) mem)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g8388600) mem)
    · exact False.elim ((by decide +kernel : (2 : V) ∉ raw g8388600) mem)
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
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g8388600) mem)
private theorem z16771581_29 : Bound g16771581 29 := by
  apply two g16771581 20 27 32 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g16771581 20 j418 z8387576_27 (by decide +kernel))
  · exact (high g16771581 20 [5] 32769 j419 z8384248_26 (by decide) (by decide +kernel) (by decide +kernel))
private theorem a12513277_29_0 : ∀ s, Pays (ev g12513277) 0 s → 29 ≤ s := arms g12513277 0 29 27 0 (low g12513277 0 j420 z12515837_27 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12513277_29_2 : ∀ s, Pays (ev g12513277) 2 s → 29 ≤ s := arms g12513277 2 29 27 0 (low g12513277 2 j421 z12515837_27 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12513277_29_3 : ∀ s, Pays (ev g12513277) 3 s → 29 ≤ s := arms g12513277 3 29 27 0 (low g12513277 3 j422 z12515837_27 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12513277_29_4 : ∀ s, Pays (ev g12513277) 4 s → 29 ≤ s := arms g12513277 4 29 27 0 (low g12513277 4 j423 z12515837_27 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12513277_29_5 : ∀ s, Pays (ev g12513277) 5 s → 29 ≤ s := arms g12513277 5 29 27 0 (low g12513277 5 j424 z12515837_27 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12513277_29_6 : ∀ s, Pays (ev g12513277) 6 s → 29 ≤ s := arms g12513277 6 29 27 0 (low g12513277 6 j425 z12515837_27 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12513277_29_7 : ∀ s, Pays (ev g12513277) 7 s → 29 ≤ s := arms g12513277 7 29 26 25 (low g12513277 7 j426 z12576637_26 (by decide +kernel)) (high g12513277 7 [15,17,18] 2097153 j427 z1998332_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_8 : ∀ s, Pays (ev g12513277) 8 s → 29 ≤ s := arms g12513277 8 29 27 0 (low g12513277 8 j428 z12515837_27 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12513277_29_9 : ∀ s, Pays (ev g12513277) 9 s → 29 ≤ s := arms g12513277 9 29 27 0 (low g12513277 9 j429 z12515837_27 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12513277_29_10 : ∀ s, Pays (ev g12513277) 10 s → 29 ≤ s := arms g12513277 10 29 27 0 (low g12513277 10 j430 z12515837_27 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12513277_29_11 : ∀ s, Pays (ev g12513277) 11 s → 29 ≤ s := arms g12513277 11 29 26 25 (low g12513277 11 j431 z12576637_26 (by decide +kernel)) (high g12513277 11 [13,19,21] 32769 j432 z1998332_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_13 : ∀ s, Pays (ev g12513277) 13 s → 29 ≤ s := arms g12513277 13 29 26 25 (low g12513277 13 j433 z6258174_26 (by decide +kernel)) (high g12513277 13 [2,3,5,11] 32769 j434 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_14 : ∀ s, Pays (ev g12513277) 14 s → 29 ≤ s := arms g12513277 14 29 25 26 (low g12513277 14 j435 z6258684_25 (by decide +kernel)) (high g12513277 14 [3,4,6] 32769 j436 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_15 : ∀ s, Pays (ev g12513277) 15 s → 29 ≤ s := arms g12513277 15 29 26 25 (low g12513277 15 j437 z6258174_26 (by decide +kernel)) (high g12513277 15 [0,4,5,7] 8196 j438 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_17 : ∀ s, Pays (ev g12513277) 17 s → 29 ≤ s := arms g12513277 17 29 26 25 (low g12513277 17 j439 z6258174_26 (by decide +kernel)) (high g12513277 17 [2,6,7,9] 32769 j440 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_18 : ∀ s, Pays (ev g12513277) 18 s → 29 ≤ s := arms g12513277 18 29 26 25 (low g12513277 18 j441 z6258174_26 (by decide +kernel)) (high g12513277 18 [3,7,8,10] 32769 j442 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_19 : ∀ s, Pays (ev g12513277) 19 s → 29 ≤ s := arms g12513277 19 29 26 25 (low g12513277 19 j443 z6258174_26 (by decide +kernel)) (high g12513277 19 [4,8,9,11] 32769 j444 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_20 : ∀ s, Pays (ev g12513277) 20 s → 29 ≤ s := arms g12513277 20 29 25 26 (low g12513277 20 j445 z6258684_25 (by decide +kernel)) (high g12513277 20 [5,9,10] 32769 j265 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_21 : ∀ s, Pays (ev g12513277) 21 s → 29 ≤ s := arms g12513277 21 29 26 25 (low g12513277 21 j446 z6258174_26 (by decide +kernel)) (high g12513277 21 [0,6,10,11] 8196 j447 z4123384_21 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12513277_29_23 : ∀ s, Pays (ev g12513277) 23 s → 29 ≤ s := arms g12513277 23 29 25 26 (low g12513277 23 j448 z6258684_25 (by decide +kernel)) (high g12513277 23 [0,2,8] 8200 j298 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z12513277_29 : Bound g12513277 29 := by
  apply fan g12513277 29 ⟨0,depOf _ 0 32768 (by decide +kernel)⟩ ?_ nf12513277 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 8196 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g12513277) (active _ _ dep))
    · exact ncOf _ 2 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g12513277) (active _ _ dep))
    · exact ncOf _ 13 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 2097153 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g12513277) (active _ _ dep))
    · exact ncOf _ 17 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g12513277) (active _ _ dep))
    · exact ncOf _ 23 b 32769 (by cases b <;> decide +kernel)
  · intro p mem
    fin_cases p
    · exact a12513277_29_0
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g12513277) mem)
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
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g12513277) mem)
    · exact a12513277_29_13
    · exact a12513277_29_14
    · exact a12513277_29_15
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g12513277) mem)
    · exact a12513277_29_17
    · exact a12513277_29_18
    · exact a12513277_29_19
    · exact a12513277_29_20
    · exact a12513277_29_21
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g12513277) mem)
    · exact a12513277_29_23
private theorem a8388600_30_3 : ∀ s, Pays (ev g8388600) 3 s → 30 ≤ s := arms g8388600 3 30 27 26 (low g8388600 3 j380 z8387576_27 (by decide +kernel)) (high g8388600 3 [13,14,18] 32784 j381 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_4 : ∀ s, Pays (ev g8388600) 4 s → 30 ≤ s := arms g8388600 4 30 27 26 (low g8388600 4 j382 z8387576_27 (by decide +kernel)) (high g8388600 4 [14,15,19] 8200 j383 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_5 : ∀ s, Pays (ev g8388600) 5 s → 30 ≤ s := arms g8388600 5 30 27 26 (low g8388600 5 j449 z8386552_27 (by decide +kernel)) (high g8388600 5 [13,15,16,20] 16392 j385 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_6 : ∀ s, Pays (ev g8388600) 6 s → 30 ≤ s := arms g8388600 6 30 27 26 (low g8388600 6 j450 z8386552_27 (by decide +kernel)) (high g8388600 6 [14,16,17,21] 8200 j387 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_7 : ∀ s, Pays (ev g8388600) 7 s → 30 ≤ s := arms g8388600 7 30 27 26 (low g8388600 7 j451 z8386552_27 (by decide +kernel)) (high g8388600 7 [15,17,18,22] 8200 j389 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_8 : ∀ s, Pays (ev g8388600) 8 s → 30 ≤ s := arms g8388600 8 30 27 26 (low g8388600 8 j390 z8387576_27 (by decide +kernel)) (high g8388600 8 [16,18,19] 8200 j391 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_9 : ∀ s, Pays (ev g8388600) 9 s → 30 ≤ s := arms g8388600 9 30 27 26 (low g8388600 9 j392 z8387576_27 (by decide +kernel)) (high g8388600 9 [17,19,20] 8200 j393 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_10 : ∀ s, Pays (ev g8388600) 10 s → 30 ≤ s := arms g8388600 10 30 27 26 (low g8388600 10 j394 z8387576_27 (by decide +kernel)) (high g8388600 10 [18,20,21] 8200 j395 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_11 : ∀ s, Pays (ev g8388600) 11 s → 30 ≤ s := arms g8388600 11 30 27 26 (low g8388600 11 j452 z8386552_27 (by decide +kernel)) (high g8388600 11 [13,19,21,22] 16392 j397 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_12 : ∀ s, Pays (ev g8388600) 12 s → 30 ≤ s := arms g8388600 12 30 27 26 (low g8388600 12 j340 z8387576_27 (by decide +kernel)) (high g8388600 12 [14,20,22] 8200 j398 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_13 : ∀ s, Pays (ev g8388600) 13 s → 30 ≤ s := arms g8388600 13 30 27 26 (low g8388600 13 j399 z8387576_27 (by decide +kernel)) (high g8388600 13 [3,5,11] 16400 j400 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_14 : ∀ s, Pays (ev g8388600) 14 s → 30 ≤ s := arms g8388600 14 30 27 26 (low g8388600 14 j453 z8386552_27 (by decide +kernel)) (high g8388600 14 [3,4,6,12] 8224 j402 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_15 : ∀ s, Pays (ev g8388600) 15 s → 30 ≤ s := arms g8388600 15 30 27 26 (low g8388600 15 j403 z8387576_27 (by decide +kernel)) (high g8388600 15 [4,5,7] 8200 j404 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_16 : ∀ s, Pays (ev g8388600) 16 s → 30 ≤ s := arms g8388600 16 30 27 26 (low g8388600 16 j405 z8387576_27 (by decide +kernel)) (high g8388600 16 [5,6,8] 8200 j406 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_17 : ∀ s, Pays (ev g8388600) 17 s → 30 ≤ s := arms g8388600 17 30 27 26 (low g8388600 17 j407 z8387576_27 (by decide +kernel)) (high g8388600 17 [6,7,9] 8200 j408 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_18 : ∀ s, Pays (ev g8388600) 18 s → 30 ≤ s := arms g8388600 18 30 27 26 (low g8388600 18 j454 z8386552_27 (by decide +kernel)) (high g8388600 18 [3,7,8,10] 16400 j410 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_19 : ∀ s, Pays (ev g8388600) 19 s → 30 ≤ s := arms g8388600 19 30 27 26 (low g8388600 19 j455 z8386552_27 (by decide +kernel)) (high g8388600 19 [4,8,9,11] 8200 j412 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_20 : ∀ s, Pays (ev g8388600) 20 s → 30 ≤ s := arms g8388600 20 30 27 26 (low g8388600 20 j456 z8386552_27 (by decide +kernel)) (high g8388600 20 [5,9,10,12] 8200 j99 z1027068_22 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_21 : ∀ s, Pays (ev g8388600) 21 s → 30 ≤ s := arms g8388600 21 30 27 26 (low g8388600 21 j414 z8387576_27 (by decide +kernel)) (high g8388600 21 [6,10,11] 8200 j415 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a8388600_30_22 : ∀ s, Pays (ev g8388600) 22 s → 30 ≤ s := arms g8388600 22 30 27 26 (low g8388600 22 j416 z8387576_27 (by decide +kernel)) (high g8388600 22 [7,11,12] 8200 j417 z4979704_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z8388600_30 : Bound g8388600 30 := by
  apply fan g8388600 30 ⟨3,depOf _ 3 8192 (by decide +kernel)⟩ ?_ nf8388600 ?_
  · intro p dep b
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g8388600) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g8388600) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (2 : V) ∉ raw g8388600) (active _ _ dep))
    · exact ncOf _ 3 b 16400 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 12 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 13 b 16392 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 16 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 17 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 8200 (by cases b <;> decide +kernel)
    · exact ncOf _ 22 b 8200 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g8388600) (active _ _ dep))
  · intro p mem
    fin_cases p
    · exact False.elim ((by decide +kernel : (0 : V) ∉ raw g8388600) mem)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g8388600) mem)
    · exact False.elim ((by decide +kernel : (2 : V) ∉ raw g8388600) mem)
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
    · exact False.elim ((by decide +kernel : (23 : V) ∉ raw g8388600) mem)
private theorem z16772093_29 : Bound g16772093 29 := one g16772093 0 false 27 32768 8196 (by decide +kernel) (by decide +kernel) (low g16772093 0 j457 z16772085_28 (by decide +kernel))
private theorem z12581885_29 : Bound g12581885 29 := one g12581885 0 false 27 32768 8196 (by decide +kernel) (by decide +kernel) (low g12581885 0 j458 z12581373_28 (by decide +kernel))
private theorem z16772861_29 : Bound g16772861 29 := one g16772861 3 false 27 8192 32769 (by decide +kernel) (by decide +kernel) (low g16772861 3 j459 z16771837_28 (by decide +kernel))
private theorem z16770047_29 : Bound g16770047 29 := one g16770047 0 false 27 32768 65538 (by decide +kernel) (by decide +kernel) (low g16770047 0 j460 z16769535_28 (by decide +kernel))
private theorem z16771069_29 : Bound g16771069 29 := one g16771069 0 false 27 32768 8196 (by decide +kernel) (by decide +kernel) (low g16771069 0 j461 z16770045_28 (by decide +kernel))
private theorem z16770815_29 : Bound g16770815 29 := one g16770815 0 false 27 32768 65538 (by decide +kernel) (by decide +kernel) (low g16770815 0 j462 z16769983_28 (by decide +kernel))
private theorem z8384509_29 : Bound g8384509 29 := one g8384509 0 false 27 32768 8196 (by decide +kernel) (by decide +kernel) (low g8384509 0 j463 z8384505_28 (by decide +kernel))
private theorem z8388601_30 : Bound g8388601 30 := one g8388601 0 false 28 32768 8200 (by decide +kernel) (by decide +kernel) (low g8388601 0 j464 z8388600_29 (by decide +kernel))
private theorem a12517373_30_0 : ∀ s, Pays (ev g12517373) 0 s → 30 ≤ s := arms g12517373 0 30 28 0 (low g12517373 0 j465 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_2 : ∀ s, Pays (ev g12517373) 2 s → 30 ≤ s := arms g12517373 2 30 28 0 (low g12517373 2 j466 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_3 : ∀ s, Pays (ev g12517373) 3 s → 30 ≤ s := arms g12517373 3 30 28 0 (low g12517373 3 j467 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_4 : ∀ s, Pays (ev g12517373) 4 s → 30 ≤ s := arms g12517373 4 30 28 0 (low g12517373 4 j468 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_5 : ∀ s, Pays (ev g12517373) 5 s → 30 ≤ s := arms g12517373 5 30 28 0 (low g12517373 5 j469 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_6 : ∀ s, Pays (ev g12517373) 6 s → 30 ≤ s := arms g12517373 6 30 28 0 (low g12517373 6 j470 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_7 : ∀ s, Pays (ev g12517373) 7 s → 30 ≤ s := arms g12517373 7 30 28 0 (low g12517373 7 j471 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_8 : ∀ s, Pays (ev g12517373) 8 s → 30 ≤ s := arms g12517373 8 30 28 0 (low g12517373 8 j472 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_9 : ∀ s, Pays (ev g12517373) 9 s → 30 ≤ s := arms g12517373 9 30 28 0 (low g12517373 9 j473 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_10 : ∀ s, Pays (ev g12517373) 10 s → 30 ≤ s := arms g12517373 10 30 28 0 (low g12517373 10 j474 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_11 : ∀ s, Pays (ev g12517373) 11 s → 30 ≤ s := arms g12517373 11 30 28 0 (low g12517373 11 j475 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_12 : ∀ s, Pays (ev g12517373) 12 s → 30 ≤ s := arms g12517373 12 30 28 0 (low g12517373 12 j476 z12516349_28 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a12517373_30_13 : ∀ s, Pays (ev g12517373) 13 s → 30 ≤ s := arms g12517373 13 30 26 27 (low g12517373 13 j477 z4128765_26 (by decide +kernel)) (high g12517373 13 [2,3,5,11] 32769 j478 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_30_14 : ∀ s, Pays (ev g12517373) 14 s → 30 ≤ s := arms g12517373 14 30 26 27 (low g12517373 14 j479 z4128765_26 (by decide +kernel)) (high g12517373 14 [3,4,6,12] 32769 j436 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_30_15 : ∀ s, Pays (ev g12517373) 15 s → 30 ≤ s := arms g12517373 15 30 26 27 (low g12517373 15 j480 z4128765_26 (by decide +kernel)) (high g12517373 15 [0,4,5,7] 8196 j481 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_30_17 : ∀ s, Pays (ev g12517373) 17 s → 30 ≤ s := arms g12517373 17 30 26 27 (low g12517373 17 j482 z4128765_26 (by decide +kernel)) (high g12517373 17 [2,6,7,9] 32769 j483 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_30_18 : ∀ s, Pays (ev g12517373) 18 s → 30 ≤ s := arms g12517373 18 30 26 27 (low g12517373 18 j484 z4128765_26 (by decide +kernel)) (high g12517373 18 [3,7,8,10] 32769 j485 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_30_19 : ∀ s, Pays (ev g12517373) 19 s → 30 ≤ s := arms g12517373 19 30 26 27 (low g12517373 19 j486 z4128765_26 (by decide +kernel)) (high g12517373 19 [4,8,9,11] 32769 j487 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_30_20 : ∀ s, Pays (ev g12517373) 20 s → 30 ≤ s := arms g12517373 20 30 26 27 (low g12517373 20 j488 z4128765_26 (by decide +kernel)) (high g12517373 20 [5,9,10,12] 32769 j265 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_30_21 : ∀ s, Pays (ev g12517373) 21 s → 30 ≤ s := arms g12517373 21 30 26 27 (low g12517373 21 j489 z4128765_26 (by decide +kernel)) (high g12517373 21 [0,6,10,11] 8196 j490 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_30_23 : ∀ s, Pays (ev g12517373) 23 s → 30 ≤ s := arms g12517373 23 30 26 27 (low g12517373 23 j491 z4128765_26 (by decide +kernel)) (high g12517373 23 [0,2,8,12] 8200 j298 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z12517373_30 : Bound g12517373 30 := by
  apply fan g12517373 30 ⟨0,depOf _ 0 32768 (by decide +kernel)⟩ ?_ nf12517373 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 8196 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g12517373) (active _ _ dep))
    · exact ncOf _ 2 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 12 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 13 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 2097153 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g12517373) (active _ _ dep))
    · exact ncOf _ 17 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g12517373) (active _ _ dep))
    · exact ncOf _ 23 b 32769 (by cases b <;> decide +kernel)
  · intro p mem
    fin_cases p
    · exact a12517373_30_0
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g12517373) mem)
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
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g12517373) mem)
    · exact a12517373_30_17
    · exact a12517373_30_18
    · exact a12517373_30_19
    · exact a12517373_30_20
    · exact a12517373_30_21
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g12517373) mem)
    · exact a12517373_30_23
private theorem z16772093_30 : Bound g16772093 30 := one g16772093 9 false 28 131072 32769 (by decide +kernel) (by decide +kernel) (low g16772093 9 j492 z16771581_29 (by decide +kernel))
private theorem z16770943_30 : Bound g16770943 30 := by
  apply two g16770943 22 28 2 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g16770943 22 j493 z12576639_28 (by decide +kernel))
  · exact (high g16770943 22 [1] 32769 j494 z12576637_27 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z7339775_30 : Bound g7339775 30 := by
  apply two g7339775 1 28 65536 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g7339775 1 j495 z7339773_28 (by decide +kernel))
  · exact (high g7339775 1 [16,22] 32769 j496 z3079933_26 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z12582653_30 : Bound g12582653 30 := one g12582653 16 false 28 32 32769 (by decide +kernel) (by decide +kernel) (low g12582653 16 j497 z12513277_29 (by decide +kernel))
private theorem z12577791_30 : Bound g12577791 30 := by
  apply two g12577791 1 28 65536 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g12577791 1 j498 z12581373_28 (by decide +kernel))
  · exact (high g12577791 1 [16] 32769 j430 z12515837_27 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8388601_31 : Bound g8388601 31 := one g8388601 0 false 29 32768 8200 (by decide +kernel) (by decide +kernel) (low g8388601 0 j464 z8388600_30 (by decide +kernel))
private theorem a12517373_31_0 : ∀ s, Pays (ev g12517373) 0 s → 31 ≤ s := arms g12517373 0 31 28 27 (low g12517373 0 j465 z12516349_28 (by decide +kernel)) (high g12517373 0 [15,21,23] 8196 j361 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_2 : ∀ s, Pays (ev g12517373) 2 s → 31 ≤ s := arms g12517373 2 31 28 27 (low g12517373 2 j466 z12516349_28 (by decide +kernel)) (high g12517373 2 [13,17,23] 32769 j499 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_3 : ∀ s, Pays (ev g12517373) 3 s → 31 ≤ s := arms g12517373 3 31 28 27 (low g12517373 3 j467 z12516349_28 (by decide +kernel)) (high g12517373 3 [13,14,18] 32769 j500 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_4 : ∀ s, Pays (ev g12517373) 4 s → 31 ≤ s := arms g12517373 4 31 28 27 (low g12517373 4 j468 z12516349_28 (by decide +kernel)) (high g12517373 4 [14,15,19] 2097153 j501 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_5 : ∀ s, Pays (ev g12517373) 5 s → 31 ≤ s := arms g12517373 5 31 28 27 (low g12517373 5 j469 z12516349_28 (by decide +kernel)) (high g12517373 5 [13,15,20] 2097153 j502 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_6 : ∀ s, Pays (ev g12517373) 6 s → 31 ≤ s := arms g12517373 6 31 28 27 (low g12517373 6 j470 z12516349_28 (by decide +kernel)) (high g12517373 6 [14,17,21] 32769 j503 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_7 : ∀ s, Pays (ev g12517373) 7 s → 31 ≤ s := arms g12517373 7 31 28 27 (low g12517373 7 j471 z12516349_28 (by decide +kernel)) (high g12517373 7 [15,17,18] 2097153 j504 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_8 : ∀ s, Pays (ev g12517373) 8 s → 31 ≤ s := arms g12517373 8 31 28 27 (low g12517373 8 j472 z12516349_28 (by decide +kernel)) (high g12517373 8 [18,19,23] 32769 j505 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_9 : ∀ s, Pays (ev g12517373) 9 s → 31 ≤ s := arms g12517373 9 31 28 27 (low g12517373 9 j473 z12516349_28 (by decide +kernel)) (high g12517373 9 [17,19,20] 32769 j506 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_10 : ∀ s, Pays (ev g12517373) 10 s → 31 ≤ s := arms g12517373 10 31 28 27 (low g12517373 10 j474 z12516349_28 (by decide +kernel)) (high g12517373 10 [18,20,21] 32769 j507 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_11 : ∀ s, Pays (ev g12517373) 11 s → 31 ≤ s := arms g12517373 11 31 28 27 (low g12517373 11 j475 z12516349_28 (by decide +kernel)) (high g12517373 11 [13,19,21] 32769 j508 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_12 : ∀ s, Pays (ev g12517373) 12 s → 31 ≤ s := arms g12517373 12 31 28 27 (low g12517373 12 j476 z12516349_28 (by decide +kernel)) (high g12517373 12 [14,20,23] 32769 j509 z1998844_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_13 : ∀ s, Pays (ev g12517373) 13 s → 31 ≤ s := arms g12517373 13 31 28 27 (low g12517373 13 j510 z6258686_28 (by decide +kernel)) (high g12517373 13 [2,3,5,11] 32769 j478 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_14 : ∀ s, Pays (ev g12517373) 14 s → 31 ≤ s := arms g12517373 14 31 28 27 (low g12517373 14 j511 z6258686_28 (by decide +kernel)) (high g12517373 14 [3,4,6,12] 32769 j436 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_15 : ∀ s, Pays (ev g12517373) 15 s → 31 ≤ s := arms g12517373 15 31 28 27 (low g12517373 15 j512 z6258686_28 (by decide +kernel)) (high g12517373 15 [0,4,5,7] 8196 j481 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_17 : ∀ s, Pays (ev g12517373) 17 s → 31 ≤ s := arms g12517373 17 31 28 27 (low g12517373 17 j513 z6258686_28 (by decide +kernel)) (high g12517373 17 [2,6,7,9] 32769 j483 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_18 : ∀ s, Pays (ev g12517373) 18 s → 31 ≤ s := arms g12517373 18 31 28 27 (low g12517373 18 j514 z6258686_28 (by decide +kernel)) (high g12517373 18 [3,7,8,10] 32769 j485 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_19 : ∀ s, Pays (ev g12517373) 19 s → 31 ≤ s := arms g12517373 19 31 28 27 (low g12517373 19 j515 z6258686_28 (by decide +kernel)) (high g12517373 19 [4,8,9,11] 32769 j487 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_20 : ∀ s, Pays (ev g12517373) 20 s → 31 ≤ s := arms g12517373 20 31 28 27 (low g12517373 20 j516 z6258686_28 (by decide +kernel)) (high g12517373 20 [5,9,10,12] 32769 j265 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_21 : ∀ s, Pays (ev g12517373) 21 s → 31 ≤ s := arms g12517373 21 31 28 27 (low g12517373 21 j517 z6258686_28 (by decide +kernel)) (high g12517373 21 [0,6,10,11] 8196 j490 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a12517373_31_23 : ∀ s, Pays (ev g12517373) 23 s → 31 ≤ s := arms g12517373 23 31 28 27 (low g12517373 23 j518 z6258686_28 (by decide +kernel)) (high g12517373 23 [0,2,8,12] 8200 j298 z4124408_23 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z12517373_31 : Bound g12517373 31 := by
  apply fan g12517373 31 ⟨0,depOf _ 0 32768 (by decide +kernel)⟩ ?_ nf12517373 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 8196 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g12517373) (active _ _ dep))
    · exact ncOf _ 2 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 12 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 13 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 2097153 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g12517373) (active _ _ dep))
    · exact ncOf _ 17 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g12517373) (active _ _ dep))
    · exact ncOf _ 23 b 32769 (by cases b <;> decide +kernel)
  · intro p mem
    fin_cases p
    · exact a12517373_31_0
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g12517373) mem)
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
    · exact False.elim ((by decide +kernel : (16 : V) ∉ raw g12517373) mem)
    · exact a12517373_31_17
    · exact a12517373_31_18
    · exact a12517373_31_19
    · exact a12517373_31_20
    · exact a12517373_31_21
    · exact False.elim ((by decide +kernel : (22 : V) ∉ raw g12517373) mem)
    · exact a12517373_31_23
private theorem z16773117_30 : Bound g16773117 30 := one g16773117 0 false 28 32768 8196 (by decide +kernel) (by decide +kernel) (low g16773117 0 j519 z16772093_29 (by decide +kernel))
private theorem z12582909_30 : Bound g12582909 30 := one g12582909 0 false 28 32768 8196 (by decide +kernel) (by decide +kernel) (low g12582909 0 j520 z12581885_29 (by decide +kernel))
private theorem z16776189_31 : Bound g16776189 31 := one g16776189 0 false 29 32768 8196 (by decide +kernel) (by decide +kernel) (low g16776189 0 j521 z8388601_30 (by decide +kernel))
private theorem z8388605_31 : Bound g8388605 31 := one g8388605 0 false 29 32768 8196 (by decide +kernel) (by decide +kernel) (low g8388605 0 j522 z8388601_30 (by decide +kernel))
private theorem z16772095_31 : Bound g16772095 31 := by
  apply two g16772095 1 29 65536 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g16772095 1 j523 z16772093_29 (by decide +kernel))
  · exact (high g16772095 1 [16,22] 32769 j430 z12515837_27 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z16773117_31 : Bound g16773117 31 := one g16773117 0 false 29 32768 8196 (by decide +kernel) (by decide +kernel) (low g16773117 0 j519 z16772093_30 (by decide +kernel))
private theorem z16772863_31 : Bound g16772863 31 := by
  apply two g16772863 1 29 65536 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g16772863 1 j524 z16772861_29 (by decide +kernel))
  · exact (high g16772863 1 [16,22] 32769 j428 z12515837_27 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8386559_31 : Bound g8386559 31 := one g8386559 19 false 29 16 32769 (by decide +kernel) (by decide +kernel) (low g8386559 19 j525 z7339775_30 (by decide +kernel))
private theorem z8384511_31 : Bound g8384511 31 := by
  apply two g8384511 1 29 65536 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g8384511 1 j526 z8384509_29 (by decide +kernel))
  · exact (high g8384511 1 [16,22] 32769 j527 z4124669_27 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z12578815_31 : Bound g12578815 31 := one g12578815 0 false 29 32768 65538 (by decide +kernel) (by decide +kernel) (low g12578815 0 j528 z12577791_30 (by decide +kernel))
private theorem z16775679_32 : Bound g16775679 32 := one g16775679 1 false 30 65536 32769 (by decide +kernel) (by decide +kernel) (low g16775679 1 j529 z8388601_31 (by decide +kernel))
private theorem a16771071_32_0 : ∀ s, Pays (ev g16771071) 0 s → 32 ≤ s := arms g16771071 0 32 29 28 (low g16771071 0 j530 z16770047_29 (by decide +kernel)) (high g16771071 0 [15,21,23] 65538 j531 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_1 : ∀ s, Pays (ev g16771071) 1 s → 32 ≤ s := arms g16771071 1 32 29 28 (low g16771071 1 j532 z16771069_29 (by decide +kernel)) (high g16771071 1 [16,22] 32769 j431 z12576637_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_2 : ∀ s, Pays (ev g16771071) 2 s → 32 ≤ s := arms g16771071 2 32 29 28 (low g16771071 2 j533 z16770047_29 (by decide +kernel)) (high g16771071 2 [13,17,23] 32769 j534 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_3 : ∀ s, Pays (ev g16771071) 3 s → 32 ≤ s := arms g16771071 3 32 29 28 (low g16771071 3 j535 z16770047_29 (by decide +kernel)) (high g16771071 3 [13,14,18] 32769 j536 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_4 : ∀ s, Pays (ev g16771071) 4 s → 32 ≤ s := arms g16771071 4 32 29 28 (low g16771071 4 j537 z16770047_29 (by decide +kernel)) (high g16771071 4 [14,15,19] 2097153 j538 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_5 : ∀ s, Pays (ev g16771071) 5 s → 32 ≤ s := arms g16771071 5 32 29 28 (low g16771071 5 j539 z16770815_29 (by decide +kernel)) (high g16771071 5 [13,15,16,20] 2097153 j540 z3124927_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_6 : ∀ s, Pays (ev g16771071) 6 s → 32 ≤ s := arms g16771071 6 32 29 28 (low g16771071 6 j541 z16770815_29 (by decide +kernel)) (high g16771071 6 [14,16,17,21] 32769 j542 z3124927_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_7 : ∀ s, Pays (ev g16771071) 7 s → 32 ≤ s := arms g16771071 7 32 30 0 (low g16771071 7 j543 z16770943_30 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16771071_32_8 : ∀ s, Pays (ev g16771071) 8 s → 32 ≤ s := arms g16771071 8 32 29 28 (low g16771071 8 j544 z16770815_29 (by decide +kernel)) (high g16771071 8 [16,18,19,23] 32769 j545 z3124927_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_9 : ∀ s, Pays (ev g16771071) 9 s → 32 ≤ s := arms g16771071 9 32 29 28 (low g16771071 9 j546 z16770047_29 (by decide +kernel)) (high g16771071 9 [17,19,20] 32769 j547 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_10 : ∀ s, Pays (ev g16771071) 10 s → 32 ≤ s := arms g16771071 10 32 29 28 (low g16771071 10 j548 z16770047_29 (by decide +kernel)) (high g16771071 10 [18,20,21] 32769 j549 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_13 : ∀ s, Pays (ev g16771071) 13 s → 32 ≤ s := arms g16771071 13 32 29 28 (low g16771071 13 j550 z16770047_29 (by decide +kernel)) (high g16771071 13 [2,3,5] 32769 j551 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_14 : ∀ s, Pays (ev g16771071) 14 s → 32 ≤ s := arms g16771071 14 32 29 28 (low g16771071 14 j552 z16770047_29 (by decide +kernel)) (high g16771071 14 [3,4,6] 32769 j553 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_15 : ∀ s, Pays (ev g16771071) 15 s → 32 ≤ s := arms g16771071 15 32 29 28 (low g16771071 15 j554 z16770815_29 (by decide +kernel)) (high g16771071 15 [0,4,5,7] 65538 j555 z3124927_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_16 : ∀ s, Pays (ev g16771071) 16 s → 32 ≤ s := arms g16771071 16 32 30 0 (low g16771071 16 j556 z16770943_30 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16771071_32_17 : ∀ s, Pays (ev g16771071) 17 s → 32 ≤ s := arms g16771071 17 32 29 28 (low g16771071 17 j557 z16770815_29 (by decide +kernel)) (high g16771071 17 [2,6,7,9] 32769 j558 z3124927_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_18 : ∀ s, Pays (ev g16771071) 18 s → 32 ≤ s := arms g16771071 18 32 29 28 (low g16771071 18 j559 z16770815_29 (by decide +kernel)) (high g16771071 18 [3,7,8,10] 32769 j560 z3124927_24 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_19 : ∀ s, Pays (ev g16771071) 19 s → 32 ≤ s := arms g16771071 19 32 29 28 (low g16771071 19 j561 z16770047_29 (by decide +kernel)) (high g16771071 19 [4,8,9] 32769 j562 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_20 : ∀ s, Pays (ev g16771071) 20 s → 32 ≤ s := arms g16771071 20 32 29 28 (low g16771071 20 j563 z16770047_29 (by decide +kernel)) (high g16771071 20 [5,9,10] 32769 j564 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_21 : ∀ s, Pays (ev g16771071) 21 s → 32 ≤ s := arms g16771071 21 32 29 28 (low g16771071 21 j565 z16770047_29 (by decide +kernel)) (high g16771071 21 [0,6,10] 65538 j566 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_22 : ∀ s, Pays (ev g16771071) 22 s → 32 ≤ s := arms g16771071 22 32 29 28 (low g16771071 22 j567 z16771069_29 (by decide +kernel)) (high g16771071 22 [1,7] 32769 j494 z12576637_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16771071_32_23 : ∀ s, Pays (ev g16771071) 23 s → 32 ≤ s := arms g16771071 23 32 29 28 (low g16771071 23 j568 z16770047_29 (by decide +kernel)) (high g16771071 23 [0,2,8] 65538 j313 z6252542_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z16771071_32 : Bound g16771071 32 := by
  apply fan g16771071 32 ⟨0,depOf _ 0 32768 (by decide +kernel)⟩ ?_ nf16771071 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 1 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 2 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (11 : V) ∉ raw g16771071) (active _ _ dep))
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g16771071) (active _ _ dep))
    · exact ncOf _ 13 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 2097153 (by cases b <;> decide +kernel)
    · exact ncOf _ 16 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 17 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 22 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 23 b 32769 (by cases b <;> decide +kernel)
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
    · exact False.elim ((by decide +kernel : (11 : V) ∉ raw g16771071) mem)
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g16771071) mem)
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
  apply two g12582655 1 30 65536 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g12582655 1 j569 z12582653_30 (by decide +kernel))
  · exact (high g12582655 1 [16] 32769 j497 z12513277_29 (by decide) (by decide +kernel) (by decide +kernel))
private theorem z8388605_32 : Bound g8388605 32 := one g8388605 0 false 30 32768 8196 (by decide +kernel) (by decide +kernel) (low g8388605 0 j522 z8388601_31 (by decide +kernel))
private theorem z12582909_32 : Bound g12582909 32 := one g12582909 16 false 30 32 32769 (by decide +kernel) (by decide +kernel) (low g12582909 16 j570 z12517373_31 (by decide +kernel))
private theorem z16776191_33 : Bound g16776191 33 := one g16776191 0 false 31 32768 65538 (by decide +kernel) (by decide +kernel) (low g16776191 0 j571 z16775679_32 (by decide +kernel))
private theorem a16777213_33_0 : ∀ s, Pays (ev g16777213) 0 s → 33 ≤ s := arms g16777213 0 33 31 0 (low g16777213 0 j572 z16776189_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_2 : ∀ s, Pays (ev g16777213) 2 s → 33 ≤ s := arms g16777213 2 33 31 0 (low g16777213 2 j573 z16776189_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_3 : ∀ s, Pays (ev g16777213) 3 s → 33 ≤ s := arms g16777213 3 33 31 0 (low g16777213 3 j574 z16776189_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_4 : ∀ s, Pays (ev g16777213) 4 s → 33 ≤ s := arms g16777213 4 33 31 0 (low g16777213 4 j575 z16776189_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_5 : ∀ s, Pays (ev g16777213) 5 s → 33 ≤ s := arms g16777213 5 33 30 29 (low g16777213 5 j576 z16773117_30 (by decide +kernel)) (high g16777213 5 [13,15,16,20] 2097153 j577 z3125245_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777213_33_6 : ∀ s, Pays (ev g16777213) 6 s → 33 ≤ s := arms g16777213 6 33 30 29 (low g16777213 6 j578 z16773117_30 (by decide +kernel)) (high g16777213 6 [14,16,17,21] 32769 j579 z3125245_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777213_33_7 : ∀ s, Pays (ev g16777213) 7 s → 33 ≤ s := arms g16777213 7 33 30 29 (low g16777213 7 j580 z16773117_30 (by decide +kernel)) (high g16777213 7 [15,17,18,22] 2097153 j581 z3125245_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777213_33_8 : ∀ s, Pays (ev g16777213) 8 s → 33 ≤ s := arms g16777213 8 33 30 29 (low g16777213 8 j582 z16773117_30 (by decide +kernel)) (high g16777213 8 [16,18,19,23] 32769 j583 z3125245_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777213_33_9 : ∀ s, Pays (ev g16777213) 9 s → 33 ≤ s := arms g16777213 9 33 31 0 (low g16777213 9 j584 z16776189_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_10 : ∀ s, Pays (ev g16777213) 10 s → 33 ≤ s := arms g16777213 10 33 31 0 (low g16777213 10 j585 z16776189_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_11 : ∀ s, Pays (ev g16777213) 11 s → 33 ≤ s := arms g16777213 11 33 30 29 (low g16777213 11 j586 z16773117_30 (by decide +kernel)) (high g16777213 11 [13,19,21,22] 32769 j587 z3125245_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777213_33_12 : ∀ s, Pays (ev g16777213) 12 s → 33 ≤ s := arms g16777213 12 33 30 29 (low g16777213 12 j588 z16773117_30 (by decide +kernel)) (high g16777213 12 [14,20,22,23] 32769 j589 z3125245_25 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777213_33_13 : ∀ s, Pays (ev g16777213) 13 s → 33 ≤ s := arms g16777213 13 33 31 0 (low g16777213 13 j590 z8388605_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_14 : ∀ s, Pays (ev g16777213) 14 s → 33 ≤ s := arms g16777213 14 33 31 0 (low g16777213 14 j591 z8388605_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_15 : ∀ s, Pays (ev g16777213) 15 s → 33 ≤ s := arms g16777213 15 33 31 0 (low g16777213 15 j592 z8388605_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_16 : ∀ s, Pays (ev g16777213) 16 s → 33 ≤ s := arms g16777213 16 33 30 29 (low g16777213 16 j593 z12582909_30 (by decide +kernel)) (high g16777213 16 [5,6,8] 32769 j594 z12576637_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777213_33_17 : ∀ s, Pays (ev g16777213) 17 s → 33 ≤ s := arms g16777213 17 33 31 0 (low g16777213 17 j595 z8388605_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_18 : ∀ s, Pays (ev g16777213) 18 s → 33 ≤ s := arms g16777213 18 33 31 0 (low g16777213 18 j596 z8388605_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_19 : ∀ s, Pays (ev g16777213) 19 s → 33 ≤ s := arms g16777213 19 33 31 0 (low g16777213 19 j597 z8388605_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_20 : ∀ s, Pays (ev g16777213) 20 s → 33 ≤ s := arms g16777213 20 33 31 0 (low g16777213 20 j598 z8388605_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_21 : ∀ s, Pays (ev g16777213) 21 s → 33 ≤ s := arms g16777213 21 33 31 0 (low g16777213 21 j599 z8388605_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777213_33_22 : ∀ s, Pays (ev g16777213) 22 s → 33 ≤ s := arms g16777213 22 33 30 29 (low g16777213 22 j600 z12582909_30 (by decide +kernel)) (high g16777213 22 [7,11,12] 32769 j494 z12576637_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777213_33_23 : ∀ s, Pays (ev g16777213) 23 s → 33 ≤ s := arms g16777213 23 33 31 0 (low g16777213 23 j601 z8388605_31 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem z16777213_33 : Bound g16777213 33 := by
  apply fan g16777213 33 ⟨0,depOf _ 0 32768 (by decide +kernel)⟩ ?_ nf16777213 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 8196 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g16777213) (active _ _ dep))
    · exact ncOf _ 2 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 12 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 13 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 2097153 (by cases b <;> decide +kernel)
    · exact ncOf _ 16 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 17 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 22 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 23 b 32769 (by cases b <;> decide +kernel)
  · intro p mem
    fin_cases p
    · exact a16777213_33_0
    · exact False.elim ((by decide +kernel : (1 : V) ∉ raw g16777213) mem)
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
private theorem z8388607_33 : Bound g8388607 33 := one g8388607 0 false 31 32768 65538 (by decide +kernel) (by decide +kernel) (low g8388607 0 j602 z8388605_32 (by decide +kernel))
private theorem a16773119_34_0 : ∀ s, Pays (ev g16773119) 0 s → 34 ≤ s := arms g16773119 0 34 31 30 (low g16773119 0 j603 z16772095_31 (by decide +kernel)) (high g16773119 0 [15,21,23] 65538 j604 z6254590_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_1 : ∀ s, Pays (ev g16773119) 1 s → 34 ≤ s := arms g16773119 1 34 31 30 (low g16773119 1 j588 z16773117_31 (by decide +kernel)) (high g16773119 1 [16,22] 32769 j476 z12516349_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_2 : ∀ s, Pays (ev g16773119) 2 s → 34 ≤ s := arms g16773119 2 34 31 30 (low g16773119 2 j605 z16772095_31 (by decide +kernel)) (high g16773119 2 [13,17,23] 32769 j606 z6254590_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_3 : ∀ s, Pays (ev g16773119) 3 s → 34 ≤ s := arms g16773119 3 34 31 30 (low g16773119 3 j607 z16772095_31 (by decide +kernel)) (high g16773119 3 [13,14,18] 32769 j608 z6254590_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_4 : ∀ s, Pays (ev g16773119) 4 s → 34 ≤ s := arms g16773119 4 34 31 30 (low g16773119 4 j609 z16772095_31 (by decide +kernel)) (high g16773119 4 [14,15,19] 2097153 j610 z6254590_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_5 : ∀ s, Pays (ev g16773119) 5 s → 34 ≤ s := arms g16773119 5 34 31 30 (low g16773119 5 j611 z16772863_31 (by decide +kernel)) (high g16773119 5 [13,15,16,20] 2097153 j612 z3124991_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_6 : ∀ s, Pays (ev g16773119) 6 s → 34 ≤ s := arms g16773119 6 34 31 30 (low g16773119 6 j613 z16772863_31 (by decide +kernel)) (high g16773119 6 [14,16,17,21] 32769 j614 z3124991_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_7 : ∀ s, Pays (ev g16773119) 7 s → 34 ≤ s := arms g16773119 7 34 32 0 (low g16773119 7 j615 z16771071_32 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16773119_34_8 : ∀ s, Pays (ev g16773119) 8 s → 34 ≤ s := arms g16773119 8 34 31 30 (low g16773119 8 j616 z16772863_31 (by decide +kernel)) (high g16773119 8 [16,18,19,23] 32769 j617 z3124991_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_9 : ∀ s, Pays (ev g16773119) 9 s → 34 ≤ s := arms g16773119 9 34 31 30 (low g16773119 9 j618 z16772095_31 (by decide +kernel)) (high g16773119 9 [17,19,20] 32769 j619 z6254590_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_10 : ∀ s, Pays (ev g16773119) 10 s → 34 ≤ s := arms g16773119 10 34 31 30 (low g16773119 10 j620 z16772095_31 (by decide +kernel)) (high g16773119 10 [18,20,21] 32769 j621 z6254590_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_11 : ∀ s, Pays (ev g16773119) 11 s → 34 ≤ s := arms g16773119 11 34 32 0 (low g16773119 11 j622 z16771071_32 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16773119_34_13 : ∀ s, Pays (ev g16773119) 13 s → 34 ≤ s := arms g16773119 13 34 31 30 (low g16773119 13 j623 z8386559_31 (by decide +kernel)) (high g16773119 13 [2,3,5,11] 32769 j624 z8382202_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_14 : ∀ s, Pays (ev g16773119) 14 s → 34 ≤ s := arms g16773119 14 34 31 30 (low g16773119 14 j625 z8384511_31 (by decide +kernel)) (high g16773119 14 [3,4,6] 32769 j626 z12515837_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_15 : ∀ s, Pays (ev g16773119) 15 s → 34 ≤ s := arms g16773119 15 34 31 30 (low g16773119 15 j627 z8386559_31 (by decide +kernel)) (high g16773119 15 [0,4,5,7] 65538 j628 z8382202_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_16 : ∀ s, Pays (ev g16773119) 16 s → 34 ≤ s := arms g16773119 16 34 32 0 (low g16773119 16 j629 z12582655_32 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16773119_34_17 : ∀ s, Pays (ev g16773119) 17 s → 34 ≤ s := arms g16773119 17 34 31 30 (low g16773119 17 j630 z8386559_31 (by decide +kernel)) (high g16773119 17 [2,6,7,9] 32769 j631 z8382202_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_18 : ∀ s, Pays (ev g16773119) 18 s → 34 ≤ s := arms g16773119 18 34 31 30 (low g16773119 18 j632 z8386559_31 (by decide +kernel)) (high g16773119 18 [3,7,8,10] 32769 j633 z8382202_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_19 : ∀ s, Pays (ev g16773119) 19 s → 34 ≤ s := arms g16773119 19 34 31 30 (low g16773119 19 j634 z8386559_31 (by decide +kernel)) (high g16773119 19 [4,8,9,11] 32769 j635 z8382202_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_20 : ∀ s, Pays (ev g16773119) 20 s → 34 ≤ s := arms g16773119 20 34 31 30 (low g16773119 20 j636 z8384511_31 (by decide +kernel)) (high g16773119 20 [5,9,10] 32769 j637 z12515837_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_21 : ∀ s, Pays (ev g16773119) 21 s → 34 ≤ s := arms g16773119 21 34 31 30 (low g16773119 21 j638 z8386559_31 (by decide +kernel)) (high g16773119 21 [0,6,10,11] 65538 j639 z8382202_26 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_22 : ∀ s, Pays (ev g16773119) 22 s → 34 ≤ s := arms g16773119 22 34 31 30 (low g16773119 22 j640 z12578815_31 (by decide +kernel)) (high g16773119 22 [1,7,11] 32769 j494 z12576637_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16773119_34_23 : ∀ s, Pays (ev g16773119) 23 s → 34 ≤ s := arms g16773119 23 34 31 30 (low g16773119 23 j641 z8384511_31 (by decide +kernel)) (high g16773119 23 [0,2,8] 65538 j642 z12515837_27 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z16773119_34 : Bound g16773119 34 := by
  apply fan g16773119 34 ⟨0,depOf _ 0 32768 (by decide +kernel)⟩ ?_ nf16773119 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 1 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 2 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 32769 (by cases b <;> decide +kernel)
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g16773119) (active _ _ dep))
    · exact ncOf _ 13 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 2097153 (by cases b <;> decide +kernel)
    · exact ncOf _ 16 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 17 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 22 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 23 b 32769 (by cases b <;> decide +kernel)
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
    · exact False.elim ((by decide +kernel : (12 : V) ∉ raw g16773119) mem)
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
  apply two g12582911 1 32 65536 32769 (by decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · exact (low g12582911 1 j600 z12582909_32 (by decide +kernel))
  · exact (high g12582911 1 [16] 32769 j570 z12517373_31 (by decide) (by decide +kernel) (by decide +kernel))
private theorem a16777215_36_0 : ∀ s, Pays (ev g16777215) 0 s → 36 ≤ s := arms g16777215 0 36 33 32 (low g16777215 0 j643 z16776191_33 (by decide +kernel)) (high g16777215 0 [15,21,23] 65538 j644 z6258686_29 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_1 : ∀ s, Pays (ev g16777215) 1 s → 36 ≤ s := arms g16777215 1 36 33 32 (low g16777215 1 j645 z16777213_33 (by decide +kernel)) (high g16777215 1 [16,22] 32769 j570 z12517373_30 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_2 : ∀ s, Pays (ev g16777215) 2 s → 36 ≤ s := arms g16777215 2 36 33 32 (low g16777215 2 j646 z16776191_33 (by decide +kernel)) (high g16777215 2 [13,17,23] 32769 j647 z6258686_29 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_3 : ∀ s, Pays (ev g16777215) 3 s → 36 ≤ s := arms g16777215 3 36 33 32 (low g16777215 3 j648 z16776191_33 (by decide +kernel)) (high g16777215 3 [13,14,18] 32769 j649 z6258686_29 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_4 : ∀ s, Pays (ev g16777215) 4 s → 36 ≤ s := arms g16777215 4 36 33 32 (low g16777215 4 j650 z16776191_33 (by decide +kernel)) (high g16777215 4 [14,15,19] 2097153 j651 z6258686_29 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_5 : ∀ s, Pays (ev g16777215) 5 s → 36 ≤ s := arms g16777215 5 36 34 0 (low g16777215 5 j652 z16773119_34 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777215_36_6 : ∀ s, Pays (ev g16777215) 6 s → 36 ≤ s := arms g16777215 6 36 34 0 (low g16777215 6 j653 z16773119_34 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777215_36_7 : ∀ s, Pays (ev g16777215) 7 s → 36 ≤ s := arms g16777215 7 36 34 0 (low g16777215 7 j654 z16773119_34 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777215_36_8 : ∀ s, Pays (ev g16777215) 8 s → 36 ≤ s := arms g16777215 8 36 34 0 (low g16777215 8 j655 z16773119_34 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777215_36_9 : ∀ s, Pays (ev g16777215) 9 s → 36 ≤ s := arms g16777215 9 36 33 32 (low g16777215 9 j656 z16776191_33 (by decide +kernel)) (high g16777215 9 [17,19,20] 32769 j657 z6258686_29 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_10 : ∀ s, Pays (ev g16777215) 10 s → 36 ≤ s := arms g16777215 10 36 33 32 (low g16777215 10 j658 z16776191_33 (by decide +kernel)) (high g16777215 10 [18,20,21] 32769 j659 z6258686_29 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_11 : ∀ s, Pays (ev g16777215) 11 s → 36 ≤ s := arms g16777215 11 36 34 0 (low g16777215 11 j660 z16773119_34 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777215_36_12 : ∀ s, Pays (ev g16777215) 12 s → 36 ≤ s := arms g16777215 12 36 34 0 (low g16777215 12 j661 z16773119_34 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777215_36_13 : ∀ s, Pays (ev g16777215) 13 s → 36 ≤ s := arms g16777215 13 36 33 32 (low g16777215 13 j662 z8388607_33 (by decide +kernel)) (high g16777215 13 [2,3,5,11] 32769 j663 z8384250_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_14 : ∀ s, Pays (ev g16777215) 14 s → 36 ≤ s := arms g16777215 14 36 33 32 (low g16777215 14 j664 z8388607_33 (by decide +kernel)) (high g16777215 14 [3,4,6,12] 32769 j665 z8384250_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_15 : ∀ s, Pays (ev g16777215) 15 s → 36 ≤ s := arms g16777215 15 36 33 32 (low g16777215 15 j666 z8388607_33 (by decide +kernel)) (high g16777215 15 [0,4,5,7] 65538 j667 z8384250_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_16 : ∀ s, Pays (ev g16777215) 16 s → 36 ≤ s := arms g16777215 16 36 34 0 (low g16777215 16 j668 z12582911_34 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777215_36_17 : ∀ s, Pays (ev g16777215) 17 s → 36 ≤ s := arms g16777215 17 36 33 32 (low g16777215 17 j669 z8388607_33 (by decide +kernel)) (high g16777215 17 [2,6,7,9] 32769 j670 z8384250_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_18 : ∀ s, Pays (ev g16777215) 18 s → 36 ≤ s := arms g16777215 18 36 33 32 (low g16777215 18 j671 z8388607_33 (by decide +kernel)) (high g16777215 18 [3,7,8,10] 32769 j672 z8384250_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_19 : ∀ s, Pays (ev g16777215) 19 s → 36 ≤ s := arms g16777215 19 36 33 32 (low g16777215 19 j673 z8388607_33 (by decide +kernel)) (high g16777215 19 [4,8,9,11] 32769 j674 z8384250_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_20 : ∀ s, Pays (ev g16777215) 20 s → 36 ≤ s := arms g16777215 20 36 33 32 (low g16777215 20 j675 z8388607_33 (by decide +kernel)) (high g16777215 20 [5,9,10,12] 32769 j676 z8384250_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_21 : ∀ s, Pays (ev g16777215) 21 s → 36 ≤ s := arms g16777215 21 36 33 32 (low g16777215 21 j677 z8388607_33 (by decide +kernel)) (high g16777215 21 [0,6,10,11] 65538 j678 z8384250_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem a16777215_36_22 : ∀ s, Pays (ev g16777215) 22 s → 36 ≤ s := arms g16777215 22 36 34 0 (low g16777215 22 j679 z12582911_34 (by decide +kernel)) (fun k _ => Nat.zero_le k) (by decide)
private theorem a16777215_36_23 : ∀ s, Pays (ev g16777215) 23 s → 36 ≤ s := arms g16777215 23 36 33 32 (low g16777215 23 j680 z8388607_33 (by decide +kernel)) (high g16777215 23 [0,2,8,12] 65538 j681 z8384250_28 (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
private theorem z16777215_36 : Bound g16777215 36 := by
  apply fan g16777215 36 ⟨0,depOf _ 0 32768 (by decide +kernel)⟩ ?_ nf16777215 ?_
  · intro p dep b
    fin_cases p
    · exact ncOf _ 0 b 65538 (by cases b <;> decide +kernel)
    · exact ncOf _ 1 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 2 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 3 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 4 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 5 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 6 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 7 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 8 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 9 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 10 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 11 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 12 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 13 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 14 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 15 b 2097153 (by cases b <;> decide +kernel)
    · exact ncOf _ 16 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 17 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 18 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 19 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 20 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 21 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 22 b 32769 (by cases b <;> decide +kernel)
    · exact ncOf _ 23 b 32769 (by cases b <;> decide +kernel)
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
