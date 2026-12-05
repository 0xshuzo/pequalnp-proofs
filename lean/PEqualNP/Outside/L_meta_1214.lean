import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1214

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


abbrev Stat := Bool ⊕ ℕ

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
  List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat)) ++ [Sum.inl b]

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
  have h' := gate_elim n _ b s hdep' hnc' hg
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
abbrev Mask := BitVec 8

def bitInput (m : ℕ) (i : Fin 3) : Bool := m.testBit i.val

def majority (x : Fin 3 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

def maskEval (op : GateOp) (l : List Mask) : Mask :=
  match op with
  | .and => l.foldr (· &&& ·) (BitVec.allOnes 8)
  | .or => l.foldr (· ||| ·) 0
  | .not => ~~~(l.headD 0)
  | _ => 0

lemma maskEval_bit {op : GateOp} (hop : op = .and ∨ op = .or ∨ op = .not)
    (l : List Mask) {m : ℕ} (hm : m < 8) :
    (maskEval op l).getLsbD m = op.eval (l.map (·.getLsbD m)) := by
  rcases hop with rfl | rfl | rfl
  · induction l with
    | nil =>
      change (BitVec.allOnes 8).getLsbD m = true
      rw [BitVec.getLsbD_allOnes]
      simp [hm]
    | cons a l ih =>
      simpa [maskEval, GateOp.eval] using (congrArg (fun u => a.getLsbD m && u) ih)
  · induction l with
    | nil => simp [maskEval, GateOp.eval]
    | cons a l ih =>
      simpa [maskEval, GateOp.eval] using (congrArg (fun u => a.getLsbD m || u) ih)
  · cases l with
    | nil =>
      change (BitVec.allOnes 8).getLsbD m = true
      rw [BitVec.getLsbD_allOnes]
      simp [hm]
    | cons a l => simp [maskEval, GateOp.eval, hm]

def maskWires (gs : List Gate) (w : List Mask) : List Mask :=
  gs.foldl (fun w g => w ++ [maskEval g.op (g.inputs.map fun i => w.getD i 0)]) w

lemma maskWires_bits (gs : List Gate) (w : List Mask) {m : ℕ} (hm : m < 8)
    (hok : ∀ g ∈ gs, Ok g) :
    (maskWires gs w).map (·.getLsbD m) = wiresFrom gs (w.map (·.getLsbD m)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [show maskWires (g :: gs) w = maskWires gs
        (w ++ [maskEval g.op (g.inputs.map fun i => w.getD i 0)]) from rfl,
      ih _ (fun g hg => hok g (List.mem_cons_of_mem _ hg))]
    have hp : g.op = .and ∨ g.op = .or ∨ g.op = .not := (hok g List.mem_cons_self).1
    have hh (i : ℕ) : (w.getD i 0).getLsbD m = (w.map (·.getLsbD m)).getD i false := by
      by_cases h : i < w.length
      · simp [List.getD_eq_getElem?_getD, h]
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h),
          List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h)]
        simp
    rw [show wiresFrom (g :: gs) (w.map (·.getLsbD m)) = wiresFrom gs
        (w.map (·.getLsbD m) ++ [g.op.eval (g.inputs.map fun i =>
          (w.map (·.getLsbD m)).getD i false)]) from rfl]
    have heq : ((fun x : Mask => x.getLsbD m) ∘ fun i => w.getD i 0) =
        (fun i => (w.map (·.getLsbD m)).getD i false) := funext hh
    simp only [List.map_append, List.map_cons, List.map_nil, maskEval_bit hp _ hm, List.map_map, heq]

def moves (p : List Mask) : List Mask :=
  (p.map (~~~·) ++ p.flatMap (fun a => p.flatMap fun b => [a &&& b, a ||| b])).eraseDups

def safe : ℕ → List Mask → Bool
  | 0, p => !(p.contains 232)
  | 1, p => !(p.contains 232 || (moves p).contains 232)
  | k + 2, p => safe (k+1) p && ((moves p).filter (fun a => !p.contains a)).all
      (fun a => safe (k+1) (a :: p))

lemma maskEval_mem (g : Gate) (w p : List Mask) (h : Ok g)
    (h0 : (0 : Mask) ∈ p) (h1 : (255 : Mask) ∈ p) (hw : ∀ a ∈ w, a ∈ p) :
    maskEval g.op (g.inputs.map fun i => w.getD i 0) ∈ p ++ moves p := by
  have ha (i : ℕ) : w.getD i (0 : Mask) ∈ p := by
    by_cases hi : i < w.length
    · apply hw
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact List.getElem_mem _
    · rwa [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
  have hn (a : Mask) (h : a ∈ p) : ~~~a ∈ moves p := by
    simp [moves, List.mem_map_of_mem h]
  have hb (a b : Mask) (ha : a ∈ p) (hb : b ∈ p) :
      a &&& b ∈ moves p ∧ a ||| b ∈ moves p := by
    constructor <;> (simp only [moves, List.mem_eraseDups, List.mem_append]; right
                     apply List.mem_flatMap.mpr; refine ⟨a, ha, ?_⟩
                     apply List.mem_flatMap.mpr; exact ⟨b, hb, by simp⟩)
  obtain ⟨op, l⟩ := g
  obtain ⟨hp, hl⟩ := h
  change op = .and ∨ op = .or ∨ op = .not at hp
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · rcases hp with rfl | rfl | rfl
    · exact List.mem_append_left _ h1
    · exact List.mem_append_left _ h0
    · exact List.mem_append_left _ (show ~~~(0 : Mask) ∈ p from h1)
  · rcases hp with rfl | rfl | rfl
    · change w.getD a 0 &&& BitVec.allOnes 8 ∈ p ++ moves p
      rw [BitVec.and_allOnes]
      exact List.mem_append_left _ (ha a)
    · simpa [maskEval] using List.mem_append_left (moves p) (ha a)
    · exact List.mem_append_right _ (hn _ (ha a))
  · rcases hp with rfl | rfl | rfl
    · change w.getD a 0 &&& (w.getD b 0 &&& BitVec.allOnes 8) ∈ p ++ moves p
      rw [BitVec.and_allOnes]
      exact List.mem_append_right _ (hb _ _ (ha a) (ha b)).1
    · simpa [maskEval] using List.mem_append_right p (hb _ _ (ha a) (ha b)).2
    · exact List.mem_append_right _ (hn _ (ha a))
  · simp at hl

lemma safe_zero {t : ℕ} {p : List Mask} (h : safe t p = true) : (232 : Mask) ∉ p := by
  induction t generalizing p with
  | zero => simpa [safe] using h
  | succ t ih =>
    cases t with
    | zero =>
      have hn : (232 : Mask) ∉ p ++ moves p := by simpa [safe] using h
      exact fun ha => hn (List.mem_append_left _ ha)
    | succ k => exact ih (Bool.and_eq_true_iff.mp h).1

lemma maskWires_safe (t : ℕ) (gs : List Gate) (w p : List Mask) (h : safe t p = true)
    (hlen : gs.length ≤ t) (h0 : (0 : Mask) ∈ p) (h1 : (255 : Mask) ∈ p)
    (hw : ∀ a ∈ w, a ∈ p) (hok : ∀ g ∈ gs, Ok g) :
    (232 : Mask) ∉ maskWires gs w := by
  induction t generalizing gs w p with
  | zero =>
    have e : gs = [] := List.length_eq_zero_iff.mp (by omega)
    subst gs
    exact fun hm => safe_zero h (hw _ hm)
  | succ t ih =>
    cases gs with
    | nil => exact fun hm => safe_zero h (hw _ hm)
    | cons g gs =>
      let a := maskEval g.op (g.inputs.map fun i => w.getD i 0)
      have ha : a ∈ p ++ moves p := maskEval_mem g w p (hok g List.mem_cons_self) h0 h1 hw
      have hl' : gs.length ≤ t := by simp at hlen; omega
      have hg' (g' : Gate) (hg : g' ∈ gs) : Ok g' := hok g' (List.mem_cons_of_mem _ hg)
      change (232 : Mask) ∉ maskWires gs (w ++ [a])
      cases t with
      | zero =>
        have e : gs = [] := List.length_eq_zero_iff.mp (by omega)
        subst gs
        have hn : (232 : Mask) ∉ p ++ moves p := by simpa [safe] using h
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hn (List.mem_append_left _ (hw _ hm))
        · have e : a = (232 : Mask) := (List.mem_singleton.mp hm).symm
          exact hn (e ▸ ha)
      | succ k =>
        obtain ⟨hbelow, hall⟩ := Bool.and_eq_true_iff.mp h
        by_cases hap : a ∈ p
        · apply ih gs (w ++ [a]) p hbelow hl' h0 h1 _ hg'
          intro b hb
          rcases List.mem_append.mp hb with hb | hb
          · exact hw _ hb
          · rw [List.mem_singleton.mp hb]; exact hap
        · have ham : a ∈ (moves p).filter (fun a => !p.contains a) :=
            List.mem_filter.mpr ⟨(List.mem_append.mp ha).resolve_left hap, by simpa using hap⟩
          apply ih gs (w ++ [a]) (a :: p) (List.all_eq_true.mp hall _ ham) hl'
            (List.mem_cons_of_mem _ h0) (List.mem_cons_of_mem _ h1) _ hg'
          intro b hb
          rcases List.mem_append.mp hb with hb | hb
          · exact List.mem_cons_of_mem _ (hw _ hb)
          · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hb))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma triangle_test : safe 3 [0, 255, 170, 204, 240] = true := by decide +kernel

lemma majority_lower (s : ℕ) (h : HasCircuitSize 3 majority s) : 4 ≤ s := by
  by_contra hn
  obtain ⟨C, hok, hsize, hev⟩ := h
  have hl : C.gates.length ≤ 3 := by unfold Circuit.size at hsize; omega
  let w := maskWires C.gates [170, 204, 240]
  have hno : (232 : Mask) ∉ w := by
    apply maskWires_safe 3 C.gates _ _ triangle_test hl (by decide) (by decide) _ hok
    intro a ha
    simp at ha ⊢
    tauto
  have he : w.getD C.output 0 = 232 := by
    apply BitVec.eq_of_getLsbD_eq
    intro m hm
    have hh := maskWires_bits C.gates [170, 204, 240] hm hok
    have hw : ([170, 204, 240] : List Mask).map (·.getLsbD m) = List.ofFn (bitInput m) := by
      interval_cases m <;> decide
    rw [hw] at hh
    have hw' : ((w.map (·.getLsbD m)).getD C.output false) = (w.getD C.output 0).getLsbD m := by
      by_cases h : C.output < w.length
      · simp [List.getD_eq_getElem?_getD, h]
      · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h),
          List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
        simp
    rw [← hw', hh]
    change C.eval (List.ofFn (bitInput m)) = _
    rw [hev]
    interval_cases m <;> decide
  by_cases ho : C.output < w.length
  · apply hno
    rw [← he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho]
    exact List.getElem_mem _
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt ho)] at he
    contradiction
abbrev Fn8 := (Fin 8 → Bool) → Bool

def fixing (f : Fn8) (i : Fin 8) (b : Bool) : Fn8 :=
  fun x => f (Function.update x i b)

def Dep8 (f : Fn8) (i : Fin 8) : Prop :=
  ∃ x : Fin 8 → Bool, f (Function.update x i (!x i)) ≠ f x

def NC8 (f : Fn8) : Prop := ∃ x y, f x ≠ f y

def Lower8 (f : Fn8) (k : ℕ) : Prop :=
  ∀ s, HasCircuitSize 8 f s → k ≤ s

def bits8 (m : ℕ) (i : Fin 8) : Bool := m.testBit i.val

lemma dep_witness (f : Fn8) (i : Fin 8) (m : ℕ)
    (h : fixing f i (!bits8 m i) (bits8 m) ≠ f (bits8 m)) : Dep8 f i :=
  ⟨bits8 m, h⟩

lemma dep_lb (f : Fn8) (T : Finset (Fin 8)) (k : ℕ)
    (hcard : k + 1 ≤ T.card) (hdep : ∀ i ∈ T, Dep8 f i) : Lower8 f k := by
  intro s h
  have hc := dep_lower_set 8 f T hdep s h
  omega

lemma one_lb (f g : Fn8) (i : Fin 8) (b : Bool) (k : ℕ) (hk : 0 < k)
    (hd : Dep8 f i) (he : ∀ x, fixing f i b x = g x) (hn : NC8 g)
    (hg : Lower8 g k) : Lower8 f (k+1) := by
  intro s h
  obtain ⟨C, hC, hsz, hfun⟩ := h
  have h' : HasCircuitSize 8 f (s-1+1) := ⟨C, hC, by omega, hfun⟩
  have he' : fixing f i b = g := funext he
  have hn' : NC8 (fixing f i b) := by rwa [he']
  have hr := one_gate_at 7 f i b (s-1) hd hn' h'
  change HasCircuitSize 8 (fixing f i b) (s-1) at hr
  rw [he'] at hr
  have := hg _ hr
  omega

lemma two_lb (f g0 g1 : Fn8) (i : Fin 8) (k : ℕ)
    (hd : Dep8 f i) (he0 : ∀ x, fixing f i false x = g0 x)
    (he1 : ∀ x, fixing f i true x = g1 x) (hn0 : NC8 g0) (hn1 : NC8 g1)
    (hg0 : Lower8 g0 k) (hg1 : Lower8 g1 k) : Lower8 f (k+2) := by
  intro s h
  have he0' : fixing f i false = g0 := funext he0
  have he1' : fixing f i true = g1 := funext he1
  have hn (b : Bool) : NC8 (fixing f i b) := by
    cases b
    · rwa [he0']
    · rwa [he1']
  obtain ⟨b, s', hs', hr⟩ := gate_elim_at 7 f i s hd hn h
  change HasCircuitSize 8 (fixing f i b) s' at hr
  cases b
  · rw [he0'] at hr
    have := hg0 _ hr
    omega
  · rw [he1'] at hr
    have := hg1 _ hr
    omega

lemma triangle_lb (f : Fn8) (π : Fin 8 → Fin 3)
    (he : ∀ x : Fin 3 → Bool, f (x ∘ π) = majority x) : Lower8 f 4 := by
  intro s h
  have hr := relabel_size π f s h
  rw [show (fun x => f (x ∘ π)) = majority from funext he] at hr
  exact majority_lower s hr

lemma transfer_lb (f : Fn8) (k : ℕ) (hf : Lower8 f k) (C : Circuit)
    (hm : Monotone2 C) (he : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = f x) : k ≤ C.size := by
  apply hf
  refine ⟨C, ?_, le_rfl, he⟩
  intro g hg
  have ⟨hop, hl⟩ := hm g hg
  rcases hop with hop | hop
  · exact ⟨Or.inl hop, hl⟩
  · exact ⟨Or.inr (Or.inl hop), hl⟩
def f000 : Fn8 := fun x => (x 0 && x 1) || (x 2 && x 3) || (x 4 && x 5) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f000_lb7 : Lower8 f000 7 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 8 else if i = 3 then 4 else if i = 4 then 32 else if i = 5 then 16 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f000 i (!bits8 (w i) i) (bits8 (w i)) ≠ f000 (bits8 (w i)) := by decide +kernel
  exact dep_lb f000 T 7 (by decide +kernel) (fun i hi => dep_witness f000 i (w i) (h i hi))

def f001 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 4 && x 5) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f001_lb7 : Lower8 f001 7 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 32 else if i = 5 then 16 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f001 i (!bits8 (w i) i) (bits8 (w i)) ≠ f001 (bits8 (w i)) := by decide +kernel
  exact dep_lb f001 T 7 (by decide +kernel) (fun i hi => dep_witness f001 i (w i) (h i hi))

def f002 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 3) || (x 4 && x 5) || (x 6 && x 7)

def f003 : Fn8 := fun x => (x 0 && x 1) || (x 1 && x 3) || (x 4 && x 5) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f003_lb6 : Lower8 f003 6 := by
  let T : Finset (Fin 8) := {0, 1, 3, 4, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 3 then 2 else if i = 4 then 32 else if i = 5 then 16 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f003 i (!bits8 (w i) i) (bits8 (w i)) ≠ f003 (bits8 (w i)) := by decide +kernel
  exact dep_lb f003 T 6 (by decide +kernel) (fun i hi => dep_witness f003 i (w i) (h i hi))

def f004 : Fn8 := fun x => x 0 || (x 1 && x 3) || (x 4 && x 5) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f004_lb6 : Lower8 f004 6 := by
  let T : Finset (Fin 8) := {0, 1, 3, 4, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 0 else if i = 1 then 8 else if i = 3 then 2 else if i = 4 then 32 else if i = 5 then 16 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f004 i (!bits8 (w i) i) (bits8 (w i)) ≠ f004 (bits8 (w i)) := by decide +kernel
  exact dep_lb f004 T 6 (by decide +kernel) (fun i hi => dep_witness f004 i (w i) (h i hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f002_lb8 : Lower8 f002 8 := by
  apply two_lb f002 f003 f004 2 6 (dep_witness f002 2 1 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f002, f003, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f002, f004, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f003_lb6
  · exact f004_lb6

def f005 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 3 && x 4) || (x 3 && x 5) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f005_lb7 : Lower8 f005 7 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 16 else if i = 4 then 8 else if i = 5 then 8 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f005 i (!bits8 (w i) i) (bits8 (w i)) ≠ f005 (bits8 (w i)) := by decide +kernel
  exact dep_lb f005 T 7 (by decide +kernel) (fun i hi => dep_witness f005 i (w i) (h i hi))

def f006 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f006_lb7 : Lower8 f006 7 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 1 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f006 i (!bits8 (w i) i) (bits8 (w i)) ≠ f006 (bits8 (w i)) := by decide +kernel
  exact dep_lb f006 T 7 (by decide +kernel) (fun i hi => dep_witness f006 i (w i) (h i hi))

def f007 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 5) || (x 6 && x 7)

def f008 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f008_lb6 : Lower8 f008 6 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f008 i (!bits8 (w i) i) (bits8 (w i)) ≠ f008 (bits8 (w i)) := by decide +kernel
  exact dep_lb f008 T 6 (by decide +kernel) (fun i hi => dep_witness f008 i (w i) (h i hi))

def f009 : Fn8 := fun x => x 1 || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f009_lb6 : Lower8 f009 6 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 4 else if i = 1 then 0 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f009 i (!bits8 (w i) i) (bits8 (w i)) ≠ f009 (bits8 (w i)) := by decide +kernel
  exact dep_lb f009 T 6 (by decide +kernel) (fun i hi => dep_witness f009 i (w i) (h i hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f007_lb8 : Lower8 f007 8 := by
  apply two_lb f007 f008 f009 5 6 (dep_witness f007 5 2 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f007, f008, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f007, f009, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f008_lb6
  · exact f009_lb6

def f010 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 5 && x 6) || (x 5 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f010_lb7 : Lower8 f010 7 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 64 else if i = 6 then 32 else 32
  have h : ∀ i : Fin 8, i ∈ T → fixing f010 i (!bits8 (w i) i) (bits8 (w i)) ≠ f010 (bits8 (w i)) := by decide +kernel
  exact dep_lb f010 T 7 (by decide +kernel) (fun i hi => dep_witness f010 i (w i) (h i hi))

def f011 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 4 && x 5) || (x 6 && x 7)

def f012 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) || (x 4 && x 5) || (x 6 && x 7)

def f013 : Fn8 := fun x => x 5 || (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) || (x 6 && x 7)

def f014 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) || (x 6 && x 7)

def f015 : Fn8 := fun x => x 7 || (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

def f016 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f016_lb4 : Lower8 f016 4 := by
  exact triangle_lb f016 (fun i => if i = 0 then 0 else if i = 1 then 1 else 2) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f015_lb5 : Lower8 f015 5 := by
  apply one_lb f015 f016 7 false 4 (by decide) (dep_witness f015 7 0 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f015, f016, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f016_lb4

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f014_lb6 : Lower8 f014 6 := by
  apply one_lb f014 f015 6 true 5 (by decide) (dep_witness f014 6 128 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f014, f015, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f015_lb5

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f013_lb7 : Lower8 f013 7 := by
  apply one_lb f013 f014 5 false 6 (by decide) (dep_witness f013 5 0 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f013, f014, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f014_lb6

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f012_lb8 : Lower8 f012 8 := by
  apply one_lb f012 f013 4 true 7 (by decide) (dep_witness f012 4 32 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f012, f013, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f013_lb7

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f011_lb9 : Lower8 f011 9 := by
  apply one_lb f011 f012 3 false 8 (by decide) (dep_witness f011 3 1 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f011, f012, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f012_lb8

def f017 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 4) || (x 1 && x 5) || (x 6 && x 7)

def f018 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 3) || (x 1 && x 4) || (x 1 && x 5) || (x 6 && x 7)

def f019 : Fn8 := fun x => (x 0 && x 1) || (x 1 && x 4) || (x 1 && x 5) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f019_lb5 : Lower8 f019 5 := by
  let T : Finset (Fin 8) := {0, 1, 4, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 4 then 2 else if i = 5 then 2 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f019 i (!bits8 (w i) i) (bits8 (w i)) ≠ f019 (bits8 (w i)) := by decide +kernel
  exact dep_lb f019 T 5 (by decide +kernel) (fun i hi => dep_witness f019 i (w i) (h i hi))

def f020 : Fn8 := fun x => x 0 || (x 1 && x 4) || (x 1 && x 5) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f020_lb5 : Lower8 f020 5 := by
  let T : Finset (Fin 8) := {0, 1, 4, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 0 else if i = 1 then 16 else if i = 4 then 2 else if i = 5 then 2 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f020 i (!bits8 (w i) i) (bits8 (w i)) ≠ f020 (bits8 (w i)) := by decide +kernel
  exact dep_lb f020 T 5 (by decide +kernel) (fun i hi => dep_witness f020 i (w i) (h i hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f018_lb7 : Lower8 f018 7 := by
  apply two_lb f018 f019 f020 3 5 (dep_witness f018 3 1 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f018, f019, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f018, f020, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f019_lb5
  · exact f020_lb5

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f017_lb8 : Lower8 f017 8 := by
  apply one_lb f017 f018 2 false 7 (by decide) (dep_witness f017 2 1 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f017, f018, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f018_lb7

def f021 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 4) || (x 2 && x 5) || (x 6 && x 7)

def f022 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 2 && x 5) || (x 6 && x 7)

def f023 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f023_lb5 : Lower8 f023 5 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f023 i (!bits8 (w i) i) (bits8 (w i)) ≠ f023 (bits8 (w i)) := by decide +kernel
  exact dep_lb f023 T 5 (by decide +kernel) (fun i hi => dep_witness f023 i (w i) (h i hi))

def f024 : Fn8 := fun x => x 2 || (x 0 && x 1) || (x 0 && x 3) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f024_lb5 : Lower8 f024 5 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 0 else if i = 3 then 1 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f024 i (!bits8 (w i) i) (bits8 (w i)) ≠ f024 (bits8 (w i)) := by decide +kernel
  exact dep_lb f024 T 5 (by decide +kernel) (fun i hi => dep_witness f024 i (w i) (h i hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f022_lb7 : Lower8 f022 7 := by
  apply two_lb f022 f023 f024 5 5 (dep_witness f022 5 4 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f022, f023, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f022, f024, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f023_lb5
  · exact f024_lb5

def f025 : Fn8 := fun x => x 1 || (x 0 && x 2) || (x 0 && x 3) || (x 2 && x 5) || (x 6 && x 7)

def f026 : Fn8 := fun x => x 1 || (x 0 && x 2) || (x 2 && x 5) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f026_lb5 : Lower8 f026 5 := by
  let T : Finset (Fin 8) := {0, 1, 2, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 4 else if i = 1 then 0 else if i = 2 then 1 else if i = 5 then 4 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f026 i (!bits8 (w i) i) (bits8 (w i)) ≠ f026 (bits8 (w i)) := by decide +kernel
  exact dep_lb f026 T 5 (by decide +kernel) (fun i hi => dep_witness f026 i (w i) (h i hi))

def f027 : Fn8 := fun x => x 0 || x 1 || (x 2 && x 5) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f027_lb5 : Lower8 f027 5 := by
  let T : Finset (Fin 8) := {0, 1, 2, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 32 else if i = 5 then 4 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f027 i (!bits8 (w i) i) (bits8 (w i)) ≠ f027 (bits8 (w i)) := by decide +kernel
  exact dep_lb f027 T 5 (by decide +kernel) (fun i hi => dep_witness f027 i (w i) (h i hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f025_lb7 : Lower8 f025 7 := by
  apply two_lb f025 f026 f027 3 5 (dep_witness f025 3 1 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f025, f026, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f025, f027, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f026_lb5
  · exact f027_lb5

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f021_lb9 : Lower8 f021 9 := by
  apply two_lb f021 f022 f025 4 7 (dep_witness f021 4 2 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f021, f022, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f021, f025, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f022_lb7
  · exact f025_lb7

def f028 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 4) || (x 4 && x 5) || (x 6 && x 7)

def f029 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 4) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f029_lb6 : Lower8 f029 6 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 2 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f029 i (!bits8 (w i) i) (bits8 (w i)) ≠ f029 (bits8 (w i)) := by decide +kernel
  exact dep_lb f029 T 6 (by decide +kernel) (fun i hi => dep_witness f029 i (w i) (h i hi))

def f030 : Fn8 := fun x => x 4 || (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f030_lb6 : Lower8 f030 6 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 0 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f030 i (!bits8 (w i) i) (bits8 (w i)) ≠ f030 (bits8 (w i)) := by decide +kernel
  exact dep_lb f030 T 6 (by decide +kernel) (fun i hi => dep_witness f030 i (w i) (h i hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f028_lb8 : Lower8 f028 8 := by
  apply two_lb f028 f029 f030 5 6 (dep_witness f028 5 16 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f028, f029, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f028, f030, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f029_lb6
  · exact f030_lb6

def f031 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 4) || (x 5 && x 6) || (x 5 && x 7)

def f032 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 5 && x 6) || (x 5 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f032_lb6 : Lower8 f032 6 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 5 then 64 else if i = 6 then 32 else 32
  have h : ∀ i : Fin 8, i ∈ T → fixing f032 i (!bits8 (w i) i) (bits8 (w i)) ≠ f032 (bits8 (w i)) := by decide +kernel
  exact dep_lb f032 T 6 (by decide +kernel) (fun i hi => dep_witness f032 i (w i) (h i hi))

def f033 : Fn8 := fun x => x 1 || (x 0 && x 2) || (x 0 && x 3) || (x 5 && x 6) || (x 5 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f033_lb6 : Lower8 f033 6 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 4 else if i = 1 then 0 else if i = 2 then 1 else if i = 3 then 1 else if i = 5 then 64 else if i = 6 then 32 else 32
  have h : ∀ i : Fin 8, i ∈ T → fixing f033 i (!bits8 (w i) i) (bits8 (w i)) ≠ f033 (bits8 (w i)) := by decide +kernel
  exact dep_lb f033 T 6 (by decide +kernel) (fun i hi => dep_witness f033 i (w i) (h i hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f031_lb8 : Lower8 f031 8 := by
  apply two_lb f031 f032 f033 4 6 (dep_witness f031 4 2 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f031, f032, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f031, f033, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f032_lb6
  · exact f033_lb6

def f034 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 4 && x 5) || (x 4 && x 6) || (x 4 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f034_lb7 : Lower8 f034 7 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 32 else if i = 5 then 16 else if i = 6 then 16 else 16
  have h : ∀ i : Fin 8, i ∈ T → fixing f034 i (!bits8 (w i) i) (bits8 (w i)) ≠ f034 (bits8 (w i)) := by decide +kernel
  exact dep_lb f034 T 7 (by decide +kernel) (fun i hi => dep_witness f034 i (w i) (h i hi))

def f035 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 4 && x 5) || (x 4 && x 6) || (x 5 && x 7)

def f036 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 4 && x 5) || (x 5 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f036_lb6 : Lower8 f036 6 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 32 else if i = 5 then 16 else 32
  have h : ∀ i : Fin 8, i ∈ T → fixing f036 i (!bits8 (w i) i) (bits8 (w i)) ≠ f036 (bits8 (w i)) := by decide +kernel
  exact dep_lb f036 T 6 (by decide +kernel) (fun i hi => dep_witness f036 i (w i) (h i hi))

def f037 : Fn8 := fun x => x 4 || (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 5 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f037_lb6 : Lower8 f037 6 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 0 else if i = 5 then 128 else 32
  have h : ∀ i : Fin 8, i ∈ T → fixing f037 i (!bits8 (w i) i) (bits8 (w i)) ≠ f037 (bits8 (w i)) := by decide +kernel
  exact dep_lb f037 T 6 (by decide +kernel) (fun i hi => dep_witness f037 i (w i) (h i hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f035_lb8 : Lower8 f035 8 := by
  apply two_lb f035 f036 f037 6 6 (dep_witness f035 6 16 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f035, f036, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f035, f037, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f036_lb6
  · exact f037_lb6

def f038 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) || (x 3 && x 4) || (x 3 && x 5) || (x 6 && x 7)

def f039 : Fn8 := fun x => x 4 || x 5 || (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f039_lb8 : Lower8 f039 8 := by
  apply one_lb f039 f013 4 false 7 (by decide) (dep_witness f039 4 0 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f039, f013, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f013_lb7

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f038_lb9 : Lower8 f038 9 := by
  apply one_lb f038 f039 3 true 8 (by decide) (dep_witness f038 3 16 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f038, f039, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f039_lb8

def f040 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 3) || (x 2 && x 4) || (x 3 && x 5) || (x 6 && x 7)

def f041 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 3) || (x 3 && x 5) || (x 6 && x 7)

def f042 : Fn8 := fun x => (x 0 && x 1) || (x 1 && x 3) || (x 3 && x 5) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f042_lb5 : Lower8 f042 5 := by
  let T : Finset (Fin 8) := {0, 1, 3, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 3 then 2 else if i = 5 then 8 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f042 i (!bits8 (w i) i) (bits8 (w i)) ≠ f042 (bits8 (w i)) := by decide +kernel
  exact dep_lb f042 T 5 (by decide +kernel) (fun i hi => dep_witness f042 i (w i) (h i hi))

def f043 : Fn8 := fun x => x 0 || (x 1 && x 3) || (x 3 && x 5) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f043_lb5 : Lower8 f043 5 := by
  let T : Finset (Fin 8) := {0, 1, 3, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 0 else if i = 1 then 8 else if i = 3 then 2 else if i = 5 then 8 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f043 i (!bits8 (w i) i) (bits8 (w i)) ≠ f043 (bits8 (w i)) := by decide +kernel
  exact dep_lb f043 T 5 (by decide +kernel) (fun i hi => dep_witness f043 i (w i) (h i hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f041_lb7 : Lower8 f041 7 := by
  apply two_lb f041 f042 f043 2 5 (dep_witness f041 2 1 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f041, f042, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f041, f043, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f042_lb5
  · exact f043_lb5

def f044 : Fn8 := fun x => x 2 || (x 0 && x 1) || (x 1 && x 3) || (x 3 && x 5) || (x 6 && x 7)

def f045 : Fn8 := fun x => x 2 || (x 1 && x 3) || (x 3 && x 5) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f045_lb5 : Lower8 f045 5 := by
  let T : Finset (Fin 8) := {1, 2, 3, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 1 then 8 else if i = 2 then 0 else if i = 3 then 2 else if i = 5 then 8 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f045 i (!bits8 (w i) i) (bits8 (w i)) ≠ f045 (bits8 (w i)) := by decide +kernel
  exact dep_lb f045 T 5 (by decide +kernel) (fun i hi => dep_witness f045 i (w i) (h i hi))

def f046 : Fn8 := fun x => x 1 || x 2 || (x 3 && x 5) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f046_lb5 : Lower8 f046 5 := by
  let T : Finset (Fin 8) := {1, 2, 3, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 1 then 0 else if i = 2 then 0 else if i = 3 then 32 else if i = 5 then 8 else if i = 6 then 128 else 64
  have h : ∀ i : Fin 8, i ∈ T → fixing f046 i (!bits8 (w i) i) (bits8 (w i)) ≠ f046 (bits8 (w i)) := by decide +kernel
  exact dep_lb f046 T 5 (by decide +kernel) (fun i hi => dep_witness f046 i (w i) (h i hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f044_lb7 : Lower8 f044 7 := by
  apply two_lb f044 f045 f046 0 5 (dep_witness f044 0 2 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f044, f045, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f044, f046, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f045_lb5
  · exact f046_lb5

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f040_lb9 : Lower8 f040 9 := by
  apply two_lb f040 f041 f044 4 7 (dep_witness f040 4 4 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f040, f041, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f040, f044, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f041_lb7
  · exact f044_lb7

def f047 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 3) || (x 2 && x 4) || (x 5 && x 6) || (x 5 && x 7)

def f048 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 2 && x 4) || (x 5 && x 6) || (x 5 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f048_lb6 : Lower8 f048 6 := by
  let T : Finset (Fin 8) := {0, 1, 2, 4, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 4 then 4 else if i = 5 then 64 else if i = 6 then 32 else 32
  have h : ∀ i : Fin 8, i ∈ T → fixing f048 i (!bits8 (w i) i) (bits8 (w i)) ≠ f048 (bits8 (w i)) := by decide +kernel
  exact dep_lb f048 T 6 (by decide +kernel) (fun i hi => dep_witness f048 i (w i) (h i hi))

def f049 : Fn8 := fun x => x 1 || (x 0 && x 2) || (x 2 && x 4) || (x 5 && x 6) || (x 5 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f049_lb6 : Lower8 f049 6 := by
  let T : Finset (Fin 8) := {0, 1, 2, 4, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 4 else if i = 1 then 0 else if i = 2 then 1 else if i = 4 then 4 else if i = 5 then 64 else if i = 6 then 32 else 32
  have h : ∀ i : Fin 8, i ∈ T → fixing f049 i (!bits8 (w i) i) (bits8 (w i)) ≠ f049 (bits8 (w i)) := by decide +kernel
  exact dep_lb f049 T 6 (by decide +kernel) (fun i hi => dep_witness f049 i (w i) (h i hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f047_lb8 : Lower8 f047 8 := by
  apply two_lb f047 f048 f049 3 6 (dep_witness f047 3 2 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f047, f048, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f047, f049, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f048_lb6
  · exact f049_lb6

def f050 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 3) || (x 4 && x 5) || (x 4 && x 6) || (x 5 && x 7)

def f051 : Fn8 := fun x => (x 0 && x 1) || (x 1 && x 3) || (x 4 && x 5) || (x 4 && x 6) || (x 5 && x 7)

def f052 : Fn8 := fun x => (x 0 && x 1) || (x 1 && x 3) || (x 4 && x 5) || (x 5 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f052_lb5 : Lower8 f052 5 := by
  let T : Finset (Fin 8) := {0, 1, 3, 4, 5, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 3 then 2 else if i = 4 then 32 else if i = 5 then 16 else 32
  have h : ∀ i : Fin 8, i ∈ T → fixing f052 i (!bits8 (w i) i) (bits8 (w i)) ≠ f052 (bits8 (w i)) := by decide +kernel
  exact dep_lb f052 T 5 (by decide +kernel) (fun i hi => dep_witness f052 i (w i) (h i hi))

def f053 : Fn8 := fun x => x 4 || (x 0 && x 1) || (x 1 && x 3) || (x 5 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f053_lb5 : Lower8 f053 5 := by
  let T : Finset (Fin 8) := {0, 1, 3, 4, 5, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 3 then 2 else if i = 4 then 0 else if i = 5 then 128 else 32
  have h : ∀ i : Fin 8, i ∈ T → fixing f053 i (!bits8 (w i) i) (bits8 (w i)) ≠ f053 (bits8 (w i)) := by decide +kernel
  exact dep_lb f053 T 5 (by decide +kernel) (fun i hi => dep_witness f053 i (w i) (h i hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f051_lb7 : Lower8 f051 7 := by
  apply two_lb f051 f052 f053 6 5 (dep_witness f051 6 16 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f051, f052, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f051, f053, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f052_lb5
  · exact f053_lb5

def f054 : Fn8 := fun x => x 0 || (x 1 && x 3) || (x 4 && x 5) || (x 4 && x 6) || (x 5 && x 7)

def f055 : Fn8 := fun x => x 0 || (x 1 && x 3) || (x 4 && x 5) || (x 5 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f055_lb5 : Lower8 f055 5 := by
  let T : Finset (Fin 8) := {0, 1, 3, 4, 5, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 0 else if i = 1 then 8 else if i = 3 then 2 else if i = 4 then 32 else if i = 5 then 16 else 32
  have h : ∀ i : Fin 8, i ∈ T → fixing f055 i (!bits8 (w i) i) (bits8 (w i)) ≠ f055 (bits8 (w i)) := by decide +kernel
  exact dep_lb f055 T 5 (by decide +kernel) (fun i hi => dep_witness f055 i (w i) (h i hi))

def f056 : Fn8 := fun x => x 0 || x 4 || (x 1 && x 3) || (x 5 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f056_lb5 : Lower8 f056 5 := by
  let T : Finset (Fin 8) := {0, 1, 3, 4, 5, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 0 else if i = 1 then 8 else if i = 3 then 2 else if i = 4 then 0 else if i = 5 then 128 else 32
  have h : ∀ i : Fin 8, i ∈ T → fixing f056 i (!bits8 (w i) i) (bits8 (w i)) ≠ f056 (bits8 (w i)) := by decide +kernel
  exact dep_lb f056 T 5 (by decide +kernel) (fun i hi => dep_witness f056 i (w i) (h i hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f054_lb7 : Lower8 f054 7 := by
  apply two_lb f054 f055 f056 6 5 (dep_witness f054 6 16 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f054, f055, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f054, f056, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f055_lb5
  · exact f056_lb5

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f050_lb9 : Lower8 f050 9 := by
  apply two_lb f050 f051 f054 2 7 (dep_witness f050 2 1 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f050, f051, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f050, f054, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f051_lb7
  · exact f054_lb7

def f057 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 0 && x 6) || (x 0 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f057_lb7 : Lower8 f057 7 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 6, 7}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 1 else if i = 6 then 1 else 1
  have h : ∀ i : Fin 8, i ∈ T → fixing f057 i (!bits8 (w i) i) (bits8 (w i)) ≠ f057 (bits8 (w i)) := by decide +kernel
  exact dep_lb f057 T 7 (by decide +kernel) (fun i hi => dep_witness f057 i (w i) (h i hi))

def f058 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 0 && x 6) || (x 1 && x 7)

def f059 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 0 && x 6)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f059_lb6 : Lower8 f059 6 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 6}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 1 else 1
  have h : ∀ i : Fin 8, i ∈ T → fixing f059 i (!bits8 (w i) i) (bits8 (w i)) ≠ f059 (bits8 (w i)) := by decide +kernel
  exact dep_lb f059 T 6 (by decide +kernel) (fun i hi => dep_witness f059 i (w i) (h i hi))

def f060 : Fn8 := fun x => x 1 || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 0 && x 6)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f060_lb6 : Lower8 f060 6 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 6}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 4 else if i = 1 then 0 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 1 else 1
  have h : ∀ i : Fin 8, i ∈ T → fixing f060 i (!bits8 (w i) i) (bits8 (w i)) ≠ f060 (bits8 (w i)) := by decide +kernel
  exact dep_lb f060 T 6 (by decide +kernel) (fun i hi => dep_witness f060 i (w i) (h i hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f058_lb8 : Lower8 f058 8 := by
  apply two_lb f058 f059 f060 7 6 (dep_witness f058 7 2 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f058, f059, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f058, f060, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f059_lb6
  · exact f060_lb6

def f061 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 2) || (x 6 && x 7)

def f062 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 2) || (x 6 && x 7)

def f063 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 5) || (x 1 && x 2) || (x 6 && x 7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f063_lb7 : Lower8 f063 7 := by
  apply one_lb f063 f014 5 false 6 (by decide) (dep_witness f063 5 1 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f063, f014, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f014_lb6

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f062_lb8 : Lower8 f062 8 := by
  apply one_lb f062 f063 4 false 7 (by decide) (dep_witness f062 4 1 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f062, f063, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f063_lb7

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f061_lb9 : Lower8 f061 9 := by
  apply one_lb f061 f062 3 false 8 (by decide) (dep_witness f061 3 1 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f061, f062, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f062_lb8

def f064 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 6) || (x 1 && x 7)

def f065 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 7)

def f066 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f066_lb5 : Lower8 f066 5 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 5}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else 1
  have h : ∀ i : Fin 8, i ∈ T → fixing f066 i (!bits8 (w i) i) (bits8 (w i)) ≠ f066 (bits8 (w i)) := by decide +kernel
  exact dep_lb f066 T 5 (by decide +kernel) (fun i hi => dep_witness f066 i (w i) (h i hi))

def f067 : Fn8 := fun x => x 1 || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f067_lb5 : Lower8 f067 5 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 5}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 4 else if i = 1 then 0 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else 1
  have h : ∀ i : Fin 8, i ∈ T → fixing f067 i (!bits8 (w i) i) (bits8 (w i)) ≠ f067 (bits8 (w i)) := by decide +kernel
  exact dep_lb f067 T 5 (by decide +kernel) (fun i hi => dep_witness f067 i (w i) (h i hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f065_lb7 : Lower8 f065 7 := by
  apply two_lb f065 f066 f067 7 5 (dep_witness f065 7 2 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f065, f066, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f065, f067, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f066_lb5
  · exact f067_lb5

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f064_lb8 : Lower8 f064 8 := by
  apply one_lb f064 f065 6 false 7 (by decide) (dep_witness f064 6 2 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f064, f065, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f065_lb7

def f068 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 6) || (x 2 && x 7)

def f069 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 2 && x 7)

def f070 : Fn8 := fun x => x 2 || (x 0 && x 1) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f070_lb5 : Lower8 f070 5 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 5}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 0 else if i = 3 then 1 else if i = 4 then 1 else 1
  have h : ∀ i : Fin 8, i ∈ T → fixing f070 i (!bits8 (w i) i) (bits8 (w i)) ≠ f070 (bits8 (w i)) := by decide +kernel
  exact dep_lb f070 T 5 (by decide +kernel) (fun i hi => dep_witness f070 i (w i) (h i hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f069_lb7 : Lower8 f069 7 := by
  apply two_lb f069 f066 f070 7 5 (dep_witness f069 7 4 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f069, f066, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f069, f070, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f066_lb5
  · exact f070_lb5

def f071 : Fn8 := fun x => x 1 || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 2 && x 7)

def f072 : Fn8 := fun x => x 1 || x 2 || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f072_lb5 : Lower8 f072 5 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 5}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 8 else if i = 1 then 0 else if i = 2 then 0 else if i = 3 then 1 else if i = 4 then 1 else 1
  have h : ∀ i : Fin 8, i ∈ T → fixing f072 i (!bits8 (w i) i) (bits8 (w i)) ≠ f072 (bits8 (w i)) := by decide +kernel
  exact dep_lb f072 T 5 (by decide +kernel) (fun i hi => dep_witness f072 i (w i) (h i hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f071_lb7 : Lower8 f071 7 := by
  apply two_lb f071 f067 f072 7 5 (dep_witness f071 7 4 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f071, f067, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f071, f072, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f067_lb5
  · exact f072_lb5

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f068_lb9 : Lower8 f068 9 := by
  apply two_lb f068 f069 f071 6 7 (dep_witness f068 6 2 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f068, f069, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f068, f071, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f069_lb7
  · exact f071_lb7

def f073 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 6) || (x 6 && x 7)

def f074 : Fn8 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 6)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f074_lb6 : Lower8 f074 6 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 6}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 1 else 2
  have h : ∀ i : Fin 8, i ∈ T → fixing f074 i (!bits8 (w i) i) (bits8 (w i)) ≠ f074 (bits8 (w i)) := by decide +kernel
  exact dep_lb f074 T 6 (by decide +kernel) (fun i hi => dep_witness f074 i (w i) (h i hi))

def f075 : Fn8 := fun x => x 6 || (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f075_lb6 : Lower8 f075 6 := by
  let T : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 6}
  let w : Fin 8 → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 1 else 0
  have h : ∀ i : Fin 8, i ∈ T → fixing f075 i (!bits8 (w i) i) (bits8 (w i)) ≠ f075 (bits8 (w i)) := by decide +kernel
  exact dep_lb f075 T 6 (by decide +kernel) (fun i hi => dep_witness f075 i (w i) (h i hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma f073_lb8 : Lower8 f073 8 := by
  apply two_lb f073 f074 f075 7 6 (dep_witness f073 7 64 (by decide +kernel))
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f073, f074, Function.update] <;> tauto
  · intro x; rw [Bool.eq_iff_iff]; simp [fixing, f073, f075, Function.update] <;> tauto
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  · exact f074_lb6
  · exact f075_lb6

end PEqualNP.Outside.L_meta_1214

theorem PEqualNP.Outside.L_meta_1214 :
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 2 && x 3) || (x 4 && x 5) || (x 6 && x 7)) x) → 7 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 4 && x 5) || (x 6 && x 7)) x) → 7 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 3) || (x 4 && x 5) || (x 6 && x 7)) x) → 8 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 3 && x 4) || (x 3 && x 5) || (x 6 && x 7)) x) → 7 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 6 && x 7)) x) → 7 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 5) || (x 6 && x 7)) x) → 8 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 5 && x 6) || (x 5 && x 7)) x) → 7 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 4 && x 5) || (x 6 && x 7)) x) → 9 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 4) || (x 1 && x 5) || (x 6 && x 7)) x) → 8 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 4) || (x 2 && x 5) || (x 6 && x 7)) x) → 9 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 4) || (x 4 && x 5) || (x 6 && x 7)) x) → 8 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 4) || (x 5 && x 6) || (x 5 && x 7)) x) → 8 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 4 && x 5) || (x 4 && x 6) || (x 4 && x 7)) x) → 7 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 4 && x 5) || (x 4 && x 6) || (x 5 && x 7)) x) → 8 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) || (x 3 && x 4) || (x 3 && x 5) || (x 6 && x 7)) x) → 9 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 3) || (x 2 && x 4) || (x 3 && x 5) || (x 6 && x 7)) x) → 9 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 3) || (x 2 && x 4) || (x 5 && x 6) || (x 5 && x 7)) x) → 8 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 3) || (x 4 && x 5) || (x 4 && x 6) || (x 5 && x 7)) x) → 9 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 0 && x 6) || (x 0 && x 7)) x) → 7 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 0 && x 6) || (x 1 && x 7)) x) → 8 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 2) || (x 6 && x 7)) x) → 9 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 6) || (x 1 && x 7)) x) → 8 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 6) || (x 2 && x 7)) x) → 9 ≤ C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 6) || (x 6 && x 7)) x) → 8 ≤ C.size) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 7 PEqualNP.Outside.L_meta_1214.f000_lb7
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 7 PEqualNP.Outside.L_meta_1214.f001_lb7
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 8 PEqualNP.Outside.L_meta_1214.f002_lb8
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 7 PEqualNP.Outside.L_meta_1214.f005_lb7
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 7 PEqualNP.Outside.L_meta_1214.f006_lb7
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 8 PEqualNP.Outside.L_meta_1214.f007_lb8
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 7 PEqualNP.Outside.L_meta_1214.f010_lb7
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 9 PEqualNP.Outside.L_meta_1214.f011_lb9
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 8 PEqualNP.Outside.L_meta_1214.f017_lb8
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 9 PEqualNP.Outside.L_meta_1214.f021_lb9
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 8 PEqualNP.Outside.L_meta_1214.f028_lb8
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 8 PEqualNP.Outside.L_meta_1214.f031_lb8
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 7 PEqualNP.Outside.L_meta_1214.f034_lb7
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 8 PEqualNP.Outside.L_meta_1214.f035_lb8
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 9 PEqualNP.Outside.L_meta_1214.f038_lb9
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 9 PEqualNP.Outside.L_meta_1214.f040_lb9
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 8 PEqualNP.Outside.L_meta_1214.f047_lb8
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 9 PEqualNP.Outside.L_meta_1214.f050_lb9
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 7 PEqualNP.Outside.L_meta_1214.f057_lb7
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 8 PEqualNP.Outside.L_meta_1214.f058_lb8
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 9 PEqualNP.Outside.L_meta_1214.f061_lb9
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 8 PEqualNP.Outside.L_meta_1214.f064_lb8
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 9 PEqualNP.Outside.L_meta_1214.f068_lb9
  · exact PEqualNP.Outside.L_meta_1214.transfer_lb _ 8 PEqualNP.Outside.L_meta_1214.f073_lb8
