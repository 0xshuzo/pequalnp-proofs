import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69904

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool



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

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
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

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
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

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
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

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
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

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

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

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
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
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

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

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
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
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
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

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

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
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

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
    · simp [hlt, statValid, statVal, wiresFrom]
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

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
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
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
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
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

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
      statVal (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y))
        ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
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

theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s' : ℕ, s' + 1 ≤ s ∧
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
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by simp [hσ, Equiv.swap_apply_right]
    rw [this]; exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨s', hs, h'⟩ := gate_elim_one n _ b s hdep' hnc' hg
  refine ⟨s', hs, ?_⟩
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
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by simp [hσ, Equiv.swap_apply_right]
    rw [this]; exact hx0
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



def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)


theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {m y a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun m y s ((if neg then a ^^^ m else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {m y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun m y s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {m y a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun m y s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {m y t ws} (h : NatRun m y t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) →
      next (m) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])


theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih



theorem simplify_nonot (op : GateOp) (hop : op ≠ GateOp.not) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, g.op ≠ GateOp.not := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp)
  · exact absurd rfl hop
  · simp at hg
  · simp at hg

theorem elim_nonot (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, g.op ≠ GateOp.not) → (∀ g ∈ acc.2, g.op ≠ GateOp.not) →
    ∀ g ∈ (elim n gs acc).2, g.op ≠ GateOp.not := by
  induction gs with
  | nil => intro acc _ h; exact h
  | cons g gs ih =>
    intro acc hg h
    apply ih (elimStep n acc g) (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_nonot _ (hg g List.mem_cons_self) _ _ g' (by simpa using h1)

theorem exists_clean_m (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (h : ∃ C : Circuit, FanInTwo C ∧ (∀ g ∈ C.gates, g.op ≠ GateOp.not) ∧ C.size ≤ s ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) :
    ∃ gs o, CleanL n gs ∧ (∀ (p : ℕ) (g : Gate), gs[p]? = some g → g.op ≠ GateOp.not) ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hC, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, fun p g hp => elim_nonot n C.gates (initId n, []) hC (fun _ h => by simp at h) g (List.mem_of_getElem? hp), hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

open Classical in
theorem run_live_m (n : ℕ) (inv : BFn n → BFn n) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (hm : ∀ (p : ℕ) (g : Gate), gs[p]? = some g → g.op ≠ GateOp.not) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run inv meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then inv (val gs n j) else val gs n j) →
          Run inv meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · exact absurd hop (hm p g hg)
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run_m {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : ∃ C : Circuit, FanInTwo C ∧ (∀ g ∈ C.gates, g.op ≠ GateOp.not) ∧ C.size ≤ s ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (fun a => a) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hm, hlen, ho, hev⟩ := exists_clean_m n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live_m n (fun a => a) gs o hcl hm ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun




theorem run_nil {α inv meet join y t} (h : @Run α inv meet join y t []) : False := by
  have key : ∀ t ws, @Run α inv meet join y t ws → ws ≠ [] := by
    intro t ws h
    induction h using Run.fold with
    | done => simp
    | perm hp _ ih => exact fun he => ih (List.Perm.eq_nil (he ▸ hp))
    | one => simp
    | two => simp
  exact key t [] h rfl

def isort (l : List ℕ) : List ℕ := l.insertionSort (· ≤ ·)

inductive BT where
  | lf : BT
  | nd : BT → List ℕ → BT → BT

def leqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => Nat.beq a b && leqL s t
  | _, _ => false

theorem leqL_eq : ∀ a b : List ℕ, leqL a b = true → a = b
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
      simp only [leqL, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, leqL_eq s t h.2]
  | [], _ :: _, h => by simp [leqL] at h
  | _ :: _, [], h => by simp [leqL] at h

theorem leqL_self : ∀ a : List ℕ, leqL a a = true
  | [] => rfl
  | a :: s => by simp [leqL, leqL_self s]

def ltL : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: s, b :: t => Nat.blt a b || (Nat.beq a b && ltL s t)

def BT.mem : BT → List ℕ → Bool
  | .lf, _ => false
  | .nd l k r, x => leqL x k || (if ltL x k then l.mem x else r.mem x)

def BT.toList : BT → List (List ℕ)
  | .lf => []
  | .nd l k r => l.toList ++ k :: r.toList

theorem BT.mem_toList : ∀ (T : BT) (x : List ℕ), T.mem x = true → x ∈ T.toList
  | .lf, x, h => by simp [BT.mem] at h
  | .nd l k r, x, hm => by
      simp only [BT.mem, Bool.or_eq_true] at hm
      simp only [BT.toList, List.mem_append, List.mem_cons]
      rcases hm with he | hm
      · exact Or.inr (Or.inl (leqL_eq x k he))
      · split at hm
        · exact Or.inl (BT.mem_toList l x hm)
        · exact Or.inr (Or.inr (BT.mem_toList r x hm))

theorem all_app {α : Type} {p : α → Bool} {A B : List α} (ha : A.all p = true) (hb : B.all p = true) :
    (A ++ B).all p = true := by
  rw [List.all_append, ha, hb]; rfl

theorem cover {p : List ℕ → List (ℕ × ℕ) → Bool} (T : BT) (L : List (List ℕ × List (ℕ × ℕ)))
    (hK : T.toList = L.map Prod.fst) (hL : L.all (fun kh => p kh.1 kh.2) = true) :
    ∀ x, T.mem x = true → ∃ h, p x h = true := by
  intro x hx
  have h1 := BT.mem_toList T x hx
  rw [hK, List.mem_map] at h1
  obtain ⟨kh, hkh, rfl⟩ := h1
  exact ⟨kh.2, List.all_eq_true.1 hL kh hkh⟩


def accD (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => Nat.lor (Nat.xor w (Nat.shiftRight w d)) (accD d t)


def accM (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => bif Nat.testBit w q then accM q t else Nat.lor w (accM q t)

theorem accD_of (d i : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit i ≠ w.testBit (d + i) →
    (accD d ws).testBit i = true
  | [], w, hw, _ => by simp at hw
  | u :: t, w, hw, hne => by
      have e : accD d (u :: t) = (u ^^^ (u >>> d)) ||| accD d t := rfl
      rw [e, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight, Bool.or_eq_true]
      rcases List.mem_cons.1 hw with rfl | hw'
      · left; cases h1 : w.testBit i <;> cases h2 : w.testBit (d + i) <;> simp_all
      · right; exact accD_of d i t w hw' hne

theorem accM_of (q p : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit p = true →
    w.testBit q = false → (accM q ws).testBit p = true
  | [], w, hw, _, _ => by simp at hw
  | u :: t, w, hw, hp, hq => by
      rcases List.mem_cons.1 hw with rfl | hw'
      · have e : accM q (w :: t) = w ||| accM q t := by simp [accM, hq]
        rw [e, Nat.testBit_or, hp, Bool.true_or]
      · have ih := accM_of q p t w hw' hp hq
        cases hu : Nat.testBit u q
        · have e : accM q (u :: t) = u ||| accM q t := by simp [accM, hu]
          rw [e, Nat.testBit_or, ih, Bool.or_true]
        · have e : accM q (u :: t) = accM q t := by simp [accM, hu]
          rw [e, ih]

theorem land_sub {R X i : ℕ} (h : Nat.beq (Nat.land R X) R = true) (hi : R.testBit i = true) :
    X.testBit i = true := by
  have he : (R &&& X) = R := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and] at h2
  exact h2

theorem land_of {R X : ℕ} (h : ∀ i, R.testBit i = true → X.testBit i = true) :
    Nat.beq (Nat.land R X) R = true := by
  have he : (R &&& X) = R := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : R.testBit i
    · rfl
    · rw [h i hi]; rfl
  exact Nat.beq_eq_true_eq _ _ ▸ he

def distOK (pD : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  pD.all fun dr => Nat.beq (Nat.land dr.2 (accD dr.1 ws)) dr.2

def monoOK (pM : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  pM.all fun qp => Nat.beq (Nat.land qp.2 (accM qp.1 ws)) qp.2

def via (y : ℕ) (pD pM : List (ℕ × ℕ)) (t : ℕ) (ws : List ℕ) : Bool :=
  Nat.ble ws.length (t + 1) && (t != 0 || leqL ws [y]) && distOK pD ws &&
    (ws.length != t + 1 || monoOK pM ws)


def prsOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) : Bool :=
  pD.all (fun dr => Nat.beq (Nat.land dr.2 (Nat.xor y (Nat.shiftRight y dr.1))) dr.2 &&
    Nat.beq (Nat.land dr.2 (Nat.xor m (Nat.shiftRight m dr.1))) 0) &&
  pM.all (fun qp => Nat.beq (Nat.land qp.2 y) qp.2 && !Nat.testBit y qp.1)

theorem land_zero {R X i : ℕ} (h : Nat.beq (Nat.land R X) 0 = true) (hi : R.testBit i = true) :
    X.testBit i = false := by
  have he : (R &&& X) = 0 := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and, Nat.zero_testBit] at h2
  exact h2

theorem via_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} (hp : prsOK m y pD pM = true) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : via y pD pM t ws = true := by
  simp only [prsOK, Bool.and_eq_true, List.all_eq_true] at hp
  have hl := run_len h
  simp only [via, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨by rw [Nat.ble_eq]; exact hl, ?_⟩, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · right; rw [zero_done h rfl]; exact leqL_self _
    · left; simp only [bne_iff_ne, ne_eq]; omega
  · simp only [distOK, List.all_eq_true]
    intro dr hdr
    apply land_of
    intro i hi
    have h12 := hp.1 dr hdr
    have hy : (y ^^^ (y >>> dr.1)).testBit i = true := land_sub h12.1 hi
    have hmx : (m ^^^ (m >>> dr.1)).testBit i = false := land_zero h12.2 hi
    simp only [Nat.testBit_xor, Nat.testBit_shiftRight] at hy hmx
    have hmm : m.testBit i = m.testBit (dr.1 + i) := by
      cases h1 : m.testBit i <;> cases h2 : m.testBit (dr.1 + i) <;> simp_all
    by_contra hc
    have hall : ∀ w ∈ ws, w.testBit i = w.testBit (dr.1 + i) := by
      intro w hw
      by_contra hne
      exact hc (accD_of dr.1 i ws w hw hne)
    have := run_bits h i (dr.1 + i) hmm hall
    rw [this] at hy; simp at hy
  · by_cases hlen : ws.length = t + 1
    · right
      simp only [monoOK, List.all_eq_true]
      intro qp hqp
      have h1 := hp.2 qp hqp
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      apply land_of
      intro p hpP
      have hyp : y.testBit p = true := land_sub h1.1 hpP
      by_contra hc
      have hle : ∀ w ∈ ws, w.testBit p ≤ w.testBit qp.1 := by
        intro w hw
        cases h2 : w.testBit p
        · exact Bool.false_le _
        · cases h3 : w.testBit qp.1
          · exact absurd (accM_of qp.1 p ws w hw h2 h3) hc
          · exact le_refl _
      have := bits_le h hlen p qp.1 hle
      rw [hyp, h1.2] at this
      exact absurd this (by decide)
    · left; simpa using hlen


def actL : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, w => Nat.bit (w.testBit p) (actL ps w)

theorem actL_testBit : ∀ (pi : List ℕ) (w k : ℕ),
    (actL pi w).testBit k = (pi[k]?.map w.testBit).getD false
  | [], w, k => by simp [actL]
  | p :: ps, w, 0 => by simp [actL, Nat.testBit_bit_zero]
  | p :: ps, w, k + 1 => by simp [actL, Nat.testBit_bit_succ, actL_testBit ps w k]

theorem actL_and (pi : List ℕ) (a b : ℕ) : actL pi (a &&& b) = actL pi a &&& actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_and]

theorem actL_or (pi : List ℕ) (a b : ℕ) : actL pi (a ||| b) = actL pi a ||| actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_or]

theorem actL_xor (pi : List ℕ) (a b : ℕ) : actL pi (a ^^^ b) = actL pi a ^^^ actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_xor]

theorem run_act {m y : ℕ} (pi : List ℕ) (hm : actL pi m = m) (hy : actL pi y = y) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : NatRun m y t (ws.map (actL pi)) := by
  have h2 := Run.map (actL pi) (inv' := (· ^^^ m)) (meet' := (· &&& ·)) (join' := (· ||| ·))
    (fun a => by simp only [actL_xor, hm]) (fun a b => actL_and pi a b) (fun a b => actL_or pi a b) h
  rwa [hy] at h2

def symOK (m y : ℕ) (G : List (List ℕ)) : Bool :=
  G.all fun pi => Nat.beq (actL pi m) m && Nat.beq (actL pi y) y

theorem symOK_mem {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) {pi : List ℕ}
    (hpi : pi ∈ G) : actL pi m = m ∧ actL pi y = y := by
  have := List.all_eq_true.1 hG pi hpi
  simp only [Bool.and_eq_true] at this
  exact ⟨Nat.eq_of_beq_eq_true this.1, Nat.eq_of_beq_eq_true this.2⟩


def hfind (G : List (List ℕ)) (T : BT) (t : ℕ) (h : List (ℕ × ℕ)) (tag : ℕ) (ys : List ℕ) : Bool :=
  match h.lookup tag with
  | some j =>
    match G[j]? with
    | some pi => T.mem (t :: isort (ys.map (actL pi)))
    | none => false
  | none => false

theorem hfind_false {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) (T : BT) (t : ℕ)
    (ih : ∀ ws, NatRun m y t ws → T.mem (t :: isort ws) = false)
    (h : List (ℕ × ℕ)) (tag : ℕ) {ys : List ℕ} (hys : NatRun m y t ys) : hfind G T t h tag ys = false := by
  unfold hfind
  split
  · split
    · rename_i pi hpi
      have hmem : pi ∈ G := List.mem_of_getElem? hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hmem
      exact ih _ (run_act pi hm hy hys)
    · rfl
  · rfl



abbrev U4 := Bool × Bool × Bool × Bool
abbrev UBank := Bool × Bool × Bool × Bool
def unot (a : U4) : U4 := (!a.1, !a.2.1, !a.2.2.1, !a.2.2.2)
def uand (a b : U4) : U4 := (a.1 && b.1, a.2.1 && b.2.1, a.2.2.1 && b.2.2.1, a.2.2.2 && b.2.2.2)
def uor (a b : U4) : U4 := (a.1 || b.1, a.2.1 || b.2.1, a.2.2.1 || b.2.2.1, a.2.2.2 || b.2.2.2)
def uempty : UBank := (true,true,true,true)
def ucons (a : U4) (r : UBank) : UBank :=
  let quiet := (a.1 == a.2.1) && (a.2.2.1 == a.2.2.2)
  let lo := !a.1 || a.2.1
  let lo' := !a.2.2.1 || a.2.2.2
  let ok := (lo || lo') && ((!a.2.1 || a.1) || (!a.2.2.2 || a.2.2.1))
  (quiet && r.1,(quiet && r.2.1) || (ok && r.1),lo && r.2.2.1,lo' && r.2.2.2)
def uvalid (r : UBank) : Bool :=
  (!r.1 || (r.2.1 && r.2.2.1 && r.2.2.2)) &&
  (!r.2.1 || (r.2.2.1 || r.2.2.2))
def ucost (r : UBank) : Nat := if r.2.1 then 2 else if r.2.2.1 || r.2.2.2 then 1 else 0
def ucalc : List U4 → UBank
  | [] => uempty
  | a :: r => ucons a (ucalc r)
def ukeep (k : Bool) (a : U4) (r : UBank) : UBank := if k then ucons a r else r
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ucalc_ok (xs : List U4) : uvalid (ucalc xs) = true := by
  have c : ∀ (a : U4) (r : UBank), uvalid r = true → uvalid (ucons a r) = true := by decide +kernel
  induction xs with
  | nil => rfl
  | cons a r ih => exact c _ _ ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ucalc_perm {xs ys : List U4} (p : xs.Perm ys) : ucalc xs = ucalc ys := by
  have c : ∀ (a b : U4) (r : UBank), ucons a (ucons b r) = ucons b (ucons a r) := by decide +kernel
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (ucons a) ih
  | swap a b r => exact c _ _ _
  | trans p q hp hq => exact hp.trans hq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ucalc_keep (k : Bool) (a : U4) (r : List U4) : ucalc (kept k a r) = ukeep k a (ucalc r) := by
  cases k <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uoneCost : ∀ (a : U4) (r : UBank) (neg save : Bool), uvalid r = true →
    ucost (ucons a r) ≤ 1 + save.toNat + ucost (ucons (if neg then unot a else a) (ukeep save a r)) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem utwoCost : ∀ (a b : U4) (r : UBank) (op ka kb : Bool), uvalid r = true →
    ucost (ucons a (ucons b r)) ≤ ka.toNat + kb.toNat +
      ucost (ucons (if op then uand a b else uor a b) (ukeep ka a (ukeep kb b r))) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem len_keep4 (k : Bool) (a : U4) (r : List U4) : (kept k a r).length = r.length + k.toNat := by
  cases k <;> simp [kept]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unate_run {t xs} (h : Run unot uand uor (true,false,true,false) t xs) :
    xs.length + ucost (ucalc xs) ≤ t + 1 := by
  induction h using Run.fold with
  | done => decide
  | perm hp _ ih => rwa [← hp.length_eq, ← ucalc_perm hp]
  | @one s a r neg save h ih =>
    have hc := uoneCost a (ucalc r) neg save (ucalc_ok r)
    simp only [List.length_cons, ucalc, ucalc_keep, len_keep4] at ih ⊢
    omega
  | @two s a b r op ka kb h ih =>
    have hc := utwoCost a b (ucalc r) op ka kb (ucalc_ok r)
    simp only [List.length_cons, ucalc, ucalc_keep, len_keep4] at ih ⊢
    omega
def probe (p n q m : Nat) (w : Nat) : U4 := (w.testBit p,w.testBit n,w.testBit q,w.testBit m)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem probe_run {M Y t xs} (h : NatRun M Y t xs) (p n q m : Nat)
    (hf : probe p n q m M = (true,true,true,true)) (hy : probe p n q m Y = (true,false,true,false)) :
    xs.length + ucost (ucalc (xs.map (probe p n q m))) ≤ t+1 := by
  have eqs : M.testBit p = true ∧ M.testBit n = true ∧ M.testBit q = true ∧ M.testBit m = true := by
    simpa [probe, Prod.mk.injEq] using hf
  have hi : ∀ a, probe p n q m (a ^^^ M) = unot (probe p n q m a) := by
    intro a
    simp [probe, unot, Nat.testBit_xor, eqs.1, eqs.2.1, eqs.2.2.1, eqs.2.2.2]
  have hm : ∀ a b, probe p n q m (a &&& b) = uand (probe p n q m a) (probe p n q m b) := by
    intros; simp [probe,uand,Nat.testBit_and]
  have hj : ∀ a b, probe p n q m (a ||| b) = uor (probe p n q m a) (probe p n q m b) := by
    intros; simp [probe,uor,Nat.testBit_or]
  have hh := Run.map (probe p n q m) hi hm hj h
  rw [hy] at hh
  simpa using unate_run hh

def ucheck (M Y t : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  if hint = 0 then true else
  let z := hint - 1
  let f := probe (z/32768) ((z/1024)%32) ((z/32)%32) (z%32)
  if f M = (true,true,true,true) ∧ f Y = (true,false,true,false) then
    Nat.ble (ws.length + ucost (ucalc (ws.map f))) (t+1)
  else true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ucheck_sound {M Y t ws} (h : NatRun M Y t ws) (i : Nat) : ucheck M Y t ws i = true := by
  unfold ucheck
  split
  · rfl
  · try dsimp only
    split
    · rename_i hh
      rw [Nat.ble_eq]
      exact probe_run h _ _ _ _ hh.1 hh.2
    · rfl
def urootHint (ws : List Nat) : Nat := (([([31,992,31744,1015808,1082401,2164802,4329604,17318416,32505856],3664),([31,992,31744,1015808,1082401,2164802,8659208,17318416,32505856],607630),([31,992,31744,1015808,1082401,4329604,8659208,17318416,32505856],1222),([31,992,31744,1015808,2164802,4329604,8659208,17318416,32505856],201730),([31,992,31744,1015808,1082401,2164802,4329604,8659208,17318416],21220),([31,992,31744,1082401,2164802,4329604,8659208,17318416,32505856],15940),([31,992,1015808,1082401,2164802,4329604,8659208,17318416,32505856],603472),([31,31744,1015808,1082401,2164802,4329604,8659208,17318416,32505856],5314),([992,31744,1015808,1082401,2164802,4329604,8659208,17318416,32505856],197638)] : List (List Nat × Nat)).lookup (isort ws)).getD 0


def ugood (m y t : Nat) (ws : List Nat) (hs : List (Nat × Nat)) : Bool :=
  if ws.length = t then hs.all (fun x => x.1 != 1024 || ucheck m y t ws x.2) else true
theorem ugood_sound {m y t ws} (h : NatRun m y t ws) (hs : List (Nat × Nat)) :
    ugood m y t ws hs = true := by
  unfold ugood
  split
  · apply List.all_eq_true.mpr
    intro x _
    simp [ucheck_sound h]
  · rfl
def qvia (y : Nat) (pd pm : List (Nat × Nat)) (t : Nat) (ws : List Nat) : Bool :=
  Nat.ble ws.length (t+1) && (t != 0 || leqL ws [y]) &&
    (if ws.length = t+1 then monoOK pm ws else distOK pd ws)
theorem qvia_sound {m y pd pm t ws} (hp : prsOK m y pd pm = true) (h : NatRun m y t ws) :
    qvia y pd pm t ws = true := by
  have hv := via_sound hp h
  simp only [via, Bool.and_eq_true] at hv
  unfold qvia
  rw [hv.1.1.1, hv.1.1.2]
  simp only [Bool.true_and]
  split
  · rename_i hw
    simpa [hw] using hv.2
  · exact hv.1.2
def stepOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) :
    List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => false
  | 0 :: _, _ => false
  | (t + 1) :: es, h => !(next m (t + 2 - es.length) es
      (fun tag ys => qvia y pD pM t ys && ugood m y t ys h && !T.mem (t :: isort ys) && !hfind G T t h tag ys))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closure_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} (T : BT)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true) :
    ∀ t ws, NatRun m y t ws → T.mem (t :: isort ws) = false := by
  intro t
  induction t with
  | zero =>
    intro ws _
    cases hm : T.mem (0 :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp [stepOK] at hs
  | succ t ih =>
    intro ws hw
    cases hm : T.mem ((t + 1) :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp only [stepOK, Bool.not_eq_true'] at hs
      have hperm : (isort ws).Perm ws := List.perm_insertionSort _ _
      have hr : NatRun m y (t + 1) (isort ws) := Run.perm hperm.symm hw
      have hn := next_complete hr t rfl (isort ws) (List.Perm.refl _)
        (fun tag ys => qvia y pD pM t ys && ugood m y t ys h && !T.mem (t :: isort ys) && !hfind G T t h tag ys)
        (fun tag ys hys => by simp [qvia_sound hp hys, ugood_sound hys, ih ys hys, hfind_false hG T t ih h tag hys])
      rw [hn] at hs; cases hs

def rootOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap : ℕ) (zs : List ℕ) : Bool :=
  !qvia y pD pM cap zs || !ucheck m y cap zs (urootHint zs) || T.mem (cap :: isort zs) || G.any (fun pi => T.mem (cap :: isort (zs.map (actL pi))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert_core {m y : ℕ} {xs : List ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} {T : BT} {cap : ℕ}
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true)
    (hi : xs.sublists.all (rootOK m y pD pM G T cap) = true)
    {s' : ℕ} (hs' : s' ≤ cap) {ws : List ℕ} (hsub : ws.Sublist xs) (hr : NatRun m y s' ws) : False := by
  have hmem := List.all_eq_true.1 hi _ (List.mem_sublists.2 hsub)
  revert hr hmem
  cases ws with
  | nil => intro hr _; exact run_nil hr
  | cons a r =>
    intro hr hmem
    have hcap : NatRun m y cap (a :: r) := extend_run hr hs'
    have hd := qvia_sound hp hcap
    have hc := closure_sound T hp hG hT cap (a :: r) hcap
    have hg : (G.any fun pi => T.mem (cap :: isort ((a :: r).map (actL pi)))) = false := by
      rw [List.any_eq_false]
      intro pi hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hpi
      rw [closure_sound T hp hG hT cap _ (run_act pi hm hy hcap)]
      simp
    unfold rootOK at hmem
    rw [hd, ucheck_sound hcap, hc, hg] at hmem
    simp at hmem

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lb_cert {n : ℕ} (f : BFn n) (l : List ℕ) (m y : ℕ) (xs : List ℕ)
    (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap lb : ℕ)
    (hlb : cap + 1 = lb)
    (hm : m = 2 ^ l.length - 1)
    (hy : encL f l = y)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map
      (fun a => encL a l) = xs)
    (hnc : ∃ a b : Fin n → Bool, f a ≠ f b)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true)
    (hi : xs.sublists.all (rootOK m y pD pM G T cap) = true) :
    ∀ s, HasCircuitSize n f s → lb ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hr : NatRun m (encL f l) s' (ws.map fun a => encL a l) :=
    Run.map (fun a : BFn n => encL a l) (fun a => by rw [hm]; exact encL_inv a l)
      (fun a b => encL_and a b l) (fun a b => encL_or a b l) hrun
  rw [hy] at hr
  have hsub' : (ws.map fun a => encL a l).Sublist xs := by rw [← hxs]; exact hsub.map _
  exact cert_core hp hG hT hi (by omega) hsub' hr


def code (k : ℕ) : ℕ := 2 ^ (k / 5) + 2 ^ (5 + k % 5)

def ohPts : List ℕ := List.ofFn fun k : Fin 25 => code k.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ofFn_code : ∀ k : Fin 25, List.ofFn (pt 10 (code k.val)) =
    PEqualNP.Represents.oneEach (Fin.mk (k.val / 5) (by have := k.isLt; omega) : Fin 5)
      (Fin.mk (k.val % 5) (by have := k.isLt; omega) : Fin 5) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ohPts_length : ohPts.length = 25 := by simp [ohPts]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rep_val (M : ℕ) (C : Circuit)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => M.testBit (5 * u.val + v.val)) C)
    (k : ℕ) (hk : k < 25) : C.eval (List.ofFn (pt 10 (code k))) = M.testBit k := by
  have h := ofFn_code ⟨k, hk⟩
  simp only at h
  rw [h, hrep]
  show M.testBit (5 * (k / 5) + k % 5) = M.testBit k
  rw [Nat.div_add_mod]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem enc_rep (M : ℕ) (hM : M < 2 ^ 25) (C : Circuit)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => M.testBit (5 * u.val + v.val)) C) :
    encL (fun x : Fin 10 → Bool => C.eval (List.ofFn x)) ohPts = M := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [encL_testBit]
  by_cases hj : j < 25
  · rw [List.getD_eq_getElem _ _ (by simp [ohPts_length, hj])]
    simp only [ohPts, List.getElem_map, List.getElem_ofFn]
    exact rep_val M C hrep j hj
  · rw [List.getD_eq_default _ _ (by simp [ohPts_length]; omega)]
    symm
    apply Nat.testBit_eq_false_of_lt
    calc M < 2 ^ 25 := hM
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem signed_rep_lb (M s one zer : ℕ) (PD PM : List (ℕ × ℕ)) (XS : List ℕ)
    (G : List (List ℕ)) (T : BT)
    (hM : M < 2 ^ 25) (h1 : M.testBit one = true) (h0 : M.testBit zer = false)
    (h1' : one < 25) (h0' : zer < 25)
    (hxs : (List.ofFn fun (i : Fin 10) => (fun x : Fin 10 → Bool => x i)).map
      (fun a => encL a ohPts) = XS)
    (hp : prsOK 33554431 M PD PM = true) (hG : symOK 33554431 M G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK 33554431 M PD PM G T x h = true)
    (hi : XS.sublists.all (rootOK 33554431 M PD PM G T s) = true) :
    ¬ ∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧ PEqualNP.Represents.Represents
      (fun u v : Fin 5 => M.testBit (5 * u.val + v.val)) C := by
  rintro ⟨C, hfan, hsize, hrep⟩
  have hnc : ∃ a b : Fin 10 → Bool, (fun x : Fin 10 → Bool => C.eval (List.ofFn x)) a ≠
      (fun x : Fin 10 → Bool => C.eval (List.ofFn x)) b := by
    refine ⟨pt 10 (code one), pt 10 (code zer), ?_⟩
    simp only [rep_val M C hrep one h1', rep_val M C hrep zer h0', h1, h0]
    decide
  have hl := lb_cert (fun x : Fin 10 → Bool => C.eval (List.ofFn x)) ohPts 33554431 M XS PD PM G T s
    (s + 1) rfl (by rw [ohPts_length]; decide) (enc_rep M hM C hrep) hxs hnc hp hG hT hi s
    ⟨C, hfan, hsize, fun _ => rfl⟩
  omega




def Y_ : Nat := 8657985
def XS_ : List Nat := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
def PD_ : List (Nat × Nat) := [(1,12980833),(2,2431825),(3,1351625),(4,810373),(5,15523),(6,396336),(7,70777),(8,39005),(9,24143),(10,15686),(11,3266),(12,5120),(13,2145),(14,1617),(15,329),(16,197),(17,3),(18,96),(19,17),(20,9),(21,5),(22,3),(24,1)]
def PM_ : List (Nat × Nat) := [(1,8657985),(2,8657985),(3,8657985),(4,8657985),(5,8657985),(7,8657985),(8,8657985),(9,8657985),(13,8657985),(14,8657985),(15,8657985),(16,8657985),(17,8657985),(19,8657985),(20,8657985),(21,8657985),(22,8657985),(24,8657985)]
def G_ : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,20,21,22,23,24,15,16,17,18,19],[6,5,7,8,9,1,0,2,3,4,11,10,12,13,14,16,15,17,18,19,21,20,22,23,24],[6,5,7,8,9,1,0,2,3,4,11,10,12,13,14,21,20,22,23,24,16,15,17,18,19]]
def z0 : List Nat := [3,31,1082401,8682560,33528006]
def z1 : List Nat := [3,31,1082401,8682824,33528006]
def z2 : List Nat := [3,31,2065441,8682824,32708806]
def z3 : List Nat := [3,31,6494406,8682824,33522721]
def z4 : List Nat := [3,31744,1082401,4329631,8652864]
def z5 : List Nat := [3,31744,1082401,6494431,8650816]
def z6 : List Nat := [3,31744,1082465,6494431,8650752]
def z7 : List Nat := [3,31744,1083361,2164831,8654848]
def z8 : List Nat := [3,31744,1083361,2168927,8650752]
def z9 : List Nat := [3,31744,4329604,9734113,10815583]
def z10 : List Nat := [3,31745,2164802,5412837,8650752]
def z11 : List Nat := [3,31745,5412005,8659944,33523778]
def z12 : List Nat := [3,1082401,4329631,8682560,33523778]
def z13 : List Nat := [3,1083361,2164831,8682496,12980356]
def z14 : List Nat := [3,1083361,2164831,8682496,33525892]
def z15 : List Nat := [3,1083361,4329604,8682496,10815583]
def z16 : List Nat := [4,1,992,2164802,8682760,33526949]
def z17 : List Nat := [4,1,992,3115074,8682760,32674981]
def z18 : List Nat := [4,1,992,5412005,8682760,33523778]
def z19 : List Nat := [4,1,31744,2164802,5412837,8650752]
def z20 : List Nat := [4,1,31744,5412005,8659944,33523778]
def z21 : List Nat := [4,31,992,1082401,8682760,10819650]
def z22 : List Nat := [4,31,992,1082401,8682760,11507778]
def z23 : List Nat := [4,31,992,1082401,8682760,33527874]
def z24 : List Nat := [4,31,992,1086497,8682760,33523778]
def z25 : List Nat := [4,31,992,1348641,8682760,32573506]
def z26 : List Nat := [4,31,992,2065441,8682760,32577602]
def z27 : List Nat := [4,31,2112,1082401,8682760,33525892]
def z28 : List Nat := [4,31,2112,2065441,8682760,32641156]
def z29 : List Nat := [4,31,2112,4329604,8682760,33522721]
def z30 : List Nat := [4,31,31744,1082401,4329604,8652864]
def z31 : List Nat := [4,31,31744,1082401,6494406,8650816]
def z32 : List Nat := [4,31,31744,1082401,7313606,8650816]
def z33 : List Nat := [4,31,31744,1082401,8650816,33528006]
def z34 : List Nat := [4,31,31744,1082401,8659272,33528006]
def z35 : List Nat := [4,31,31744,1082401,8659944,33527874]
def z36 : List Nat := [4,31,31744,1082401,10815554,12981220]
def z37 : List Nat := [4,31,31744,1082465,6494406,8650752]
def z38 : List Nat := [4,31,31744,1083361,2164802,8654848]
def z39 : List Nat := [4,31,31744,1083361,2168898,8650752]
def z40 : List Nat := [4,31,31744,1083361,10815554,12980356]
def z41 : List Nat := [4,31,31744,1086497,8659944,33523778]
def z42 : List Nat := [4,31,31744,1087457,2164802,8650752]
def z43 : List Nat := [4,31,31744,2065441,8659272,32708806]
def z44 : List Nat := [4,31,31744,4329604,9734113,10815554]
def z45 : List Nat := [4,31,31744,4330468,9733153,10815554]
def z46 : List Nat := [4,31,31744,6494406,8659272,33522721]
def z47 : List Nat := [4,31,31808,1082401,6494406,8650752]
def z48 : List Nat := [4,31,31808,1082401,8659208,33528006]
def z49 : List Nat := [4,31,31808,2065441,8659208,32708806]
def z50 : List Nat := [4,31,31808,6494406,8659208,33522721]
def z51 : List Nat := [4,31,264256,1082401,8682760,32641156]
def z52 : List Nat := [4,31,264256,4329604,8682760,32539681]
def z53 : List Nat := [4,31,1015808,1082401,8682824,32708806]
def z54 : List Nat := [4,31,1015808,6494406,8682824,32539681]
def z55 : List Nat := [4,31,1082401,2164802,8682496,12981220]
def z56 : List Nat := [4,31,1082401,2164802,8682824,33525892]
def z57 : List Nat := [4,31,1082401,3115074,8682824,32641156]
def z58 : List Nat := [4,31,1082401,4329604,8652864,8682760]
def z59 : List Nat := [4,31,1082401,4329604,8682560,33523778]
def z60 : List Nat := [4,31,1082401,4329604,8682824,33523778]
def z61 : List Nat := [4,31,1082401,4330468,8682496,10815554]
def z62 : List Nat := [4,31,1082401,6494406,8682824,33521664]
def z63 : List Nat := [4,31,1082465,2164802,8682760,33525892]
def z64 : List Nat := [4,31,1082465,6494406,8682760,33521664]
def z65 : List Nat := [4,31,1083361,2164802,8682496,12980356]
def z66 : List Nat := [4,31,1083361,2164802,8682496,33525892]
def z67 : List Nat := [4,31,1083361,2164802,8682760,33526949]
def z68 : List Nat := [4,31,1083361,4329604,8682496,10815554]
def z69 : List Nat := [4,31,2065441,2164802,8682824,32641156]
def z70 : List Nat := [4,31,2065441,4329604,8682824,32573506]
def z71 : List Nat := [4,31,2164802,4329604,8682496,9734113]
def z72 : List Nat := [4,31,2164802,4329604,8682824,33522721]
def z73 : List Nat := [4,31,2164802,4329668,8682760,33522721]
def z74 : List Nat := [4,31,2164802,4330468,8682496,9733153]
def z75 : List Nat := [4,31,2164802,4330468,8682496,33522721]
def z76 : List Nat := [4,1025,31744,2164802,4330468,8650752]
def z77 : List Nat := [4,1025,31744,4329604,8659944,33523778]
def z78 : List Nat := [4,4096,31744,1083361,2164831,8650752]
def z79 : List Nat := [4,4127,31744,1082401,8659944,33523778]
def z80 : List Nat := [4,4127,31744,1083361,2164802,8650752]
def z81 : List Nat := [4,31744,1082401,2164802,4329631,8650816]
def z82 : List Nat := [4,31744,1082401,2164803,4330468,8650752]
def z83 : List Nat := [4,31744,1082401,2164831,4329604,8650816]
def z84 : List Nat := [4,31744,1082401,3115074,4329631,8650816]
def z85 : List Nat := [4,31744,1082401,4329604,8651744,10815583]
def z86 : List Nat := [4,31744,1082401,4329605,8659944,33523778]
def z87 : List Nat := [4,31744,1082401,4329631,8650816,33523778]
def z88 : List Nat := [4,31744,1082401,4329631,8651744,10815554]
def z89 : List Nat := [4,31744,1082401,4329631,8651744,33523778]
def z90 : List Nat := [4,31744,1082401,4329631,8659272,33523778]
def z91 : List Nat := [4,31744,1082401,4329631,8659944,10815554]
def z92 : List Nat := [4,31744,1082401,4329631,8659944,11503682]
def z93 : List Nat := [4,31744,1082401,4329631,8659944,33523778]
def z94 : List Nat := [4,31744,1082401,4329631,8683496,33523778]
def z95 : List Nat := [4,31744,1082401,6494431,8659944,33523778]
def z96 : List Nat := [4,31744,1082465,2164831,4329604,8650752]
def z97 : List Nat := [4,31744,1082465,2164831,8659208,33525892]
def z98 : List Nat := [4,31744,1082465,6494406,8659231,33521664]
def z99 : List Nat := [4,31744,1082465,6494431,8659208,33521664]
def z100 : List Nat := [4,31744,1083361,2164831,4329604,8650752]
def z101 : List Nat := [4,31744,1083361,2164831,4329631,8650752]
def z102 : List Nat := [4,31744,1083361,2164831,5214340,8650752]
def z103 : List Nat := [4,31744,1083361,2164831,5412005,8650752]
def z104 : List Nat := [4,31744,1083361,2164831,5412837,8650752]
def z105 : List Nat := [4,31744,1083361,2164831,8650752,12980356]
def z106 : List Nat := [4,31744,1083361,2164831,8650752,33525892]
def z107 : List Nat := [4,31744,1083361,2164831,8659208,12980356]
def z108 : List Nat := [4,31744,1083361,2164831,8659208,13602948]
def z109 : List Nat := [4,31744,1083361,2164831,8659208,33525760]
def z110 : List Nat := [4,31744,1083361,2164831,8659208,33525892]
def z111 : List Nat := [4,31744,1083361,2164831,8659208,33526949]
def z112 : List Nat := [4,31744,1083361,2164831,8682760,33525892]
def z113 : List Nat := [4,31744,1083361,2168927,8659208,33521664]
def z114 : List Nat := [4,31744,1083361,4329604,8650752,10815583]
def z115 : List Nat := [4,31745,1015808,5412005,8659944,32573506]
def z116 : List Nat := [4,31745,1082401,2164802,4330468,8650752]
def z117 : List Nat := [4,31745,1082401,4329604,8659944,33523778]
def z118 : List Nat := [4,31745,1083361,2164802,4329604,8650752]
def z119 : List Nat := [4,31745,1083361,2164802,8659208,33525892]
def z120 : List Nat := [4,31745,2164802,4330468,8659208,33522721]
def z121 : List Nat := [4,31745,2164802,5412005,8659944,33521664]
def z122 : List Nat := [4,31745,2164802,5412837,8659208,33521664]
def z123 : List Nat := [4,31775,1082401,4329604,8683496,33523778]
def z124 : List Nat := [4,31775,1083361,2164802,8682760,33525892]
def z125 : List Nat := [4,31775,2164802,4330468,8682760,33522721]
def z126 : List Nat := [4,1082401,2164802,4329631,8651744,8682496]
def z127 : List Nat := [4,1082401,2164802,8682783,8683496,33525892]
def z128 : List Nat := [4,1082401,2164831,4329604,8651744,8682496]
def z129 : List Nat := [4,1082401,3115074,8682783,8683496,32641156]
def z130 : List Nat := [4,1082401,4329604,8682783,8683496,33523778]
def z131 : List Nat := [4,1083361,2164831,4329604,8650752,8682496]
def z132 : List Nat := [4,1083361,2164831,4329604,8682496,33521664]
def z133 : List Nat := [4,2065441,4329604,8682783,8683496,32573506]
def z134 : List Nat := [5,1,992,31744,2164802,5412005,8650752]
def z135 : List Nat := [5,1,992,31744,2164802,8659208,33526949]
def z136 : List Nat := [5,1,992,31744,3115074,8659208,32674981]
def z137 : List Nat := [5,1,992,31744,5412005,8659208,33523778]
def z138 : List Nat := [5,1,992,1015808,2164802,8682760,32674981]
def z139 : List Nat := [5,1,992,1015808,5412005,8682760,32573506]
def z140 : List Nat := [5,1,992,1082401,2164802,8682760,33525892]
def z141 : List Nat := [5,1,992,1082401,3115074,8682760,32641156]
def z142 : List Nat := [5,1,992,1082401,4329604,8682760,33523778]
def z143 : List Nat := [5,1,992,2065441,2164802,8682760,32641156]
def z144 : List Nat := [5,1,992,2065441,4329604,8682760,32573506]
def z145 : List Nat := [5,1,992,2164802,4329604,8682760,33522721]
def z146 : List Nat := [5,1,992,2164802,5412005,8682760,33521664]
def z147 : List Nat := [5,1,31744,1015808,5412005,8659944,32573506]
def z148 : List Nat := [5,1,31744,1082401,2164802,4330468,8650752]
def z149 : List Nat := [5,1,31744,1082401,4329604,8659944,33523778]
def z150 : List Nat := [5,1,31744,1083361,2164802,4329604,8650752]
def z151 : List Nat := [5,1,31744,1083361,2164802,8659208,33525892]
def z152 : List Nat := [5,1,31744,2164802,4330468,8659208,33522721]
def z153 : List Nat := [5,1,31744,2164802,5412005,8659944,33521664]
def z154 : List Nat := [5,1,31744,2164802,5412837,8659208,33521664]
def z155 : List Nat := [5,31,992,4096,1082401,8682760,33523778]
def z156 : List Nat := [5,31,992,4096,2065441,8682760,32573506]
def z157 : List Nat := [5,31,992,31744,1082401,2164802,8654848]
def z158 : List Nat := [5,31,992,31744,1082401,2168898,8650752]
def z159 : List Nat := [5,31,992,31744,1082401,8659208,33527874]
def z160 : List Nat := [5,31,992,31744,1082401,10815554,12980356]
def z161 : List Nat := [5,31,992,31744,1086497,8659208,33523778]
def z162 : List Nat := [5,31,992,31744,2065441,8659208,32577602]
def z163 : List Nat := [5,31,992,31744,4329604,9733153,10815554]
def z164 : List Nat := [5,31,992,266240,1082401,8682760,32573506]
def z165 : List Nat := [5,31,992,1015808,1082401,8682760,10557506]
def z166 : List Nat := [5,31,992,1015808,1082401,8682760,32577602]
def z167 : List Nat := [5,31,992,1015808,1086497,8682760,32573506]
def z168 : List Nat := [5,31,992,1019904,1082401,8682760,32573506]
def z169 : List Nat := [5,31,992,1082401,2164802,8654848,8682760]
def z170 : List Nat := [5,31,992,1082401,2164802,8682496,12980356]
def z171 : List Nat := [5,31,992,1082401,2164802,8682496,33525892]
def z172 : List Nat := [5,31,992,1082401,2164802,8682760,9408512]
def z173 : List Nat := [5,31,992,1082401,2164802,8682760,12980356]
def z174 : List Nat := [5,31,992,1082401,2164802,8682760,13602948]
def z175 : List Nat := [5,31,992,1082401,2164802,8682760,33525760]
def z176 : List Nat := [5,31,992,1082401,2164802,8682760,33525892]
def z177 : List Nat := [5,31,992,1082401,2164802,8682760,33526949]
def z178 : List Nat := [5,31,992,1082401,2168898,8682760,33521664]
def z179 : List Nat := [5,31,992,1082401,2426946,8682760,32641156]
def z180 : List Nat := [5,31,992,1082401,3115074,8682760,12718212]
def z181 : List Nat := [5,31,992,1082401,3115074,8682760,32641156]
def z182 : List Nat := [5,31,992,1082401,3115074,8682760,32674981]
def z183 : List Nat := [5,31,992,1082401,3115074,8682760,32708806]
def z184 : List Nat := [5,31,992,1082401,3115074,8682760,33525892]
def z185 : List Nat := [5,31,992,1082401,3115074,8682760,33528006]
def z186 : List Nat := [5,31,992,1082401,4329604,8682496,10815554]
def z187 : List Nat := [5,31,992,1082401,4329604,8682496,33523778]
def z188 : List Nat := [5,31,992,1082401,4329604,8682760,10815554]
def z189 : List Nat := [5,31,992,1082401,4329604,8682760,11503682]
def z190 : List Nat := [5,31,992,1082401,4329604,8682760,33523778]
def z191 : List Nat := [5,31,992,1082401,5214340,8682760,33523778]
def z192 : List Nat := [5,31,992,1082401,5412005,8682760,33523778]
def z193 : List Nat := [5,31,992,1082401,6494406,8682760,33523778]
def z194 : List Nat := [5,31,992,1082401,7313606,8682760,33523778]
def z195 : List Nat := [5,31,992,1082401,8682760,33523778,33525892]
def z196 : List Nat := [5,31,992,1082401,8682760,33523778,33528006]
def z197 : List Nat := [5,31,992,1344545,4329604,8682760,32573506]
def z198 : List Nat := [5,31,992,2065441,3115074,8682760,32641156]
def z199 : List Nat := [5,31,992,2065441,4329604,8682760,32573506]
def z200 : List Nat := [5,31,992,2065441,4329604,8682760,33523778]
def z201 : List Nat := [5,31,992,2065441,5214340,8682760,32573506]
def z202 : List Nat := [5,31,992,2065441,5412005,8682760,32573506]
def z203 : List Nat := [5,31,992,2065441,6263973,8682760,32573506]
def z204 : List Nat := [5,31,992,4329604,8682760,33522721,33523778]
def z205 : List Nat := [5,31,2112,31744,1082401,4329604,8650752]
def z206 : List Nat := [5,31,2112,31744,1082401,8659208,33525892]
def z207 : List Nat := [5,31,2112,31744,2065441,8659208,32641156]
def z208 : List Nat := [5,31,2112,31744,4329604,8659208,33522721]
def z209 : List Nat := [5,31,2112,1015808,1082401,8682760,32641156]
def z210 : List Nat := [5,31,2112,1015808,4329604,8682760,32539681]
def z211 : List Nat := [5,31,2112,1082401,4329604,8682760,33521664]
def z212 : List Nat := [5,31,4096,31744,1082401,8659944,33523778]
def z213 : List Nat := [5,31,4096,31744,1083361,2164802,8650752]
def z214 : List Nat := [5,31,5088,31744,1082401,2164802,8650752]
def z215 : List Nat := [5,31,5088,31744,1082401,8659208,33523778]
def z216 : List Nat := [5,31,5088,31744,2065441,8659208,32573506]
def z217 : List Nat := [5,31,5088,31744,2164802,8659208,33522721]
def z218 : List Nat := [5,31,31744,1015808,1082401,8659272,32708806]
def z219 : List Nat := [5,31,31744,1015808,1082401,8659944,32577602]
def z220 : List Nat := [5,31,31744,1015808,1086497,8659944,32573506]
def z221 : List Nat := [5,31,31744,1015808,6494406,8659272,32539681]
def z222 : List Nat := [5,31,31744,1019904,1082401,8659944,32573506]
def z223 : List Nat := [5,31,31744,1082401,2164802,4329604,8650816]
def z224 : List Nat := [5,31,31744,1082401,2164802,4329668,8650752]
def z225 : List Nat := [5,31,31744,1082401,2164802,4330468,8650752]
def z226 : List Nat := [5,31,31744,1082401,2164802,5412837,8650752]
def z227 : List Nat := [5,31,31744,1082401,2164802,8650752,12981220]
def z228 : List Nat := [5,31,31744,1082401,2164802,8659272,33525892]
def z229 : List Nat := [5,31,31744,1082401,2164802,8659944,33525760]
def z230 : List Nat := [5,31,31744,1082401,2168898,8659944,33521664]
def z231 : List Nat := [5,31,31744,1082401,3115074,4329604,8650816]
def z232 : List Nat := [5,31,31744,1082401,3115074,8659272,32641156]
def z233 : List Nat := [5,31,31744,1082401,4329604,8650816,33523778]
def z234 : List Nat := [5,31,31744,1082401,4329604,8651744,10815554]
def z235 : List Nat := [5,31,31744,1082401,4329604,8651744,33523778]
def z236 : List Nat := [5,31,31744,1082401,4329604,8659272,33523778]
def z237 : List Nat := [5,31,31744,1082401,4329604,8659944,10815554]
def z238 : List Nat := [5,31,31744,1082401,4329604,8659944,11503682]
def z239 : List Nat := [5,31,31744,1082401,4329604,8659944,33523778]
def z240 : List Nat := [5,31,31744,1082401,4329604,8683496,33523778]
def z241 : List Nat := [5,31,31744,1082401,4329631,8659944,33523778]
def z242 : List Nat := [5,31,31744,1082401,4330468,8650752,10815554]
def z243 : List Nat := [5,31,31744,1082401,4330468,8659208,10815554]
def z244 : List Nat := [5,31,31744,1082401,4330468,8659944,33523778]
def z245 : List Nat := [5,31,31744,1082401,5214340,8659944,33523778]
def z246 : List Nat := [5,31,31744,1082401,5412005,8659944,33523778]
def z247 : List Nat := [5,31,31744,1082401,6494406,8659272,33521664]
def z248 : List Nat := [5,31,31744,1082401,6494406,8659944,33523778]
def z249 : List Nat := [5,31,31744,1082401,7313606,8659944,33523778]
def z250 : List Nat := [5,31,31744,1082401,8659944,33523778,33525892]
def z251 : List Nat := [5,31,31744,1082401,8659944,33523778,33528006]
def z252 : List Nat := [5,31,31744,1082465,2164802,4329604,8650752]
def z253 : List Nat := [5,31,31744,1082465,2164802,8659208,33525892]
def z254 : List Nat := [5,31,31744,1082465,6494406,8659208,33521664]
def z255 : List Nat := [5,31,31744,1083361,2164802,4329604,8650752]
def z256 : List Nat := [5,31,31744,1083361,2164802,4329631,8650752]
def z257 : List Nat := [5,31,31744,1083361,2164802,4330468,8650752]
def z258 : List Nat := [5,31,31744,1083361,2164802,5214340,8650752]
def z259 : List Nat := [5,31,31744,1083361,2164802,5412005,8650752]
def z260 : List Nat := [5,31,31744,1083361,2164802,5412837,8650752]
def z261 : List Nat := [5,31,31744,1083361,2164802,6494406,8650752]
def z262 : List Nat := [5,31,31744,1083361,2164802,8650752,12980356]
def z263 : List Nat := [5,31,31744,1083361,2164802,8650752,33525892]
def z264 : List Nat := [5,31,31744,1083361,2164802,8659208,12980356]
def z265 : List Nat := [5,31,31744,1083361,2164802,8659208,13602948]
def z266 : List Nat := [5,31,31744,1083361,2164802,8659208,33525760]
def z267 : List Nat := [5,31,31744,1083361,2164802,8659208,33525892]
def z268 : List Nat := [5,31,31744,1083361,2164802,8659208,33526949]
def z269 : List Nat := [5,31,31744,1083361,2164802,8659208,33528006]
def z270 : List Nat := [5,31,31744,1083361,2164802,8682760,33525892]
def z271 : List Nat := [5,31,31744,1083361,2164831,4329604,8650752]
def z272 : List Nat := [5,31,31744,1083361,2164831,8659208,33525892]
def z273 : List Nat := [5,31,31744,1083361,2168898,8659208,33521664]
def z274 : List Nat := [5,31,31744,1083361,2426946,8659208,32641156]
def z275 : List Nat := [5,31,31744,1083361,3115074,8659208,32708806]
def z276 : List Nat := [5,31,31744,1083361,4329604,8650752,10815554]
def z277 : List Nat := [5,31,31744,1083361,4329604,8659208,10815554]
def z278 : List Nat := [5,31,31744,1083361,4329604,8659944,33523778]
def z279 : List Nat := [5,31,31744,1083361,4330468,8659208,33523778]
def z280 : List Nat := [5,31,31744,1083361,6494406,8659208,33523778]
def z281 : List Nat := [5,31,31744,1086497,2164802,8659944,33521664]
def z282 : List Nat := [5,31,31744,1087457,2164802,8659208,33521664]
def z283 : List Nat := [5,31,31744,2065441,2164802,4330468,8650752]
def z284 : List Nat := [5,31,31744,2065441,2164802,8659272,32641156]
def z285 : List Nat := [5,31,31744,2065441,4329604,8659272,32573506]
def z286 : List Nat := [5,31,31744,2065441,4329604,8659944,33523778]
def z287 : List Nat := [5,31,31744,2065441,4330468,8659208,10553410]
def z288 : List Nat := [5,31,31744,2065441,5214340,8659944,32573506]
def z289 : List Nat := [5,31,31744,2164802,4329604,8650752,9734113]
def z290 : List Nat := [5,31,31744,2164802,4329604,8659272,33522721]
def z291 : List Nat := [5,31,31744,2164802,4329668,8659208,33522721]
def z292 : List Nat := [5,31,31744,2164802,4330468,8650752,9733153]
def z293 : List Nat := [5,31,31744,2164802,4330468,8650752,33522721]
def z294 : List Nat := [5,31,31744,2164802,4330468,8659208,9733153]
def z295 : List Nat := [5,31,31744,2164802,4330468,8659208,10454049]
def z296 : List Nat := [5,31,31744,2164802,4330468,8659208,33522721]
def z297 : List Nat := [5,31,31744,2164802,4330468,8659231,33522721]
def z298 : List Nat := [5,31,31744,2164802,4330468,8682760,33522721]
def z299 : List Nat := [5,31,31744,2164802,5412837,8659208,33522721]
def z300 : List Nat := [5,31,31744,2164802,8659944,33522721,33525892]
def z301 : List Nat := [5,31,31744,4329604,8659944,33522721,33523778]
def z302 : List Nat := [5,31,31808,1015808,1082401,8659208,32708806]
def z303 : List Nat := [5,31,31808,1015808,6494406,8659208,32539681]
def z304 : List Nat := [5,31,31808,1082401,2164802,4329604,8650752]
def z305 : List Nat := [5,31,31808,1082401,2164802,8659208,33525892]
def z306 : List Nat := [5,31,31808,1082401,3115074,8659208,32641156]
def z307 : List Nat := [5,31,31808,1082401,4329604,8659208,33523778]
def z308 : List Nat := [5,31,31808,1082401,6494406,8659208,33521664]
def z309 : List Nat := [5,31,31808,2065441,2164802,8659208,32641156]
def z310 : List Nat := [5,31,31808,2065441,4329604,8659208,32573506]
def z311 : List Nat := [5,31,31808,2164802,4329604,8659208,33522721]
def z312 : List Nat := [5,31,32736,1082401,2164802,8682760,33525892]
def z313 : List Nat := [5,31,32736,1082401,3115074,8682760,32641156]
def z314 : List Nat := [5,31,32736,1082401,4329604,8682760,33523778]
def z315 : List Nat := [5,31,32736,2065441,2164802,8682760,32641156]
def z316 : List Nat := [5,31,32736,2065441,4329604,8682760,32573506]
def z317 : List Nat := [5,31,32736,2164802,4329604,8682760,33522721]
def z318 : List Nat := [5,31,264256,1082401,4329604,8682760,32505856]
def z319 : List Nat := [5,31,1015808,1082401,2164802,8682824,32641156]
def z320 : List Nat := [5,31,1015808,1082401,4329604,8682824,32573506]
def z321 : List Nat := [5,31,1015808,1082401,6494406,8682824,32505856]
def z322 : List Nat := [5,31,1015808,1082465,2164802,8682760,32641156]
def z323 : List Nat := [5,31,1015808,1082465,6494406,8682760,32505856]
def z324 : List Nat := [5,31,1015808,1083361,2164802,8682760,32674981]
def z325 : List Nat := [5,31,1015808,2164802,4329604,8682824,32539681]
def z326 : List Nat := [5,31,1015808,2164802,4329668,8682760,32539681]
def z327 : List Nat := [5,31,1082401,1083361,2164802,8682760,33525892]
def z328 : List Nat := [5,31,1082401,2164802,4329604,8651744,8682496]
def z329 : List Nat := [5,31,1082401,2164802,4329604,8682824,33521664]
def z330 : List Nat := [5,31,1082401,2164802,4329668,8682760,33521664]
def z331 : List Nat := [5,31,1082401,2164802,4330468,8650752,8682496]
def z332 : List Nat := [5,31,1082401,2164802,4330468,8682496,33521664]
def z333 : List Nat := [5,31,1082401,2164802,4330468,8682760,33525892]
def z334 : List Nat := [5,31,1082401,2164802,8659944,8682760,33525892]
def z335 : List Nat := [5,31,1082401,2164802,8682760,8683496,33525892]
def z336 : List Nat := [5,31,1082401,2164802,8682760,17318896,33525892]
def z337 : List Nat := [5,31,1082401,3115074,8659944,8682760,32641156]
def z338 : List Nat := [5,31,1082401,3115074,8682760,8683496,32641156]
def z339 : List Nat := [5,31,1082401,4329604,8659944,8682760,33523778]
def z340 : List Nat := [5,31,1082401,4329604,8682760,8683496,33523778]
def z341 : List Nat := [5,31,1082465,2164802,4329604,8682760,33521664]
def z342 : List Nat := [5,31,1083361,2065441,2164802,8682760,32641156]
def z343 : List Nat := [5,31,1083361,2164802,4329604,8650752,8682496]
def z344 : List Nat := [5,31,1083361,2164802,4329604,8682496,33521664]
def z345 : List Nat := [5,31,1083361,2164802,4329604,8682760,33522721]
def z346 : List Nat := [5,31,1083361,2164802,5412005,8682760,33521664]
def z347 : List Nat := [5,31,2065441,2164802,4330468,8682760,32641156]
def z348 : List Nat := [5,31,2065441,2164802,8659944,8682760,32641156]
def z349 : List Nat := [5,31,2065441,2164802,8682760,8683496,32641156]
def z350 : List Nat := [5,31,2065441,2164802,8682760,17318896,32641156]
def z351 : List Nat := [5,31,2065441,4329604,8659944,8682760,32573506]
def z352 : List Nat := [5,31,2065441,4329604,8682760,8683496,32573506]
def z353 : List Nat := [5,31,2164802,4329604,4330468,8682760,33522721]
def z354 : List Nat := [5,31,2164802,4329604,8659944,8682760,33522721]
def z355 : List Nat := [5,31,2164802,4329604,8682760,8683496,33522721]
def z356 : List Nat := [5,31,2164802,4329604,8682760,17318896,33522721]
def z357 : List Nat := [5,1025,31744,1015808,4329604,8659944,32573506]
def z358 : List Nat := [5,1025,31744,2164802,4329604,8659944,33521664]
def z359 : List Nat := [5,1025,31744,2164802,4330468,8659208,33521664]
def z360 : List Nat := [5,4096,31744,1083361,2164831,8659208,33521664]
def z361 : List Nat := [5,4127,31744,1015808,1082401,8659944,32573506]
def z362 : List Nat := [5,4127,31744,1082401,2164802,8659944,33521664]
def z363 : List Nat := [5,4127,31744,1083361,2164802,8659208,33521664]
def z364 : List Nat := [5,15360,1083361,2164831,8659208]
def z365 : List Nat := [5,31744,31775,1082401,2164802,4330468,8650752]
def z366 : List Nat := [5,31744,31775,1082401,4329604,8659944,33523778]
def z367 : List Nat := [5,31744,31775,1083361,2164802,4329604,8650752]
def z368 : List Nat := [5,31744,31775,1083361,2164802,8659208,33525892]
def z369 : List Nat := [5,31744,31775,2164802,4330468,8659208,33522721]
def z370 : List Nat := [5,31744,262144,1082401,4329631,8659944,32573506]
def z371 : List Nat := [5,31744,262144,1083361,2164831,4329604,8388608]
def z372 : List Nat := [5,31744,262144,1083361,2164831,8659208,32641156]
def z373 : List Nat := [5,31744,1015808,1082401,4329605,8659944,32573506]
def z374 : List Nat := [5,31744,1015808,1082401,4329631,8659272,32573506]
def z375 : List Nat := [5,31744,1015808,1082401,4329631,8659944,10553410]
def z376 : List Nat := [5,31744,1015808,1082401,4329631,8659944,32573506]
def z377 : List Nat := [5,31744,1015808,1082401,4329631,8659944,33523778]
def z378 : List Nat := [5,31744,1015808,1082401,4329631,8683496,32573506]
def z379 : List Nat := [5,31744,1015808,1082401,6494431,8659944,32573506]
def z380 : List Nat := [5,31744,1015808,1082465,2164831,8659208,32641156]
def z381 : List Nat := [5,31744,1015808,1082465,6494406,8659231,32505856]
def z382 : List Nat := [5,31744,1015808,1082465,6494431,8659208,32505856]
def z383 : List Nat := [5,31744,1015808,1083361,2164831,4329604,8650752]
def z384 : List Nat := [5,31744,1015808,1083361,2164831,8659208,12718212]
def z385 : List Nat := [5,31744,1015808,1083361,2164831,8659208,32509952]
def z386 : List Nat := [5,31744,1015808,1083361,2164831,8659208,32641156]
def z387 : List Nat := [5,31744,1015808,1083361,2164831,8659208,32674981]
def z388 : List Nat := [5,31744,1015808,1083361,2164831,8659208,33525892]
def z389 : List Nat := [5,31744,1015808,1083361,2164831,8682760,32641156]
def z390 : List Nat := [5,31744,1015808,1083361,2168927,8659208,32505856]
def z391 : List Nat := [5,31744,1082401,1083361,2164802,4329631,8650752]
def z392 : List Nat := [5,31744,1082401,1083361,2164831,4329604,8650752]
def z393 : List Nat := [5,31744,1082401,1083361,2164831,8659208,33525892]
def z394 : List Nat := [5,31744,1082401,2164802,4329604,8650783,8651744]
def z395 : List Nat := [5,31744,1082401,2164802,4329605,8659944,33521664]
def z396 : List Nat := [5,31744,1082401,2164802,4329631,4330468,8650752]
def z397 : List Nat := [5,31744,1082401,2164802,4329631,8650752,8651744]
def z398 : List Nat := [5,31744,1082401,2164802,4329631,8650752,8659944]
def z399 : List Nat := [5,31744,1082401,2164802,4329631,8650752,17318896]
def z400 : List Nat := [5,31744,1082401,2164802,4329631,8651744,33521664]
def z401 : List Nat := [5,31744,1082401,2164802,4329631,8659272,33521664]
def z402 : List Nat := [5,31744,1082401,2164802,4329631,8659944,9404416]
def z403 : List Nat := [5,31744,1082401,2164802,4329631,8659944,33521664]
def z404 : List Nat := [5,31744,1082401,2164802,4329631,8659944,33523778]
def z405 : List Nat := [5,31744,1082401,2164802,4329631,8683496,33521664]
def z406 : List Nat := [5,31744,1082401,2164802,5412837,8659231,33521664]
def z407 : List Nat := [5,31744,1082401,2164802,8659231,8659944,33525892]
def z408 : List Nat := [5,31744,1082401,2164803,4329604,8659944,33521664]
def z409 : List Nat := [5,31744,1082401,2164803,4330468,8659208,33521664]
def z410 : List Nat := [5,31744,1082401,2164831,4329604,8650752,8651744]
def z411 : List Nat := [5,31744,1082401,2164831,4329604,8651744,33521664]
def z412 : List Nat := [5,31744,1082401,2164831,4329604,8659944,33523778]
def z413 : List Nat := [5,31744,1082401,2164831,4330468,8659208,33523778]
def z414 : List Nat := [5,31744,1082401,2164831,4330468,8659944,33521664]
def z415 : List Nat := [5,31744,1082401,2164831,6494406,8659944,33521664]
def z416 : List Nat := [5,31744,1082401,3115074,4329631,8659944,32573506]
def z417 : List Nat := [5,31744,1082401,3115074,4329631,8659944,33521664]
def z418 : List Nat := [5,31744,1082401,3115074,4329631,8659944,33523778]
def z419 : List Nat := [5,31744,1082401,3115074,8659231,8659944,32641156]
def z420 : List Nat := [5,31744,1082401,4329604,4329631,8659944,33523778]
def z421 : List Nat := [5,31744,1082401,4329604,8659231,8659944,33523778]
def z422 : List Nat := [5,31744,1082401,4329604,8659944,17318431,33523778]
def z423 : List Nat := [5,31744,1082401,4329631,8659208,8659944,33523778]
def z424 : List Nat := [5,31744,1082401,4329631,8659944,17318416,33523778]
def z425 : List Nat := [5,31744,1082401,4329631,8659944,33521664,33523778]
def z426 : List Nat := [5,31744,1082401,4329631,8659944,33523778]
def z427 : List Nat := [5,31744,1082465,2164831,4329604,8659208,33521664]
def z428 : List Nat := [5,31744,1083361,2065441,2164831,8659208,32641156]
def z429 : List Nat := [5,31744,1083361,2164831,4329604,8650752]
def z430 : List Nat := [5,31744,1083361,2164831,4329604,8650752,8659208]
def z431 : List Nat := [5,31744,1083361,2164831,4329604,8650752,17318416]
def z432 : List Nat := [5,31744,1083361,2164831,4329604,8650752,33521664]
def z433 : List Nat := [5,31744,1083361,2164831,4329604,8659208,9404416]
def z434 : List Nat := [5,31744,1083361,2164831,4329604,8659208,33521664]
def z435 : List Nat := [5,31744,1083361,2164831,4329604,8659208,33522721]
def z436 : List Nat := [5,31744,1083361,2164831,4329604,8659208,33525892]
def z437 : List Nat := [5,31744,1083361,2164831,4329604,8659208,33538576]
def z438 : List Nat := [5,31744,1083361,2164831,4329604,8659231,33521664]
def z439 : List Nat := [5,31744,1083361,2164831,4329604,8682760,33521664]
def z440 : List Nat := [5,31744,1083361,2164831,4329631,8659208,33521664]
def z441 : List Nat := [5,31744,1083361,2164831,5214340,8659208,32641156]
def z442 : List Nat := [5,31744,1083361,2164831,5214340,8659208,33047056]
def z443 : List Nat := [5,31744,1083361,2164831,5214340,8659208,33521664]
def z444 : List Nat := [5,31744,1083361,2164831,5214340,8659208,33525892]
def z445 : List Nat := [5,31744,1083361,2164831,5412005,8659208,33521664]
def z446 : List Nat := [5,31744,1083361,2164831,5412837,8659208,33521664]
def z447 : List Nat := [5,31744,1083361,2164831,8659208,17318416,33525892]
def z448 : List Nat := [5,31744,1083361,2164831,8659208,33521664,33525892]
def z449 : List Nat := [5,31744,1083361,2164831,8659208,33525892]
def z450 : List Nat := [5,31744,1083361,2164831,8675592]
def z451 : List Nat := [5,31744,1083361,2168927,8659208]
def z452 : List Nat := [5,31744,1083361,6494431,10824031]
def z453 : List Nat := [5,31744,1083361,6494431,12988812]
def z454 : List Nat := [5,31744,1083361,6494431,19483231]
def z455 : List Nat := [5,31744,1083361,6494431,21648020]
def z456 : List Nat := [5,31744,1083361,10824031,19483231]
def z457 : List Nat := [5,31744,1083361,19483231,21648020]
def z458 : List Nat := [5,31744,1083361,19483231,25977624]
def z459 : List Nat := [5,31744,2065441,4329604,8659231,8659944,32573506]
def z460 : List Nat := [5,31745,1015808,1082401,4329604,8659944,32573506]
def z461 : List Nat := [5,31745,1015808,1083361,2164802,8659208,32641156]
def z462 : List Nat := [5,31745,1015808,2164802,4330468,8659208,32539681]
def z463 : List Nat := [5,31745,1015808,2164802,5412005,8659944,32505856]
def z464 : List Nat := [5,31745,1015808,2164802,5412837,8659208,32505856]
def z465 : List Nat := [5,31745,1082401,2164802,4329604,8659944,33521664]
def z466 : List Nat := [5,31745,1082401,2164802,4330468,8659208,33521664]
def z467 : List Nat := [5,31745,1083361,2164802,4329604,8659208,33521664]
def z468 : List Nat := [5,31753,2164802,8659208,17318896]
def z469 : List Nat := [5,31775,32736,1082401,2164802,4329604,8650752]
def z470 : List Nat := [5,31775,32736,1082401,2164802,8659208,33525892]
def z471 : List Nat := [5,31775,32736,1082401,3115074,8659208,32641156]
def z472 : List Nat := [5,31775,32736,1082401,4329604,8659208,33523778]
def z473 : List Nat := [5,31775,32736,2065441,4329604,8659208,32573506]
def z474 : List Nat := [5,31775,1015808,1082401,4329604,8683496,32573506]
def z475 : List Nat := [5,31775,1015808,1083361,2164802,8682760,32641156]
def z476 : List Nat := [5,31775,1015808,2164802,4330468,8682760,32539681]
def z477 : List Nat := [5,31775,1082401,2164802,4329604,8683496,33521664]
def z478 : List Nat := [5,31775,1082401,2164802,4330468,8682760,33521664]
def z479 : List Nat := [5,31775,1083361,2164802,4329604,8682760,33521664]
def z480 : List Nat := [5,1015808,1082401,2164802,8682783,8683496,32641156]
def z481 : List Nat := [5,1015808,1082401,4329604,8682783,8683496,32573506]
def z482 : List Nat := [5,1082401,2164802,4329604,8682783,8683496,33521664]
def z483 : List Nat := [5,1082401,2164802,4329631,4330468,8682760,33521664]
def z484 : List Nat := [5,1083361,2164831,8659208,33539071]
def z485 : List Nat := [5,1083361,2164831,17333776,25977624]
def z486 : List Nat := [5,1114081,2194527,8659208,17318416]
def z487 : List Nat := [6,1,992,31744,1015808,2164802,8659208,32674981]
def z488 : List Nat := [6,1,992,31744,1015808,5412005,8659208,32573506]
def z489 : List Nat := [6,1,992,31744,1082401,2164802,4329604,8650752]
def z490 : List Nat := [6,1,992,31744,1082401,2164802,8659208,33525892]
def z491 : List Nat := [6,1,992,31744,1082401,3115074,8659208,32641156]
def z492 : List Nat := [6,1,992,31744,1082401,4329604,8659208,33523778]
def z493 : List Nat := [6,1,992,31744,2065441,2164802,8659208,32641156]
def z494 : List Nat := [6,1,992,31744,2065441,4329604,8659208,32573506]
def z495 : List Nat := [6,1,992,31744,2164802,4329604,8659208,33522721]
def z496 : List Nat := [6,1,992,31744,2164802,5412005,8659208,33521664]
def z497 : List Nat := [6,1,992,1015808,1082401,2164802,8682760,32641156]
def z498 : List Nat := [6,1,992,1015808,1082401,4329604,8682760,32573506]
def z499 : List Nat := [6,1,992,1015808,2164802,4329604,8682760,32539681]
def z500 : List Nat := [6,1,992,1015808,2164802,5412005,8682760,32505856]
def z501 : List Nat := [6,1,992,1082401,2164802,4329604,8682760,33521664]
def z502 : List Nat := [6,1,31744,1015808,1082401,4329604,8659944,32573506]
def z503 : List Nat := [6,1,31744,1015808,1083361,2164802,8659208,32641156]
def z504 : List Nat := [6,1,31744,1015808,2164802,4330468,8659208,32539681]
def z505 : List Nat := [6,1,31744,1015808,2164802,5412005,8659944,32505856]
def z506 : List Nat := [6,1,31744,1015808,2164802,5412837,8659208,32505856]
def z507 : List Nat := [6,1,31744,1082401,2164802,4329604,8659944,33521664]
def z508 : List Nat := [6,1,31744,1082401,2164802,4330468,8659208,33521664]
def z509 : List Nat := [6,1,31744,1083361,2164802,4329604,8659208,33521664]
def z510 : List Nat := [6,9,31744,2164802,8659208,17318896]
def z511 : List Nat := [6,27,31744,2164802,8659208,17318896]
def z512 : List Nat := [6,31,992,4096,31744,1082401,2164802,8650752]
def z513 : List Nat := [6,31,992,4096,31744,1082401,8659208,33523778]
def z514 : List Nat := [6,31,992,4096,31744,2065441,8659208,32573506]
def z515 : List Nat := [6,31,992,4096,1015808,1082401,8682760,32573506]
def z516 : List Nat := [6,31,992,4096,1082401,2164802,8682760,33521664]
def z517 : List Nat := [6,31,992,31744,1015808,1082401,8659208,32577602]
def z518 : List Nat := [6,31,992,31744,1015808,1086497,8659208,32573506]
def z519 : List Nat := [6,31,992,31744,1019904,1082401,8659208,32573506]
def z520 : List Nat := [6,31,992,31744,1082401,2164802,4329604,8650752]
def z521 : List Nat := [6,31,992,31744,1082401,2164802,4329631,8650752]
def z522 : List Nat := [6,31,992,31744,1082401,2164802,5214340,8650752]
def z523 : List Nat := [6,31,992,31744,1082401,2164802,5412005,8650752]
def z524 : List Nat := [6,31,992,31744,1082401,2164802,8650752,12980356]
def z525 : List Nat := [6,31,992,31744,1082401,2164802,8650752,33525892]
def z526 : List Nat := [6,31,992,31744,1082401,2164802,8659208,12980356]
def z527 : List Nat := [6,31,992,31744,1082401,2164802,8659208,13602948]
def z528 : List Nat := [6,31,992,31744,1082401,2164802,8659208,33525760]
def z529 : List Nat := [6,31,992,31744,1082401,2164802,8659208,33525892]
def z530 : List Nat := [6,31,992,31744,1082401,2164802,8659208,33526949]
def z531 : List Nat := [6,31,992,31744,1082401,2164802,8682760,33525892]
def z532 : List Nat := [6,31,992,31744,1082401,2164831,4329604,8650752]
def z533 : List Nat := [6,31,992,31744,1082401,2164831,8659208,33525892]
def z534 : List Nat := [6,31,992,31744,1082401,2168898,8659208,33521664]
def z535 : List Nat := [6,31,992,31744,1082401,2426946,8659208,32641156]
def z536 : List Nat := [6,31,992,31744,1082401,3115074,4329604,8650752]
def z537 : List Nat := [6,31,992,31744,1082401,3115074,8659208,12718212]
def z538 : List Nat := [6,31,992,31744,1082401,3115074,8659208,32641156]
def z539 : List Nat := [6,31,992,31744,1082401,3115074,8659208,32674981]
def z540 : List Nat := [6,31,992,31744,1082401,3115074,8659208,32708806]
def z541 : List Nat := [6,31,992,31744,1082401,3115074,8659208,33525892]
def z542 : List Nat := [6,31,992,31744,1082401,3115074,8659208,33528006]
def z543 : List Nat := [6,31,992,31744,1082401,3115074,8682760,32641156]
def z544 : List Nat := [6,31,992,31744,1082401,4329604,8650752,10815554]
def z545 : List Nat := [6,31,992,31744,1082401,4329604,8650752,33523778]
def z546 : List Nat := [6,31,992,31744,1082401,4329604,8659208,10815554]
def z547 : List Nat := [6,31,992,31744,1082401,4329604,8659208,11503682]
def z548 : List Nat := [6,31,992,31744,1082401,4329604,8659208,33523778]
def z549 : List Nat := [6,31,992,31744,1082401,4329604,8659944,33523778]
def z550 : List Nat := [6,31,992,31744,1082401,4329604,8682760,33523778]
def z551 : List Nat := [6,31,992,31744,1082401,4329631,8659208,33523778]
def z552 : List Nat := [6,31,992,31744,1082401,4330468,8659208,33523778]
def z553 : List Nat := [6,31,992,31744,1082401,5214340,8659208,33523778]
def z554 : List Nat := [6,31,992,31744,1082401,5412005,8659208,33523778]
def z555 : List Nat := [6,31,992,31744,1082401,6494406,8659208,33523778]
def z556 : List Nat := [6,31,992,31744,1082401,7313606,8659208,33523778]
def z557 : List Nat := [6,31,992,31744,1082401,8659208,33523778,33525892]
def z558 : List Nat := [6,31,992,31744,1082401,8659208,33523778,33528006]
def z559 : List Nat := [6,31,992,31744,1083361,3115074,8659208,32641156]
def z560 : List Nat := [6,31,992,31744,1083361,4329604,8659208,33523778]
def z561 : List Nat := [6,31,992,31744,1344545,4329604,8659208,32573506]
def z562 : List Nat := [6,31,992,31744,2065441,3115074,8659208,32641156]
def z563 : List Nat := [6,31,992,31744,2065441,4329604,8659208,32573506]
def z564 : List Nat := [6,31,992,31744,2065441,4329604,8659208,33523778]
def z565 : List Nat := [6,31,992,31744,2065441,4329604,8682760,32573506]
def z566 : List Nat := [6,31,992,31744,2065441,4329631,8659208,32573506]
def z567 : List Nat := [6,31,992,31744,2065441,5214340,8659208,32573506]
def z568 : List Nat := [6,31,992,31744,2065441,5412005,8659208,32573506]
def z569 : List Nat := [6,31,992,31744,2065441,6263973,8659208,32573506]
def z570 : List Nat := [6,31,992,31744,4329604,8659208,33522721,33523778]
def z571 : List Nat := [6,31,992,262144,1082401,2164802,8682760,32641156]
def z572 : List Nat := [6,31,992,262144,1082401,4329604,8682760,32573506]
def z573 : List Nat := [6,31,992,266240,1082401,2164802,8682760,32505856]
def z574 : List Nat := [6,31,992,1015808,1082401,2164802,8682760,12718212]
def z575 : List Nat := [6,31,992,1015808,1082401,2164802,8682760,32509952]
def z576 : List Nat := [6,31,992,1015808,1082401,2164802,8682760,32641156]
def z577 : List Nat := [6,31,992,1015808,1082401,2164802,8682760,32674981]
def z578 : List Nat := [6,31,992,1015808,1082401,2164802,8682760,33525892]
def z579 : List Nat := [6,31,992,1015808,1082401,2168898,8682760,32505856]
def z580 : List Nat := [6,31,992,1015808,1082401,3115074,8682760,32641156]
def z581 : List Nat := [6,31,992,1015808,1082401,4329604,8682760,10553410]
def z582 : List Nat := [6,31,992,1015808,1082401,4329604,8682760,32573506]
def z583 : List Nat := [6,31,992,1015808,1082401,4329604,8682760,33523778]
def z584 : List Nat := [6,31,992,1015808,1082401,5214340,8682760,32573506]
def z585 : List Nat := [6,31,992,1015808,1082401,5412005,8682760,32573506]
def z586 : List Nat := [6,31,992,1015808,1082401,6494406,8682760,32573506]
def z587 : List Nat := [6,31,992,1015808,1082401,8682760,32573506,32641156]
def z588 : List Nat := [6,31,992,1015808,1082401,8682760,32573506,32708806]
def z589 : List Nat := [6,31,992,1015808,2065441,4329604,8682760,32573506]
def z590 : List Nat := [6,31,992,1015808,4329604,8682760,32539681,32573506]
def z591 : List Nat := [6,31,992,1082401,2065441,2164802,8682760,32641156]
def z592 : List Nat := [6,31,992,1082401,2065441,4329604,8682760,32573506]
def z593 : List Nat := [6,31,992,1082401,2164802,4329604,8650752,8682496]
def z594 : List Nat := [6,31,992,1082401,2164802,4329604,8650752,8682760]
def z595 : List Nat := [6,31,992,1082401,2164802,4329604,8650752,17333776]
def z596 : List Nat := [6,31,992,1082401,2164802,4329604,8682496,33521664]
def z597 : List Nat := [6,31,992,1082401,2164802,4329604,8682760,9404416]
def z598 : List Nat := [6,31,992,1082401,2164802,4329604,8682760,33521664]
def z599 : List Nat := [6,31,992,1082401,2164802,4329604,8682760,33522721]
def z600 : List Nat := [6,31,992,1082401,2164802,4329604,8682760,33525892]
def z601 : List Nat := [6,31,992,1082401,2164802,5214340,8682760,32641156]
def z602 : List Nat := [6,31,992,1082401,2164802,5214340,8682760,33521664]
def z603 : List Nat := [6,31,992,1082401,2164802,5214340,8682760,33525892]
def z604 : List Nat := [6,31,992,1082401,2164802,5412005,8682760,33521664]
def z605 : List Nat := [6,31,992,1082401,2164802,8659208,8682760,33525892]
def z606 : List Nat := [6,31,992,1082401,2164802,8682760,17318416,33525892]
def z607 : List Nat := [6,31,992,1082401,2164802,8682760,33521664,33525892]
def z608 : List Nat := [6,31,992,1082401,2164802,8682760,33525892]
def z609 : List Nat := [6,31,992,1082401,3115074,4329604,8682760,32573506]
def z610 : List Nat := [6,31,992,1082401,3115074,4329604,8682760,32641156]
def z611 : List Nat := [6,31,992,1082401,3115074,4329604,8682760,33521664]
def z612 : List Nat := [6,31,992,1082401,3115074,4329604,8682760,33523778]
def z613 : List Nat := [6,31,992,1082401,3115074,8659208,8682760,32641156]
def z614 : List Nat := [6,31,992,1082401,3115074,8682760,17318416,32641156]
def z615 : List Nat := [6,31,992,1082401,3115074,8682760,32641156]
def z616 : List Nat := [6,31,992,1082401,4329604,8659208,8682760,33523778]
def z617 : List Nat := [6,31,992,1082401,4329604,8682760,17318416,33523778]
def z618 : List Nat := [6,31,992,1082401,4329604,8682760,33521664,33523778]
def z619 : List Nat := [6,31,992,1082401,4329604,8682760,33523778]
def z620 : List Nat := [6,31,992,2065441,4329604,8659208,8682760,32573506]
def z621 : List Nat := [6,31,992,2065441,4329604,8682760,17318416,32573506]
def z622 : List Nat := [6,31,992,2065441,4329604,8682760,32573506]
def z623 : List Nat := [6,31,992,3247203,5412005,17333776]
def z624 : List Nat := [6,31,992,5412005,6494406,17333776]
def z625 : List Nat := [6,31,2112,31744,1015808,1082401,8659208,32641156]
def z626 : List Nat := [6,31,2112,31744,1015808,4329604,8659208,32539681]
def z627 : List Nat := [6,31,2112,31744,1082401,4329604,8659208,33521664]
def z628 : List Nat := [6,31,2112,1015808,1082401,4329604,8682760,32505856]
def z629 : List Nat := [6,31,4096,31744,1015808,1082401,8659944,32573506]
def z630 : List Nat := [6,31,4096,31744,1082401,2164802,8659944,33521664]
def z631 : List Nat := [6,31,4096,31744,1083361,2164802,8659208,33521664]
def z632 : List Nat := [6,31,5088,31744,1015808,1082401,8659208,32573506]
def z633 : List Nat := [6,31,5088,31744,1015808,2164802,8659208,32539681]
def z634 : List Nat := [6,31,5088,31744,1082401,2164802,8659208,33521664]
def z635 : List Nat := [6,31,15360,1083361,2164802,8659208]
def z636 : List Nat := [6,31,31744,32736,1082401,2164802,4329604,8650752]
def z637 : List Nat := [6,31,31744,32736,1082401,2164802,8659208,33525892]
def z638 : List Nat := [6,31,31744,32736,1082401,3115074,8659208,32641156]
def z639 : List Nat := [6,31,31744,32736,1082401,4329604,8659208,33523778]
def z640 : List Nat := [6,31,31744,32736,2065441,2164802,8659208,32641156]
def z641 : List Nat := [6,31,31744,32736,2065441,4329604,8659208,32573506]
def z642 : List Nat := [6,31,31744,32736,2164802,4329604,8659208,33522721]
def z643 : List Nat := [6,31,31744,262144,1082401,2164802,4330468,8388608]
def z644 : List Nat := [6,31,31744,262144,1082401,4329604,8659944,32573506]
def z645 : List Nat := [6,31,31744,262144,1083361,2164802,4329604,8388608]
def z646 : List Nat := [6,31,31744,262144,1083361,2164802,8659208,32641156]
def z647 : List Nat := [6,31,31744,262144,2164802,4330468,8659208,32539681]
def z648 : List Nat := [6,31,31744,1015808,1082401,2164802,4330468,8650752]
def z649 : List Nat := [6,31,31744,1015808,1082401,2164802,8659272,32641156]
def z650 : List Nat := [6,31,31744,1015808,1082401,2164802,8659944,32509952]
def z651 : List Nat := [6,31,31744,1015808,1082401,2168898,8659944,32505856]
def z652 : List Nat := [6,31,31744,1015808,1082401,4329604,8659272,32573506]
def z653 : List Nat := [6,31,31744,1015808,1082401,4329604,8659944,10553410]
def z654 : List Nat := [6,31,31744,1015808,1082401,4329604,8659944,32573506]
def z655 : List Nat := [6,31,31744,1015808,1082401,4329604,8659944,33523778]
def z656 : List Nat := [6,31,31744,1015808,1082401,4329604,8683496,32573506]
def z657 : List Nat := [6,31,31744,1015808,1082401,4329631,8659944,32573506]
def z658 : List Nat := [6,31,31744,1015808,1082401,4330468,8659208,10553410]
def z659 : List Nat := [6,31,31744,1015808,1082401,4330468,8659944,32573506]
def z660 : List Nat := [6,31,31744,1015808,1082401,5214340,8659944,32573506]
def z661 : List Nat := [6,31,31744,1015808,1082401,5412005,8659944,32573506]
def z662 : List Nat := [6,31,31744,1015808,1082401,6494406,8659272,32505856]
def z663 : List Nat := [6,31,31744,1015808,1082401,6494406,8659944,32573506]
def z664 : List Nat := [6,31,31744,1015808,1082401,8659944,32573506,32641156]
def z665 : List Nat := [6,31,31744,1015808,1082401,8659944,32573506,32708806]
def z666 : List Nat := [6,31,31744,1015808,1082465,2164802,8659208,32641156]
def z667 : List Nat := [6,31,31744,1015808,1082465,6494406,8659208,32505856]
def z668 : List Nat := [6,31,31744,1015808,1083361,2164802,4329604,8650752]
def z669 : List Nat := [6,31,31744,1015808,1083361,2164802,8659208,12718212]
def z670 : List Nat := [6,31,31744,1015808,1083361,2164802,8659208,32509952]
def z671 : List Nat := [6,31,31744,1015808,1083361,2164802,8659208,32641156]
def z672 : List Nat := [6,31,31744,1015808,1083361,2164802,8659208,32674981]
def z673 : List Nat := [6,31,31744,1015808,1083361,2164802,8659208,32708806]
def z674 : List Nat := [6,31,31744,1015808,1083361,2164802,8659208,33525892]
def z675 : List Nat := [6,31,31744,1015808,1083361,2164802,8682760,32641156]
def z676 : List Nat := [6,31,31744,1015808,1083361,2164831,8659208,32641156]
def z677 : List Nat := [6,31,31744,1015808,1083361,2168898,8659208,32505856]
def z678 : List Nat := [6,31,31744,1015808,1083361,4329604,8659208,10553410]
def z679 : List Nat := [6,31,31744,1015808,1083361,4329604,8659944,32573506]
def z680 : List Nat := [6,31,31744,1015808,1083361,4330468,8659208,32573506]
def z681 : List Nat := [6,31,31744,1015808,1083361,6494406,8659208,32573506]
def z682 : List Nat := [6,31,31744,1015808,1086497,2164802,8659944,32505856]
def z683 : List Nat := [6,31,31744,1015808,1087457,2164802,8659208,32505856]
def z684 : List Nat := [6,31,31744,1015808,2065441,4329604,8659944,32573506]
def z685 : List Nat := [6,31,31744,1015808,2164802,4329604,8659272,32539681]
def z686 : List Nat := [6,31,31744,1015808,2164802,4329668,8659208,32539681]
def z687 : List Nat := [6,31,31744,1015808,2164802,4330468,8659208,9471009]
def z688 : List Nat := [6,31,31744,1015808,2164802,4330468,8659208,32539681]
def z689 : List Nat := [6,31,31744,1015808,2164802,4330468,8659208,33522721]
def z690 : List Nat := [6,31,31744,1015808,2164802,4330468,8659231,32539681]
def z691 : List Nat := [6,31,31744,1015808,2164802,4330468,8682760,32539681]
def z692 : List Nat := [6,31,31744,1015808,2164802,5412837,8659208,32539681]
def z693 : List Nat := [6,31,31744,1015808,2164802,8659944,32539681,32641156]
def z694 : List Nat := [6,31,31744,1015808,4329604,8659944,32539681,32573506]
def z695 : List Nat := [6,31,31744,1082401,1083361,2164802,4329604,8650752]
def z696 : List Nat := [6,31,31744,1082401,1083361,2164802,8659208,33525892]
def z697 : List Nat := [6,31,31744,1082401,2164802,4329604,4330468,8650752]
def z698 : List Nat := [6,31,31744,1082401,2164802,4329604,8650752,8651744]
def z699 : List Nat := [6,31,31744,1082401,2164802,4329604,8650752,8659944]
def z700 : List Nat := [6,31,31744,1082401,2164802,4329604,8650752,17318896]
def z701 : List Nat := [6,31,31744,1082401,2164802,4329604,8651744,33521664]
def z702 : List Nat := [6,31,31744,1082401,2164802,4329604,8659272,33521664]
def z703 : List Nat := [6,31,31744,1082401,2164802,4329604,8659944,9404416]
def z704 : List Nat := [6,31,31744,1082401,2164802,4329604,8659944,33521664]
def z705 : List Nat := [6,31,31744,1082401,2164802,4329604,8659944,33523778]
def z706 : List Nat := [6,31,31744,1082401,2164802,4329604,8683496,33521664]
def z707 : List Nat := [6,31,31744,1082401,2164802,4329631,8659944,33521664]
def z708 : List Nat := [6,31,31744,1082401,2164802,4329668,8659208,33521664]
def z709 : List Nat := [6,31,31744,1082401,2164802,4330468,8650752]
def z710 : List Nat := [6,31,31744,1082401,2164802,4330468,8650752,8659208]
def z711 : List Nat := [6,31,31744,1082401,2164802,4330468,8650752,17318416]
def z712 : List Nat := [6,31,31744,1082401,2164802,4330468,8650752,33521664]
def z713 : List Nat := [6,31,31744,1082401,2164802,4330468,8659208,9404416]
def z714 : List Nat := [6,31,31744,1082401,2164802,4330468,8659208,33521664]
def z715 : List Nat := [6,31,31744,1082401,2164802,4330468,8659208,33522721]
def z716 : List Nat := [6,31,31744,1082401,2164802,4330468,8659208,33523778]
def z717 : List Nat := [6,31,31744,1082401,2164802,4330468,8659208,33525892]
def z718 : List Nat := [6,31,31744,1082401,2164802,4330468,8659208,33538576]
def z719 : List Nat := [6,31,31744,1082401,2164802,4330468,8659231,33521664]
def z720 : List Nat := [6,31,31744,1082401,2164802,4330468,8659944,33521664]
def z721 : List Nat := [6,31,31744,1082401,2164802,4330468,8682760,33521664]
def z722 : List Nat := [6,31,31744,1082401,2164802,5214340,8659944,33521664]
def z723 : List Nat := [6,31,31744,1082401,2164802,5412005,8659944,33521664]
def z724 : List Nat := [6,31,31744,1082401,2164802,5412837,8659208,33521664]
def z725 : List Nat := [6,31,31744,1082401,2164802,6494406,8659944,33521664]
def z726 : List Nat := [6,31,31744,1082401,2164802,8659208,8659944,33525892]
def z727 : List Nat := [6,31,31744,1082401,2164802,8659208,17318896,33525892]
def z728 : List Nat := [6,31,31744,1082401,2164802,8659944,33521664,33525892]
def z729 : List Nat := [6,31,31744,1082401,3115074,4329604,8659944,32573506]
def z730 : List Nat := [6,31,31744,1082401,3115074,4329604,8659944,33521664]
def z731 : List Nat := [6,31,31744,1082401,3115074,4329604,8659944,33523778]
def z732 : List Nat := [6,31,31744,1082401,3115074,4330468,8659208,32573506]
def z733 : List Nat := [6,31,31744,1082401,3115074,8659208,8659944,32641156]
def z734 : List Nat := [6,31,31744,1082401,4329604,8659208,8659944,33523778]
def z735 : List Nat := [6,31,31744,1082401,4329604,8659944,17318416,33523778]
def z736 : List Nat := [6,31,31744,1082401,4329604,8659944,33521664,33523778]
def z737 : List Nat := [6,31,31744,1082401,4329604,8659944,33523778]
def z738 : List Nat := [6,31,31744,1082465,2164802,4329604,8659208,33521664]
def z739 : List Nat := [6,31,31744,1083361,2065441,2164802,8659208,32641156]
def z740 : List Nat := [6,31,31744,1083361,2164802,3115074,8659208,32641156]
def z741 : List Nat := [6,31,31744,1083361,2164802,4329604,8650752]
def z742 : List Nat := [6,31,31744,1083361,2164802,4329604,8650752,8659208]
def z743 : List Nat := [6,31,31744,1083361,2164802,4329604,8650752,17318416]
def z744 : List Nat := [6,31,31744,1083361,2164802,4329604,8650752,33521664]
def z745 : List Nat := [6,31,31744,1083361,2164802,4329604,8659208,9404416]
def z746 : List Nat := [6,31,31744,1083361,2164802,4329604,8659208,33521664]
def z747 : List Nat := [6,31,31744,1083361,2164802,4329604,8659208,33522721]
def z748 : List Nat := [6,31,31744,1083361,2164802,4329604,8659208,33523778]
def z749 : List Nat := [6,31,31744,1083361,2164802,4329604,8659208,33525892]
def z750 : List Nat := [6,31,31744,1083361,2164802,4329604,8659208,33538576]
def z751 : List Nat := [6,31,31744,1083361,2164802,4329604,8659231,33521664]
def z752 : List Nat := [6,31,31744,1083361,2164802,4329604,8659944,33521664]
def z753 : List Nat := [6,31,31744,1083361,2164802,4329604,8682760,33521664]
def z754 : List Nat := [6,31,31744,1083361,2164802,4329631,8659208,33521664]
def z755 : List Nat := [6,31,31744,1083361,2164802,4330468,8659208,33521664]
def z756 : List Nat := [6,31,31744,1083361,2164802,5214340,8659208,32641156]
def z757 : List Nat := [6,31,31744,1083361,2164802,5214340,8659208,33047056]
def z758 : List Nat := [6,31,31744,1083361,2164802,5214340,8659208,33521664]
def z759 : List Nat := [6,31,31744,1083361,2164802,5214340,8659208,33525892]
def z760 : List Nat := [6,31,31744,1083361,2164802,5412005,8659208,33521664]
def z761 : List Nat := [6,31,31744,1083361,2164802,5412837,8659208,33521664]
def z762 : List Nat := [6,31,31744,1083361,2164802,6494406,8659208,33521664]
def z763 : List Nat := [6,31,31744,1083361,2164802,8659208,17318416,33525892]
def z764 : List Nat := [6,31,31744,1083361,2164802,8659208,33521664,33525892]
def z765 : List Nat := [6,31,31744,1083361,2164802,8659208,33525892]
def z766 : List Nat := [6,31,31744,1083361,2164802,8675592]
def z767 : List Nat := [6,31,31744,1083361,2164831,4329604,8659208,33521664]
def z768 : List Nat := [6,31,31744,1083361,2168898,8659208]
def z769 : List Nat := [6,31,31744,1083361,3115074,4329604,8659208,32573506]
def z770 : List Nat := [6,31,31744,1083361,6494406,10824010]
def z771 : List Nat := [6,31,31744,1083361,6494406,12988812]
def z772 : List Nat := [6,31,31744,1083361,6494406,19483218]
def z773 : List Nat := [6,31,31744,1083361,6494406,21648020]
def z774 : List Nat := [6,31,31744,1083361,10824010,12988812]
def z775 : List Nat := [6,31,31744,1083361,10824010,19483218]
def z776 : List Nat := [6,31,31744,1083361,10824010,25977624]
def z777 : List Nat := [6,31,31744,1083361,19483218,21648020]
def z778 : List Nat := [6,31,31744,1083361,19483218,25977624]
def z779 : List Nat := [6,31,31744,1087457,2164802,8659208]
def z780 : List Nat := [6,31,31744,2065441,2164802,4329604,8659944,33521664]
def z781 : List Nat := [6,31,31744,2065441,2164802,4330468,8659208,32539681]
def z782 : List Nat := [6,31,31744,2065441,2164802,4330468,8659208,32573506]
def z783 : List Nat := [6,31,31744,2065441,2164802,4330468,8659208,32641156]
def z784 : List Nat := [6,31,31744,2065441,2164802,4330468,8659208,33047056]
def z785 : List Nat := [6,31,31744,2065441,2164802,4330468,8659208,33521664]
def z786 : List Nat := [6,31,31744,2065441,2164802,4330468,8659208,33522721]
def z787 : List Nat := [6,31,31744,2065441,2164802,8659208,8659944,32641156]
def z788 : List Nat := [6,31,31744,2065441,2164802,8659208,17318896,32641156]
def z789 : List Nat := [6,31,31744,2065441,4329604,8659208,8659944,32573506]
def z790 : List Nat := [6,31,31744,2164802,4329604,4330468,8659208,33522721]
def z791 : List Nat := [6,31,31744,2164802,4329604,8659208,8659944,33522721]
def z792 : List Nat := [6,31,31744,2164802,4329604,8659208,17318896,33522721]
def z793 : List Nat := [6,31,31744,2164802,4329604,8659944,33521664,33522721]
def z794 : List Nat := [6,31,31744,2164802,4330468,8659208,17318416,33522721]
def z795 : List Nat := [6,31,31744,2164802,4330468,8659208,33521664,33522721]
def z796 : List Nat := [6,31,31744,2164802,4330468,8659208,33522721]
def z797 : List Nat := [6,31,31744,2164802,5412005,18401265]
def z798 : List Nat := [6,31,31744,2164802,5412005,21648372]
def z799 : List Nat := [6,31,31744,2164802,5412837,9741609]
def z800 : List Nat := [6,31,31744,2164802,5412837,9742313]
def z801 : List Nat := [6,31,31744,2164802,5412837,12988812]
def z802 : List Nat := [6,31,31744,2164802,5412837,12989420]
def z803 : List Nat := [6,31,31744,2164802,5412837,18400817]
def z804 : List Nat := [6,31,31744,2164802,5412837,18401265]
def z805 : List Nat := [6,31,31744,2164802,5412837,21648020]
def z806 : List Nat := [6,31,31744,2164802,5412837,21648372]
def z807 : List Nat := [6,31,31744,2164802,8659208,17318900]
def z808 : List Nat := [6,31,31744,2164802,8659212,17318896]
def z809 : List Nat := [6,31,31744,2164802,9741609,18401265]
def z810 : List Nat := [6,31,31744,2164802,9742313,18401265]
def z811 : List Nat := [6,31,31744,2164802,12988812,21648372]
def z812 : List Nat := [6,31,31744,2164802,12989420,21648372]
def z813 : List Nat := [6,31,31744,2164802,18400817,21648372]
def z814 : List Nat := [6,31,31744,2164802,18401265,21648020]
def z815 : List Nat := [6,31,31744,2164802,18401265,21648372]
def z816 : List Nat := [6,31,31744,2164802,18401265,25977624]
def z817 : List Nat := [6,31,31744,2164802,18401265,25977848]
def z818 : List Nat := [6,31,31744,2164802,21648372,25977624]
def z819 : List Nat := [6,31,31744,2164802,21648372,25977848]
def z820 : List Nat := [6,31,31744,2164806,8659208,17318896]
def z821 : List Nat := [6,31,31744,3247203,4330468,9741609]
def z822 : List Nat := [6,31,31744,3247203,4330468,10824010]
def z823 : List Nat := [6,31,31744,3247203,4330468,18400817]
def z824 : List Nat := [6,31,31744,3247203,4330468,19483218]
def z825 : List Nat := [6,31,31744,3247203,5412005,17318896]
def z826 : List Nat := [6,31,31744,3247203,6494406,17318896]
def z827 : List Nat := [6,31,31744,3247203,9741609,17318896]
def z828 : List Nat := [6,31,31744,3247203,10824010,17318896]
def z829 : List Nat := [6,31,31744,4330468,9741609,10824010]
def z830 : List Nat := [6,31,31744,4330468,10824010,19483218]
def z831 : List Nat := [6,31,31744,4330468,10824010,25977624]
def z832 : List Nat := [6,31,31744,4330468,18400817,19483218]
def z833 : List Nat := [6,31,31744,4330468,19483218,25977624]
def z834 : List Nat := [6,31,31744,5412005,6494406,17318896]
def z835 : List Nat := [6,31,31744,6494406,10824010,17318896]
def z836 : List Nat := [6,31,31744,6494406,12988812,17318896]
def z837 : List Nat := [6,31,31744,9741609,10824010,17318896]
def z838 : List Nat := [6,31,31744,10824010,12988812,17318896]
def z839 : List Nat := [6,31,31745,2164802,8659208,17318896]
def z840 : List Nat := [6,31,31748,2164802,8659208,17318896]
def z841 : List Nat := [6,31,31808,1015808,1082401,2164802,8659208,32641156]
def z842 : List Nat := [6,31,31808,1015808,1082401,4329604,8659208,32573506]
def z843 : List Nat := [6,31,31808,1015808,1082401,6494406,8659208,32505856]
def z844 : List Nat := [6,31,31808,1015808,2164802,4329604,8659208,32539681]
def z845 : List Nat := [6,31,31808,1082401,2164802,4329604,8659208,33521664]
def z846 : List Nat := [6,31,31808,1083361,8659208,17318416]
def z847 : List Nat := [6,31,32064,1082401,8659208,17318416]
def z848 : List Nat := [6,31,32736,1015808,1082401,2164802,8682760,32641156]
def z849 : List Nat := [6,31,32736,1015808,1082401,4329604,8682760,32573506]
def z850 : List Nat := [6,31,32736,1015808,2164802,4329604,8682760,32539681]
def z851 : List Nat := [6,31,32736,1082401,2164802,4329604,8682760,33521664]
def z852 : List Nat := [6,31,1015808,1082401,1083361,2164802,8682760,32641156]
def z853 : List Nat := [6,31,1015808,1082401,2164802,4329604,8682824,32505856]
def z854 : List Nat := [6,31,1015808,1082401,2164802,4329668,8682760,32505856]
def z855 : List Nat := [6,31,1015808,1082401,2164802,4330468,8682760,32641156]
def z856 : List Nat := [6,31,1015808,1082401,2164802,8659944,8682760,32641156]
def z857 : List Nat := [6,31,1015808,1082401,2164802,8682760,8683496,32641156]
def z858 : List Nat := [6,31,1015808,1082401,2164802,8682760,17318896,32641156]
def z859 : List Nat := [6,31,1015808,1082401,4329604,8659944,8682760,32573506]
def z860 : List Nat := [6,31,1015808,1082401,4329604,8682760,8683496,32573506]
def z861 : List Nat := [6,31,1015808,1082465,2164802,4329604,8682760,32505856]
def z862 : List Nat := [6,31,1015808,1083361,2164802,4329604,8682760,32539681]
def z863 : List Nat := [6,31,1015808,1083361,2164802,5412005,8682760,32505856]
def z864 : List Nat := [6,31,1015808,2164802,4329604,4330468,8682760,32539681]
def z865 : List Nat := [6,31,1015808,2164802,4329604,8659944,8682760,32539681]
def z866 : List Nat := [6,31,1015808,2164802,4329604,8682760,8683496,32539681]
def z867 : List Nat := [6,31,1015808,2164802,4329604,8682760,17318896,32539681]
def z868 : List Nat := [6,31,1082401,1083361,2164802,4329604,8682760,33521664]
def z869 : List Nat := [6,31,1082401,2164802,4329604,4330468,8682760,33521664]
def z870 : List Nat := [6,31,1082401,2164802,4329604,8659944,8682760,33521664]
def z871 : List Nat := [6,31,1082401,2164802,4329604,8659944,17333776,33521664]
def z872 : List Nat := [6,31,1082401,2164802,4329604,8682760,8683496,33521664]
def z873 : List Nat := [6,31,1082401,2164802,4329604,8682760,17318896,33521664]
def z874 : List Nat := [6,31,1082401,2164802,8682760,33525892]
def z875 : List Nat := [6,31,1082401,2164802,17334256,25977848]
def z876 : List Nat := [6,31,1082401,2194498,8659208,33538576]
def z877 : List Nat := [6,31,1083361,2164802,4330468,17333776]
def z878 : List Nat := [6,31,1083361,2164802,5412005,17333776]
def z879 : List Nat := [6,31,1083361,2164802,8659208,33539071]
def z880 : List Nat := [6,31,1083361,2164802,17333776,25977624]
def z881 : List Nat := [6,31,1113121,2194498,8659208,17318896]
def z882 : List Nat := [6,31,1114081,2194498,8659208,17318416]
def z883 : List Nat := [6,31,2065441,2164802,8682760,32641156]
def z884 : List Nat := [6,31,2164802,4329604,8682760,33522721]
def z885 : List Nat := [6,31,2164802,4329604,17334256,25977848]
def z886 : List Nat := [6,31,2164802,4330468,5412005,17333776]
def z887 : List Nat := [6,31,2164802,4330468,17333776,25977624]
def z888 : List Nat := [6,31,2194498,4329604,8659208,33538576]
def z889 : List Nat := [6,31,2194498,4357252,8659208,17318896]
def z890 : List Nat := [6,31,2194498,4358116,8659208,17318416]
def z891 : List Nat := [6,95,31744,1083361,8659208,17318416]
def z892 : List Nat := [6,1023,1082401,2164802,4329604,17333791]
def z893 : List Nat := [6,1023,1082401,2164802,4329631,17333776]
def z894 : List Nat := [6,1025,31744,1015808,2164802,4329604,8659944,32505856]
def z895 : List Nat := [6,1025,31744,1015808,2164802,4330468,8659208,32505856]
def z896 : List Nat := [6,4096,31744,1015808,1083361,2164831,8659208,32505856]
def z897 : List Nat := [6,4096,31744,1083361,2164831,8659208]
def z898 : List Nat := [6,4127,31744,1015808,1082401,2164802,8659944,32505856]
def z899 : List Nat := [6,4127,31744,1015808,1083361,2164802,8659208,32505856]
def z900 : List Nat := [6,4127,31744,1083361,2164802,8659208]
def z901 : List Nat := [6,16384,31744,1083361,2164831,8659208]
def z902 : List Nat := [6,16415,31744,1083361,2164802,8659208]
def z903 : List Nat := [6,31744,31775,1015808,1082401,4329604,8659944,32573506]
def z904 : List Nat := [6,31744,31775,1015808,1083361,2164802,8659208,32641156]
def z905 : List Nat := [6,31744,31775,1015808,2164802,4330468,8659208,32539681]
def z906 : List Nat := [6,31744,31775,1082401,2164802,4329604,8659944,33521664]
def z907 : List Nat := [6,31744,31775,1082401,2164802,4330468,8659208,33521664]
def z908 : List Nat := [6,31744,31775,1083361,2164802,4329604,8659208,33521664]
def z909 : List Nat := [6,31744,262144,1082401,2164802,4329631,8659944,32505856]
def z910 : List Nat := [6,31744,262144,1083361,2164831,4329604,8659208,32505856]
def z911 : List Nat := [6,31744,1015808,1082401,1083361,2164831,8659208,32641156]
def z912 : List Nat := [6,31744,1015808,1082401,2164802,4329605,8659944,32505856]
def z913 : List Nat := [6,31744,1015808,1082401,2164802,4329631,8659272,32505856]
def z914 : List Nat := [6,31744,1015808,1082401,2164802,4329631,8659944,32505856]
def z915 : List Nat := [6,31744,1015808,1082401,2164802,4329631,8659944,32573506]
def z916 : List Nat := [6,31744,1015808,1082401,2164802,4329631,8659944,33521664]
def z917 : List Nat := [6,31744,1015808,1082401,2164802,4329631,8683496,32505856]
def z918 : List Nat := [6,31744,1015808,1082401,2164802,5412837,8659231,32505856]
def z919 : List Nat := [6,31744,1015808,1082401,2164802,8659231,8659944,32641156]
def z920 : List Nat := [6,31744,1015808,1082401,2164803,4329604,8659944,32505856]
def z921 : List Nat := [6,31744,1015808,1082401,2164803,4330468,8659208,32505856]
def z922 : List Nat := [6,31744,1015808,1082401,2164831,4329604,8659944,32573506]
def z923 : List Nat := [6,31744,1015808,1082401,2164831,4330468,8659208,32573506]
def z924 : List Nat := [6,31744,1015808,1082401,2164831,4330468,8659944,32505856]
def z925 : List Nat := [6,31744,1015808,1082401,2164831,6494406,8659944,32505856]
def z926 : List Nat := [6,31744,1015808,1082401,3115074,4329631,8659944,32505856]
def z927 : List Nat := [6,31744,1015808,1082401,4329604,4329631,8659944,32573506]
def z928 : List Nat := [6,31744,1015808,1082401,4329604,8659231,8659944,32573506]
def z929 : List Nat := [6,31744,1015808,1082401,4329604,8659944,17318431,32573506]
def z930 : List Nat := [6,31744,1015808,1082401,4329631,8659208,8659944,32573506]
def z931 : List Nat := [6,31744,1015808,1082401,4329631,8659944,17318416,32573506]
def z932 : List Nat := [6,31744,1015808,1082401,4329631,8659944,32573506]
def z933 : List Nat := [6,31744,1015808,1082465,2164831,4329604,8659208,32505856]
def z934 : List Nat := [6,31744,1015808,1083361,2164831,4329604,8659208,32505856]
def z935 : List Nat := [6,31744,1015808,1083361,2164831,4329604,8659208,32539681]
def z936 : List Nat := [6,31744,1015808,1083361,2164831,4329604,8659208,32641156]
def z937 : List Nat := [6,31744,1015808,1083361,2164831,4329604,8659208,33047056]
def z938 : List Nat := [6,31744,1015808,1083361,2164831,4329604,8659208,33521664]
def z939 : List Nat := [6,31744,1015808,1083361,2164831,4329604,8659231,32505856]
def z940 : List Nat := [6,31744,1015808,1083361,2164831,4329604,8682760,32505856]
def z941 : List Nat := [6,31744,1015808,1083361,2164831,4329631,8659208,32505856]
def z942 : List Nat := [6,31744,1015808,1083361,2164831,5214340,8659208,32505856]
def z943 : List Nat := [6,31744,1015808,1083361,2164831,5412005,8659208,32505856]
def z944 : List Nat := [6,31744,1015808,1083361,2164831,5412837,8659208,32505856]
def z945 : List Nat := [6,31744,1015808,1083361,2164831,8659208,17318416,32641156]
def z946 : List Nat := [6,31744,1015808,1083361,2164831,8659208,32641156]
def z947 : List Nat := [6,31744,1082401,1083361,2164802,4329604,8659231,33521664]
def z948 : List Nat := [6,31744,1082401,1083361,2164802,4329631,8659208,33521664]
def z949 : List Nat := [6,31744,1082401,1083361,2164831,4329604,8659208,33521664]
def z950 : List Nat := [6,31744,1082401,2164802,4329604,4329631,8659944,33521664]
def z951 : List Nat := [6,31744,1082401,2164802,4329604,8659231,8659944,33521664]
def z952 : List Nat := [6,31744,1082401,2164802,4329604,8659231,17318896,33521664]
def z953 : List Nat := [6,31744,1082401,2164802,4329631,4330468,8659208,33521664]
def z954 : List Nat := [6,31744,1082401,2164802,4329631,8659208,8659944,33521664]
def z955 : List Nat := [6,31744,1082401,2164802,4329631,8659208,17318896,33521664]
def z956 : List Nat := [6,31744,1082401,2164802,4329631,8659944,17318416,33521664]
def z957 : List Nat := [6,31744,1082401,2164802,4329631,8659944,33521664]
def z958 : List Nat := [6,31744,1082401,2164802,4329631,16235535]
def z959 : List Nat := [6,31744,1082401,2164802,4329631,17318896]
def z960 : List Nat := [6,31744,1082401,2164802,4329631,17318911]
def z961 : List Nat := [6,31744,1082401,2164802,4329631,17334256]
def z962 : List Nat := [6,31744,1082401,2164802,4329631,18401265]
def z963 : List Nat := [6,31744,1082401,2164802,4329631,21648372]
def z964 : List Nat := [6,31744,1082401,2164802,4329631,21648383]
def z965 : List Nat := [6,31744,1082401,2164802,4330495,8659231]
def z966 : List Nat := [6,31744,1082401,2164802,4330495,12988831]
def z967 : List Nat := [6,31744,1082401,2164802,4330495,17318431]
def z968 : List Nat := [6,31744,1082401,2164802,4330495,21648031]
def z969 : List Nat := [6,31744,1082401,2164802,5412837,17318431]
def z970 : List Nat := [6,31744,1082401,2164802,8659231,17318911]
def z971 : List Nat := [6,31744,1082401,2164802,17318431,21648372]
def z972 : List Nat := [6,31744,1082401,2164802,17318431,21648383]
def z973 : List Nat := [6,31744,1082401,2164802,17318431,29223963]
def z974 : List Nat := [6,31744,1082401,2164802,17318911,21648031]
def z975 : List Nat := [6,31744,1082401,2164802,17318911,25977631]
def z976 : List Nat := [6,31744,1082401,2164831,4329631,17318896]
def z977 : List Nat := [6,31744,1082401,2164831,4330468,8659231]
def z978 : List Nat := [6,31744,1082401,2164831,4330468,8659944]
def z979 : List Nat := [6,31744,1082401,2164831,4330468,10824010]
def z980 : List Nat := [6,31744,1082401,2164831,4330468,12988812]
def z981 : List Nat := [6,31744,1082401,2164831,4330468,17318431]
def z982 : List Nat := [6,31744,1082401,2164831,4330468,17318896]
def z983 : List Nat := [6,31744,1082401,2164831,4330468,19483218]
def z984 : List Nat := [6,31744,1082401,2164831,4330468,21648020]
def z985 : List Nat := [6,31744,1082401,2164831,6494406,17318896]
def z986 : List Nat := [6,31744,1082401,2164831,8659231,17318896]
def z987 : List Nat := [6,31744,1082401,2164831,8659944,17318896]
def z988 : List Nat := [6,31744,1082401,2164831,10824010,17318896]
def z989 : List Nat := [6,31744,1082401,2164831,17318896,21648020]
def z990 : List Nat := [6,31744,1082401,2164831,17318896,25977624]
def z991 : List Nat := [6,31744,1082401,3247203,4329631,17318896]
def z992 : List Nat := [6,31744,1082401,3247203,4330468,17318431]
def z993 : List Nat := [6,31744,1082401,4329604,8659944,33523778]
def z994 : List Nat := [6,31744,1082401,4329604,17318911,25977631]
def z995 : List Nat := [6,31744,1082401,4329631,6494406,17318896]
def z996 : List Nat := [6,31744,1082401,4329631,6494431,17318896]
def z997 : List Nat := [6,31744,1082401,4329631,8659208,33538576]
def z998 : List Nat := [6,31744,1082401,4329631,17318896,25977624]
def z999 : List Nat := [6,31744,1082401,4329631,17318896,31389629]
def z1000 : List Nat := [6,31744,1082401,4330468,8659208,21648031]
def z1001 : List Nat := [6,31744,1082401,4330468,12988812,17318431]
def z1002 : List Nat := [6,31744,1082401,4330468,17318431,19483218]
def z1003 : List Nat := [6,31744,1082401,4330468,17318431,19483231]
def z1004 : List Nat := [6,31744,1082401,4330468,17318431,31389629]
def z1005 : List Nat := [6,31744,1082401,4330495,8659208,21648031]
def z1006 : List Nat := [6,31744,1082401,4330495,12988831,17318416]
def z1007 : List Nat := [6,31744,1082401,8659208,17318431,33525892]
def z1008 : List Nat := [6,31744,1082401,8659208,17318431,33553567]
def z1009 : List Nat := [6,31744,1082401,8659208,17318896,21648031]
def z1010 : List Nat := [6,31744,1082401,8659208,17318911,21648031]
def z1011 : List Nat := [6,31744,1082401,8659944,17318416,33523778]
def z1012 : List Nat := [6,31744,1083361,2164831,4329604,8659208]
def z1013 : List Nat := [6,31744,1083361,2164831,4329604,8659208,17318416,33521664]
def z1014 : List Nat := [6,31744,1083361,2164831,4329604,8659208,33521664]
def z1015 : List Nat := [6,31744,1083361,2164831,4329604,8659231]
def z1016 : List Nat := [6,31744,1083361,2164831,4329604,8682760]
def z1017 : List Nat := [6,31744,1083361,2164831,4329604,9741609]
def z1018 : List Nat := [6,31744,1083361,2164831,4329604,9742313]
def z1019 : List Nat := [6,31744,1083361,2164831,4329604,12988812]
def z1020 : List Nat := [6,31744,1083361,2164831,4329604,16236015]
def z1021 : List Nat := [6,31744,1083361,2164831,4329604,17318416]
def z1022 : List Nat := [6,31744,1083361,2164831,4329604,17318431]
def z1023 : List Nat := [6,31744,1083361,2164831,4329604,17333776]
def z1024 : List Nat := [6,31744,1083361,2164831,4329604,18400817]
def z1025 : List Nat := [6,31744,1083361,2164831,4329604,18401265]
def z1026 : List Nat := [6,31744,1083361,2164831,4329604,21648020]
def z1027 : List Nat := [6,31744,1083361,2164831,4329604,24895223]
def z1028 : List Nat := [6,31744,1083361,2164831,4329631,8659208]
def z1029 : List Nat := [6,31744,1083361,2164831,4329631,17318416]
def z1030 : List Nat := [6,31744,1083361,2164831,5214340,8659208]
def z1031 : List Nat := [6,31744,1083361,2164831,5412005,8659208]
def z1032 : List Nat := [6,31744,1083361,2164831,5412005,17318416]
def z1033 : List Nat := [6,31744,1083361,2164831,5412837,8659208]
def z1034 : List Nat := [6,31744,1083361,2164831,5412837,17318416]
def z1035 : List Nat := [6,31744,1083361,2164831,8659208,12988812]
def z1036 : List Nat := [6,31744,1083361,2164831,8659208,16236015]
def z1037 : List Nat := [6,31744,1083361,2164831,8659208,17318416]
def z1038 : List Nat := [6,31744,1083361,2164831,8659208,17318431]
def z1039 : List Nat := [6,31744,1083361,2164831,8659208,17809936]
def z1040 : List Nat := [6,31744,1083361,2164831,8659208,18400817]
def z1041 : List Nat := [6,31744,1083361,2164831,8659208,18401265]
def z1042 : List Nat := [6,31744,1083361,2164831,8659208,25977624]
def z1043 : List Nat := [6,31744,1083361,2164831,8659208,29224827]
def z1044 : List Nat := [6,31744,1083361,2164831,8659231,17318416]
def z1045 : List Nat := [6,31744,1083361,2164831,9741609,17318416]
def z1046 : List Nat := [6,31744,1083361,2164831,9742313,17318416]
def z1047 : List Nat := [6,31744,1083361,2164831,17318416,21648020]
def z1048 : List Nat := [6,31744,1083361,2164831,17318416,24895223]
def z1049 : List Nat := [6,31744,1083361,2164831,17318416,25977624]
def z1050 : List Nat := [6,31744,1083361,2164831,17318416,29224827]
def z1051 : List Nat := [6,31744,1083361,2194527,8659208,17318416]
def z1052 : List Nat := [6,31744,1083361,4329604,6494431,8659208]
def z1053 : List Nat := [6,31744,1083361,4329604,6494431,17318416]
def z1054 : List Nat := [6,31744,1083361,4329604,8659208,31389600]
def z1055 : List Nat := [6,31744,1083361,4329604,9741609,17318431]
def z1056 : List Nat := [6,31744,1083361,4329604,17318416,19483231]
def z1057 : List Nat := [6,31744,1083361,4329604,17318416,31389600]
def z1058 : List Nat := [6,31744,1083361,4329604,17318431,19483218]
def z1059 : List Nat := [6,31744,1083361,4329631,6494406,8659208]
def z1060 : List Nat := [6,31744,1083361,4329631,6494406,17318416]
def z1061 : List Nat := [6,31744,1083361,4329631,8659208,18400817]
def z1062 : List Nat := [6,31744,1083361,4329631,9741609,17318416]
def z1063 : List Nat := [6,31744,1083361,5412005,8659208,17318431]
def z1064 : List Nat := [6,31744,1083361,8659208,17318416,19483231]
def z1065 : List Nat := [6,31744,1083361,8659208,17318416,31389600]
def z1066 : List Nat := [6,31744,1083361,8659208,17318431,19483218]
def z1067 : List Nat := [6,31744,4329604,8659231,17318416,33522721]
def z1068 : List Nat := [6,31744,4329631,6494406,8659208,17318896]
def z1069 : List Nat := [6,31744,4329631,8659208,17318896,18400817]
def z1070 : List Nat := [6,31745,1015808,1082401,2164802,4329604,8659944,32505856]
def z1071 : List Nat := [6,31745,1015808,1082401,2164802,4330468,8659208,32505856]
def z1072 : List Nat := [6,31745,1015808,1083361,2164802,4329604,8659208,32505856]
def z1073 : List Nat := [6,31775,32736,1015808,1082401,2164802,8659208,32641156]
def z1074 : List Nat := [6,31775,32736,1015808,1082401,4329604,8659208,32573506]
def z1075 : List Nat := [6,31775,32736,1082401,2164802,4329604,8659208,33521664]
def z1076 : List Nat := [6,31775,1015808,1082401,2164802,4329604,8683496,32505856]
def z1077 : List Nat := [6,31775,1015808,1082401,2164802,4330468,8682760,32505856]
def z1078 : List Nat := [6,31775,1015808,1083361,2164802,4329604,8682760,32505856]
def z1079 : List Nat := [6,31775,1082401,2164802,4329604,17318911]
def z1080 : List Nat := [6,31775,1082401,2164802,4329604,17334256]
def z1081 : List Nat := [6,31775,1082401,2164802,4330468,8659231]
def z1082 : List Nat := [6,31775,1082401,2164802,4330468,8682760]
def z1083 : List Nat := [6,31775,1082401,2164802,4330468,17318431]
def z1084 : List Nat := [6,31775,1082401,2164802,4330468,17333776]
def z1085 : List Nat := [6,31775,1082401,2164802,8659208,17318911]
def z1086 : List Nat := [6,31775,1082401,2164802,8659231,17318896]
def z1087 : List Nat := [6,31775,1083361,2164802,4329604,8659231]
def z1088 : List Nat := [6,31775,1083361,2164802,4329604,8682760]
def z1089 : List Nat := [6,31775,1083361,2164802,4329604,17318431]
def z1090 : List Nat := [6,31775,1083361,2164802,4329604,17333776]
def z1091 : List Nat := [6,31775,1083361,2164802,8659208,17318431]
def z1092 : List Nat := [6,31775,1083361,2164802,8659231,17318416]
def z1093 : List Nat := [6,31775,1113121,2164802,8659208,17318896]
def z1094 : List Nat := [6,31775,1114081,2164802,8659208,17318416]
def z1095 : List Nat := [6,1015808,1082401,2164802,4329604,8682783,8683496,32505856]
def z1096 : List Nat := [6,1015808,1082401,2164802,4329631,4330468,8682760,32505856]
def z1097 : List Nat := [6,1082401,2164802,4329604,17318911,17333791]
def z1098 : List Nat := [6,1082401,2164802,4329604,17333791,17334256]
def z1099 : List Nat := [6,1082401,2164802,4329631,4330468,17333776]
def z1100 : List Nat := [6,1082401,2164802,4329631,17318896,17333776]
def z1101 : List Nat := [6,1082401,2164802,4329631,17318896,17334256]
def z1102 : List Nat := [6,1082401,2164802,4329631,17318896,33522687]
def z1103 : List Nat := [6,1082401,2164802,8659208,17318911,17333791]
def z1104 : List Nat := [6,1082401,2164802,8659231,17318896,33521664]
def z1105 : List Nat := [6,1082401,2164831,4329604,17318896,17333776]
def z1106 : List Nat := [6,1082401,2164831,8659208,17318896,17333776]
def z1107 : List Nat := [6,1082401,2194498,8659208,17318431,33521664]
def z1108 : List Nat := [6,1082401,2194498,8659231,17318416,33521664]
def z1109 : List Nat := [6,1082401,4329604,8659208,17318911,17333791]
def z1110 : List Nat := [6,1082401,4329631,8659208,17318896,17333776]
def z1111 : List Nat := [6,1083361,2164831,4329604,8659208,33522687]
def z1112 : List Nat := [6,1083361,2164831,4329604,17318416,17333776]
def z1113 : List Nat := [6,1083361,2164831,4329604,17318416,33522687]
def z1114 : List Nat := [6,1083361,2164831,8659208,17318416,17333776]
def z1115 : List Nat := [6,1083361,2164831,8659208,17318416,33522687]
def z1116 : List Nat := [7,1,31,31744,2164802,8659208,17318896]
def z1117 : List Nat := [7,1,992,31744,1015808,1082401,2164802,8659208,32641156]
def z1118 : List Nat := [7,1,992,31744,1015808,1082401,4329604,8659208,32573506]
def z1119 : List Nat := [7,1,992,31744,1015808,2164802,4329604,8659208,32539681]
def z1120 : List Nat := [7,1,992,31744,1015808,2164802,5412005,8659208,32505856]
def z1121 : List Nat := [7,1,992,31744,1082401,2164802,4329604,8659208,33521664]
def z1122 : List Nat := [7,1,992,31744,2164802,8659208,17318431]
def z1123 : List Nat := [7,1,992,31744,2164831,8659208,17318416]
def z1124 : List Nat := [7,1,992,1015808,1082401,2164802,4329604,8682760,32505856]
def z1125 : List Nat := [7,1,31744,1015808,1082401,2164802,4329604,8659944,32505856]
def z1126 : List Nat := [7,1,31744,1015808,1082401,2164802,4330468,8659208,32505856]
def z1127 : List Nat := [7,1,31744,1015808,1083361,2164802,4329604,8659208,32505856]
def z1128 : List Nat := [7,4,31,31744,2164802,8659208,17318896]
def z1129 : List Nat := [7,9,992,31744,2164802,8659208,17318416]
def z1130 : List Nat := [7,27,992,31744,2164802,8659208,17318416]
def z1131 : List Nat := [7,31,992,4096,31744,1015808,1082401,8659208,32573506]
def z1132 : List Nat := [7,31,992,4096,31744,1082401,2164802,8659208,33521664]
def z1133 : List Nat := [7,31,992,4096,1015808,1082401,2164802,8682760,32505856]
def z1134 : List Nat := [7,31,992,15360,1082401,2164802,8659208]
def z1135 : List Nat := [7,31,992,31744,262144,1082401,2164802,4329604,8388608]
def z1136 : List Nat := [7,31,992,31744,262144,1082401,2164802,8659208,32641156]
def z1137 : List Nat := [7,31,992,31744,262144,1082401,4329604,8659208,32573506]
def z1138 : List Nat := [7,31,992,31744,1015808,1082401,2164802,4329604,8650752]
def z1139 : List Nat := [7,31,992,31744,1015808,1082401,2164802,8659208,12718212]
def z1140 : List Nat := [7,31,992,31744,1015808,1082401,2164802,8659208,32509952]
def z1141 : List Nat := [7,31,992,31744,1015808,1082401,2164802,8659208,32641156]
def z1142 : List Nat := [7,31,992,31744,1015808,1082401,2164802,8659208,32674981]
def z1143 : List Nat := [7,31,992,31744,1015808,1082401,2164802,8659208,33525892]
def z1144 : List Nat := [7,31,992,31744,1015808,1082401,2164802,8682760,32641156]
def z1145 : List Nat := [7,31,992,31744,1015808,1082401,2164831,8659208,32641156]
def z1146 : List Nat := [7,31,992,31744,1015808,1082401,2168898,8659208,32505856]
def z1147 : List Nat := [7,31,992,31744,1015808,1082401,3115074,8659208,32641156]
def z1148 : List Nat := [7,31,992,31744,1015808,1082401,4329604,8659208,10553410]
def z1149 : List Nat := [7,31,992,31744,1015808,1082401,4329604,8659208,32573506]
def z1150 : List Nat := [7,31,992,31744,1015808,1082401,4329604,8659208,33523778]
def z1151 : List Nat := [7,31,992,31744,1015808,1082401,4329604,8659944,32573506]
def z1152 : List Nat := [7,31,992,31744,1015808,1082401,4329604,8682760,32573506]
def z1153 : List Nat := [7,31,992,31744,1015808,1082401,4329631,8659208,32573506]
def z1154 : List Nat := [7,31,992,31744,1015808,1082401,4330468,8659208,32573506]
def z1155 : List Nat := [7,31,992,31744,1015808,1082401,5214340,8659208,32573506]
def z1156 : List Nat := [7,31,992,31744,1015808,1082401,5412005,8659208,32573506]
def z1157 : List Nat := [7,31,992,31744,1015808,1082401,6494406,8659208,32573506]
def z1158 : List Nat := [7,31,992,31744,1015808,1082401,8659208,32573506,32641156]
def z1159 : List Nat := [7,31,992,31744,1015808,1082401,8659208,32573506,32708806]
def z1160 : List Nat := [7,31,992,31744,1015808,1083361,4329604,8659208,32573506]
def z1161 : List Nat := [7,31,992,31744,1015808,2065441,4329604,8659208,32573506]
def z1162 : List Nat := [7,31,992,31744,1015808,4329604,8659208,32539681,32573506]
def z1163 : List Nat := [7,31,992,31744,1082401,2065441,2164802,8659208,32641156]
def z1164 : List Nat := [7,31,992,31744,1082401,2065441,4329604,8659208,32573506]
def z1165 : List Nat := [7,31,992,31744,1082401,2164802,4329604,8650752]
def z1166 : List Nat := [7,31,992,31744,1082401,2164802,4329604,8650752,8659208]
def z1167 : List Nat := [7,31,992,31744,1082401,2164802,4329604,8650752,17318416]
def z1168 : List Nat := [7,31,992,31744,1082401,2164802,4329604,8650752,33521664]
def z1169 : List Nat := [7,31,992,31744,1082401,2164802,4329604,8659208,9404416]
def z1170 : List Nat := [7,31,992,31744,1082401,2164802,4329604,8659208,33521664]
def z1171 : List Nat := [7,31,992,31744,1082401,2164802,4329604,8659208,33522721]
def z1172 : List Nat := [7,31,992,31744,1082401,2164802,4329604,8659208,33525892]
def z1173 : List Nat := [7,31,992,31744,1082401,2164802,4329604,8659208,33538576]
def z1174 : List Nat := [7,31,992,31744,1082401,2164802,4329604,8659231,33521664]
def z1175 : List Nat := [7,31,992,31744,1082401,2164802,4329604,8682760,33521664]
def z1176 : List Nat := [7,31,992,31744,1082401,2164802,4329631,8659208,33521664]
def z1177 : List Nat := [7,31,992,31744,1082401,2164802,5214340,8659208,32641156]
def z1178 : List Nat := [7,31,992,31744,1082401,2164802,5214340,8659208,33047056]
def z1179 : List Nat := [7,31,992,31744,1082401,2164802,5214340,8659208,33521664]
def z1180 : List Nat := [7,31,992,31744,1082401,2164802,5214340,8659208,33525892]
def z1181 : List Nat := [7,31,992,31744,1082401,2164802,5412005,8659208,33521664]
def z1182 : List Nat := [7,31,992,31744,1082401,2164802,8659208,17318416,33525892]
def z1183 : List Nat := [7,31,992,31744,1082401,2164802,8659208,33521664,33525892]
def z1184 : List Nat := [7,31,992,31744,1082401,2164802,8659208,33525892]
def z1185 : List Nat := [7,31,992,31744,1082401,2164802,8675592]
def z1186 : List Nat := [7,31,992,31744,1082401,2164831,4329604,8659208,33521664]
def z1187 : List Nat := [7,31,992,31744,1082401,2168898,8659208]
def z1188 : List Nat := [7,31,992,31744,1082401,3115074,4329604,8659208,32573506]
def z1189 : List Nat := [7,31,992,31744,1082401,3115074,4329604,8659208,32641156]
def z1190 : List Nat := [7,31,992,31744,1082401,3115074,4329604,8659208,33047056]
def z1191 : List Nat := [7,31,992,31744,1082401,3115074,4329604,8659208,33521664]
def z1192 : List Nat := [7,31,992,31744,1082401,3115074,4329604,8659208,33523778]
def z1193 : List Nat := [7,31,992,31744,1082401,3115074,8659208,17318416,32641156]
def z1194 : List Nat := [7,31,992,31744,1082401,3115074,8659208,32641156]
def z1195 : List Nat := [7,31,992,31744,1082401,4329604,8659208,17318416,33523778]
def z1196 : List Nat := [7,31,992,31744,1082401,4329604,8659208,33521664,33523778]
def z1197 : List Nat := [7,31,992,31744,1082401,4329604,8659208,33523778]
def z1198 : List Nat := [7,31,992,31744,1082401,6494406,10824010]
def z1199 : List Nat := [7,31,992,31744,1082401,6494406,12988812]
def z1200 : List Nat := [7,31,992,31744,1082401,6494406,19483218]
def z1201 : List Nat := [7,31,992,31744,1082401,6494406,21648020]
def z1202 : List Nat := [7,31,992,31744,1082401,8659208,17318544]
def z1203 : List Nat := [7,31,992,31744,1082401,8659336,17318416]
def z1204 : List Nat := [7,31,992,31744,1082401,10824010,12988812]
def z1205 : List Nat := [7,31,992,31744,1082401,10824010,19483218]
def z1206 : List Nat := [7,31,992,31744,1082401,10824010,25977624]
def z1207 : List Nat := [7,31,992,31744,1082401,12988812,21648020]
def z1208 : List Nat := [7,31,992,31744,1082401,12988812,25977624]
def z1209 : List Nat := [7,31,992,31744,1082401,19483218,21648020]
def z1210 : List Nat := [7,31,992,31744,1082401,19483218,25977624]
def z1211 : List Nat := [7,31,992,31744,1082401,21648020,25977624]
def z1212 : List Nat := [7,31,992,31744,1082529,8659208,17318416]
def z1213 : List Nat := [7,31,992,31744,2065441,4329604,8659208,17318416,32573506]
def z1214 : List Nat := [7,31,992,31744,2065441,4329604,8659208,32573506]
def z1215 : List Nat := [7,31,992,31744,3247203,4329604,9741609]
def z1216 : List Nat := [7,31,992,31744,3247203,4329604,18400817]
def z1217 : List Nat := [7,31,992,31744,3247203,5412005,8659208]
def z1218 : List Nat := [7,31,992,31744,3247203,5412005,17318416]
def z1219 : List Nat := [7,31,992,31744,3247203,8659208,18400817]
def z1220 : List Nat := [7,31,992,31744,3247203,9741609,17318416]
def z1221 : List Nat := [7,31,992,31744,4329604,9741609,10824010]
def z1222 : List Nat := [7,31,992,31744,4329604,9741609,18400817]
def z1223 : List Nat := [7,31,992,31744,4329604,9741609,25977624]
def z1224 : List Nat := [7,31,992,31744,4329604,18400817,19483218]
def z1225 : List Nat := [7,31,992,31744,4329604,18400817,25977624]
def z1226 : List Nat := [7,31,992,31744,5412005,6494406,8659208]
def z1227 : List Nat := [7,31,992,31744,5412005,6494406,17318416]
def z1228 : List Nat := [7,31,992,31744,5412005,8659208,18400817]
def z1229 : List Nat := [7,31,992,31744,5412005,8659208,21648020]
def z1230 : List Nat := [7,31,992,31744,5412005,9741609,17318416]
def z1231 : List Nat := [7,31,992,31744,5412005,12988812,17318416]
def z1232 : List Nat := [7,31,992,31744,8659208,18400817,19483218]
def z1233 : List Nat := [7,31,992,31744,8659208,18400817,21648020]
def z1234 : List Nat := [7,31,992,31744,9741609,10824010,17318416]
def z1235 : List Nat := [7,31,992,31744,9741609,12988812,17318416]
def z1236 : List Nat := [7,31,992,31745,2164802,8659208,17318416]
def z1237 : List Nat := [7,31,992,31748,2164802,8659208,17318416]
def z1238 : List Nat := [7,31,992,262144,1082401,2164802,4329604,8682760,32505856]
def z1239 : List Nat := [7,31,992,1015808,1082401,2164802,4329604,8682760,32505856]
def z1240 : List Nat := [7,31,992,1015808,1082401,2164802,4329604,8682760,32539681]
def z1241 : List Nat := [7,31,992,1015808,1082401,2164802,4329604,8682760,32641156]
def z1242 : List Nat := [7,31,992,1015808,1082401,2164802,4329604,8682760,33521664]
def z1243 : List Nat := [7,31,992,1015808,1082401,2164802,5214340,8682760,32505856]
def z1244 : List Nat := [7,31,992,1015808,1082401,2164802,5412005,8682760,32505856]
def z1245 : List Nat := [7,31,992,1015808,1082401,2164802,8659208,8682760,32641156]
def z1246 : List Nat := [7,31,992,1015808,1082401,2164802,8682760,17318416,32641156]
def z1247 : List Nat := [7,31,992,1015808,1082401,2164802,8682760,32641156]
def z1248 : List Nat := [7,31,992,1015808,1082401,3115074,4329604,8682760,32505856]
def z1249 : List Nat := [7,31,992,1015808,1082401,4329604,8659208,8682760,32573506]
def z1250 : List Nat := [7,31,992,1015808,1082401,4329604,8682760,17318416,32573506]
def z1251 : List Nat := [7,31,992,1015808,1082401,4329604,8682760,32573506]
def z1252 : List Nat := [7,31,992,1082401,2164802,4329604,8650752,33521664]
def z1253 : List Nat := [7,31,992,1082401,2164802,4329604,8659208,8682760,33521664]
def z1254 : List Nat := [7,31,992,1082401,2164802,4329604,8659208,17333776,33521664]
def z1255 : List Nat := [7,31,992,1082401,2164802,4329604,8682760,17318416,33521664]
def z1256 : List Nat := [7,31,992,1082401,2164802,4329604,8682760,33521664]
def z1257 : List Nat := [7,31,992,1082401,2164802,4329604,16220655]
def z1258 : List Nat := [7,31,992,1082401,2164802,4329604,17333776]
def z1259 : List Nat := [7,31,992,1082401,2164802,4329604,17333791]
def z1260 : List Nat := [7,31,992,1082401,2164802,4329631,17333776]
def z1261 : List Nat := [7,31,992,1082401,2164802,5412005,17333776]
def z1262 : List Nat := [7,31,992,1082401,2164802,8659208,33521664,33525892]
def z1263 : List Nat := [7,31,992,1082401,2164802,8659208,33538576]
def z1264 : List Nat := [7,31,992,1082401,2164802,8659208,33539071]
def z1265 : List Nat := [7,31,992,1082401,2164802,17333776,25977624]
def z1266 : List Nat := [7,31,992,1082401,2164802,17333776,29224827]
def z1267 : List Nat := [7,31,992,1082401,2164831,4329604,17333776]
def z1268 : List Nat := [7,31,992,1082401,3247203,4329604,17333776]
def z1269 : List Nat := [7,31,992,1082401,4329604,6494406,17333776]
def z1270 : List Nat := [7,31,992,1082401,4329604,8659208,33521664,33523778]
def z1271 : List Nat := [7,31,992,1082401,4329604,8659208,33538576]
def z1272 : List Nat := [7,31,992,1082401,4329604,17333776,25977624]
def z1273 : List Nat := [7,31,992,1082401,4329604,17333776,31389629]
def z1274 : List Nat := [7,31,992,1113121,2194498,8659208,17318416]
def z1275 : List Nat := [7,31,992,1113121,4357252,8659208,17318416]
def z1276 : List Nat := [7,31,993,31744,2164802,8659208,17318416]
def z1277 : List Nat := [7,31,996,31744,2164802,8659208,17318416]
def z1278 : List Nat := [7,31,1023,1082401,2164802,4329604,17333776]
def z1279 : List Nat := [7,31,2112,31744,1015808,1082401,4329604,8659208,32505856]
def z1280 : List Nat := [7,31,4096,31744,1015808,1082401,2164802,8659944,32505856]
def z1281 : List Nat := [7,31,4096,31744,1015808,1083361,2164802,8659208,32505856]
def z1282 : List Nat := [7,31,4096,31744,1083361,2164802,8659208]
def z1283 : List Nat := [7,31,5088,31744,1015808,1082401,2164802,8659208,32505856]
def z1284 : List Nat := [7,31,5088,31744,1082401,2164802,8659208]
def z1285 : List Nat := [7,31,16384,31744,1083361,2164802,8659208]
def z1286 : List Nat := [7,31,17376,31744,1082401,2164802,8659208]
def z1287 : List Nat := [7,31,31744,32736,1015808,1082401,2164802,8659208,32641156]
def z1288 : List Nat := [7,31,31744,32736,1015808,1082401,4329604,8659208,32573506]
def z1289 : List Nat := [7,31,31744,32736,1015808,2164802,4329604,8659208,32539681]
def z1290 : List Nat := [7,31,31744,32736,1082401,2164802,4329604,8659208,33521664]
def z1291 : List Nat := [7,31,31744,262144,1082401,2164802,4329604,8659944,32505856]
def z1292 : List Nat := [7,31,31744,262144,1082401,2164802,4330468,8659208,32505856]
def z1293 : List Nat := [7,31,31744,262144,1083361,2164802,4329604,8659208,32505856]
def z1294 : List Nat := [7,31,31744,1015808,1082401,1083361,2164802,8659208,32641156]
def z1295 : List Nat := [7,31,31744,1015808,1082401,2164802,4329604,8659272,32505856]
def z1296 : List Nat := [7,31,31744,1015808,1082401,2164802,4329604,8659944,32505856]
def z1297 : List Nat := [7,31,31744,1015808,1082401,2164802,4329604,8659944,32573506]
def z1298 : List Nat := [7,31,31744,1015808,1082401,2164802,4329604,8659944,33521664]
def z1299 : List Nat := [7,31,31744,1015808,1082401,2164802,4329604,8683496,32505856]
def z1300 : List Nat := [7,31,31744,1015808,1082401,2164802,4329631,8659944,32505856]
def z1301 : List Nat := [7,31,31744,1015808,1082401,2164802,4329668,8659208,32505856]
def z1302 : List Nat := [7,31,31744,1015808,1082401,2164802,4330468,8659208,32505856]
def z1303 : List Nat := [7,31,31744,1015808,1082401,2164802,4330468,8659208,32539681]
def z1304 : List Nat := [7,31,31744,1015808,1082401,2164802,4330468,8659208,32573506]
def z1305 : List Nat := [7,31,31744,1015808,1082401,2164802,4330468,8659208,32641156]
def z1306 : List Nat := [7,31,31744,1015808,1082401,2164802,4330468,8659208,33047056]
def z1307 : List Nat := [7,31,31744,1015808,1082401,2164802,4330468,8659208,33521664]
def z1308 : List Nat := [7,31,31744,1015808,1082401,2164802,4330468,8659231,32505856]
def z1309 : List Nat := [7,31,31744,1015808,1082401,2164802,4330468,8659944,32505856]
def z1310 : List Nat := [7,31,31744,1015808,1082401,2164802,4330468,8682760,32505856]
def z1311 : List Nat := [7,31,31744,1015808,1082401,2164802,5214340,8659944,32505856]
def z1312 : List Nat := [7,31,31744,1015808,1082401,2164802,5412005,8659944,32505856]
def z1313 : List Nat := [7,31,31744,1015808,1082401,2164802,5412837,8659208,32505856]
def z1314 : List Nat := [7,31,31744,1015808,1082401,2164802,6494406,8659944,32505856]
def z1315 : List Nat := [7,31,31744,1015808,1082401,2164802,8659208,8659944,32641156]
def z1316 : List Nat := [7,31,31744,1015808,1082401,2164802,8659208,17318896,32641156]
def z1317 : List Nat := [7,31,31744,1015808,1082401,3115074,4329604,8659944,32505856]
def z1318 : List Nat := [7,31,31744,1015808,1082401,4329604,8659208,8659944,32573506]
def z1319 : List Nat := [7,31,31744,1015808,1082401,4329604,8659944,17318416,32573506]
def z1320 : List Nat := [7,31,31744,1015808,1082401,4329604,8659944,32573506]
def z1321 : List Nat := [7,31,31744,1015808,1082465,2164802,4329604,8659208,32505856]
def z1322 : List Nat := [7,31,31744,1015808,1083361,2164802,4329604,8659208,32505856]
def z1323 : List Nat := [7,31,31744,1015808,1083361,2164802,4329604,8659208,32539681]
def z1324 : List Nat := [7,31,31744,1015808,1083361,2164802,4329604,8659208,32573506]
def z1325 : List Nat := [7,31,31744,1015808,1083361,2164802,4329604,8659208,32641156]
def z1326 : List Nat := [7,31,31744,1015808,1083361,2164802,4329604,8659208,33047056]
def z1327 : List Nat := [7,31,31744,1015808,1083361,2164802,4329604,8659208,33521664]
def z1328 : List Nat := [7,31,31744,1015808,1083361,2164802,4329604,8659231,32505856]
def z1329 : List Nat := [7,31,31744,1015808,1083361,2164802,4329604,8659944,32505856]
def z1330 : List Nat := [7,31,31744,1015808,1083361,2164802,4329604,8682760,32505856]
def z1331 : List Nat := [7,31,31744,1015808,1083361,2164802,4329631,8659208,32505856]
def z1332 : List Nat := [7,31,31744,1015808,1083361,2164802,4330468,8659208,32505856]
def z1333 : List Nat := [7,31,31744,1015808,1083361,2164802,5214340,8659208,32505856]
def z1334 : List Nat := [7,31,31744,1015808,1083361,2164802,5412005,8659208,32505856]
def z1335 : List Nat := [7,31,31744,1015808,1083361,2164802,5412837,8659208,32505856]
def z1336 : List Nat := [7,31,31744,1015808,1083361,2164802,6494406,8659208,32505856]
def z1337 : List Nat := [7,31,31744,1015808,1083361,2164802,8659208,17318416,32641156]
def z1338 : List Nat := [7,31,31744,1015808,1083361,2164802,8659208,32641156]
def z1339 : List Nat := [7,31,31744,1015808,1083361,2164831,4329604,8659208,32505856]
def z1340 : List Nat := [7,31,31744,1015808,2065441,2164802,4329604,8659944,32505856]
def z1341 : List Nat := [7,31,31744,1015808,2065441,2164802,4330468,8659208,32505856]
def z1342 : List Nat := [7,31,31744,1015808,2164802,4329604,4330468,8659208,32539681]
def z1343 : List Nat := [7,31,31744,1015808,2164802,4329604,8659208,8659944,32539681]
def z1344 : List Nat := [7,31,31744,1015808,2164802,4329604,8659208,17318896,32539681]
def z1345 : List Nat := [7,31,31744,1015808,2164802,4330468,8659208,17318416,32539681]
def z1346 : List Nat := [7,31,31744,1015808,2164802,4330468,8659208,32539681]
def z1347 : List Nat := [7,31,31744,1082401,1083361,2164802,4329604,8659208,33521664]
def z1348 : List Nat := [7,31,31744,1082401,2164802,4329604,4330468,8659208,33521664]
def z1349 : List Nat := [7,31,31744,1082401,2164802,4329604,8659208,8659944,33521664]
def z1350 : List Nat := [7,31,31744,1082401,2164802,4329604,8659208,17318896,33521664]
def z1351 : List Nat := [7,31,31744,1082401,2164802,4329604,8659944,17318416,33521664]
def z1352 : List Nat := [7,31,31744,1082401,2164802,4329604,8659944,33521664]
def z1353 : List Nat := [7,31,31744,1082401,2164802,4329604,16235535]
def z1354 : List Nat := [7,31,31744,1082401,2164802,4329604,17318896]
def z1355 : List Nat := [7,31,31744,1082401,2164802,4329604,17318911]
def z1356 : List Nat := [7,31,31744,1082401,2164802,4329604,17334256]
def z1357 : List Nat := [7,31,31744,1082401,2164802,4329604,18401265]
def z1358 : List Nat := [7,31,31744,1082401,2164802,4329604,21648372]
def z1359 : List Nat := [7,31,31744,1082401,2164802,4329631,17318896]
def z1360 : List Nat := [7,31,31744,1082401,2164802,4330468,8659208]
def z1361 : List Nat := [7,31,31744,1082401,2164802,4330468,8659208,17318416,33521664]
def z1362 : List Nat := [7,31,31744,1082401,2164802,4330468,8659208,33521664]
def z1363 : List Nat := [7,31,31744,1082401,2164802,4330468,8659231]
def z1364 : List Nat := [7,31,31744,1082401,2164802,4330468,8659944]
def z1365 : List Nat := [7,31,31744,1082401,2164802,4330468,8682760]
def z1366 : List Nat := [7,31,31744,1082401,2164802,4330468,9741609]
def z1367 : List Nat := [7,31,31744,1082401,2164802,4330468,10824010]
def z1368 : List Nat := [7,31,31744,1082401,2164802,4330468,12988812]
def z1369 : List Nat := [7,31,31744,1082401,2164802,4330468,12989420]
def z1370 : List Nat := [7,31,31744,1082401,2164802,4330468,16236015]
def z1371 : List Nat := [7,31,31744,1082401,2164802,4330468,17318416]
def z1372 : List Nat := [7,31,31744,1082401,2164802,4330468,17318431]
def z1373 : List Nat := [7,31,31744,1082401,2164802,4330468,17318896]
def z1374 : List Nat := [7,31,31744,1082401,2164802,4330468,17333776]
def z1375 : List Nat := [7,31,31744,1082401,2164802,4330468,18400817]
def z1376 : List Nat := [7,31,31744,1082401,2164802,4330468,19483218]
def z1377 : List Nat := [7,31,31744,1082401,2164802,4330468,21648020]
def z1378 : List Nat := [7,31,31744,1082401,2164802,4330468,21648372]
def z1379 : List Nat := [7,31,31744,1082401,2164802,4330468,24895223]
def z1380 : List Nat := [7,31,31744,1082401,2164802,4330495,8659208]
def z1381 : List Nat := [7,31,31744,1082401,2164802,4330495,17318416]
def z1382 : List Nat := [7,31,31744,1082401,2164802,5412005,17318896]
def z1383 : List Nat := [7,31,31744,1082401,2164802,5412837,8659208]
def z1384 : List Nat := [7,31,31744,1082401,2164802,5412837,17318416]
def z1385 : List Nat := [7,31,31744,1082401,2164802,6494406,17318896]
def z1386 : List Nat := [7,31,31744,1082401,2164802,8659208,16235535]
def z1387 : List Nat := [7,31,31744,1082401,2164802,8659208,17318896]
def z1388 : List Nat := [7,31,31744,1082401,2164802,8659208,17318911]
def z1389 : List Nat := [7,31,31744,1082401,2164802,8659208,18401265]
def z1390 : List Nat := [7,31,31744,1082401,2164802,8659208,29223963]
def z1391 : List Nat := [7,31,31744,1082401,2164802,8659208,33525892]
def z1392 : List Nat := [7,31,31744,1082401,2164802,8659208,33538576]
def z1393 : List Nat := [7,31,31744,1082401,2164802,8659231,17318896]
def z1394 : List Nat := [7,31,31744,1082401,2164802,8659944,17318896]
def z1395 : List Nat := [7,31,31744,1082401,2164802,9741609,17318896]
def z1396 : List Nat := [7,31,31744,1082401,2164802,10824010,17318896]
def z1397 : List Nat := [7,31,31744,1082401,2164802,17318416,21648372]
def z1398 : List Nat := [7,31,31744,1082401,2164802,17318416,29223963]
def z1399 : List Nat := [7,31,31744,1082401,2164802,17318896,21648020]
def z1400 : List Nat := [7,31,31744,1082401,2164802,17318896,21648372]
def z1401 : List Nat := [7,31,31744,1082401,2164802,17318896,24895223]
def z1402 : List Nat := [7,31,31744,1082401,2164802,17318896,25977624]
def z1403 : List Nat := [7,31,31744,1082401,2164802,17318896,25977848]
def z1404 : List Nat := [7,31,31744,1082401,2164802,17318896,29224827]
def z1405 : List Nat := [7,31,31744,1082401,2164831,4329604,17318896]
def z1406 : List Nat := [7,31,31744,1082401,2164831,4330468,8659208]
def z1407 : List Nat := [7,31,31744,1082401,2164831,4330468,17318416]
def z1408 : List Nat := [7,31,31744,1082401,2164831,8659208,17318896]
def z1409 : List Nat := [7,31,31744,1082401,2194498,8659208,17318896]
def z1410 : List Nat := [7,31,31744,1082401,3247203,4329604,17318896]
def z1411 : List Nat := [7,31,31744,1082401,3247203,4330468,8659208]
def z1412 : List Nat := [7,31,31744,1082401,3247203,4330468,17318416]
def z1413 : List Nat := [7,31,31744,1082401,3247203,8659208,17318896]
def z1414 : List Nat := [7,31,31744,1082401,4329604,6494406,17318896]
def z1415 : List Nat := [7,31,31744,1082401,4329604,8659208,33538576]
def z1416 : List Nat := [7,31,31744,1082401,4329604,17318896,25977624]
def z1417 : List Nat := [7,31,31744,1082401,4329604,17318896,31389629]
def z1418 : List Nat := [7,31,31744,1082401,4330468,8659208,10824010]
def z1419 : List Nat := [7,31,31744,1082401,4330468,8659208,21648020]
def z1420 : List Nat := [7,31,31744,1082401,4330468,8659208,31389629]
def z1421 : List Nat := [7,31,31744,1082401,4330468,12988812,17318416]
def z1422 : List Nat := [7,31,31744,1082401,4330468,17318416,19483218]
def z1423 : List Nat := [7,31,31744,1082401,4330468,17318416,31389629]
def z1424 : List Nat := [7,31,31744,1082401,5214340,8659208,33047056]
def z1425 : List Nat := [7,31,31744,1082401,8659208,10824010,17318896]
def z1426 : List Nat := [7,31,31744,1082401,8659208,17318416,33525892]
def z1427 : List Nat := [7,31,31744,1082401,8659208,17318416,33553567]
def z1428 : List Nat := [7,31,31744,1082401,8659208,17318896,21648020]
def z1429 : List Nat := [7,31,31744,1082401,8659208,17318896,31389629]
def z1430 : List Nat := [7,31,31744,1083361,2164802,4329604,8659208]
def z1431 : List Nat := [7,31,31744,1083361,2164802,4329604,8659208,17318416,33521664]
def z1432 : List Nat := [7,31,31744,1083361,2164802,4329604,8659208,33521664]
def z1433 : List Nat := [7,31,31744,1083361,2164802,4329604,8659231]
def z1434 : List Nat := [7,31,31744,1083361,2164802,4329604,8659944]
def z1435 : List Nat := [7,31,31744,1083361,2164802,4329604,8682760]
def z1436 : List Nat := [7,31,31744,1083361,2164802,4329604,9741609]
def z1437 : List Nat := [7,31,31744,1083361,2164802,4329604,9742313]
def z1438 : List Nat := [7,31,31744,1083361,2164802,4329604,10824010]
def z1439 : List Nat := [7,31,31744,1083361,2164802,4329604,12988812]
def z1440 : List Nat := [7,31,31744,1083361,2164802,4329604,16236015]
def z1441 : List Nat := [7,31,31744,1083361,2164802,4329604,17318416]
def z1442 : List Nat := [7,31,31744,1083361,2164802,4329604,17318431]
def z1443 : List Nat := [7,31,31744,1083361,2164802,4329604,17318896]
def z1444 : List Nat := [7,31,31744,1083361,2164802,4329604,17333776]
def z1445 : List Nat := [7,31,31744,1083361,2164802,4329604,18400817]
def z1446 : List Nat := [7,31,31744,1083361,2164802,4329604,18401265]
def z1447 : List Nat := [7,31,31744,1083361,2164802,4329604,19483218]
def z1448 : List Nat := [7,31,31744,1083361,2164802,4329604,21648020]
def z1449 : List Nat := [7,31,31744,1083361,2164802,4329604,24895223]
def z1450 : List Nat := [7,31,31744,1083361,2164802,4329631,8659208]
def z1451 : List Nat := [7,31,31744,1083361,2164802,4329631,17318416]
def z1452 : List Nat := [7,31,31744,1083361,2164802,4330468,8659208]
def z1453 : List Nat := [7,31,31744,1083361,2164802,4330468,17318416]
def z1454 : List Nat := [7,31,31744,1083361,2164802,5214340,8659208]
def z1455 : List Nat := [7,31,31744,1083361,2164802,5412005,8659208]
def z1456 : List Nat := [7,31,31744,1083361,2164802,5412005,17318416]
def z1457 : List Nat := [7,31,31744,1083361,2164802,5412837,8659208]
def z1458 : List Nat := [7,31,31744,1083361,2164802,5412837,17318416]
def z1459 : List Nat := [7,31,31744,1083361,2164802,6494406,8659208]
def z1460 : List Nat := [7,31,31744,1083361,2164802,6494406,17318416]
def z1461 : List Nat := [7,31,31744,1083361,2164802,8659208,12988812]
def z1462 : List Nat := [7,31,31744,1083361,2164802,8659208,16236015]
def z1463 : List Nat := [7,31,31744,1083361,2164802,8659208,17318416]
def z1464 : List Nat := [7,31,31744,1083361,2164802,8659208,17318431]
def z1465 : List Nat := [7,31,31744,1083361,2164802,8659208,17318896]
def z1466 : List Nat := [7,31,31744,1083361,2164802,8659208,17809936]
def z1467 : List Nat := [7,31,31744,1083361,2164802,8659208,18400817]
def z1468 : List Nat := [7,31,31744,1083361,2164802,8659208,18401265]
def z1469 : List Nat := [7,31,31744,1083361,2164802,8659208,19483218]
def z1470 : List Nat := [7,31,31744,1083361,2164802,8659208,25977624]
def z1471 : List Nat := [7,31,31744,1083361,2164802,8659208,29224827]
def z1472 : List Nat := [7,31,31744,1083361,2164802,8659231,17318416]
def z1473 : List Nat := [7,31,31744,1083361,2164802,8659944,17318416]
def z1474 : List Nat := [7,31,31744,1083361,2164802,9741609,17318416]
def z1475 : List Nat := [7,31,31744,1083361,2164802,9742313,17318416]
def z1476 : List Nat := [7,31,31744,1083361,2164802,10824010,17318416]
def z1477 : List Nat := [7,31,31744,1083361,2164802,17318416,21648020]
def z1478 : List Nat := [7,31,31744,1083361,2164802,17318416,24895223]
def z1479 : List Nat := [7,31,31744,1083361,2164802,17318416,25977624]
def z1480 : List Nat := [7,31,31744,1083361,2164802,17318416,29224827]
def z1481 : List Nat := [7,31,31744,1083361,2164831,4329604,8659208]
def z1482 : List Nat := [7,31,31744,1083361,2164831,4329604,17318416]
def z1483 : List Nat := [7,31,31744,1083361,2164831,8659208,17318416]
def z1484 : List Nat := [7,31,31744,1083361,2194498,8659208,17318416]
def z1485 : List Nat := [7,31,31744,1083361,4329604,6494406,8659208]
def z1486 : List Nat := [7,31,31744,1083361,4329604,6494406,17318416]
def z1487 : List Nat := [7,31,31744,1083361,4329604,8659208,10824010]
def z1488 : List Nat := [7,31,31744,1083361,4329604,8659208,18400817]
def z1489 : List Nat := [7,31,31744,1083361,4329604,8659208,31389629]
def z1490 : List Nat := [7,31,31744,1083361,4329604,9741609,17318416]
def z1491 : List Nat := [7,31,31744,1083361,4329604,17318416,19483218]
def z1492 : List Nat := [7,31,31744,1083361,4329604,17318416,31389629]
def z1493 : List Nat := [7,31,31744,1083361,5412005,8659208,17318416]
def z1494 : List Nat := [7,31,31744,1083361,8659208,10824010,17318416]
def z1495 : List Nat := [7,31,31744,1083361,8659208,17318416,19483218]
def z1496 : List Nat := [7,31,31744,1083361,8659208,17318416,31389629]
def z1497 : List Nat := [7,31,31744,1113121,2164802,8659208,17318896]
def z1498 : List Nat := [7,31,31744,1114081,2164802,8659208,17318416]
def z1499 : List Nat := [7,31,31744,2065441,2164802,4330468,8659208]
def z1500 : List Nat := [7,31,31744,2065441,2164802,8659208,17318896]
def z1501 : List Nat := [7,31,31744,2065441,2164802,8659208,32641156]
def z1502 : List Nat := [7,31,31744,2065441,2164802,8659208,33047056]
def z1503 : List Nat := [7,31,31744,2065441,4329604,8659208,33047056]
def z1504 : List Nat := [7,31,31744,2065441,8659208,17318416,32641156]
def z1505 : List Nat := [7,31,31744,2164802,3247203,4329604,17318896]
def z1506 : List Nat := [7,31,31744,2164802,3247203,4330468,8659208]
def z1507 : List Nat := [7,31,31744,2164802,3247203,4330468,17318416]
def z1508 : List Nat := [7,31,31744,2164802,3247203,8659208,17318896]
def z1509 : List Nat := [7,31,31744,2164802,4329604,5412005,17318896]
def z1510 : List Nat := [7,31,31744,2164802,4329604,5412837,8659208]
def z1511 : List Nat := [7,31,31744,2164802,4329604,5412837,17318416]
def z1512 : List Nat := [7,31,31744,2164802,4329604,8659208,16235535]
def z1513 : List Nat := [7,31,31744,2164802,4329604,8659208,17318896]
def z1514 : List Nat := [7,31,31744,2164802,4329604,8659208,21648372]
def z1515 : List Nat := [7,31,31744,2164802,4329604,8659208,32471070]
def z1516 : List Nat := [7,31,31744,2164802,4329604,8659208,33522721]
def z1517 : List Nat := [7,31,31744,2164802,4329604,8659208,33538576]
def z1518 : List Nat := [7,31,31744,2164802,4329604,8659944,17318896]
def z1519 : List Nat := [7,31,31744,2164802,4329604,10824010,17318896]
def z1520 : List Nat := [7,31,31744,2164802,4329604,12988812,17318896]
def z1521 : List Nat := [7,31,31744,2164802,4329604,17318416,18401265]
def z1522 : List Nat := [7,31,31744,2164802,4329604,17318416,32471070]
def z1523 : List Nat := [7,31,31744,2164802,4329604,17318896,18400817]
def z1524 : List Nat := [7,31,31744,2164802,4329604,17318896,18401265]
def z1525 : List Nat := [7,31,31744,2164802,4329604,17318896,24895223]
def z1526 : List Nat := [7,31,31744,2164802,4329604,17318896,25977624]
def z1527 : List Nat := [7,31,31744,2164802,4329604,17318896,25977848]
def z1528 : List Nat := [7,31,31744,2164802,4329604,17318896,32472030]
def z1529 : List Nat := [7,31,31744,2164802,4330468,5412005,8659208]
def z1530 : List Nat := [7,31,31744,2164802,4330468,5412005,17318416]
def z1531 : List Nat := [7,31,31744,2164802,4330468,5412837,8659208]
def z1532 : List Nat := [7,31,31744,2164802,4330468,5412837,17318416]
def z1533 : List Nat := [7,31,31744,2164802,4330468,8659208,9741609]
def z1534 : List Nat := [7,31,31744,2164802,4330468,8659208,16236015]
def z1535 : List Nat := [7,31,31744,2164802,4330468,8659208,17318416]
def z1536 : List Nat := [7,31,31744,2164802,4330468,8659208,17318896]
def z1537 : List Nat := [7,31,31744,2164802,4330468,8659208,17809936]
def z1538 : List Nat := [7,31,31744,2164802,4330468,8659208,19483218]
def z1539 : List Nat := [7,31,31744,2164802,4330468,8659208,21648020]
def z1540 : List Nat := [7,31,31744,2164802,4330468,8659208,21648372]
def z1541 : List Nat := [7,31,31744,2164802,4330468,8659208,25977624]
def z1542 : List Nat := [7,31,31744,2164802,4330468,8659208,32472030]
def z1543 : List Nat := [7,31,31744,2164802,4330468,8659944,17318416]
def z1544 : List Nat := [7,31,31744,2164802,4330468,10824010,17318416]
def z1545 : List Nat := [7,31,31744,2164802,4330468,12988812,17318416]
def z1546 : List Nat := [7,31,31744,2164802,4330468,12989420,17318416]
def z1547 : List Nat := [7,31,31744,2164802,4330468,17318416,18400817]
def z1548 : List Nat := [7,31,31744,2164802,4330468,17318416,24895223]
def z1549 : List Nat := [7,31,31744,2164802,4330468,17318416,25977624]
def z1550 : List Nat := [7,31,31744,2164802,4330468,17318416,32472030]
def z1551 : List Nat := [7,31,31744,2164802,4357252,8659208,17318896]
def z1552 : List Nat := [7,31,31744,2164802,4358116,8659208,17318416]
def z1553 : List Nat := [7,31,31744,2164802,5214340,8659208,17318896]
def z1554 : List Nat := [7,31,31744,2164802,5214340,8659208,33047056]
def z1555 : List Nat := [7,31,31744,2164802,6494406,8659208,17318896]
def z1556 : List Nat := [7,31,31744,2164802,8659208,9741609,17318896]
def z1557 : List Nat := [7,31,31744,2164802,8659208,12988812,17318896]
def z1558 : List Nat := [7,31,31744,2164802,8659208,17318416,18401265]
def z1559 : List Nat := [7,31,31744,2164802,8659208,17318416,21648372]
def z1560 : List Nat := [7,31,31744,2164802,8659208,17318416,29223963]
def z1561 : List Nat := [7,31,31744,2164802,8659208,17318416,32471070]
def z1562 : List Nat := [7,31,31744,2164802,8659208,17318416,33522721]
def z1563 : List Nat := [7,31,31744,2164802,8659208,17318416,33525892]
def z1564 : List Nat := [7,31,31744,2164802,8659208,17318896,18400817]
def z1565 : List Nat := [7,31,31744,2164802,8659208,17318896,18401265]
def z1566 : List Nat := [7,31,31744,2164802,8659208,17318896,21648020]
def z1567 : List Nat := [7,31,31744,2164802,8659208,17318896,21648372]
def z1568 : List Nat := [7,31,31744,2164802,8659208,17318896,29224827]
def z1569 : List Nat := [7,31,31744,2164802,8659208,17318896,32472030]
def z1570 : List Nat := [7,31,31744,2194498,4329604,8659208,17318896]
def z1571 : List Nat := [7,31,31744,2194498,4330468,8659208,17318416]
def z1572 : List Nat := [7,31,31744,4329604,6494406,8659208,17318896]
def z1573 : List Nat := [7,31,31744,4329604,8659208,10824010,17318896]
def z1574 : List Nat := [7,31,31744,4329604,8659208,17318416,33522721]
def z1575 : List Nat := [7,31,31744,4329604,8659208,17318896,18400817]
def z1576 : List Nat := [7,31,31744,4329604,8659208,17318896,31389629]
def z1577 : List Nat := [7,31,31744,4330468,5412005,8659208,17318416]
def z1578 : List Nat := [7,31,31744,4330468,8659208,10824010,17318416]
def z1579 : List Nat := [7,31,31744,4330468,8659208,17318416,19483218]
def z1580 : List Nat := [7,31,31744,4330468,8659208,17318416,31389629]
def z1581 : List Nat := [7,31,31775,1082401,2164802,4329604,17318896]
def z1582 : List Nat := [7,31,31775,1082401,2164802,4330468,8659208]
def z1583 : List Nat := [7,31,31775,1082401,2164802,4330468,17318416]
def z1584 : List Nat := [7,31,31775,1082401,2164802,8659208,17318896]
def z1585 : List Nat := [7,31,31775,1083361,2164802,4329604,8659208]
def z1586 : List Nat := [7,31,31775,1083361,2164802,4329604,17318416]
def z1587 : List Nat := [7,31,31775,1083361,2164802,8659208,17318416]
def z1588 : List Nat := [7,31,31775,2164802,4329604,8659208,17318896]
def z1589 : List Nat := [7,31,31775,2164802,4330468,8659208,17318416]
def z1590 : List Nat := [7,31,31808,1015808,1082401,2164802,4329604,8659208,32505856]
def z1591 : List Nat := [7,31,32736,1015808,1082401,2164802,4329604,8682760,32505856]
def z1592 : List Nat := [7,31,32736,1082401,2164802,4329604,8659944]
def z1593 : List Nat := [7,31,32736,1082401,2164802,4329604,8682760]
def z1594 : List Nat := [7,31,32736,1082401,2164802,4329604,17318896]
def z1595 : List Nat := [7,31,32736,1082401,2164802,4329604,17333776]
def z1596 : List Nat := [7,31,32736,1082401,2164802,8659208,17318896]
def z1597 : List Nat := [7,31,32736,1082401,2164802,8659944,17318416]
def z1598 : List Nat := [7,31,32736,1082401,2194498,8659208,17318416]
def z1599 : List Nat := [7,31,32736,2164802,4329604,8659208,17318896]
def z1600 : List Nat := [7,31,32736,2164802,4329604,8659944,17318416]
def z1601 : List Nat := [7,31,32736,2194498,4329604,8659208,17318416]
def z1602 : List Nat := [7,31,1015808,1082401,1083361,2164802,4329604,8682760,32505856]
def z1603 : List Nat := [7,31,1015808,1082401,2164802,4329604,4330468,8682760,32505856]
def z1604 : List Nat := [7,31,1015808,1082401,2164802,4329604,8659944,8682760,32505856]
def z1605 : List Nat := [7,31,1015808,1082401,2164802,4329604,8659944,17333776,32505856]
def z1606 : List Nat := [7,31,1015808,1082401,2164802,4329604,8682760,8683496,32505856]
def z1607 : List Nat := [7,31,1015808,1082401,2164802,4329604,8682760,17318896,32505856]
def z1608 : List Nat := [7,31,1015808,1082401,2164802,8682760,32641156]
def z1609 : List Nat := [7,31,1015808,1082401,2194498,8659208,33047056]
def z1610 : List Nat := [7,31,1015808,2164802,4329604,8682760,32539681]
def z1611 : List Nat := [7,31,1015808,2194498,4329604,8659208,33047056]
def z1612 : List Nat := [7,31,1082401,1083361,2164802,4329604,17333776]
def z1613 : List Nat := [7,31,1082401,2164802,4329604,4330468,17333776]
def z1614 : List Nat := [7,31,1082401,2164802,4329604,8659944,33521664]
def z1615 : List Nat := [7,31,1082401,2164802,4329604,8682760,33521664]
def z1616 : List Nat := [7,31,1082401,2164802,4329604,17318896,17333776]
def z1617 : List Nat := [7,31,1082401,2164802,4329604,17318896,17334256]
def z1618 : List Nat := [7,31,1082401,2164802,4329604,17318896,33521664]
def z1619 : List Nat := [7,31,1082401,2164802,4329604,17318896,33522687]
def z1620 : List Nat := [7,31,1082401,2164802,4329604,17333776,17334256]
def z1621 : List Nat := [7,31,1082401,2164802,4329604,17333776,33521664]
def z1622 : List Nat := [7,31,1082401,2164802,4329604,17333776,33553439]
def z1623 : List Nat := [7,31,1082401,2164802,4330468,8659208,33522687]
def z1624 : List Nat := [7,31,1082401,2164802,4330468,17318416,17333776]
def z1625 : List Nat := [7,31,1082401,2164802,4330468,17318416,33522687]
def z1626 : List Nat := [7,31,1082401,2164802,8659208,17318896,17333776]
def z1627 : List Nat := [7,31,1082401,2164802,8659208,17318896,17334256]
def z1628 : List Nat := [7,31,1082401,2164802,8659208,17318896,33521664]
def z1629 : List Nat := [7,31,1082401,2164802,8659208,17318896,33522687]
def z1630 : List Nat := [7,31,1082401,2164802,8659944,17318416,33521664]
def z1631 : List Nat := [7,31,1082401,2194498,8659208,17318416,33521664]
def z1632 : List Nat := [7,31,1082401,4329604,8659208,17318896,17333776]
def z1633 : List Nat := [7,31,1083361,2164802,4329604,8659208,33522687]
def z1634 : List Nat := [7,31,1083361,2164802,4329604,17318416,17333776]
def z1635 : List Nat := [7,31,1083361,2164802,4329604,17318416,33522687]
def z1636 : List Nat := [7,31,1083361,2164802,8659208,17318416,17333776]
def z1637 : List Nat := [7,31,1083361,2164802,8659208,17318416,33522687]
def z1638 : List Nat := [7,31,2164802,4329604,8659208,17318896,17333776]
def z1639 : List Nat := [7,31,2164802,4329604,8659208,17318896,17334256]
def z1640 : List Nat := [7,31,2164802,4329604,8659208,17318896,33521664]
def z1641 : List Nat := [7,31,2164802,4329604,8659208,17318896,33522687]
def z1642 : List Nat := [7,31,2164802,4329604,8659944,17318416,33521664]
def z1643 : List Nat := [7,31,2164802,4330468,8659208,17318416,17333776]
def z1644 : List Nat := [7,31,2164802,4330468,8659208,17318416,33522687]
def z1645 : List Nat := [7,31,2194498,4329604,8659208,17318416,33521664]
def z1646 : List Nat := [7,1023,31744,1082401,2164802,4329604,8659231]
def z1647 : List Nat := [7,1023,31744,1082401,2164802,4329604,17318431]
def z1648 : List Nat := [7,1023,31744,1082401,2164802,4329631,8659208]
def z1649 : List Nat := [7,1023,31744,1082401,2164802,4329631,17318416]
def z1650 : List Nat := [7,1023,31744,1082401,2164802,8659208,17318431]
def z1651 : List Nat := [7,1023,31744,1082401,2164802,8659231,17318416]
def z1652 : List Nat := [7,1023,31744,1082401,4329604,8659208,17318431]
def z1653 : List Nat := [7,1023,31744,1082401,4329604,8659231,17318416]
def z1654 : List Nat := [7,1023,31744,1082401,4329631,8659208,17318416]
def z1655 : List Nat := [7,1023,31775,1082401,2164802,4329604,8659208]
def z1656 : List Nat := [7,1023,31775,1082401,2164802,4329604,17318416]
def z1657 : List Nat := [7,1023,31775,1082401,2164802,8659208,17318416]
def z1658 : List Nat := [7,1023,31775,1082401,4329604,8659208,17318416]
def z1659 : List Nat := [7,1023,31775,2164802,4329604,8659208,17318416]
def z1660 : List Nat := [7,31744,31775,1015808,1082401,2164802,4329604,8659944,32505856]
def z1661 : List Nat := [7,31744,31775,1015808,1082401,2164802,4330468,8659208,32505856]
def z1662 : List Nat := [7,31744,31775,1015808,1083361,2164802,4329604,8659208,32505856]
def z1663 : List Nat := [7,31744,31775,1082401,2164802,4329604,17318896]
def z1664 : List Nat := [7,31744,31775,1082401,2164802,4330468,8659208]
def z1665 : List Nat := [7,31744,31775,1082401,2164802,4330468,17318416]
def z1666 : List Nat := [7,31744,31775,1082401,2164802,8659208,17318896]
def z1667 : List Nat := [7,31744,31775,1083361,2164802,4329604,8659208]
def z1668 : List Nat := [7,31744,31775,1083361,2164802,4329604,17318416]
def z1669 : List Nat := [7,31744,31775,1083361,2164802,8659208,17318416]
def z1670 : List Nat := [7,31744,31775,2164802,4329604,8659208,17318896]
def z1671 : List Nat := [7,31744,31775,2164802,4330468,8659208,17318416]
def z1672 : List Nat := [7,31744,1015808,1082401,1083361,2164802,4329604,8659231,32505856]
def z1673 : List Nat := [7,31744,1015808,1082401,1083361,2164802,4329631,8659208,32505856]
def z1674 : List Nat := [7,31744,1015808,1082401,1083361,2164831,4329604,8659208,32505856]
def z1675 : List Nat := [7,31744,1015808,1082401,2164802,4329604,4329631,8659944,32505856]
def z1676 : List Nat := [7,31744,1015808,1082401,2164802,4329604,8659231,8659944,32505856]
def z1677 : List Nat := [7,31744,1015808,1082401,2164802,4329604,8659231,17318896,32505856]
def z1678 : List Nat := [7,31744,1015808,1082401,2164802,4329631,4330468,8659208,32505856]
def z1679 : List Nat := [7,31744,1015808,1082401,2164802,4329631,8659208,8659944,32505856]
def z1680 : List Nat := [7,31744,1015808,1082401,2164802,4329631,8659208,17318896,32505856]
def z1681 : List Nat := [7,31744,1015808,1082401,2164802,4329631,8659944,17318416,32505856]
def z1682 : List Nat := [7,31744,1015808,1082401,2164802,4329631,8659944,32505856]
def z1683 : List Nat := [7,31744,1015808,1082401,2164802,4329631,17318896]
def z1684 : List Nat := [7,31744,1015808,1082401,4329604,8659944,32573506]
def z1685 : List Nat := [7,31744,1015808,1082401,4329631,8659208,33047056]
def z1686 : List Nat := [7,31744,1015808,1082401,8659208,17318431,32641156]
def z1687 : List Nat := [7,31744,1015808,1082401,8659944,17318416,32573506]
def z1688 : List Nat := [7,31744,1015808,1083361,2164831,4329604,8659208]
def z1689 : List Nat := [7,31744,1015808,1083361,2164831,4329604,8659208,17318416,32505856]
def z1690 : List Nat := [7,31744,1015808,1083361,2164831,4329604,8659208,32505856]
def z1691 : List Nat := [7,31744,1015808,1083361,2164831,4329604,17318416]
def z1692 : List Nat := [7,31744,1015808,1083361,2164831,8659208,17318416]
def z1693 : List Nat := [7,31744,1015808,4329604,8659231,17318416,32539681]
def z1694 : List Nat := [7,31744,1082401,1083361,2164802,4329604,17318431]
def z1695 : List Nat := [7,31744,1082401,1083361,2164802,4329631,8659208]
def z1696 : List Nat := [7,31744,1082401,1083361,2164802,4329631,17318416]
def z1697 : List Nat := [7,31744,1082401,1083361,2164802,8659208,17318431]
def z1698 : List Nat := [7,31744,1082401,1083361,2164831,4329604,8659208]
def z1699 : List Nat := [7,31744,1082401,1083361,2164831,4329604,17318416]
def z1700 : List Nat := [7,31744,1082401,1083361,2164831,8659208,17318416]
def z1701 : List Nat := [7,31744,1082401,1083361,4329604,8659208,17318431]
def z1702 : List Nat := [7,31744,1082401,1083361,4329631,8659208,17318416]
def z1703 : List Nat := [7,31744,1082401,2164802,4329604,4329631,17318896]
def z1704 : List Nat := [7,31744,1082401,2164802,4329604,8659231,33521664]
def z1705 : List Nat := [7,31744,1082401,2164802,4329604,17318431,17318896]
def z1706 : List Nat := [7,31744,1082401,2164802,4329604,17318431,17318911]
def z1707 : List Nat := [7,31744,1082401,2164802,4329604,17318431,33521664]
def z1708 : List Nat := [7,31744,1082401,2164802,4329604,17318431,33553439]
def z1709 : List Nat := [7,31744,1082401,2164802,4329631,4330468,8659208]
def z1710 : List Nat := [7,31744,1082401,2164802,4329631,4330468,17318416]
def z1711 : List Nat := [7,31744,1082401,2164802,4329631,4330495,8659208]
def z1712 : List Nat := [7,31744,1082401,2164802,4329631,4330495,17318416]
def z1713 : List Nat := [7,31744,1082401,2164802,4329631,8659208,17318896]
def z1714 : List Nat := [7,31744,1082401,2164802,4329631,8659208,33521664]
def z1715 : List Nat := [7,31744,1082401,2164802,4329631,8659208,33553439]
def z1716 : List Nat := [7,31744,1082401,2164802,4329631,17318416,17318896]
def z1717 : List Nat := [7,31744,1082401,2164802,4329631,17318416,33521664]
def z1718 : List Nat := [7,31744,1082401,2164802,4329631,17318416,33553439]
def z1719 : List Nat := [7,31744,1082401,2164802,4329631,17318896]
def z1720 : List Nat := [7,31744,1082401,2164802,8659208,17318431,17318896]
def z1721 : List Nat := [7,31744,1082401,2164802,8659208,17318431,17318911]
def z1722 : List Nat := [7,31744,1082401,2164802,8659208,17318431,33521664]
def z1723 : List Nat := [7,31744,1082401,2164802,8659208,17318431,33553439]
def z1724 : List Nat := [7,31744,1082401,2164802,8659231,17318416,33521664]
def z1725 : List Nat := [7,31744,1082401,2164831,4329604,4330468,8659208]
def z1726 : List Nat := [7,31744,1082401,2164831,4329604,4330468,17318416]
def z1727 : List Nat := [7,31744,1082401,2164831,4329604,8659208,33553439]
def z1728 : List Nat := [7,31744,1082401,2164831,4329604,17318416,17318896]
def z1729 : List Nat := [7,31744,1082401,2164831,4329604,17318416,33553439]
def z1730 : List Nat := [7,31744,1082401,2164831,8659208,17318416,17318896]
def z1731 : List Nat := [7,31744,1082401,2164831,8659208,17318416,33553439]
def z1732 : List Nat := [7,31744,1082401,4329604,4330468,8659208,17318431]
def z1733 : List Nat := [7,31744,1082401,4329604,8659208,17318431,17318896]
def z1734 : List Nat := [7,31744,1082401,4329604,8659208,17318431,17318911]
def z1735 : List Nat := [7,31744,1082401,4329604,8659208,17318431,33521664]
def z1736 : List Nat := [7,31744,1082401,4329604,8659208,17318431,33553439]
def z1737 : List Nat := [7,31744,1082401,4329604,8659231,17318416,33521664]
def z1738 : List Nat := [7,31744,1082401,4329631,4330468,8659208,17318416]
def z1739 : List Nat := [7,31744,1082401,4329631,4330495,8659208,17318416]
def z1740 : List Nat := [7,31744,1082401,4329631,8659208,17318416,17318896]
def z1741 : List Nat := [7,31744,1082401,4329631,8659208,17318416,33521664]
def z1742 : List Nat := [7,31744,1082401,4329631,8659208,17318416,33553439]
def z1743 : List Nat := [7,31744,1083361,2164831,4329604,8659208]
def z1744 : List Nat := [7,31744,1083361,2164831,4329604,8659208,17318416]
def z1745 : List Nat := [7,31744,1083361,2164831,4329604,17318416]
def z1746 : List Nat := [7,31744,1083361,2164831,8659208,17318416]
def z1747 : List Nat := [7,31775,32736,1015808,1082401,2164802,4329604,8659208,32505856]
def z1748 : List Nat := [7,31775,32736,1082401,2164802,4329604,8659208]
def z1749 : List Nat := [7,31775,32736,1082401,2164802,4329604,17318416]
def z1750 : List Nat := [7,31775,32736,1082401,2164802,8659208,17318416]
def z1751 : List Nat := [7,31775,32736,1082401,4329604,8659208,17318416]
def z1752 : List Nat := [7,1015808,1082401,2164802,8659231,17318896,32505856]
def z1753 : List Nat := [7,1015808,1082401,2194498,8659208,17318431,32505856]
def z1754 : List Nat := [7,1015808,1082401,2194498,8659231,17318416,32505856]
def z1755 : List Nat := [8,1,31,992,31744,2164802,8659208,17318416]
def z1756 : List Nat := [8,1,992,31744,1015808,1082401,2164802,4329604,8659208,32505856]
def z1757 : List Nat := [8,4,31,992,31744,2164802,8659208,17318416]
def z1758 : List Nat := [8,31,992,4096,31744,1015808,1082401,2164802,8659208,32505856]
def z1759 : List Nat := [8,31,992,4096,31744,1082401,2164802,8659208]
def z1760 : List Nat := [8,31,992,16384,31744,1082401,2164802,8659208]
def z1761 : List Nat := [8,31,992,31744,262144,1082401,2164802,4329604,8659208,32505856]
def z1762 : List Nat := [8,31,992,31744,1015808,1082401,2164802,4329604,8659208,32505856]
def z1763 : List Nat := [8,31,992,31744,1015808,1082401,2164802,4329604,8659208,32539681]
def z1764 : List Nat := [8,31,992,31744,1015808,1082401,2164802,4329604,8659208,32641156]
def z1765 : List Nat := [8,31,992,31744,1015808,1082401,2164802,4329604,8659208,33047056]
def z1766 : List Nat := [8,31,992,31744,1015808,1082401,2164802,4329604,8659208,33521664]
def z1767 : List Nat := [8,31,992,31744,1015808,1082401,2164802,4329604,8659231,32505856]
def z1768 : List Nat := [8,31,992,31744,1015808,1082401,2164802,4329604,8682760,32505856]
def z1769 : List Nat := [8,31,992,31744,1015808,1082401,2164802,4329631,8659208,32505856]
def z1770 : List Nat := [8,31,992,31744,1015808,1082401,2164802,5214340,8659208,32505856]
def z1771 : List Nat := [8,31,992,31744,1015808,1082401,2164802,5412005,8659208,32505856]
def z1772 : List Nat := [8,31,992,31744,1015808,1082401,2164802,8659208,17318416,32641156]
def z1773 : List Nat := [8,31,992,31744,1015808,1082401,2164802,8659208,32641156]
def z1774 : List Nat := [8,31,992,31744,1015808,1082401,2164831,4329604,8659208,32505856]
def z1775 : List Nat := [8,31,992,31744,1015808,1082401,3115074,4329604,8659208,32505856]
def z1776 : List Nat := [8,31,992,31744,1015808,1082401,4329604,8659208,17318416,32573506]
def z1777 : List Nat := [8,31,992,31744,1015808,1082401,4329604,8659208,32573506]
def z1778 : List Nat := [8,31,992,31744,1082401,2164802,4329604,8659208]
def z1779 : List Nat := [8,31,992,31744,1082401,2164802,4329604,8659208,17318416,33521664]
def z1780 : List Nat := [8,31,992,31744,1082401,2164802,4329604,8659208,33521664]
def z1781 : List Nat := [8,31,992,31744,1082401,2164802,4329604,8659231]
def z1782 : List Nat := [8,31,992,31744,1082401,2164802,4329604,8682760]
def z1783 : List Nat := [8,31,992,31744,1082401,2164802,4329604,9741609]
def z1784 : List Nat := [8,31,992,31744,1082401,2164802,4329604,12988812]
def z1785 : List Nat := [8,31,992,31744,1082401,2164802,4329604,16236015]
def z1786 : List Nat := [8,31,992,31744,1082401,2164802,4329604,17318416]
def z1787 : List Nat := [8,31,992,31744,1082401,2164802,4329604,17318431]
def z1788 : List Nat := [8,31,992,31744,1082401,2164802,4329604,17333776]
def z1789 : List Nat := [8,31,992,31744,1082401,2164802,4329604,18400817]
def z1790 : List Nat := [8,31,992,31744,1082401,2164802,4329604,21648020]
def z1791 : List Nat := [8,31,992,31744,1082401,2164802,4329604,24895223]
def z1792 : List Nat := [8,31,992,31744,1082401,2164802,4329631,8659208]
def z1793 : List Nat := [8,31,992,31744,1082401,2164802,4329631,17318416]
def z1794 : List Nat := [8,31,992,31744,1082401,2164802,5214340,8659208]
def z1795 : List Nat := [8,31,992,31744,1082401,2164802,5412005,8659208]
def z1796 : List Nat := [8,31,992,31744,1082401,2164802,5412005,17318416]
def z1797 : List Nat := [8,31,992,31744,1082401,2164802,8659208,12988812]
def z1798 : List Nat := [8,31,992,31744,1082401,2164802,8659208,16236015]
def z1799 : List Nat := [8,31,992,31744,1082401,2164802,8659208,17318416]
def z1800 : List Nat := [8,31,992,31744,1082401,2164802,8659208,17318431]
def z1801 : List Nat := [8,31,992,31744,1082401,2164802,8659208,17809936]
def z1802 : List Nat := [8,31,992,31744,1082401,2164802,8659208,18400817]
def z1803 : List Nat := [8,31,992,31744,1082401,2164802,8659208,25977624]
def z1804 : List Nat := [8,31,992,31744,1082401,2164802,8659208,29224827]
def z1805 : List Nat := [8,31,992,31744,1082401,2164802,8659231,17318416]
def z1806 : List Nat := [8,31,992,31744,1082401,2164802,9741609,17318416]
def z1807 : List Nat := [8,31,992,31744,1082401,2164802,17318416,21648020]
def z1808 : List Nat := [8,31,992,31744,1082401,2164802,17318416,24895223]
def z1809 : List Nat := [8,31,992,31744,1082401,2164802,17318416,25977624]
def z1810 : List Nat := [8,31,992,31744,1082401,2164802,17318416,29224827]
def z1811 : List Nat := [8,31,992,31744,1082401,2164831,4329604,8659208]
def z1812 : List Nat := [8,31,992,31744,1082401,2164831,4329604,17318416]
def z1813 : List Nat := [8,31,992,31744,1082401,2164831,8659208,17318416]
def z1814 : List Nat := [8,31,992,31744,1082401,2194498,8659208,17318416]
def z1815 : List Nat := [8,31,992,31744,1082401,3115074,4329604,8659208]
def z1816 : List Nat := [8,31,992,31744,1082401,3115074,8659208,17318416]
def z1817 : List Nat := [8,31,992,31744,1082401,3247203,4329604,8659208]
def z1818 : List Nat := [8,31,992,31744,1082401,3247203,4329604,17318416]
def z1819 : List Nat := [8,31,992,31744,1082401,3247203,8659208,17318416]
def z1820 : List Nat := [8,31,992,31744,1082401,4329604,6494406,8659208]
def z1821 : List Nat := [8,31,992,31744,1082401,4329604,6494406,17318416]
def z1822 : List Nat := [8,31,992,31744,1082401,4329604,8659208,10824010]
def z1823 : List Nat := [8,31,992,31744,1082401,4329604,8659208,16236015]
def z1824 : List Nat := [8,31,992,31744,1082401,4329604,8659208,17318416]
def z1825 : List Nat := [8,31,992,31744,1082401,4329604,8659208,17318431]
def z1826 : List Nat := [8,31,992,31744,1082401,4329604,8659208,17809936]
def z1827 : List Nat := [8,31,992,31744,1082401,4329604,8659208,18400817]
def z1828 : List Nat := [8,31,992,31744,1082401,4329604,8659208,21648020]
def z1829 : List Nat := [8,31,992,31744,1082401,4329604,8659208,25977624]
def z1830 : List Nat := [8,31,992,31744,1082401,4329604,8659208,31389629]
def z1831 : List Nat := [8,31,992,31744,1082401,4329604,8659231,17318416]
def z1832 : List Nat := [8,31,992,31744,1082401,4329604,9741609,17318416]
def z1833 : List Nat := [8,31,992,31744,1082401,4329604,12988812,17318416]
def z1834 : List Nat := [8,31,992,31744,1082401,4329604,17318416,19483218]
def z1835 : List Nat := [8,31,992,31744,1082401,4329604,17318416,24895223]
def z1836 : List Nat := [8,31,992,31744,1082401,4329604,17318416,25977624]
def z1837 : List Nat := [8,31,992,31744,1082401,4329604,17318416,31389629]
def z1838 : List Nat := [8,31,992,31744,1082401,4329631,8659208,17318416]
def z1839 : List Nat := [8,31,992,31744,1082401,4357252,8659208,17318416]
def z1840 : List Nat := [8,31,992,31744,1082401,5214340,8659208,17318416]
def z1841 : List Nat := [8,31,992,31744,1082401,5412005,8659208,17318416]
def z1842 : List Nat := [8,31,992,31744,1082401,8659208,10824010,17318416]
def z1843 : List Nat := [8,31,992,31744,1082401,8659208,12988812,17318416]
def z1844 : List Nat := [8,31,992,31744,1082401,8659208,17318416,19483218]
def z1845 : List Nat := [8,31,992,31744,1082401,8659208,17318416,21648020]
def z1846 : List Nat := [8,31,992,31744,1082401,8659208,17318416,29224827]
def z1847 : List Nat := [8,31,992,31744,1082401,8659208,17318416,31389629]
def z1848 : List Nat := [8,31,992,31744,1113121,4329604,8659208,17318416]
def z1849 : List Nat := [8,31,992,31744,2065441,4329604,8659208,17318416]
def z1850 : List Nat := [8,31,992,31744,4329604,5412005,8659208,17318416]
def z1851 : List Nat := [8,31,992,31744,4329604,8659208,9741609,17318416]
def z1852 : List Nat := [8,31,992,31744,4329604,8659208,17318416,18400817]
def z1853 : List Nat := [8,31,992,31744,4329604,8659208,17318416,31389629]
def z1854 : List Nat := [8,31,992,31775,1082401,2164802,4329604,8659208]
def z1855 : List Nat := [8,31,992,31775,1082401,2164802,4329604,17318416]
def z1856 : List Nat := [8,31,992,31775,1082401,2164802,8659208,17318416]
def z1857 : List Nat := [8,31,992,31775,1082401,4329604,8659208,17318416]
def z1858 : List Nat := [8,31,992,31775,2164802,4329604,8659208,17318416]
def z1859 : List Nat := [8,31,992,1015808,1082401,2164802,4329604,8659208,8682760,32505856]
def z1860 : List Nat := [8,31,992,1015808,1082401,2164802,4329604,8659208,17333776,32505856]
def z1861 : List Nat := [8,31,992,1015808,1082401,2164802,4329604,8682760,17318416,32505856]
def z1862 : List Nat := [8,31,992,1015808,1082401,2164802,4329604,8682760,32505856]
def z1863 : List Nat := [8,31,992,1015808,1082401,2164802,4329604,17333776]
def z1864 : List Nat := [8,31,992,1015808,1082401,2164802,8659208,33047056]
def z1865 : List Nat := [8,31,992,1015808,1082401,4329604,8659208,33047056]
def z1866 : List Nat := [8,31,992,1082401,2164802,4329604,8659208,17333776]
def z1867 : List Nat := [8,31,992,1082401,2164802,4329604,8659208,33521664]
def z1868 : List Nat := [8,31,992,1082401,2164802,4329604,8659208,33522687]
def z1869 : List Nat := [8,31,992,1082401,2164802,4329604,17318416,17333776]
def z1870 : List Nat := [8,31,992,1082401,2164802,4329604,17318416,33521664]
def z1871 : List Nat := [8,31,992,1082401,2164802,4329604,17318416,33522687]
def z1872 : List Nat := [8,31,992,1082401,2164802,4329604,17333776]
def z1873 : List Nat := [8,31,992,1082401,2164802,8659208,17318416,17333776]
def z1874 : List Nat := [8,31,992,1082401,2164802,8659208,17318416,33521664]
def z1875 : List Nat := [8,31,992,1082401,2164802,8659208,17318416,33522687]
def z1876 : List Nat := [8,31,992,1082401,4329604,8659208,17318416,17333776]
def z1877 : List Nat := [8,31,992,1082401,4329604,8659208,17318416,33521664]
def z1878 : List Nat := [8,31,992,1082401,4329604,8659208,17318416,33522687]
def z1879 : List Nat := [8,31,1023,31744,1082401,2164802,4329604,8659208]
def z1880 : List Nat := [8,31,1023,31744,1082401,2164802,4329604,17318416]
def z1881 : List Nat := [8,31,1023,31744,1082401,2164802,8659208,17318416]
def z1882 : List Nat := [8,31,1023,31744,1082401,4329604,8659208,17318416]
def z1883 : List Nat := [8,31,1023,31744,2164802,4329604,8659208,17318416]
def z1884 : List Nat := [8,31,31744,32736,1015808,1082401,2164802,4329604,8659208,32505856]
def z1885 : List Nat := [8,31,31744,32736,1082401,2164802,4329604,8659208]
def z1886 : List Nat := [8,31,31744,32736,1082401,2164802,4329604,17318416]
def z1887 : List Nat := [8,31,31744,32736,1082401,2164802,8659208,17318416]
def z1888 : List Nat := [8,31,31744,32736,1082401,4329604,8659208,17318416]
def z1889 : List Nat := [8,31,31744,32736,2164802,4329604,8659208,17318416]
def z1890 : List Nat := [8,31,31744,1015808,1082401,1083361,2164802,4329604,8659208,32505856]
def z1891 : List Nat := [8,31,31744,1015808,1082401,2164802,4329604,4330468,8659208,32505856]
def z1892 : List Nat := [8,31,31744,1015808,1082401,2164802,4329604,8659208,8659944,32505856]
def z1893 : List Nat := [8,31,31744,1015808,1082401,2164802,4329604,8659208,17318896,32505856]
def z1894 : List Nat := [8,31,31744,1015808,1082401,2164802,4329604,8659944,17318416,32505856]
def z1895 : List Nat := [8,31,31744,1015808,1082401,2164802,4329604,8659944,32505856]
def z1896 : List Nat := [8,31,31744,1015808,1082401,2164802,4329604,17318896]
def z1897 : List Nat := [8,31,31744,1015808,1082401,2164802,4330468,8659208]
def z1898 : List Nat := [8,31,31744,1015808,1082401,2164802,4330468,8659208,17318416,32505856]
def z1899 : List Nat := [8,31,31744,1015808,1082401,2164802,4330468,8659208,32505856]
def z1900 : List Nat := [8,31,31744,1015808,1082401,2164802,4330468,17318416]
def z1901 : List Nat := [8,31,31744,1015808,1082401,2164802,8659208,17318896]
def z1902 : List Nat := [8,31,31744,1015808,1082401,2164802,8659208,32641156]
def z1903 : List Nat := [8,31,31744,1015808,1082401,2164802,8659208,33047056]
def z1904 : List Nat := [8,31,31744,1015808,1082401,4329604,8659208,33047056]
def z1905 : List Nat := [8,31,31744,1015808,1082401,8659208,17318416,32641156]
def z1906 : List Nat := [8,31,31744,1015808,1083361,2164802,4329604,8659208]
def z1907 : List Nat := [8,31,31744,1015808,1083361,2164802,4329604,8659208,17318416,32505856]
def z1908 : List Nat := [8,31,31744,1015808,1083361,2164802,4329604,8659208,32505856]
def z1909 : List Nat := [8,31,31744,1015808,1083361,2164802,4329604,17318416]
def z1910 : List Nat := [8,31,31744,1015808,1083361,2164802,8659208,17318416]
def z1911 : List Nat := [8,31,31744,1015808,2164802,4329604,8659208,17318896]
def z1912 : List Nat := [8,31,31744,1015808,2164802,4329604,8659208,32539681]
def z1913 : List Nat := [8,31,31744,1015808,2164802,4329604,8659208,33047056]
def z1914 : List Nat := [8,31,31744,1015808,2164802,4330468,8659208,17318416]
def z1915 : List Nat := [8,31,31744,1015808,2164802,8659208,17318416,32539681]
def z1916 : List Nat := [8,31,31744,1015808,2164802,8659208,17318416,32641156]
def z1917 : List Nat := [8,31,31744,1015808,4329604,8659208,17318416,32539681]
def z1918 : List Nat := [8,31,31744,1082401,1083361,2164802,4329604,8659208]
def z1919 : List Nat := [8,31,31744,1082401,1083361,2164802,4329604,17318416]
def z1920 : List Nat := [8,31,31744,1082401,1083361,2164802,8659208,17318416]
def z1921 : List Nat := [8,31,31744,1082401,1083361,4329604,8659208,17318416]
def z1922 : List Nat := [8,31,31744,1082401,2164802,4329604,4330468,8659208]
def z1923 : List Nat := [8,31,31744,1082401,2164802,4329604,4330468,17318416]
def z1924 : List Nat := [8,31,31744,1082401,2164802,4329604,8659208,17318896]
def z1925 : List Nat := [8,31,31744,1082401,2164802,4329604,8659208,33521664]
def z1926 : List Nat := [8,31,31744,1082401,2164802,4329604,8659208,33553439]
def z1927 : List Nat := [8,31,31744,1082401,2164802,4329604,17318416,17318896]
def z1928 : List Nat := [8,31,31744,1082401,2164802,4329604,17318416,33521664]
def z1929 : List Nat := [8,31,31744,1082401,2164802,4329604,17318416,33553439]
def z1930 : List Nat := [8,31,31744,1082401,2164802,4329604,17318896]
def z1931 : List Nat := [8,31,31744,1082401,2164802,4330468,8659208]
def z1932 : List Nat := [8,31,31744,1082401,2164802,4330468,8659208,17318416]
def z1933 : List Nat := [8,31,31744,1082401,2164802,4330468,17318416]
def z1934 : List Nat := [8,31,31744,1082401,2164802,8659208,17318416,17318896]
def z1935 : List Nat := [8,31,31744,1082401,2164802,8659208,17318416,33521664]
def z1936 : List Nat := [8,31,31744,1082401,2164802,8659208,17318416,33553439]
def z1937 : List Nat := [8,31,31744,1082401,2164802,8659208,17318896]
def z1938 : List Nat := [8,31,31744,1082401,4329604,4330468,8659208,17318416]
def z1939 : List Nat := [8,31,31744,1082401,4329604,8659208,17318416,17318896]
def z1940 : List Nat := [8,31,31744,1082401,4329604,8659208,17318416,33521664]
def z1941 : List Nat := [8,31,31744,1082401,4329604,8659208,17318416,33553439]
def z1942 : List Nat := [8,31,31744,1083361,2164802,4329604,8659208]
def z1943 : List Nat := [8,31,31744,1083361,2164802,4329604,8659208,17318416]
def z1944 : List Nat := [8,31,31744,1083361,2164802,4329604,17318416]
def z1945 : List Nat := [8,31,31744,1083361,2164802,8659208,17318416]
def z1946 : List Nat := [8,31,31744,2164802,4329604,4330468,8659208,17318416]
def z1947 : List Nat := [8,31,31744,2164802,4329604,8659208,17318416,17318896]
def z1948 : List Nat := [8,31,31744,2164802,4329604,8659208,17318416,33521664]
def z1949 : List Nat := [8,31,31744,2164802,4329604,8659208,17318416,33553439]
def z1950 : List Nat := [8,31,31744,2164802,4329604,8659208,17318896]
def z1951 : List Nat := [8,31,31744,2164802,4330468,8659208,17318416]
def z1952 : List Nat := [8,31,1015808,1082401,2164802,4329604,8659944,32505856]
def z1953 : List Nat := [8,31,1015808,1082401,2164802,4329604,8682760,32505856]
def z1954 : List Nat := [8,31,1015808,1082401,2164802,4329604,17318896,32505856]
def z1955 : List Nat := [8,31,1015808,1082401,2164802,4329604,17333776,32505856]
def z1956 : List Nat := [8,31,1015808,1082401,2164802,8659208,17318896,32505856]
def z1957 : List Nat := [8,31,1015808,1082401,2164802,8659944,17318416,32505856]
def z1958 : List Nat := [8,31,1015808,1082401,2194498,8659208,17318416,32505856]
def z1959 : List Nat := [8,31,1015808,2164802,4329604,8659208,17318896,32505856]
def z1960 : List Nat := [8,31,1015808,2164802,4329604,8659944,17318416,32505856]
def z1961 : List Nat := [8,31,1015808,2194498,4329604,8659208,17318416,32505856]
def z1962 : List Nat := [8,31744,1015808,1082401,2164802,4329604,8659231,32505856]
def z1963 : List Nat := [8,31744,1015808,1082401,2164802,4329604,17318431,32505856]
def z1964 : List Nat := [8,31744,1015808,1082401,2164802,4329631,8659208,32505856]
def z1965 : List Nat := [8,31744,1015808,1082401,2164802,4329631,17318416,32505856]
def z1966 : List Nat := [8,31744,1015808,1082401,2164802,8659208,17318431,32505856]
def z1967 : List Nat := [8,31744,1015808,1082401,2164802,8659231,17318416,32505856]
def z1968 : List Nat := [8,31744,1015808,1082401,4329604,8659208,17318431,32505856]
def z1969 : List Nat := [8,31744,1015808,1082401,4329604,8659231,17318416,32505856]
def z1970 : List Nat := [8,31744,1015808,1082401,4329631,8659208,17318416,32505856]
def z1971 : List Nat := [9,31,992,31744,1015808,1082401,2164802,4329604,8659208]
def z1972 : List Nat := [9,31,992,31744,1015808,1082401,2164802,4329604,8659208,17318416,32505856]
def z1973 : List Nat := [9,31,992,31744,1015808,1082401,2164802,4329604,8659208,32505856]
def z1974 : List Nat := [9,31,992,31744,1015808,1082401,2164802,4329604,17318416]
def z1975 : List Nat := [9,31,992,31744,1015808,1082401,2164802,8659208,17318416]
def z1976 : List Nat := [9,31,992,31744,1015808,1082401,4329604,8659208,17318416]
def z1977 : List Nat := [9,31,992,31744,1082401,2164802,4329604,8659208]
def z1978 : List Nat := [9,31,992,31744,1082401,2164802,4329604,8659208,17318416]
def z1979 : List Nat := [9,31,992,31744,1082401,2164802,4329604,17318416]
def z1980 : List Nat := [9,31,992,31744,1082401,2164802,8659208,17318416]
def z1981 : List Nat := [9,31,992,31744,1082401,4329604,8659208,17318416]
def z1982 : List Nat := [9,31,992,1015808,1082401,2164802,4329604,8659208,32505856]
def z1983 : List Nat := [9,31,992,1015808,1082401,2164802,4329604,17318416,32505856]
def z1984 : List Nat := [9,31,992,1015808,1082401,2164802,8659208,17318416,32505856]
def z1985 : List Nat := [9,31,992,1015808,1082401,4329604,8659208,17318416,32505856]
def z1986 : List Nat := [9,31,31744,1015808,1082401,2164802,4329604,8659208,32505856]
def z1987 : List Nat := [9,31,31744,1015808,1082401,2164802,4329604,17318416,32505856]
def z1988 : List Nat := [9,31,31744,1015808,1082401,2164802,8659208,17318416,32505856]
def z1989 : List Nat := [9,31,31744,1015808,1082401,4329604,8659208,17318416,32505856]
def z1990 : List Nat := [9,31,31744,1015808,2164802,4329604,8659208,17318416,32505856]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def T_ : BT := (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z0 .lf) z1 (.nd .lf z2 .lf)) z3 (.nd (.nd .lf z4 .lf) z5 (.nd .lf z6 .lf))) z7 (.nd (.nd (.nd .lf z8 .lf) z9 (.nd .lf z10 .lf)) z11 (.nd (.nd .lf z12 .lf) z13 (.nd .lf z14 .lf)))) z15 (.nd (.nd (.nd (.nd .lf z16 .lf) z17 (.nd .lf z18 .lf)) z19 (.nd (.nd .lf z20 .lf) z21 (.nd .lf z22 .lf))) z23 (.nd (.nd (.nd .lf z24 .lf) z25 (.nd .lf z26 .lf)) z27 (.nd (.nd .lf z28 .lf) z29 (.nd .lf z30 .lf))))) z31 (.nd (.nd (.nd (.nd (.nd .lf z32 .lf) z33 (.nd .lf z34 .lf)) z35 (.nd (.nd .lf z36 .lf) z37 (.nd .lf z38 .lf))) z39 (.nd (.nd (.nd .lf z40 .lf) z41 (.nd .lf z42 .lf)) z43 (.nd (.nd .lf z44 .lf) z45 (.nd .lf z46 .lf)))) z47 (.nd (.nd (.nd (.nd .lf z48 .lf) z49 (.nd .lf z50 .lf)) z51 (.nd (.nd .lf z52 .lf) z53 (.nd .lf z54 .lf))) z55 (.nd (.nd (.nd .lf z56 .lf) z57 (.nd .lf z58 .lf)) z59 (.nd (.nd .lf z60 .lf) z61 .lf))))) z62 (.nd (.nd (.nd (.nd (.nd (.nd .lf z63 .lf) z64 (.nd .lf z65 .lf)) z66 (.nd (.nd .lf z67 .lf) z68 (.nd .lf z69 .lf))) z70 (.nd (.nd (.nd .lf z71 .lf) z72 (.nd .lf z73 .lf)) z74 (.nd (.nd .lf z75 .lf) z76 (.nd .lf z77 .lf)))) z78 (.nd (.nd (.nd (.nd .lf z79 .lf) z80 (.nd .lf z81 .lf)) z82 (.nd (.nd .lf z83 .lf) z84 (.nd .lf z85 .lf))) z86 (.nd (.nd (.nd .lf z87 .lf) z88 (.nd .lf z89 .lf)) z90 (.nd (.nd .lf z91 .lf) z92 .lf)))) z93 (.nd (.nd (.nd (.nd (.nd .lf z94 .lf) z95 (.nd .lf z96 .lf)) z97 (.nd (.nd .lf z98 .lf) z99 (.nd .lf z100 .lf))) z101 (.nd (.nd (.nd .lf z102 .lf) z103 (.nd .lf z104 .lf)) z105 (.nd (.nd .lf z106 .lf) z107 (.nd .lf z108 .lf)))) z109 (.nd (.nd (.nd (.nd .lf z110 .lf) z111 (.nd .lf z112 .lf)) z113 (.nd (.nd .lf z114 .lf) z115 (.nd .lf z116 .lf))) z117 (.nd (.nd (.nd .lf z118 .lf) z119 (.nd .lf z120 .lf)) z121 (.nd (.nd .lf z122 .lf) z123 .lf)))))) z124 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z125 .lf) z126 (.nd .lf z127 .lf)) z128 (.nd (.nd .lf z129 .lf) z130 (.nd .lf z131 .lf))) z132 (.nd (.nd (.nd .lf z133 .lf) z134 (.nd .lf z135 .lf)) z136 (.nd (.nd .lf z137 .lf) z138 (.nd .lf z139 .lf)))) z140 (.nd (.nd (.nd (.nd .lf z141 .lf) z142 (.nd .lf z143 .lf)) z144 (.nd (.nd .lf z145 .lf) z146 (.nd .lf z147 .lf))) z148 (.nd (.nd (.nd .lf z149 .lf) z150 (.nd .lf z151 .lf)) z152 (.nd (.nd .lf z153 .lf) z154 .lf)))) z155 (.nd (.nd (.nd (.nd (.nd .lf z156 .lf) z157 (.nd .lf z158 .lf)) z159 (.nd (.nd .lf z160 .lf) z161 (.nd .lf z162 .lf))) z163 (.nd (.nd (.nd .lf z164 .lf) z165 (.nd .lf z166 .lf)) z167 (.nd (.nd .lf z168 .lf) z169 (.nd .lf z170 .lf)))) z171 (.nd (.nd (.nd (.nd .lf z172 .lf) z173 (.nd .lf z174 .lf)) z175 (.nd (.nd .lf z176 .lf) z177 (.nd .lf z178 .lf))) z179 (.nd (.nd (.nd .lf z180 .lf) z181 (.nd .lf z182 .lf)) z183 (.nd (.nd .lf z184 .lf) z185 .lf))))) z186 (.nd (.nd (.nd (.nd (.nd (.nd .lf z187 .lf) z188 (.nd .lf z189 .lf)) z190 (.nd (.nd .lf z191 .lf) z192 (.nd .lf z193 .lf))) z194 (.nd (.nd (.nd .lf z195 .lf) z196 (.nd .lf z197 .lf)) z198 (.nd (.nd .lf z199 .lf) z200 (.nd .lf z201 .lf)))) z202 (.nd (.nd (.nd (.nd .lf z203 .lf) z204 (.nd .lf z205 .lf)) z206 (.nd (.nd .lf z207 .lf) z208 (.nd .lf z209 .lf))) z210 (.nd (.nd (.nd .lf z211 .lf) z212 (.nd .lf z213 .lf)) z214 (.nd (.nd .lf z215 .lf) z216 .lf)))) z217 (.nd (.nd (.nd (.nd (.nd .lf z218 .lf) z219 (.nd .lf z220 .lf)) z221 (.nd (.nd .lf z222 .lf) z223 (.nd .lf z224 .lf))) z225 (.nd (.nd (.nd .lf z226 .lf) z227 (.nd .lf z228 .lf)) z229 (.nd (.nd .lf z230 .lf) z231 (.nd .lf z232 .lf)))) z233 (.nd (.nd (.nd (.nd .lf z234 .lf) z235 (.nd .lf z236 .lf)) z237 (.nd (.nd .lf z238 .lf) z239 (.nd .lf z240 .lf))) z241 (.nd (.nd (.nd .lf z242 .lf) z243 (.nd .lf z244 .lf)) z245 (.nd (.nd .lf z246 .lf) z247 .lf))))))) z248 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z249 .lf) z250 (.nd .lf z251 .lf)) z252 (.nd (.nd .lf z253 .lf) z254 (.nd .lf z255 .lf))) z256 (.nd (.nd (.nd .lf z257 .lf) z258 (.nd .lf z259 .lf)) z260 (.nd (.nd .lf z261 .lf) z262 (.nd .lf z263 .lf)))) z264 (.nd (.nd (.nd (.nd .lf z265 .lf) z266 (.nd .lf z267 .lf)) z268 (.nd (.nd .lf z269 .lf) z270 (.nd .lf z271 .lf))) z272 (.nd (.nd (.nd .lf z273 .lf) z274 (.nd .lf z275 .lf)) z276 (.nd (.nd .lf z277 .lf) z278 (.nd .lf z279 .lf))))) z280 (.nd (.nd (.nd (.nd (.nd .lf z281 .lf) z282 (.nd .lf z283 .lf)) z284 (.nd (.nd .lf z285 .lf) z286 (.nd .lf z287 .lf))) z288 (.nd (.nd (.nd .lf z289 .lf) z290 (.nd .lf z291 .lf)) z292 (.nd (.nd .lf z293 .lf) z294 (.nd .lf z295 .lf)))) z296 (.nd (.nd (.nd (.nd .lf z297 .lf) z298 (.nd .lf z299 .lf)) z300 (.nd (.nd .lf z301 .lf) z302 (.nd .lf z303 .lf))) z304 (.nd (.nd (.nd .lf z305 .lf) z306 (.nd .lf z307 .lf)) z308 (.nd (.nd .lf z309 .lf) z310 .lf))))) z311 (.nd (.nd (.nd (.nd (.nd (.nd .lf z312 .lf) z313 (.nd .lf z314 .lf)) z315 (.nd (.nd .lf z316 .lf) z317 (.nd .lf z318 .lf))) z319 (.nd (.nd (.nd .lf z320 .lf) z321 (.nd .lf z322 .lf)) z323 (.nd (.nd .lf z324 .lf) z325 (.nd .lf z326 .lf)))) z327 (.nd (.nd (.nd (.nd .lf z328 .lf) z329 (.nd .lf z330 .lf)) z331 (.nd (.nd .lf z332 .lf) z333 (.nd .lf z334 .lf))) z335 (.nd (.nd (.nd .lf z336 .lf) z337 (.nd .lf z338 .lf)) z339 (.nd (.nd .lf z340 .lf) z341 .lf)))) z342 (.nd (.nd (.nd (.nd (.nd .lf z343 .lf) z344 (.nd .lf z345 .lf)) z346 (.nd (.nd .lf z347 .lf) z348 (.nd .lf z349 .lf))) z350 (.nd (.nd (.nd .lf z351 .lf) z352 (.nd .lf z353 .lf)) z354 (.nd (.nd .lf z355 .lf) z356 (.nd .lf z357 .lf)))) z358 (.nd (.nd (.nd (.nd .lf z359 .lf) z360 (.nd .lf z361 .lf)) z362 (.nd (.nd .lf z363 .lf) z364 (.nd .lf z365 .lf))) z366 (.nd (.nd (.nd .lf z367 .lf) z368 (.nd .lf z369 .lf)) z370 (.nd (.nd .lf z371 .lf) z372 .lf)))))) z373 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z374 .lf) z375 (.nd .lf z376 .lf)) z377 (.nd (.nd .lf z378 .lf) z379 (.nd .lf z380 .lf))) z381 (.nd (.nd (.nd .lf z382 .lf) z383 (.nd .lf z384 .lf)) z385 (.nd (.nd .lf z386 .lf) z387 (.nd .lf z388 .lf)))) z389 (.nd (.nd (.nd (.nd .lf z390 .lf) z391 (.nd .lf z392 .lf)) z393 (.nd (.nd .lf z394 .lf) z395 (.nd .lf z396 .lf))) z397 (.nd (.nd (.nd .lf z398 .lf) z399 (.nd .lf z400 .lf)) z401 (.nd (.nd .lf z402 .lf) z403 .lf)))) z404 (.nd (.nd (.nd (.nd (.nd .lf z405 .lf) z406 (.nd .lf z407 .lf)) z408 (.nd (.nd .lf z409 .lf) z410 (.nd .lf z411 .lf))) z412 (.nd (.nd (.nd .lf z413 .lf) z414 (.nd .lf z415 .lf)) z416 (.nd (.nd .lf z417 .lf) z418 (.nd .lf z419 .lf)))) z420 (.nd (.nd (.nd (.nd .lf z421 .lf) z422 (.nd .lf z423 .lf)) z424 (.nd (.nd .lf z425 .lf) z426 (.nd .lf z427 .lf))) z428 (.nd (.nd (.nd .lf z429 .lf) z430 (.nd .lf z431 .lf)) z432 (.nd (.nd .lf z433 .lf) z434 .lf))))) z435 (.nd (.nd (.nd (.nd (.nd (.nd .lf z436 .lf) z437 (.nd .lf z438 .lf)) z439 (.nd (.nd .lf z440 .lf) z441 (.nd .lf z442 .lf))) z443 (.nd (.nd (.nd .lf z444 .lf) z445 (.nd .lf z446 .lf)) z447 (.nd (.nd .lf z448 .lf) z449 (.nd .lf z450 .lf)))) z451 (.nd (.nd (.nd (.nd .lf z452 .lf) z453 (.nd .lf z454 .lf)) z455 (.nd (.nd .lf z456 .lf) z457 (.nd .lf z458 .lf))) z459 (.nd (.nd (.nd .lf z460 .lf) z461 (.nd .lf z462 .lf)) z463 (.nd (.nd .lf z464 .lf) z465 .lf)))) z466 (.nd (.nd (.nd (.nd (.nd .lf z467 .lf) z468 (.nd .lf z469 .lf)) z470 (.nd (.nd .lf z471 .lf) z472 (.nd .lf z473 .lf))) z474 (.nd (.nd (.nd .lf z475 .lf) z476 (.nd .lf z477 .lf)) z478 (.nd (.nd .lf z479 .lf) z480 (.nd .lf z481 .lf)))) z482 (.nd (.nd (.nd (.nd .lf z483 .lf) z484 (.nd .lf z485 .lf)) z486 (.nd (.nd .lf z487 .lf) z488 (.nd .lf z489 .lf))) z490 (.nd (.nd (.nd .lf z491 .lf) z492 (.nd .lf z493 .lf)) z494 (.nd (.nd .lf z495 .lf) z496 .lf)))))))) z497 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z498 .lf) z499 (.nd .lf z500 .lf)) z501 (.nd (.nd .lf z502 .lf) z503 (.nd .lf z504 .lf))) z505 (.nd (.nd (.nd .lf z506 .lf) z507 (.nd .lf z508 .lf)) z509 (.nd (.nd .lf z510 .lf) z511 (.nd .lf z512 .lf)))) z513 (.nd (.nd (.nd (.nd .lf z514 .lf) z515 (.nd .lf z516 .lf)) z517 (.nd (.nd .lf z518 .lf) z519 (.nd .lf z520 .lf))) z521 (.nd (.nd (.nd .lf z522 .lf) z523 (.nd .lf z524 .lf)) z525 (.nd (.nd .lf z526 .lf) z527 (.nd .lf z528 .lf))))) z529 (.nd (.nd (.nd (.nd (.nd .lf z530 .lf) z531 (.nd .lf z532 .lf)) z533 (.nd (.nd .lf z534 .lf) z535 (.nd .lf z536 .lf))) z537 (.nd (.nd (.nd .lf z538 .lf) z539 (.nd .lf z540 .lf)) z541 (.nd (.nd .lf z542 .lf) z543 (.nd .lf z544 .lf)))) z545 (.nd (.nd (.nd (.nd .lf z546 .lf) z547 (.nd .lf z548 .lf)) z549 (.nd (.nd .lf z550 .lf) z551 (.nd .lf z552 .lf))) z553 (.nd (.nd (.nd .lf z554 .lf) z555 (.nd .lf z556 .lf)) z557 (.nd (.nd .lf z558 .lf) z559 .lf))))) z560 (.nd (.nd (.nd (.nd (.nd (.nd .lf z561 .lf) z562 (.nd .lf z563 .lf)) z564 (.nd (.nd .lf z565 .lf) z566 (.nd .lf z567 .lf))) z568 (.nd (.nd (.nd .lf z569 .lf) z570 (.nd .lf z571 .lf)) z572 (.nd (.nd .lf z573 .lf) z574 (.nd .lf z575 .lf)))) z576 (.nd (.nd (.nd (.nd .lf z577 .lf) z578 (.nd .lf z579 .lf)) z580 (.nd (.nd .lf z581 .lf) z582 (.nd .lf z583 .lf))) z584 (.nd (.nd (.nd .lf z585 .lf) z586 (.nd .lf z587 .lf)) z588 (.nd (.nd .lf z589 .lf) z590 .lf)))) z591 (.nd (.nd (.nd (.nd (.nd .lf z592 .lf) z593 (.nd .lf z594 .lf)) z595 (.nd (.nd .lf z596 .lf) z597 (.nd .lf z598 .lf))) z599 (.nd (.nd (.nd .lf z600 .lf) z601 (.nd .lf z602 .lf)) z603 (.nd (.nd .lf z604 .lf) z605 (.nd .lf z606 .lf)))) z607 (.nd (.nd (.nd (.nd .lf z608 .lf) z609 (.nd .lf z610 .lf)) z611 (.nd (.nd .lf z612 .lf) z613 (.nd .lf z614 .lf))) z615 (.nd (.nd (.nd .lf z616 .lf) z617 (.nd .lf z618 .lf)) z619 (.nd (.nd .lf z620 .lf) z621 .lf)))))) z622 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z623 .lf) z624 (.nd .lf z625 .lf)) z626 (.nd (.nd .lf z627 .lf) z628 (.nd .lf z629 .lf))) z630 (.nd (.nd (.nd .lf z631 .lf) z632 (.nd .lf z633 .lf)) z634 (.nd (.nd .lf z635 .lf) z636 (.nd .lf z637 .lf)))) z638 (.nd (.nd (.nd (.nd .lf z639 .lf) z640 (.nd .lf z641 .lf)) z642 (.nd (.nd .lf z643 .lf) z644 (.nd .lf z645 .lf))) z646 (.nd (.nd (.nd .lf z647 .lf) z648 (.nd .lf z649 .lf)) z650 (.nd (.nd .lf z651 .lf) z652 .lf)))) z653 (.nd (.nd (.nd (.nd (.nd .lf z654 .lf) z655 (.nd .lf z656 .lf)) z657 (.nd (.nd .lf z658 .lf) z659 (.nd .lf z660 .lf))) z661 (.nd (.nd (.nd .lf z662 .lf) z663 (.nd .lf z664 .lf)) z665 (.nd (.nd .lf z666 .lf) z667 (.nd .lf z668 .lf)))) z669 (.nd (.nd (.nd (.nd .lf z670 .lf) z671 (.nd .lf z672 .lf)) z673 (.nd (.nd .lf z674 .lf) z675 (.nd .lf z676 .lf))) z677 (.nd (.nd (.nd .lf z678 .lf) z679 (.nd .lf z680 .lf)) z681 (.nd (.nd .lf z682 .lf) z683 .lf))))) z684 (.nd (.nd (.nd (.nd (.nd (.nd .lf z685 .lf) z686 (.nd .lf z687 .lf)) z688 (.nd (.nd .lf z689 .lf) z690 (.nd .lf z691 .lf))) z692 (.nd (.nd (.nd .lf z693 .lf) z694 (.nd .lf z695 .lf)) z696 (.nd (.nd .lf z697 .lf) z698 (.nd .lf z699 .lf)))) z700 (.nd (.nd (.nd (.nd .lf z701 .lf) z702 (.nd .lf z703 .lf)) z704 (.nd (.nd .lf z705 .lf) z706 (.nd .lf z707 .lf))) z708 (.nd (.nd (.nd .lf z709 .lf) z710 (.nd .lf z711 .lf)) z712 (.nd (.nd .lf z713 .lf) z714 .lf)))) z715 (.nd (.nd (.nd (.nd (.nd .lf z716 .lf) z717 (.nd .lf z718 .lf)) z719 (.nd (.nd .lf z720 .lf) z721 (.nd .lf z722 .lf))) z723 (.nd (.nd (.nd .lf z724 .lf) z725 (.nd .lf z726 .lf)) z727 (.nd (.nd .lf z728 .lf) z729 (.nd .lf z730 .lf)))) z731 (.nd (.nd (.nd (.nd .lf z732 .lf) z733 (.nd .lf z734 .lf)) z735 (.nd (.nd .lf z736 .lf) z737 (.nd .lf z738 .lf))) z739 (.nd (.nd (.nd .lf z740 .lf) z741 (.nd .lf z742 .lf)) z743 (.nd (.nd .lf z744 .lf) z745 .lf))))))) z746 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z747 .lf) z748 (.nd .lf z749 .lf)) z750 (.nd (.nd .lf z751 .lf) z752 (.nd .lf z753 .lf))) z754 (.nd (.nd (.nd .lf z755 .lf) z756 (.nd .lf z757 .lf)) z758 (.nd (.nd .lf z759 .lf) z760 (.nd .lf z761 .lf)))) z762 (.nd (.nd (.nd (.nd .lf z763 .lf) z764 (.nd .lf z765 .lf)) z766 (.nd (.nd .lf z767 .lf) z768 (.nd .lf z769 .lf))) z770 (.nd (.nd (.nd .lf z771 .lf) z772 (.nd .lf z773 .lf)) z774 (.nd (.nd .lf z775 .lf) z776 (.nd .lf z777 .lf))))) z778 (.nd (.nd (.nd (.nd (.nd .lf z779 .lf) z780 (.nd .lf z781 .lf)) z782 (.nd (.nd .lf z783 .lf) z784 (.nd .lf z785 .lf))) z786 (.nd (.nd (.nd .lf z787 .lf) z788 (.nd .lf z789 .lf)) z790 (.nd (.nd .lf z791 .lf) z792 (.nd .lf z793 .lf)))) z794 (.nd (.nd (.nd (.nd .lf z795 .lf) z796 (.nd .lf z797 .lf)) z798 (.nd (.nd .lf z799 .lf) z800 (.nd .lf z801 .lf))) z802 (.nd (.nd (.nd .lf z803 .lf) z804 (.nd .lf z805 .lf)) z806 (.nd (.nd .lf z807 .lf) z808 .lf))))) z809 (.nd (.nd (.nd (.nd (.nd (.nd .lf z810 .lf) z811 (.nd .lf z812 .lf)) z813 (.nd (.nd .lf z814 .lf) z815 (.nd .lf z816 .lf))) z817 (.nd (.nd (.nd .lf z818 .lf) z819 (.nd .lf z820 .lf)) z821 (.nd (.nd .lf z822 .lf) z823 (.nd .lf z824 .lf)))) z825 (.nd (.nd (.nd (.nd .lf z826 .lf) z827 (.nd .lf z828 .lf)) z829 (.nd (.nd .lf z830 .lf) z831 (.nd .lf z832 .lf))) z833 (.nd (.nd (.nd .lf z834 .lf) z835 (.nd .lf z836 .lf)) z837 (.nd (.nd .lf z838 .lf) z839 .lf)))) z840 (.nd (.nd (.nd (.nd (.nd .lf z841 .lf) z842 (.nd .lf z843 .lf)) z844 (.nd (.nd .lf z845 .lf) z846 (.nd .lf z847 .lf))) z848 (.nd (.nd (.nd .lf z849 .lf) z850 (.nd .lf z851 .lf)) z852 (.nd (.nd .lf z853 .lf) z854 (.nd .lf z855 .lf)))) z856 (.nd (.nd (.nd (.nd .lf z857 .lf) z858 (.nd .lf z859 .lf)) z860 (.nd (.nd .lf z861 .lf) z862 (.nd .lf z863 .lf))) z864 (.nd (.nd (.nd .lf z865 .lf) z866 (.nd .lf z867 .lf)) z868 (.nd (.nd .lf z869 .lf) z870 .lf)))))) z871 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z872 .lf) z873 (.nd .lf z874 .lf)) z875 (.nd (.nd .lf z876 .lf) z877 (.nd .lf z878 .lf))) z879 (.nd (.nd (.nd .lf z880 .lf) z881 (.nd .lf z882 .lf)) z883 (.nd (.nd .lf z884 .lf) z885 (.nd .lf z886 .lf)))) z887 (.nd (.nd (.nd (.nd .lf z888 .lf) z889 (.nd .lf z890 .lf)) z891 (.nd (.nd .lf z892 .lf) z893 (.nd .lf z894 .lf))) z895 (.nd (.nd (.nd .lf z896 .lf) z897 (.nd .lf z898 .lf)) z899 (.nd (.nd .lf z900 .lf) z901 .lf)))) z902 (.nd (.nd (.nd (.nd (.nd .lf z903 .lf) z904 (.nd .lf z905 .lf)) z906 (.nd (.nd .lf z907 .lf) z908 (.nd .lf z909 .lf))) z910 (.nd (.nd (.nd .lf z911 .lf) z912 (.nd .lf z913 .lf)) z914 (.nd (.nd .lf z915 .lf) z916 (.nd .lf z917 .lf)))) z918 (.nd (.nd (.nd (.nd .lf z919 .lf) z920 (.nd .lf z921 .lf)) z922 (.nd (.nd .lf z923 .lf) z924 (.nd .lf z925 .lf))) z926 (.nd (.nd (.nd .lf z927 .lf) z928 (.nd .lf z929 .lf)) z930 (.nd (.nd .lf z931 .lf) z932 .lf))))) z933 (.nd (.nd (.nd (.nd (.nd (.nd .lf z934 .lf) z935 (.nd .lf z936 .lf)) z937 (.nd (.nd .lf z938 .lf) z939 (.nd .lf z940 .lf))) z941 (.nd (.nd (.nd .lf z942 .lf) z943 (.nd .lf z944 .lf)) z945 (.nd (.nd .lf z946 .lf) z947 (.nd .lf z948 .lf)))) z949 (.nd (.nd (.nd (.nd .lf z950 .lf) z951 (.nd .lf z952 .lf)) z953 (.nd (.nd .lf z954 .lf) z955 (.nd .lf z956 .lf))) z957 (.nd (.nd (.nd .lf z958 .lf) z959 (.nd .lf z960 .lf)) z961 (.nd (.nd .lf z962 .lf) z963 .lf)))) z964 (.nd (.nd (.nd (.nd (.nd .lf z965 .lf) z966 (.nd .lf z967 .lf)) z968 (.nd (.nd .lf z969 .lf) z970 (.nd .lf z971 .lf))) z972 (.nd (.nd (.nd .lf z973 .lf) z974 (.nd .lf z975 .lf)) z976 (.nd (.nd .lf z977 .lf) z978 (.nd .lf z979 .lf)))) z980 (.nd (.nd (.nd (.nd .lf z981 .lf) z982 (.nd .lf z983 .lf)) z984 (.nd (.nd .lf z985 .lf) z986 (.nd .lf z987 .lf))) z988 (.nd (.nd (.nd .lf z989 .lf) z990 (.nd .lf z991 .lf)) z992 (.nd (.nd .lf z993 .lf) z994 .lf))))))))) z995 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z996 .lf) z997 (.nd .lf z998 .lf)) z999 (.nd (.nd .lf z1000 .lf) z1001 (.nd .lf z1002 .lf))) z1003 (.nd (.nd (.nd .lf z1004 .lf) z1005 (.nd .lf z1006 .lf)) z1007 (.nd (.nd .lf z1008 .lf) z1009 (.nd .lf z1010 .lf)))) z1011 (.nd (.nd (.nd (.nd .lf z1012 .lf) z1013 (.nd .lf z1014 .lf)) z1015 (.nd (.nd .lf z1016 .lf) z1017 (.nd .lf z1018 .lf))) z1019 (.nd (.nd (.nd .lf z1020 .lf) z1021 (.nd .lf z1022 .lf)) z1023 (.nd (.nd .lf z1024 .lf) z1025 (.nd .lf z1026 .lf))))) z1027 (.nd (.nd (.nd (.nd (.nd .lf z1028 .lf) z1029 (.nd .lf z1030 .lf)) z1031 (.nd (.nd .lf z1032 .lf) z1033 (.nd .lf z1034 .lf))) z1035 (.nd (.nd (.nd .lf z1036 .lf) z1037 (.nd .lf z1038 .lf)) z1039 (.nd (.nd .lf z1040 .lf) z1041 (.nd .lf z1042 .lf)))) z1043 (.nd (.nd (.nd (.nd .lf z1044 .lf) z1045 (.nd .lf z1046 .lf)) z1047 (.nd (.nd .lf z1048 .lf) z1049 (.nd .lf z1050 .lf))) z1051 (.nd (.nd (.nd .lf z1052 .lf) z1053 (.nd .lf z1054 .lf)) z1055 (.nd (.nd .lf z1056 .lf) z1057 .lf))))) z1058 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1059 .lf) z1060 (.nd .lf z1061 .lf)) z1062 (.nd (.nd .lf z1063 .lf) z1064 (.nd .lf z1065 .lf))) z1066 (.nd (.nd (.nd .lf z1067 .lf) z1068 (.nd .lf z1069 .lf)) z1070 (.nd (.nd .lf z1071 .lf) z1072 (.nd .lf z1073 .lf)))) z1074 (.nd (.nd (.nd (.nd .lf z1075 .lf) z1076 (.nd .lf z1077 .lf)) z1078 (.nd (.nd .lf z1079 .lf) z1080 (.nd .lf z1081 .lf))) z1082 (.nd (.nd (.nd .lf z1083 .lf) z1084 (.nd .lf z1085 .lf)) z1086 (.nd (.nd .lf z1087 .lf) z1088 .lf)))) z1089 (.nd (.nd (.nd (.nd (.nd .lf z1090 .lf) z1091 (.nd .lf z1092 .lf)) z1093 (.nd (.nd .lf z1094 .lf) z1095 (.nd .lf z1096 .lf))) z1097 (.nd (.nd (.nd .lf z1098 .lf) z1099 (.nd .lf z1100 .lf)) z1101 (.nd (.nd .lf z1102 .lf) z1103 (.nd .lf z1104 .lf)))) z1105 (.nd (.nd (.nd (.nd .lf z1106 .lf) z1107 (.nd .lf z1108 .lf)) z1109 (.nd (.nd .lf z1110 .lf) z1111 (.nd .lf z1112 .lf))) z1113 (.nd (.nd (.nd .lf z1114 .lf) z1115 (.nd .lf z1116 .lf)) z1117 (.nd (.nd .lf z1118 .lf) z1119 .lf)))))) z1120 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1121 .lf) z1122 (.nd .lf z1123 .lf)) z1124 (.nd (.nd .lf z1125 .lf) z1126 (.nd .lf z1127 .lf))) z1128 (.nd (.nd (.nd .lf z1129 .lf) z1130 (.nd .lf z1131 .lf)) z1132 (.nd (.nd .lf z1133 .lf) z1134 (.nd .lf z1135 .lf)))) z1136 (.nd (.nd (.nd (.nd .lf z1137 .lf) z1138 (.nd .lf z1139 .lf)) z1140 (.nd (.nd .lf z1141 .lf) z1142 (.nd .lf z1143 .lf))) z1144 (.nd (.nd (.nd .lf z1145 .lf) z1146 (.nd .lf z1147 .lf)) z1148 (.nd (.nd .lf z1149 .lf) z1150 .lf)))) z1151 (.nd (.nd (.nd (.nd (.nd .lf z1152 .lf) z1153 (.nd .lf z1154 .lf)) z1155 (.nd (.nd .lf z1156 .lf) z1157 (.nd .lf z1158 .lf))) z1159 (.nd (.nd (.nd .lf z1160 .lf) z1161 (.nd .lf z1162 .lf)) z1163 (.nd (.nd .lf z1164 .lf) z1165 (.nd .lf z1166 .lf)))) z1167 (.nd (.nd (.nd (.nd .lf z1168 .lf) z1169 (.nd .lf z1170 .lf)) z1171 (.nd (.nd .lf z1172 .lf) z1173 (.nd .lf z1174 .lf))) z1175 (.nd (.nd (.nd .lf z1176 .lf) z1177 (.nd .lf z1178 .lf)) z1179 (.nd (.nd .lf z1180 .lf) z1181 .lf))))) z1182 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1183 .lf) z1184 (.nd .lf z1185 .lf)) z1186 (.nd (.nd .lf z1187 .lf) z1188 (.nd .lf z1189 .lf))) z1190 (.nd (.nd (.nd .lf z1191 .lf) z1192 (.nd .lf z1193 .lf)) z1194 (.nd (.nd .lf z1195 .lf) z1196 (.nd .lf z1197 .lf)))) z1198 (.nd (.nd (.nd (.nd .lf z1199 .lf) z1200 (.nd .lf z1201 .lf)) z1202 (.nd (.nd .lf z1203 .lf) z1204 (.nd .lf z1205 .lf))) z1206 (.nd (.nd (.nd .lf z1207 .lf) z1208 (.nd .lf z1209 .lf)) z1210 (.nd (.nd .lf z1211 .lf) z1212 .lf)))) z1213 (.nd (.nd (.nd (.nd (.nd .lf z1214 .lf) z1215 (.nd .lf z1216 .lf)) z1217 (.nd (.nd .lf z1218 .lf) z1219 (.nd .lf z1220 .lf))) z1221 (.nd (.nd (.nd .lf z1222 .lf) z1223 (.nd .lf z1224 .lf)) z1225 (.nd (.nd .lf z1226 .lf) z1227 (.nd .lf z1228 .lf)))) z1229 (.nd (.nd (.nd (.nd .lf z1230 .lf) z1231 (.nd .lf z1232 .lf)) z1233 (.nd (.nd .lf z1234 .lf) z1235 (.nd .lf z1236 .lf))) z1237 (.nd (.nd (.nd .lf z1238 .lf) z1239 (.nd .lf z1240 .lf)) z1241 (.nd (.nd .lf z1242 .lf) z1243 .lf))))))) z1244 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1245 .lf) z1246 (.nd .lf z1247 .lf)) z1248 (.nd (.nd .lf z1249 .lf) z1250 (.nd .lf z1251 .lf))) z1252 (.nd (.nd (.nd .lf z1253 .lf) z1254 (.nd .lf z1255 .lf)) z1256 (.nd (.nd .lf z1257 .lf) z1258 (.nd .lf z1259 .lf)))) z1260 (.nd (.nd (.nd (.nd .lf z1261 .lf) z1262 (.nd .lf z1263 .lf)) z1264 (.nd (.nd .lf z1265 .lf) z1266 (.nd .lf z1267 .lf))) z1268 (.nd (.nd (.nd .lf z1269 .lf) z1270 (.nd .lf z1271 .lf)) z1272 (.nd (.nd .lf z1273 .lf) z1274 (.nd .lf z1275 .lf))))) z1276 (.nd (.nd (.nd (.nd (.nd .lf z1277 .lf) z1278 (.nd .lf z1279 .lf)) z1280 (.nd (.nd .lf z1281 .lf) z1282 (.nd .lf z1283 .lf))) z1284 (.nd (.nd (.nd .lf z1285 .lf) z1286 (.nd .lf z1287 .lf)) z1288 (.nd (.nd .lf z1289 .lf) z1290 (.nd .lf z1291 .lf)))) z1292 (.nd (.nd (.nd (.nd .lf z1293 .lf) z1294 (.nd .lf z1295 .lf)) z1296 (.nd (.nd .lf z1297 .lf) z1298 (.nd .lf z1299 .lf))) z1300 (.nd (.nd (.nd .lf z1301 .lf) z1302 (.nd .lf z1303 .lf)) z1304 (.nd (.nd .lf z1305 .lf) z1306 .lf))))) z1307 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1308 .lf) z1309 (.nd .lf z1310 .lf)) z1311 (.nd (.nd .lf z1312 .lf) z1313 (.nd .lf z1314 .lf))) z1315 (.nd (.nd (.nd .lf z1316 .lf) z1317 (.nd .lf z1318 .lf)) z1319 (.nd (.nd .lf z1320 .lf) z1321 (.nd .lf z1322 .lf)))) z1323 (.nd (.nd (.nd (.nd .lf z1324 .lf) z1325 (.nd .lf z1326 .lf)) z1327 (.nd (.nd .lf z1328 .lf) z1329 (.nd .lf z1330 .lf))) z1331 (.nd (.nd (.nd .lf z1332 .lf) z1333 (.nd .lf z1334 .lf)) z1335 (.nd (.nd .lf z1336 .lf) z1337 .lf)))) z1338 (.nd (.nd (.nd (.nd (.nd .lf z1339 .lf) z1340 (.nd .lf z1341 .lf)) z1342 (.nd (.nd .lf z1343 .lf) z1344 (.nd .lf z1345 .lf))) z1346 (.nd (.nd (.nd .lf z1347 .lf) z1348 (.nd .lf z1349 .lf)) z1350 (.nd (.nd .lf z1351 .lf) z1352 (.nd .lf z1353 .lf)))) z1354 (.nd (.nd (.nd (.nd .lf z1355 .lf) z1356 (.nd .lf z1357 .lf)) z1358 (.nd (.nd .lf z1359 .lf) z1360 (.nd .lf z1361 .lf))) z1362 (.nd (.nd (.nd .lf z1363 .lf) z1364 (.nd .lf z1365 .lf)) z1366 (.nd (.nd .lf z1367 .lf) z1368 .lf)))))) z1369 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1370 .lf) z1371 (.nd .lf z1372 .lf)) z1373 (.nd (.nd .lf z1374 .lf) z1375 (.nd .lf z1376 .lf))) z1377 (.nd (.nd (.nd .lf z1378 .lf) z1379 (.nd .lf z1380 .lf)) z1381 (.nd (.nd .lf z1382 .lf) z1383 (.nd .lf z1384 .lf)))) z1385 (.nd (.nd (.nd (.nd .lf z1386 .lf) z1387 (.nd .lf z1388 .lf)) z1389 (.nd (.nd .lf z1390 .lf) z1391 (.nd .lf z1392 .lf))) z1393 (.nd (.nd (.nd .lf z1394 .lf) z1395 (.nd .lf z1396 .lf)) z1397 (.nd (.nd .lf z1398 .lf) z1399 .lf)))) z1400 (.nd (.nd (.nd (.nd (.nd .lf z1401 .lf) z1402 (.nd .lf z1403 .lf)) z1404 (.nd (.nd .lf z1405 .lf) z1406 (.nd .lf z1407 .lf))) z1408 (.nd (.nd (.nd .lf z1409 .lf) z1410 (.nd .lf z1411 .lf)) z1412 (.nd (.nd .lf z1413 .lf) z1414 (.nd .lf z1415 .lf)))) z1416 (.nd (.nd (.nd (.nd .lf z1417 .lf) z1418 (.nd .lf z1419 .lf)) z1420 (.nd (.nd .lf z1421 .lf) z1422 (.nd .lf z1423 .lf))) z1424 (.nd (.nd (.nd .lf z1425 .lf) z1426 (.nd .lf z1427 .lf)) z1428 (.nd (.nd .lf z1429 .lf) z1430 .lf))))) z1431 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1432 .lf) z1433 (.nd .lf z1434 .lf)) z1435 (.nd (.nd .lf z1436 .lf) z1437 (.nd .lf z1438 .lf))) z1439 (.nd (.nd (.nd .lf z1440 .lf) z1441 (.nd .lf z1442 .lf)) z1443 (.nd (.nd .lf z1444 .lf) z1445 (.nd .lf z1446 .lf)))) z1447 (.nd (.nd (.nd (.nd .lf z1448 .lf) z1449 (.nd .lf z1450 .lf)) z1451 (.nd (.nd .lf z1452 .lf) z1453 (.nd .lf z1454 .lf))) z1455 (.nd (.nd (.nd .lf z1456 .lf) z1457 (.nd .lf z1458 .lf)) z1459 (.nd (.nd .lf z1460 .lf) z1461 .lf)))) z1462 (.nd (.nd (.nd (.nd (.nd .lf z1463 .lf) z1464 (.nd .lf z1465 .lf)) z1466 (.nd (.nd .lf z1467 .lf) z1468 (.nd .lf z1469 .lf))) z1470 (.nd (.nd (.nd .lf z1471 .lf) z1472 (.nd .lf z1473 .lf)) z1474 (.nd (.nd .lf z1475 .lf) z1476 (.nd .lf z1477 .lf)))) z1478 (.nd (.nd (.nd (.nd .lf z1479 .lf) z1480 (.nd .lf z1481 .lf)) z1482 (.nd (.nd .lf z1483 .lf) z1484 (.nd .lf z1485 .lf))) z1486 (.nd (.nd (.nd .lf z1487 .lf) z1488 (.nd .lf z1489 .lf)) z1490 (.nd (.nd .lf z1491 .lf) z1492 .lf)))))))) z1493 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1494 .lf) z1495 (.nd .lf z1496 .lf)) z1497 (.nd (.nd .lf z1498 .lf) z1499 (.nd .lf z1500 .lf))) z1501 (.nd (.nd (.nd .lf z1502 .lf) z1503 (.nd .lf z1504 .lf)) z1505 (.nd (.nd .lf z1506 .lf) z1507 (.nd .lf z1508 .lf)))) z1509 (.nd (.nd (.nd (.nd .lf z1510 .lf) z1511 (.nd .lf z1512 .lf)) z1513 (.nd (.nd .lf z1514 .lf) z1515 (.nd .lf z1516 .lf))) z1517 (.nd (.nd (.nd .lf z1518 .lf) z1519 (.nd .lf z1520 .lf)) z1521 (.nd (.nd .lf z1522 .lf) z1523 (.nd .lf z1524 .lf))))) z1525 (.nd (.nd (.nd (.nd (.nd .lf z1526 .lf) z1527 (.nd .lf z1528 .lf)) z1529 (.nd (.nd .lf z1530 .lf) z1531 (.nd .lf z1532 .lf))) z1533 (.nd (.nd (.nd .lf z1534 .lf) z1535 (.nd .lf z1536 .lf)) z1537 (.nd (.nd .lf z1538 .lf) z1539 (.nd .lf z1540 .lf)))) z1541 (.nd (.nd (.nd (.nd .lf z1542 .lf) z1543 (.nd .lf z1544 .lf)) z1545 (.nd (.nd .lf z1546 .lf) z1547 (.nd .lf z1548 .lf))) z1549 (.nd (.nd (.nd .lf z1550 .lf) z1551 (.nd .lf z1552 .lf)) z1553 (.nd (.nd .lf z1554 .lf) z1555 .lf))))) z1556 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1557 .lf) z1558 (.nd .lf z1559 .lf)) z1560 (.nd (.nd .lf z1561 .lf) z1562 (.nd .lf z1563 .lf))) z1564 (.nd (.nd (.nd .lf z1565 .lf) z1566 (.nd .lf z1567 .lf)) z1568 (.nd (.nd .lf z1569 .lf) z1570 (.nd .lf z1571 .lf)))) z1572 (.nd (.nd (.nd (.nd .lf z1573 .lf) z1574 (.nd .lf z1575 .lf)) z1576 (.nd (.nd .lf z1577 .lf) z1578 (.nd .lf z1579 .lf))) z1580 (.nd (.nd (.nd .lf z1581 .lf) z1582 (.nd .lf z1583 .lf)) z1584 (.nd (.nd .lf z1585 .lf) z1586 .lf)))) z1587 (.nd (.nd (.nd (.nd (.nd .lf z1588 .lf) z1589 (.nd .lf z1590 .lf)) z1591 (.nd (.nd .lf z1592 .lf) z1593 (.nd .lf z1594 .lf))) z1595 (.nd (.nd (.nd .lf z1596 .lf) z1597 (.nd .lf z1598 .lf)) z1599 (.nd (.nd .lf z1600 .lf) z1601 (.nd .lf z1602 .lf)))) z1603 (.nd (.nd (.nd (.nd .lf z1604 .lf) z1605 (.nd .lf z1606 .lf)) z1607 (.nd (.nd .lf z1608 .lf) z1609 (.nd .lf z1610 .lf))) z1611 (.nd (.nd (.nd .lf z1612 .lf) z1613 (.nd .lf z1614 .lf)) z1615 (.nd (.nd .lf z1616 .lf) z1617 .lf)))))) z1618 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1619 .lf) z1620 (.nd .lf z1621 .lf)) z1622 (.nd (.nd .lf z1623 .lf) z1624 (.nd .lf z1625 .lf))) z1626 (.nd (.nd (.nd .lf z1627 .lf) z1628 (.nd .lf z1629 .lf)) z1630 (.nd (.nd .lf z1631 .lf) z1632 (.nd .lf z1633 .lf)))) z1634 (.nd (.nd (.nd (.nd .lf z1635 .lf) z1636 (.nd .lf z1637 .lf)) z1638 (.nd (.nd .lf z1639 .lf) z1640 (.nd .lf z1641 .lf))) z1642 (.nd (.nd (.nd .lf z1643 .lf) z1644 (.nd .lf z1645 .lf)) z1646 (.nd (.nd .lf z1647 .lf) z1648 .lf)))) z1649 (.nd (.nd (.nd (.nd (.nd .lf z1650 .lf) z1651 (.nd .lf z1652 .lf)) z1653 (.nd (.nd .lf z1654 .lf) z1655 (.nd .lf z1656 .lf))) z1657 (.nd (.nd (.nd .lf z1658 .lf) z1659 (.nd .lf z1660 .lf)) z1661 (.nd (.nd .lf z1662 .lf) z1663 (.nd .lf z1664 .lf)))) z1665 (.nd (.nd (.nd (.nd .lf z1666 .lf) z1667 (.nd .lf z1668 .lf)) z1669 (.nd (.nd .lf z1670 .lf) z1671 (.nd .lf z1672 .lf))) z1673 (.nd (.nd (.nd .lf z1674 .lf) z1675 (.nd .lf z1676 .lf)) z1677 (.nd (.nd .lf z1678 .lf) z1679 .lf))))) z1680 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1681 .lf) z1682 (.nd .lf z1683 .lf)) z1684 (.nd (.nd .lf z1685 .lf) z1686 (.nd .lf z1687 .lf))) z1688 (.nd (.nd (.nd .lf z1689 .lf) z1690 (.nd .lf z1691 .lf)) z1692 (.nd (.nd .lf z1693 .lf) z1694 (.nd .lf z1695 .lf)))) z1696 (.nd (.nd (.nd (.nd .lf z1697 .lf) z1698 (.nd .lf z1699 .lf)) z1700 (.nd (.nd .lf z1701 .lf) z1702 (.nd .lf z1703 .lf))) z1704 (.nd (.nd (.nd .lf z1705 .lf) z1706 (.nd .lf z1707 .lf)) z1708 (.nd (.nd .lf z1709 .lf) z1710 .lf)))) z1711 (.nd (.nd (.nd (.nd (.nd .lf z1712 .lf) z1713 (.nd .lf z1714 .lf)) z1715 (.nd (.nd .lf z1716 .lf) z1717 (.nd .lf z1718 .lf))) z1719 (.nd (.nd (.nd .lf z1720 .lf) z1721 (.nd .lf z1722 .lf)) z1723 (.nd (.nd .lf z1724 .lf) z1725 (.nd .lf z1726 .lf)))) z1727 (.nd (.nd (.nd (.nd .lf z1728 .lf) z1729 (.nd .lf z1730 .lf)) z1731 (.nd (.nd .lf z1732 .lf) z1733 (.nd .lf z1734 .lf))) z1735 (.nd (.nd (.nd .lf z1736 .lf) z1737 (.nd .lf z1738 .lf)) z1739 (.nd (.nd .lf z1740 .lf) z1741 .lf))))))) z1742 (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1743 .lf) z1744 (.nd .lf z1745 .lf)) z1746 (.nd (.nd .lf z1747 .lf) z1748 (.nd .lf z1749 .lf))) z1750 (.nd (.nd (.nd .lf z1751 .lf) z1752 (.nd .lf z1753 .lf)) z1754 (.nd (.nd .lf z1755 .lf) z1756 (.nd .lf z1757 .lf)))) z1758 (.nd (.nd (.nd (.nd .lf z1759 .lf) z1760 (.nd .lf z1761 .lf)) z1762 (.nd (.nd .lf z1763 .lf) z1764 (.nd .lf z1765 .lf))) z1766 (.nd (.nd (.nd .lf z1767 .lf) z1768 (.nd .lf z1769 .lf)) z1770 (.nd (.nd .lf z1771 .lf) z1772 (.nd .lf z1773 .lf))))) z1774 (.nd (.nd (.nd (.nd (.nd .lf z1775 .lf) z1776 (.nd .lf z1777 .lf)) z1778 (.nd (.nd .lf z1779 .lf) z1780 (.nd .lf z1781 .lf))) z1782 (.nd (.nd (.nd .lf z1783 .lf) z1784 (.nd .lf z1785 .lf)) z1786 (.nd (.nd .lf z1787 .lf) z1788 (.nd .lf z1789 .lf)))) z1790 (.nd (.nd (.nd (.nd .lf z1791 .lf) z1792 (.nd .lf z1793 .lf)) z1794 (.nd (.nd .lf z1795 .lf) z1796 (.nd .lf z1797 .lf))) z1798 (.nd (.nd (.nd .lf z1799 .lf) z1800 (.nd .lf z1801 .lf)) z1802 (.nd (.nd .lf z1803 .lf) z1804 .lf))))) z1805 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1806 .lf) z1807 (.nd .lf z1808 .lf)) z1809 (.nd (.nd .lf z1810 .lf) z1811 (.nd .lf z1812 .lf))) z1813 (.nd (.nd (.nd .lf z1814 .lf) z1815 (.nd .lf z1816 .lf)) z1817 (.nd (.nd .lf z1818 .lf) z1819 (.nd .lf z1820 .lf)))) z1821 (.nd (.nd (.nd (.nd .lf z1822 .lf) z1823 (.nd .lf z1824 .lf)) z1825 (.nd (.nd .lf z1826 .lf) z1827 (.nd .lf z1828 .lf))) z1829 (.nd (.nd (.nd .lf z1830 .lf) z1831 (.nd .lf z1832 .lf)) z1833 (.nd (.nd .lf z1834 .lf) z1835 .lf)))) z1836 (.nd (.nd (.nd (.nd (.nd .lf z1837 .lf) z1838 (.nd .lf z1839 .lf)) z1840 (.nd (.nd .lf z1841 .lf) z1842 (.nd .lf z1843 .lf))) z1844 (.nd (.nd (.nd .lf z1845 .lf) z1846 (.nd .lf z1847 .lf)) z1848 (.nd (.nd .lf z1849 .lf) z1850 (.nd .lf z1851 .lf)))) z1852 (.nd (.nd (.nd (.nd .lf z1853 .lf) z1854 (.nd .lf z1855 .lf)) z1856 (.nd (.nd .lf z1857 .lf) z1858 (.nd .lf z1859 .lf))) z1860 (.nd (.nd (.nd .lf z1861 .lf) z1862 (.nd .lf z1863 .lf)) z1864 (.nd (.nd .lf z1865 .lf) z1866 .lf)))))) z1867 (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf z1868 .lf) z1869 (.nd .lf z1870 .lf)) z1871 (.nd (.nd .lf z1872 .lf) z1873 (.nd .lf z1874 .lf))) z1875 (.nd (.nd (.nd .lf z1876 .lf) z1877 (.nd .lf z1878 .lf)) z1879 (.nd (.nd .lf z1880 .lf) z1881 (.nd .lf z1882 .lf)))) z1883 (.nd (.nd (.nd (.nd .lf z1884 .lf) z1885 (.nd .lf z1886 .lf)) z1887 (.nd (.nd .lf z1888 .lf) z1889 (.nd .lf z1890 .lf))) z1891 (.nd (.nd (.nd .lf z1892 .lf) z1893 (.nd .lf z1894 .lf)) z1895 (.nd (.nd .lf z1896 .lf) z1897 .lf)))) z1898 (.nd (.nd (.nd (.nd (.nd .lf z1899 .lf) z1900 (.nd .lf z1901 .lf)) z1902 (.nd (.nd .lf z1903 .lf) z1904 (.nd .lf z1905 .lf))) z1906 (.nd (.nd (.nd .lf z1907 .lf) z1908 (.nd .lf z1909 .lf)) z1910 (.nd (.nd .lf z1911 .lf) z1912 (.nd .lf z1913 .lf)))) z1914 (.nd (.nd (.nd (.nd .lf z1915 .lf) z1916 (.nd .lf z1917 .lf)) z1918 (.nd (.nd .lf z1919 .lf) z1920 (.nd .lf z1921 .lf))) z1922 (.nd (.nd (.nd .lf z1923 .lf) z1924 (.nd .lf z1925 .lf)) z1926 (.nd (.nd .lf z1927 .lf) z1928 .lf))))) z1929 (.nd (.nd (.nd (.nd (.nd (.nd .lf z1930 .lf) z1931 (.nd .lf z1932 .lf)) z1933 (.nd (.nd .lf z1934 .lf) z1935 (.nd .lf z1936 .lf))) z1937 (.nd (.nd (.nd .lf z1938 .lf) z1939 (.nd .lf z1940 .lf)) z1941 (.nd (.nd .lf z1942 .lf) z1943 (.nd .lf z1944 .lf)))) z1945 (.nd (.nd (.nd (.nd .lf z1946 .lf) z1947 (.nd .lf z1948 .lf)) z1949 (.nd (.nd .lf z1950 .lf) z1951 (.nd .lf z1952 .lf))) z1953 (.nd (.nd (.nd .lf z1954 .lf) z1955 (.nd .lf z1956 .lf)) z1957 (.nd (.nd .lf z1958 .lf) z1959 .lf)))) z1960 (.nd (.nd (.nd (.nd (.nd .lf z1961 .lf) z1962 (.nd .lf z1963 .lf)) z1964 (.nd (.nd .lf z1965 .lf) z1966 (.nd .lf z1967 .lf))) z1968 (.nd (.nd (.nd .lf z1969 .lf) z1970 (.nd .lf z1971 .lf)) z1972 (.nd (.nd .lf z1973 .lf) z1974 (.nd .lf z1975 .lf)))) z1976 (.nd (.nd (.nd (.nd .lf z1977 .lf) z1978 (.nd .lf z1979 .lf)) z1980 (.nd (.nd .lf z1981 .lf) z1982 (.nd .lf z1983 .lf))) z1984 (.nd (.nd (.nd .lf z1985 .lf) z1986 (.nd .lf z1987 .lf)) z1988 (.nd (.nd .lf z1989 .lf) z1990 .lf))))))))))
def P_ := stepOK 33554431 Y_ PD_ PM_ G_ T_
def b0 : List (List Nat × List (Nat × Nat)) := [(z0,[]),(z1,[]),(z2,[]),(z3,[]),(z4,[]),(z5,[]),(z6,[]),(z7,[]),(z8,[]),(z9,[]),(z10,[]),(z11,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k0 : b0.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b1 : List (List Nat × List (Nat × Nat)) := [(z12,[]),(z13,[]),(z14,[]),(z15,[]),(z16,[(96,1)]),(z17,[(96,1)]),(z18,[(96,1)]),(z19,[(72,1),(128,1)]),(z20,[]),(z21,[]),(z22,[]),(z23,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1 : b1.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b2 : List (List Nat × List (Nat × Nat)) := [(z24,[]),(z25,[]),(z26,[]),(z27,[]),(z28,[]),(z29,[]),(z30,[]),(z31,[]),(z32,[]),(z33,[]),(z34,[]),(z35,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k2 : b2.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b3 : List (List Nat × List (Nat × Nat)) := [(z36,[]),(z37,[]),(z38,[]),(z39,[]),(z40,[]),(z41,[]),(z42,[(96,1)]),(z43,[]),(z44,[]),(z45,[]),(z46,[]),(z47,[(96,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k3 : b3.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b4 : List (List Nat × List (Nat × Nat)) := [(z48,[]),(z49,[]),(z50,[(96,1)]),(z51,[]),(z52,[]),(z53,[]),(z54,[(80,0)]),(z55,[]),(z56,[]),(z57,[]),(z58,[]),(z59,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k4 : b4.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b5 : List (List Nat × List (Nat × Nat)) := [(z60,[]),(z61,[]),(z62,[]),(z63,[]),(z64,[]),(z65,[]),(z66,[]),(z67,[]),(z68,[]),(z69,[]),(z70,[]),(z71,[(56,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k5 : b5.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b6 : List (List Nat × List (Nat × Nat)) := [(z72,[]),(z73,[]),(z74,[]),(z75,[]),(z76,[(128,1)]),(z77,[]),(z78,[(72,1)]),(z79,[]),(z80,[]),(z81,[]),(z82,[(104,1)]),(z83,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k6 : b6.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b7 : List (List Nat × List (Nat × Nat)) := [(z84,[]),(z85,[]),(z86,[]),(z87,[]),(z88,[]),(z89,[]),(z90,[]),(z91,[]),(z92,[]),(z93,[]),(z94,[]),(z95,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k7 : b7.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b8 : List (List Nat × List (Nat × Nat)) := [(z96,[]),(z97,[]),(z98,[]),(z99,[]),(z100,[]),(z101,[]),(z102,[]),(z103,[]),(z104,[]),(z105,[]),(z106,[]),(z107,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k8 : b8.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b9 : List (List Nat × List (Nat × Nat)) := [(z108,[]),(z109,[]),(z110,[]),(z111,[]),(z112,[]),(z113,[]),(z114,[]),(z115,[]),(z116,[]),(z117,[]),(z118,[]),(z119,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k9 : b9.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b10 : List (List Nat × List (Nat × Nat)) := [(z120,[]),(z121,[]),(z122,[]),(z123,[]),(z124,[]),(z125,[]),(z126,[]),(z127,[]),(z128,[(96,1)]),(z129,[]),(z130,[]),(z131,[(96,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10 : b10.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b11 : List (List Nat × List (Nat × Nat)) := [(z132,[]),(z133,[]),(z134,[(72,1),(96,1),(168,1)]),(z135,[(72,1),(128,1)]),(z136,[(72,1),(128,1)]),(z137,[(72,1),(128,1)]),(z138,[(128,1)]),(z139,[(112,0),(128,1)]),(z140,[(96,1),(128,1)]),(z141,[(128,1)]),(z142,[(96,1),(128,1)]),(z143,[(128,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k11 : b11.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b12 : List (List Nat × List (Nat × Nat)) := [(z144,[(112,0),(128,2)]),(z145,[(128,1)]),(z146,[(72,1),(128,1)]),(z147,[]),(z148,[(168,1)]),(z149,[]),(z150,[(96,1),(168,1)]),(z151,[(96,1)]),(z152,[(128,1)]),(z153,[(72,1)]),(z154,[(72,1)]),(z155,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12 : b12.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b13 : List (List Nat × List (Nat × Nat)) := [(z156,[(112,2)]),(z157,[(128,1)]),(z158,[(128,1)]),(z159,[]),(z160,[]),(z161,[]),(z162,[]),(z163,[(96,1),(168,1)]),(z164,[(184,0)]),(z165,[(112,2)]),(z166,[]),(z167,[(112,2)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13 : b13.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b14 : List (List Nat × List (Nat × Nat)) := [(z168,[(112,2)]),(z169,[(144,1)]),(z170,[(96,1),(168,1)]),(z171,[(96,1)]),(z172,[(184,1)]),(z173,[]),(z174,[]),(z175,[(184,1)]),(z176,[]),(z177,[]),(z178,[(184,1)]),(z179,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k14 : b14.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b15 : List (List Nat × List (Nat × Nat)) := [(z180,[]),(z181,[]),(z182,[]),(z183,[]),(z184,[]),(z185,[(108,1)]),(z186,[(96,1),(168,1)]),(z187,[(96,1)]),(z188,[]),(z189,[]),(z190,[]),(z191,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k15 : b15.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b16 : List (List Nat × List (Nat × Nat)) := [(z192,[]),(z193,[]),(z194,[]),(z195,[]),(z196,[(140,1)]),(z197,[]),(z198,[]),(z199,[]),(z200,[]),(z201,[]),(z202,[]),(z203,[(76,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k16 : b16.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b17 : List (List Nat × List (Nat × Nat)) := [(z204,[]),(z205,[(128,1)]),(z206,[]),(z207,[]),(z208,[(128,1)]),(z209,[]),(z210,[(112,0)]),(z211,[]),(z212,[]),(z213,[]),(z214,[(128,1)]),(z215,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k17 : b17.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b18 : List (List Nat × List (Nat × Nat)) := [(z216,[]),(z217,[(128,1)]),(z218,[]),(z219,[]),(z220,[]),(z221,[(112,0)]),(z222,[]),(z223,[]),(z224,[]),(z225,[]),(z226,[]),(z227,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k18 : b18.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b19 : List (List Nat × List (Nat × Nat)) := [(z228,[]),(z229,[]),(z230,[]),(z231,[]),(z232,[]),(z233,[]),(z234,[]),(z235,[]),(z236,[]),(z237,[]),(z238,[]),(z239,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k19 : b19.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b20 : List (List Nat × List (Nat × Nat)) := [(z240,[]),(z241,[]),(z242,[]),(z243,[]),(z244,[]),(z245,[]),(z246,[]),(z247,[]),(z248,[]),(z249,[]),(z250,[]),(z251,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k20 : b20.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b21 : List (List Nat × List (Nat × Nat)) := [(z252,[(128,1)]),(z253,[]),(z254,[]),(z255,[]),(z256,[]),(z257,[(96,1)]),(z258,[]),(z259,[]),(z260,[]),(z261,[(96,1)]),(z262,[]),(z263,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k21 : b21.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b22 : List (List Nat × List (Nat × Nat)) := [(z264,[]),(z265,[]),(z266,[]),(z267,[]),(z268,[]),(z269,[(96,1)]),(z270,[]),(z271,[]),(z272,[]),(z273,[]),(z274,[]),(z275,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k22 : b22.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b23 : List (List Nat × List (Nat × Nat)) := [(z276,[]),(z277,[]),(z278,[]),(z279,[]),(z280,[]),(z281,[]),(z282,[(96,1)]),(z283,[]),(z284,[]),(z285,[]),(z286,[]),(z287,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k23 : b23.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b24 : List (List Nat × List (Nat × Nat)) := [(z288,[]),(z289,[(72,1),(128,1)]),(z290,[]),(z291,[(128,1)]),(z292,[(128,1)]),(z293,[(128,1)]),(z294,[(128,1)]),(z295,[(128,1)]),(z296,[(128,1)]),(z297,[(128,1)]),(z298,[(128,1)]),(z299,[(128,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k24 : b24.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b25 : List (List Nat × List (Nat × Nat)) := [(z300,[]),(z301,[]),(z302,[]),(z303,[(112,0),(128,1)]),(z304,[(96,1),(128,1)]),(z305,[(96,1)]),(z306,[]),(z307,[(96,1)]),(z308,[(96,1),(128,1)]),(z309,[]),(z310,[]),(z311,[(128,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k25 : b25.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b26 : List (List Nat × List (Nat × Nat)) := [(z312,[(96,1)]),(z313,[]),(z314,[(96,1)]),(z315,[]),(z316,[]),(z317,[(128,1)]),(z318,[]),(z319,[]),(z320,[(104,0)]),(z321,[(80,0),(104,0)]),(z322,[]),(z323,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k26 : b26.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b27 : List (List Nat × List (Nat × Nat)) := [(z324,[]),(z325,[(80,0),(104,0)]),(z326,[]),(z327,[]),(z328,[]),(z329,[]),(z330,[]),(z331,[(128,1)]),(z332,[]),(z333,[]),(z334,[]),(z335,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k27 : b27.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b28 : List (List Nat × List (Nat × Nat)) := [(z336,[]),(z337,[]),(z338,[]),(z339,[]),(z340,[]),(z341,[]),(z342,[]),(z343,[(128,1)]),(z344,[]),(z345,[]),(z346,[]),(z347,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k28 : b28.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b29 : List (List Nat × List (Nat × Nat)) := [(z348,[]),(z349,[(96,1)]),(z350,[]),(z351,[]),(z352,[(204,0)]),(z353,[]),(z354,[]),(z355,[(96,1)]),(z356,[]),(z357,[]),(z358,[]),(z359,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k29 : b29.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b30 : List (List Nat × List (Nat × Nat)) := [(z360,[(72,1)]),(z361,[]),(z362,[]),(z363,[]),(z364,[(1024,604558),(1024,1609)]),(z365,[]),(z366,[]),(z367,[]),(z368,[]),(z369,[(136,1)]),(z370,[(176,0)]),(z371,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k30 : b30.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b31 : List (List Nat × List (Nat × Nat)) := [(z372,[(176,0)]),(z373,[]),(z374,[]),(z375,[]),(z376,[]),(z377,[]),(z378,[]),(z379,[]),(z380,[]),(z381,[]),(z382,[]),(z383,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k31 : b31.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b32 : List (List Nat × List (Nat × Nat)) := [(z384,[]),(z385,[]),(z386,[]),(z387,[]),(z388,[]),(z389,[]),(z390,[]),(z391,[]),(z392,[]),(z393,[]),(z394,[(176,1)]),(z395,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k32 : b32.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b33 : List (List Nat × List (Nat × Nat)) := [(z396,[]),(z397,[]),(z398,[]),(z399,[]),(z400,[]),(z401,[]),(z402,[]),(z403,[]),(z404,[]),(z405,[]),(z406,[(176,1)]),(z407,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k33 : b33.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b34 : List (List Nat × List (Nat × Nat)) := [(z408,[(104,1)]),(z409,[(104,1)]),(z410,[(176,1)]),(z411,[]),(z412,[]),(z413,[]),(z414,[]),(z415,[]),(z416,[]),(z417,[]),(z418,[]),(z419,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k34 : b34.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b35 : List (List Nat × List (Nat × Nat)) := [(z420,[]),(z421,[]),(z422,[]),(z423,[]),(z424,[]),(z425,[]),(z426,[]),(z427,[]),(z428,[]),(z429,[(114,1),(137,1)]),(z430,[]),(z431,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k35 : b35.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b36 : List (List Nat × List (Nat × Nat)) := [(z432,[]),(z433,[]),(z434,[]),(z435,[]),(z436,[]),(z437,[]),(z438,[]),(z439,[]),(z440,[]),(z441,[]),(z442,[]),(z443,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k36 : b36.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b37 : List (List Nat × List (Nat × Nat)) := [(z444,[]),(z445,[]),(z446,[]),(z447,[]),(z448,[]),(z449,[]),(z450,[(1024,607630),(1024,1609)]),(z451,[(1024,1609),(1024,5700)]),(z452,[(1024,1609),(1024,8770)]),(z453,[(1024,1609),(1024,5699)]),(z454,[(1024,1606),(1024,7764)]),(z455,[(1024,1606),(1024,5698)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k37 : b37.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b38 : List (List Nat × List (Nat × Nat)) := [(z456,[(1024,1609),(1024,8591)]),(z457,[(1024,1606),(1024,5519)]),(z458,[(1024,1609),(1024,5700)]),(z459,[]),(z460,[]),(z461,[]),(z462,[]),(z463,[(80,0)]),(z464,[]),(z465,[]),(z466,[]),(z467,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k38 : b38.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b39 : List (List Nat × List (Nat × Nat)) := [(z468,[(1024,2628),(1024,197647)]),(z469,[]),(z470,[]),(z471,[]),(z472,[]),(z473,[]),(z474,[]),(z475,[]),(z476,[]),(z477,[]),(z478,[]),(z479,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k39 : b39.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b40 : List (List Nat × List (Nat × Nat)) := [(z480,[(56,1)]),(z481,[(72,0)]),(z482,[(168,1)]),(z483,[]),(z484,[(1024,603535),(1024,1609)]),(z485,[(1024,1609),(1024,5700)]),(z486,[(1024,1609),(1024,5700)]),(z487,[(72,1),(168,1)]),(z488,[(72,1),(152,0),(168,1)]),(z489,[(72,1),(128,1),(168,1),(216,1)]),(z490,[(72,1),(128,1),(168,1)]),(z491,[(72,1),(168,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k40 : b40.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b41 : List (List Nat × List (Nat × Nat)) := [(z492,[(72,1),(128,1),(168,1)]),(z493,[(72,1),(168,1)]),(z494,[(72,2),(152,0),(168,2)]),(z495,[(72,1),(168,1)]),(z496,[(72,1),(96,1),(168,1)]),(z497,[(128,1),(168,1)]),(z498,[(128,1),(144,0),(168,1)]),(z499,[(112,0),(144,0),(168,1)]),(z500,[(96,1),(112,0),(144,0),(168,1)]),(z501,[(96,1),(128,1),(168,1)]),(z502,[]),(z503,[(128,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k41 : b41.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b42 : List (List Nat × List (Nat × Nat)) := [(z504,[(168,1)]),(z505,[(96,1),(112,0)]),(z506,[(96,1)]),(z507,[]),(z508,[(168,1)]),(z509,[(96,1)]),(z510,[(1024,2628),(1024,197967)]),(z511,[(1024,2628),(1024,201730)]),(z512,[(72,1),(144,1),(168,1)]),(z513,[(72,1)]),(z514,[(72,2),(144,2)]),(z515,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k42 : b42.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b43 : List (List Nat × List (Nat × Nat)) := [(z516,[(112,1),(240,1)]),(z517,[]),(z518,[(152,2)]),(z519,[(152,2)]),(z520,[(128,1),(168,1)]),(z521,[(128,1),(168,1)]),(z522,[(128,1)]),(z523,[(128,1)]),(z524,[(128,1),(192,1),(216,1)]),(z525,[(128,1)]),(z526,[(128,1)]),(z527,[(128,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k43 : b43.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b44 : List (List Nat × List (Nat × Nat)) := [(z528,[(128,1),(168,1),(240,1)]),(z529,[(128,1)]),(z530,[(128,1)]),(z531,[(72,1),(128,1)]),(z532,[(128,1),(168,1)]),(z533,[(128,1)]),(z534,[(128,1),(168,1),(240,1)]),(z535,[]),(z536,[(168,1)]),(z537,[]),(z538,[]),(z539,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k44 : b44.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b45 : List (List Nat × List (Nat × Nat)) := [(z540,[]),(z541,[]),(z542,[(140,1)]),(z543,[(72,1)]),(z544,[(128,1),(216,1)]),(z545,[(128,1)]),(z546,[(128,1)]),(z547,[(128,1)]),(z548,[(128,1)]),(z549,[(128,1)]),(z550,[(72,1),(128,1)]),(z551,[(128,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k45 : b45.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b46 : List (List Nat × List (Nat × Nat)) := [(z552,[]),(z553,[]),(z554,[]),(z555,[(128,1)]),(z556,[]),(z557,[(128,1)]),(z558,[(180,1)]),(z559,[]),(z560,[]),(z561,[(128,2)]),(z562,[]),(z563,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k46 : b46.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b47 : List (List Nat × List (Nat × Nat)) := [(z564,[]),(z565,[(72,2)]),(z566,[]),(z567,[]),(z568,[]),(z569,[(100,0)]),(z570,[(128,1)]),(z571,[(112,1),(232,0)]),(z572,[(144,0),(232,0)]),(z573,[(112,2),(144,0),(232,0),(240,1)]),(z574,[(112,1)]),(z575,[(112,2),(144,0),(240,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k47 : b47.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b48 : List (List Nat × List (Nat × Nat)) := [(z576,[(112,1)]),(z577,[(112,1)]),(z578,[(112,1)]),(z579,[(112,2),(144,0),(240,1)]),(z580,[]),(z581,[(112,2),(144,0)]),(z582,[(144,0)]),(z583,[]),(z584,[(144,0)]),(z585,[(144,0)]),(z586,[(112,2),(144,0)]),(z587,[(112,2),(184,0),(232,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k48 : b48.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b49 : List (List Nat × List (Nat × Nat)) := [(z588,[(112,2),(180,1),(184,0),(232,0)]),(z589,[]),(z590,[(112,0),(184,2),(232,0)]),(z591,[(112,1),(232,1)]),(z592,[(152,0)]),(z593,[(96,1),(128,1),(168,1),(184,1)]),(z594,[(184,1)]),(z595,[]),(z596,[(96,1),(128,1),(232,1)]),(z597,[(232,1)]),(z598,[(232,1)]),(z599,[(144,1),(232,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k49 : b49.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b50 : List (List Nat × List (Nat × Nat)) := [(z600,[(128,1)]),(z601,[]),(z602,[(232,1)]),(z603,[]),(z604,[(232,1)]),(z605,[(128,1)]),(z606,[(168,1)]),(z607,[(184,1)]),(z608,[(97,1),(109,1),(129,1),(194,1)]),(z609,[(152,0)]),(z610,[(128,1)]),(z611,[(232,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k50 : b50.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b51 : List (List Nat × List (Nat × Nat)) := [(z612,[(108,1)]),(z613,[(128,1)]),(z614,[(168,1)]),(z615,[(109,1),(129,1),(206,0)]),(z616,[(128,1)]),(z617,[(168,1)]),(z618,[]),(z619,[(97,1),(129,1),(181,1)]),(z620,[(128,2)]),(z621,[]),(z622,[(129,2),(181,2),(193,2)]),(z623,[(1024,2641),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k51 : b51.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b52 : List (List Nat × List (Nat × Nat)) := [(z624,[(1024,3272),(1024,15940)]),(z625,[]),(z626,[(152,0),(168,1)]),(z627,[(128,1),(168,1)]),(z628,[(112,0),(144,0)]),(z629,[]),(z630,[]),(z631,[]),(z632,[]),(z633,[(152,0),(168,1)]),(z634,[(128,1),(168,1)]),(z635,[(1024,2633),(1024,5700)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k52 : b52.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b53 : List (List Nat × List (Nat × Nat)) := [(z636,[(128,1),(168,1)]),(z637,[(128,1)]),(z638,[]),(z639,[(128,1)]),(z640,[(56,1)]),(z641,[]),(z642,[(56,1),(168,1)]),(z643,[]),(z644,[(232,0)]),(z645,[]),(z646,[(232,0)]),(z647,[(112,0),(168,1),(232,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k53 : b53.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b54 : List (List Nat × List (Nat × Nat)) := [(z648,[]),(z649,[]),(z650,[(144,0)]),(z651,[(144,0)]),(z652,[(144,0)]),(z653,[]),(z654,[]),(z655,[]),(z656,[]),(z657,[]),(z658,[]),(z659,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k54 : b54.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b55 : List (List Nat × List (Nat × Nat)) := [(z660,[]),(z661,[]),(z662,[(112,0),(144,0)]),(z663,[]),(z664,[(184,0)]),(z665,[(184,0)]),(z666,[]),(z667,[]),(z668,[]),(z669,[]),(z670,[]),(z671,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k55 : b55.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b56 : List (List Nat × List (Nat × Nat)) := [(z672,[]),(z673,[(128,1)]),(z674,[]),(z675,[]),(z676,[]),(z677,[]),(z678,[(144,0)]),(z679,[]),(z680,[]),(z681,[(144,0)]),(z682,[(144,0)]),(z683,[(128,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k56 : b56.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b57 : List (List Nat × List (Nat × Nat)) := [(z684,[]),(z685,[(112,0),(144,0)]),(z686,[(168,1)]),(z687,[(168,1)]),(z688,[(168,1)]),(z689,[(168,1)]),(z690,[(168,1)]),(z691,[(168,1)]),(z692,[(168,1)]),(z693,[(112,0)]),(z694,[(232,0)]),(z695,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k57 : b57.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b58 : List (List Nat × List (Nat × Nat)) := [(z696,[]),(z697,[]),(z698,[]),(z699,[]),(z700,[]),(z701,[]),(z702,[]),(z703,[]),(z704,[]),(z705,[]),(z706,[]),(z707,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k58 : b58.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b59 : List (List Nat × List (Nat × Nat)) := [(z708,[(168,1)]),(z709,[(97,1),(169,1)]),(z710,[(216,1)]),(z711,[(216,1)]),(z712,[(168,1)]),(z713,[(168,1)]),(z714,[(168,1)]),(z715,[(168,1)]),(z716,[]),(z717,[]),(z718,[]),(z719,[(168,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k59 : b59.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b60 : List (List Nat × List (Nat × Nat)) := [(z720,[]),(z721,[(168,1)]),(z722,[]),(z723,[]),(z724,[]),(z725,[(128,1)]),(z726,[]),(z727,[]),(z728,[]),(z729,[]),(z730,[]),(z731,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k60 : b60.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b61 : List (List Nat × List (Nat × Nat)) := [(z732,[]),(z733,[]),(z734,[]),(z735,[]),(z736,[]),(z737,[]),(z738,[(128,1),(168,1)]),(z739,[]),(z740,[(96,1)]),(z741,[(97,1),(169,1)]),(z742,[]),(z743,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k61 : b61.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b62 : List (List Nat × List (Nat × Nat)) := [(z744,[(168,1)]),(z745,[]),(z746,[]),(z747,[(128,1),(168,1)]),(z748,[(96,1)]),(z749,[]),(z750,[]),(z751,[(128,1)]),(z752,[(96,1)]),(z753,[]),(z754,[(168,1)]),(z755,[(96,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k62 : b62.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b63 : List (List Nat × List (Nat × Nat)) := [(z756,[]),(z757,[]),(z758,[]),(z759,[]),(z760,[(168,1)]),(z761,[]),(z762,[(96,1)]),(z763,[]),(z764,[]),(z765,[(97,1)]),(z766,[(1024,2633),(1024,5700)]),(z767,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k63 : b63.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b64 : List (List Nat × List (Nat × Nat)) := [(z768,[(1024,2633),(1024,5700)]),(z769,[(152,0)]),(z770,[(1024,4681),(1024,5700)]),(z771,[(1024,4681),(1024,5700)]),(z772,[(1024,3654),(1024,5700)]),(z773,[(1024,3654),(1024,5700)]),(z774,[(1024,4681),(1024,5700)]),(z775,[(1024,2633),(1024,5700)]),(z776,[(1024,2633),(1024,5700)]),(z777,[(1024,3654),(1024,5700)]),(z778,[(1024,2633),(1024,5700)]),(z779,[(96,1),(1024,2633),(1024,5700)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k64 : b64.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b65 : List (List Nat × List (Nat × Nat)) := [(z780,[]),(z781,[(168,1)]),(z782,[]),(z783,[]),(z784,[]),(z785,[(168,1)]),(z786,[(168,1)]),(z787,[(128,1)]),(z788,[]),(z789,[]),(z790,[(168,1)]),(z791,[(128,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k65 : b65.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b66 : List (List Nat × List (Nat × Nat)) := [(z792,[(128,1)]),(z793,[]),(z794,[(128,1)]),(z795,[(128,1)]),(z796,[(128,1),(129,1)]),(z797,[(1024,2633),(1024,4690)]),(z798,[(1024,3664),(1024,15940)]),(z799,[(1024,3654),(1024,5700)]),(z800,[(72,1),(1024,3654),(1024,5700)]),(z801,[(72,1),(1024,4680),(1024,5700)]),(z802,[(1024,4678),(1024,15940)]),(z803,[(1024,4680),(1024,2644)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k66 : b66.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b67 : List (List Nat × List (Nat × Nat)) := [(z804,[(72,1),(1024,2644),(1024,4690)]),(z805,[(72,1),(1024,3654),(1024,5700)]),(z806,[(1024,3664),(1024,15940)]),(z807,[(1024,15940),(1024,201730)]),(z808,[(1024,15939),(1024,201730)]),(z809,[(1024,3471),(1024,4494)]),(z810,[(72,1),(1024,3471),(1024,4494)]),(z811,[(1024,15940),(1024,201730)]),(z812,[(1024,407556),(1024,3471)]),(z813,[(1024,3471),(1024,15940)]),(z814,[(72,1),(1024,3471),(1024,5700)]),(z815,[(1024,3471),(1024,15940)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k67 : b67.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b68 : List (List Nat × List (Nat × Nat)) := [(z816,[(72,1),(1024,2633),(1024,5700)]),(z817,[(1024,2630),(1024,15940)]),(z818,[(1024,15940),(1024,201730)]),(z819,[(1024,605188),(1024,3664)]),(z820,[(1024,15940),(1024,201730)]),(z821,[(1024,3664),(1024,1222)]),(z822,[(1024,4689),(1024,15940)]),(z823,[(1024,4689),(1024,1222)]),(z824,[(1024,3664),(1024,15940)]),(z825,[(1024,2641),(1024,1222)]),(z826,[(1024,3664),(1024,15940)]),(z827,[(1024,3664),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k68 : b68.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b69 : List (List Nat × List (Nat × Nat)) := [(z828,[(1024,2641),(1024,15940)]),(z829,[(1024,203780),(1024,3272)]),(z830,[(1024,205828),(1024,3274)]),(z831,[(1024,201730),(1024,1222)]),(z832,[(1024,3274),(1024,15940)]),(z833,[(1024,605188),(1024,3664)]),(z834,[(1024,3272),(1024,15940)]),(z835,[(1024,203780),(1024,3272)]),(z836,[(1024,605188),(1024,3664)]),(z837,[(1024,203780),(1024,2249)]),(z838,[(1024,201730),(1024,1222)]),(z839,[(1024,605518),(1024,2638)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k69 : b69.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b70 : List (List Nat × List (Nat × Nat)) := [(z840,[(1024,15683),(1024,201730)]),(z841,[(128,1)]),(z842,[(128,1),(144,0)]),(z843,[(112,0),(128,1),(144,0),(168,1)]),(z844,[(112,0),(144,0),(168,1)]),(z845,[(96,1),(128,1),(168,1)]),(z846,[(1024,606574),(1024,1609)]),(z847,[(128,1),(1024,5700),(1024,204361)]),(z848,[(128,1)]),(z849,[(128,1),(144,0)]),(z850,[(112,0),(144,0),(168,1)]),(z851,[(96,1),(128,1),(168,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k70 : b70.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b71 : List (List Nat × List (Nat × Nat)) := [(z852,[]),(z853,[(80,0),(104,0),(136,0)]),(z854,[(80,0)]),(z855,[]),(z856,[]),(z857,[]),(z858,[]),(z859,[(104,0)]),(z860,[(104,0),(260,0)]),(z861,[(136,0)]),(z862,[(136,0)]),(z863,[(136,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k71 : b71.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b72 : List (List Nat × List (Nat × Nat)) := [(z864,[(104,0)]),(z865,[(80,0),(104,0)]),(z866,[(80,0),(104,0),(128,1)]),(z867,[(104,0)]),(z868,[]),(z869,[]),(z870,[]),(z871,[]),(z872,[]),(z873,[]),(z874,[(1024,5314),(1024,401617)]),(z875,[(1024,607558),(1024,15940)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k72 : b72.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b73 : List (List Nat × List (Nat × Nat)) := [(z876,[(1024,5314),(1024,598223)]),(z877,[(1024,3466),(1024,15940)]),(z878,[(1024,2633),(1024,5700)]),(z879,[(1024,603535),(1024,2633)]),(z880,[(1024,2633),(1024,5700)]),(z881,[(1024,2255),(1024,15940)]),(z882,[(1024,2633),(1024,5700)]),(z883,[(1024,4305),(1024,5314)]),(z884,[(1024,4305),(1024,5314)]),(z885,[(1024,15940),(1024,201730)]),(z886,[(1024,3664),(1024,15940)]),(z887,[(1024,15940),(1024,201730)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k73 : b73.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b74 : List (List Nat × List (Nat × Nat)) := [(z888,[(1024,5314),(1024,197638)]),(z889,[(1024,15940),(1024,201730)]),(z890,[(1024,15940),(1024,201730)]),(z891,[(1024,606574),(1024,1609)]),(z892,[(1024,5314),(1024,3664)]),(z893,[(1024,343630),(1024,2640)]),(z894,[(112,0)]),(z895,[]),(z896,[(72,0),(96,1)]),(z897,[(72,1),(1024,333390),(1024,1609)]),(z898,[(144,0)]),(z899,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k74 : b74.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b75 : List (List Nat × List (Nat × Nat)) := [(z900,[(1024,2633),(1024,5700)]),(z901,[(1024,607630),(1024,1609)]),(z902,[(1024,2633),(1024,5519)]),(z903,[]),(z904,[]),(z905,[(176,1)]),(z906,[]),(z907,[(176,1)]),(z908,[]),(z909,[(104,0),(224,0)]),(z910,[(136,0),(224,0)]),(z911,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k75 : b75.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b76 : List (List Nat × List (Nat × Nat)) := [(z912,[(104,0)]),(z913,[(104,0)]),(z914,[(104,0)]),(z915,[]),(z916,[]),(z917,[(104,0)]),(z918,[(80,2),(232,1)]),(z919,[(80,1)]),(z920,[(144,1)]),(z921,[(144,1)]),(z922,[]),(z923,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k76 : b76.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b77 : List (List Nat × List (Nat × Nat)) := [(z924,[]),(z925,[]),(z926,[(104,0)]),(z927,[]),(z928,[(104,0)]),(z929,[]),(z930,[]),(z931,[]),(z932,[(177,0)]),(z933,[(136,0)]),(z934,[(136,0)]),(z935,[(136,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k77 : b77.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b78 : List (List Nat × List (Nat × Nat)) := [(z936,[]),(z937,[]),(z938,[]),(z939,[]),(z940,[(136,0)]),(z941,[]),(z942,[(136,0)]),(z943,[(136,0)]),(z944,[]),(z945,[(176,0)]),(z946,[(177,0)]),(z947,[(136,1),(224,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k78 : b78.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b79 : List (List Nat × List (Nat × Nat)) := [(z948,[(224,1)]),(z949,[]),(z950,[]),(z951,[(224,1)]),(z952,[(224,1)]),(z953,[]),(z954,[]),(z955,[]),(z956,[]),(z957,[(114,1)]),(z958,[(1024,343630),(1024,2640)]),(z959,[(1024,343630),(1024,2640)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k79 : b79.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b80 : List (List Nat × List (Nat × Nat)) := [(z960,[(1024,5314),(1024,2640)]),(z961,[(1024,213577),(1024,2640)]),(z962,[(1024,213577),(1024,5699)]),(z963,[(1024,213577),(1024,3664)]),(z964,[(1024,213577),(1024,2640)]),(z965,[(1024,213571),(1024,5314)]),(z966,[(1024,213571),(1024,5314)]),(z967,[(1024,213576),(1024,2640)]),(z968,[(1024,213577),(1024,2640)]),(z969,[(1024,213576),(1024,5700)]),(z970,[(1024,607426),(1024,213391)]),(z971,[(1024,343630),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k80 : b80.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b81 : List (List Nat × List (Nat × Nat)) := [(z972,[(1024,213576),(1024,2640)]),(z973,[(1024,597201),(1024,3664)]),(z974,[(1024,343630),(1024,2640)]),(z975,[(1024,607426),(1024,213571)]),(z976,[(1024,205393),(1024,1616)]),(z977,[(1024,204354),(1024,213577)]),(z978,[(1024,15940),(1024,200264)]),(z979,[(1024,15938),(1024,198217)]),(z980,[(104,1),(1024,15940),(1024,198216)]),(z981,[(1024,204369),(1024,1616)]),(z982,[(1024,15938),(1024,1616)]),(z983,[(1024,15940),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k81 : b81.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b82 : List (List Nat × List (Nat × Nat)) := [(z984,[(104,1),(1024,15938),(1024,1616)]),(z985,[(1024,15940),(1024,3664)]),(z986,[(1024,204354),(1024,213391)]),(z987,[(1024,204356),(1024,200079)]),(z988,[(1024,205378),(1024,198031)]),(z989,[(104,1),(1024,15938),(1024,1616)]),(z990,[(104,1),(1024,204356),(1024,198217)]),(z991,[(1024,205393),(1024,1222)]),(z992,[(1024,204369),(1024,1222)]),(z993,[(1024,199696),(1024,197638)]),(z994,[(1024,1222),(1024,5314)]),(z995,[(1024,205393),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k82 : b82.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b83 : List (List Nat × List (Nat × Nat)) := [(z996,[(1024,205393),(1024,1616)]),(z997,[(1024,1222),(1024,5314)]),(z998,[(1024,213577),(1024,1222)]),(z999,[(1024,606409),(1024,2640)]),(z1000,[(1024,213577),(1024,1222)]),(z1001,[(1024,213576),(1024,1222)]),(z1002,[(1024,343630),(1024,3664)]),(z1003,[(1024,204369),(1024,1616)]),(z1004,[(1024,606408),(1024,3664)]),(z1005,[(1024,213577),(1024,1222)]),(z1006,[(1024,213570),(1024,1222)]),(z1007,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k83 : b83.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b84 : List (List Nat × List (Nat × Nat)) := [(z1008,[(1024,598216),(1024,1222)]),(z1009,[(1024,15557),(1024,1222)]),(z1010,[(1024,1222),(1024,5314)]),(z1011,[(1024,199696),(1024,197638)]),(z1012,[(1024,333390),(1024,1609)]),(z1013,[]),(z1014,[(114,1)]),(z1015,[(1024,1609),(1024,8770)]),(z1016,[(1024,336462),(1024,1609)]),(z1017,[(1024,333390),(1024,3654)]),(z1018,[(104,1),(1024,333390),(1024,3654)]),(z1019,[(104,1),(1024,411214),(1024,1609)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k84 : b84.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b85 : List (List Nat × List (Nat × Nat)) := [(z1020,[(1024,333390),(1024,1606)]),(z1021,[(1024,333390),(1024,1606)]),(z1022,[(1024,333390),(1024,1606)]),(z1023,[(1024,1606),(1024,5698)]),(z1024,[(1024,333390),(1024,4681)]),(z1025,[(104,1),(1024,333390),(1024,5698)]),(z1026,[(104,1),(1024,333390),(1024,1606)]),(z1027,[(1024,333390),(1024,1609)]),(z1028,[(1024,333390),(1024,1609)]),(z1029,[(1024,333390),(1024,1606)]),(z1030,[(1024,333550),(1024,1769)]),(z1031,[(1024,2633),(1024,5700)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k85 : b85.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b86 : List (List Nat × List (Nat × Nat)) := [(z1032,[(1024,407122),(1024,2633)]),(z1033,[(136,1),(1024,362062),(1024,5700)]),(z1034,[(136,1),(1024,407122),(1024,5698)]),(z1035,[(1024,607630),(1024,1609)]),(z1036,[(1024,607630),(1024,1609)]),(z1037,[(1024,607630),(1024,1609)]),(z1038,[(1024,333390),(1024,1609)]),(z1039,[(1024,607630),(1024,1769)]),(z1040,[(1024,362062),(1024,4681)]),(z1041,[(104,1),(1024,362062),(1024,5700)]),(z1042,[(1024,1609),(1024,5700)]),(z1043,[(1024,1609),(1024,5700)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k86 : b86.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b87 : List (List Nat × List (Nat × Nat)) := [(z1044,[(1024,1609),(1024,8770)]),(z1045,[(1024,3654),(1024,5700)]),(z1046,[(136,1),(1024,3654),(1024,5700)]),(z1047,[(104,1),(1024,333390),(1024,1606)]),(z1048,[(1024,407122),(1024,1609)]),(z1049,[(104,1),(1024,607630),(1024,1609)]),(z1050,[(1024,607630),(1024,1606)]),(z1051,[(1024,5700),(1024,1609)]),(z1052,[(1024,1609),(1024,5700)]),(z1053,[(1024,1606),(1024,5698)]),(z1054,[(1024,333390),(1024,1609)]),(z1055,[(1024,3654),(1024,5322)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k87 : b87.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b88 : List (List Nat × List (Nat × Nat)) := [(z1056,[(1024,333390),(1024,1606)]),(z1057,[(1024,590854),(1024,1606)]),(z1058,[(1024,333390),(1024,3654)]),(z1059,[(1024,4681),(1024,5320)]),(z1060,[(1024,3654),(1024,5320)]),(z1061,[(1024,4681),(1024,5320)]),(z1062,[(1024,3654),(1024,5320)]),(z1063,[(1024,213577),(1024,5322)]),(z1064,[(1024,1609),(1024,5700)]),(z1065,[(1024,333390),(1024,1609)]),(z1066,[(1024,2633),(1024,5322)]),(z1067,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k88 : b88.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b89 : List (List Nat × List (Nat × Nat)) := [(z1068,[(1024,15560),(1024,201730)]),(z1069,[(1024,1222),(1024,15560)]),(z1070,[(104,0)]),(z1071,[(80,0)]),(z1072,[(136,0)]),(z1073,[(112,1)]),(z1074,[(144,0)]),(z1075,[(168,1),(232,1)]),(z1076,[(104,0)]),(z1077,[(80,0)]),(z1078,[(136,0)]),(z1079,[(1024,5314),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k89 : b89.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b90 : List (List Nat × List (Nat × Nat)) := [(z1080,[(1024,15940),(1024,3664)]),(z1081,[(1024,377412),(1024,213577)]),(z1082,[(1024,401988),(1024,213577)]),(z1083,[(1024,343630),(1024,3664)]),(z1084,[(1024,15940),(1024,3664)]),(z1085,[(1024,377026),(1024,197638)]),(z1086,[(1024,377411),(1024,213391)]),(z1087,[(1024,8772),(1024,3657)]),(z1088,[(1024,5700),(1024,4681)]),(z1089,[(1024,9806),(1024,3654)]),(z1090,[(1024,5700),(1024,3654)]),(z1091,[(1024,333390),(1024,2633)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k90 : b90.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b91 : List (List Nat × List (Nat × Nat)) := [(z1092,[(1024,2633),(1024,8771)]),(z1093,[(1024,15940),(1024,213007)]),(z1094,[(1024,2633),(1024,5700)]),(z1095,[(56,2),(72,0),(96,0),(224,1)]),(z1096,[]),(z1097,[(1024,5314),(1024,3664)]),(z1098,[(1024,15940),(1024,3664)]),(z1099,[(1024,343630),(1024,3664)]),(z1100,[(1024,343630),(1024,2640)]),(z1101,[(1024,343630),(1024,2640)]),(z1102,[(1024,603472),(1024,2640)]),(z1103,[(1024,377026),(1024,197638)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k91 : b91.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b92 : List (List Nat × List (Nat × Nat)) := [(z1104,[(1024,607586),(1024,592208)]),(z1105,[(1024,343237),(1024,1616)]),(z1106,[(1024,204356),(1024,197989)]),(z1107,[(1024,5314),(1024,598225)]),(z1108,[(1024,607426),(1024,592081)]),(z1109,[(1024,213346),(1024,1222)]),(z1110,[(1024,213354),(1024,1222)]),(z1111,[(1024,1609),(1024,5700)]),(z1112,[(1024,333390),(1024,1606)]),(z1113,[(1024,603462),(1024,1606)]),(z1114,[(1024,1609),(1024,5700)]),(z1115,[(1024,603538),(1024,1609)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k92 : b92.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b93 : List (List Nat × List (Nat × Nat)) := [(z1116,[(1024,213327),(1024,343630)]),(z1117,[(72,1),(168,1),(216,1)]),(z1118,[(72,1),(168,1),(192,0),(216,1)]),(z1119,[(72,1),(152,0),(192,0),(216,1)]),(z1120,[(72,1),(128,1),(152,0),(192,0),(216,1)]),(z1121,[(72,1),(128,1),(168,1),(216,1)]),(z1122,[(1024,213577),(1024,343630)]),(z1123,[(56,1),(72,1),(1024,605518),(1024,198217)]),(z1124,[(112,0),(128,1),(144,0),(168,1),(184,0),(216,1)]),(z1125,[(144,0)]),(z1126,[(112,0),(216,1)]),(z1127,[(128,1),(184,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k93 : b93.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b94 : List (List Nat × List (Nat × Nat)) := [(z1128,[(1024,15940),(1024,201730)]),(z1129,[(72,1),(1024,2628),(1024,198217)]),(z1130,[(1024,2628),(1024,201730)]),(z1131,[(72,1)]),(z1132,[(72,1),(144,1),(168,1),(216,1),(304,1)]),(z1133,[(112,0),(144,1),(152,2),(192,0),(304,1)]),(z1134,[(128,1),(1024,604558),(1024,15940)]),(z1135,[(168,1),(216,1)]),(z1136,[(152,1),(168,1),(296,0)]),(z1137,[(168,1),(192,0),(296,0)]),(z1138,[(152,1),(168,1),(216,1)]),(z1139,[(152,1),(168,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k94 : b94.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b95 : List (List Nat × List (Nat × Nat)) := [(z1140,[(152,2),(168,1),(192,0),(216,1),(304,1)]),(z1141,[(152,1),(168,1)]),(z1142,[(152,1),(168,1)]),(z1143,[(152,1),(168,1)]),(z1144,[(72,1),(152,1),(168,1)]),(z1145,[(152,1),(168,1)]),(z1146,[(152,2),(168,1),(192,0),(216,1),(304,1)]),(z1147,[]),(z1148,[(152,2),(168,1),(192,0)]),(z1149,[(168,1),(192,0)]),(z1150,[(168,1)]),(z1151,[(168,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k95 : b95.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b96 : List (List Nat × List (Nat × Nat)) := [(z1152,[(72,1),(168,1),(192,0)]),(z1153,[(168,1)]),(z1154,[(152,2)]),(z1155,[(192,0)]),(z1156,[(192,0)]),(z1157,[(152,2),(168,1),(192,0)]),(z1158,[(152,2),(168,1),(240,0),(296,0)]),(z1159,[(152,2),(228,1),(240,0),(296,0)]),(z1160,[(192,0)]),(z1161,[]),(z1162,[(152,0),(168,1),(240,2),(296,0)]),(z1163,[(152,1),(168,1),(296,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k96 : b96.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b97 : List (List Nat × List (Nat × Nat)) := [(z1164,[(168,2),(200,0)]),(z1165,[(73,1),(106,1),(128,1),(129,1),(141,1),(168,1),(169,1),(178,1),(202,1),(217,1),(241,1)]),(z1166,[(128,1),(168,1),(240,1),(272,1)]),(z1167,[(128,1),(168,1),(272,1)]),(z1168,[(128,1),(168,1),(216,1),(296,1)]),(z1169,[(128,1),(168,1),(216,1),(296,1)]),(z1170,[(128,1),(168,1),(216,1),(296,1)]),(z1171,[(128,1),(168,1),(192,1),(216,1),(296,1)]),(z1172,[(128,1),(168,1)]),(z1173,[(128,1),(168,1)]),(z1174,[(128,1),(168,1),(216,1),(296,1)]),(z1175,[(72,1),(128,1),(168,1),(216,1),(296,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k97 : b97.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b98 : List (List Nat × List (Nat × Nat)) := [(z1176,[(128,1),(168,1),(216,1),(296,1)]),(z1177,[(128,1)]),(z1178,[(128,1)]),(z1179,[(128,1),(216,1),(296,1)]),(z1180,[(128,1)]),(z1181,[(128,1),(216,1),(296,1)]),(z1182,[(128,1),(216,1)]),(z1183,[(128,1),(168,1),(240,1)]),(z1184,[(73,1),(106,1),(128,1),(129,1),(141,1),(169,1),(250,1)]),(z1185,[(128,1),(1024,607630),(1024,15940)]),(z1186,[(128,1),(168,1),(216,1),(296,1)]),(z1187,[(128,1),(1024,343630),(1024,15940)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k98 : b98.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b99 : List (List Nat × List (Nat × Nat)) := [(z1188,[(168,1),(200,0)]),(z1189,[(168,1)]),(z1190,[(168,1)]),(z1191,[(168,1),(216,1),(296,1)]),(z1192,[(140,1),(168,1)]),(z1193,[(216,1)]),(z1194,[(73,1),(141,1),(169,1)]),(z1195,[(128,1),(216,1)]),(z1196,[(128,1),(168,1)]),(z1197,[(73,1),(128,1),(129,1),(169,1),(229,1)]),(z1198,[(128,1),(1024,377422),(1024,15940)]),(z1199,[(128,1),(1024,411214),(1024,15940)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k99 : b99.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b100 : List (List Nat × List (Nat × Nat)) := [(z1200,[(128,1),(168,1),(1024,3664),(1024,15940)]),(z1201,[(128,1),(168,1),(1024,205393),(1024,3664)]),(z1202,[(168,1),(1024,213577),(1024,1222)]),(z1203,[(168,1),(1024,213576),(1024,1222)]),(z1204,[(1024,343630),(1024,15940)]),(z1205,[(168,1),(1024,375182),(1024,15940)]),(z1206,[(1024,606409),(1024,15940)]),(z1207,[(168,1),(1024,407753),(1024,1222)]),(z1208,[(1024,607434),(1024,1222)]),(z1209,[(128,1),(168,1),(1024,343630),(1024,3664)]),(z1210,[(128,1),(1024,607434),(1024,15940)]),(z1211,[(128,1),(1024,606409),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k100 : b100.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b101 : List (List Nat × List (Nat × Nat)) := [(z1212,[(168,1),(1024,213577),(1024,1222)]),(z1213,[]),(z1214,[(73,2),(138,2),(169,2),(229,2),(249,2)]),(z1215,[(128,1),(1024,3664),(1024,1222)]),(z1216,[(128,1),(1024,4689),(1024,1222)]),(z1217,[(1024,1222),(1024,15940)]),(z1218,[(168,1),(1024,2641),(1024,1222)]),(z1219,[(1024,343630),(1024,1222)]),(z1220,[(168,1),(1024,3664),(1024,1222)]),(z1221,[(96,1),(1024,342217),(1024,15940)]),(z1222,[(96,1),(1024,342217),(1024,3274)]),(z1223,[(96,1),(1024,605188),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k101 : b101.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b102 : List (List Nat × List (Nat × Nat)) := [(z1224,[(96,1),(1024,343630),(1024,3274)]),(z1225,[(96,1),(1024,606213),(1024,1222)]),(z1226,[(1024,4296),(1024,15940)]),(z1227,[(168,1),(1024,3272),(1024,15940)]),(z1228,[(1024,343630),(1024,2250)]),(z1229,[(1024,343630),(1024,1222)]),(z1230,[(168,1),(1024,343630),(1024,2249)]),(z1231,[(168,1),(1024,343630),(1024,1222)]),(z1232,[(1024,343630),(1024,2250)]),(z1233,[(1024,343630),(1024,1222)]),(z1234,[(168,1),(1024,343630),(1024,2249)]),(z1235,[(168,1),(1024,343630),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k102 : b102.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b103 : List (List Nat × List (Nat × Nat)) := [(z1236,[(96,1),(1024,213577),(1024,2638)]),(z1237,[(1024,15683),(1024,201730)]),(z1238,[(112,2),(144,0),(184,0),(288,0),(296,1)]),(z1239,[(112,2),(144,0),(184,0),(296,1)]),(z1240,[(112,1),(144,0),(184,0),(192,1),(296,1)]),(z1241,[(112,1),(168,1)]),(z1242,[(112,1),(296,1)]),(z1243,[(112,2),(144,0),(184,0),(296,1)]),(z1244,[(112,2),(144,0),(184,0),(296,1)]),(z1245,[(112,1),(168,1)]),(z1246,[(112,1),(216,1)]),(z1247,[(112,1),(114,1),(129,1),(141,1),(145,1),(169,1),(233,0),(250,1),(262,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k103 : b103.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b104 : List (List Nat × List (Nat × Nat)) := [(z1248,[(112,0),(144,0),(184,0),(296,1)]),(z1249,[(144,0),(168,1)]),(z1250,[(144,0),(216,1)]),(z1251,[(129,1),(144,0),(145,0),(169,1),(229,1),(233,0)]),(z1252,[(1024,593232),(1024,598352)]),(z1253,[(168,1),(288,1)]),(z1254,[(168,1)]),(z1255,[(216,1),(288,1)]),(z1256,[(97,1),(109,1),(129,1),(154,1),(169,1),(232,1),(233,1),(242,1)]),(z1257,[(1024,603472),(1024,3664)]),(z1258,[(1024,343630),(1024,3664)]),(z1259,[(1024,343630),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k104 : b104.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b105 : List (List Nat × List (Nat × Nat)) := [(z1260,[(96,1),(1024,343630),(1024,2640)]),(z1261,[(1024,205393),(1024,15940)]),(z1262,[(1024,4496),(1024,206225),(1024,407568),(1024,407761),(1024,592274),(1024,597394)]),(z1263,[(1024,603472),(1024,604558)]),(z1264,[(96,1),(1024,603535),(1024,15940)]),(z1265,[(96,1),(1024,607630),(1024,15940)]),(z1266,[(1024,607630),(1024,3664)]),(z1267,[(128,1),(1024,205393),(1024,1616)]),(z1268,[(1024,205393),(1024,1222)]),(z1269,[(96,1),(1024,205393),(1024,3664)]),(z1270,[(1024,4464),(1024,205840),(1024,206225),(1024,591217),(1024,606534)]),(z1271,[(1024,1222),(1024,603338)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k105 : b105.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b106 : List (List Nat × List (Nat × Nat)) := [(z1272,[(96,1),(1024,213577),(1024,1222)]),(z1273,[(1024,606409),(1024,3664)]),(z1274,[(96,1),(168,1),(1024,15940),(1024,213577)]),(z1275,[(96,1),(168,1),(1024,1222),(1024,15940)]),(z1276,[(96,1),(1024,343630),(1024,2633)]),(z1277,[(1024,15940),(1024,201730)]),(z1278,[(1024,205393),(1024,3664)]),(z1279,[(152,0),(168,1),(192,0),(216,1)]),(z1280,[(104,0),(192,0)]),(z1281,[(104,0)]),(z1282,[(1024,2633),(1024,5700)]),(z1283,[(152,0),(168,1),(192,0),(216,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k106 : b106.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b107 : List (List Nat × List (Nat × Nat)) := [(z1284,[(128,1),(1024,15940),(1024,213577)]),(z1285,[(1024,2633),(1024,5700)]),(z1286,[(128,1),(1024,607630),(1024,15940)]),(z1287,[(168,1)]),(z1288,[(168,1),(192,0)]),(z1289,[(56,1),(152,0),(192,0),(216,1)]),(z1290,[(128,1),(168,1),(216,1)]),(z1291,[(144,0),(288,0)]),(z1292,[(112,0),(144,0),(216,1),(288,0)]),(z1293,[(144,0),(184,0),(288,0)]),(z1294,[]),(z1295,[(112,0),(144,0),(184,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k107 : b107.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b108 : List (List Nat × List (Nat × Nat)) := [(z1296,[(144,0)]),(z1297,[]),(z1298,[]),(z1299,[(144,0)]),(z1300,[(144,0)]),(z1301,[(112,0),(216,1)]),(z1302,[(112,0),(216,1)]),(z1303,[(216,1)]),(z1304,[]),(z1305,[]),(z1306,[]),(z1307,[(216,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k108 : b108.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b109 : List (List Nat × List (Nat × Nat)) := [(z1308,[(112,0),(216,1)]),(z1309,[(144,0)]),(z1310,[(112,0),(216,1)]),(z1311,[(112,0),(144,0)]),(z1312,[(144,0)]),(z1313,[(112,0)]),(z1314,[(144,0),(168,1)]),(z1315,[]),(z1316,[]),(z1317,[(112,0),(144,0),(184,0)]),(z1318,[(144,0)]),(z1319,[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k109 : b109.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b110 : List (List Nat × List (Nat × Nat)) := [(z1320,[(233,0)]),(z1321,[(168,1),(184,0),(216,1)]),(z1322,[(184,0)]),(z1323,[(168,1),(184,0),(216,1)]),(z1324,[(128,1),(184,0)]),(z1325,[]),(z1326,[]),(z1327,[]),(z1328,[(168,1)]),(z1329,[(128,1),(144,0)]),(z1330,[(184,0)]),(z1331,[(216,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k110 : b110.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b111 : List (List Nat × List (Nat × Nat)) := [(z1332,[(128,1),(144,0)]),(z1333,[(184,0)]),(z1334,[(184,0),(216,1)]),(z1335,[]),(z1336,[(128,1),(144,0),(184,0)]),(z1337,[(232,0)]),(z1338,[(129,1),(233,0)]),(z1339,[(184,0)]),(z1340,[(144,0),(184,0)]),(z1341,[(112,0),(216,1)]),(z1342,[(144,0),(216,1)]),(z1343,[(112,0),(144,0),(168,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k111 : b111.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b112 : List (List Nat × List (Nat × Nat)) := [(z1344,[(144,0),(168,1)]),(z1345,[(168,1),(232,0)]),(z1346,[(113,0),(168,1),(169,1),(233,0)]),(z1347,[]),(z1348,[(216,1)]),(z1349,[]),(z1350,[]),(z1351,[(216,1)]),(z1352,[(97,1),(1024,597328)]),(z1353,[(1024,598225),(1024,3664)]),(z1354,[(1024,343630),(1024,3664)]),(z1355,[(1024,205393),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k112 : b112.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b113 : List (List Nat × List (Nat × Nat)) := [(z1356,[(1024,213577),(1024,3664)]),(z1357,[(1024,213577),(1024,5700)]),(z1358,[(1024,213577),(1024,3664)]),(z1359,[(1024,205393),(1024,2640)]),(z1360,[(1024,15940),(1024,213577)]),(z1361,[(168,1),(216,1)]),(z1362,[(97,1),(168,1),(169,1)]),(z1363,[(1024,343630),(1024,213577)]),(z1364,[(128,1),(1024,15940),(1024,343630)]),(z1365,[(1024,401998),(1024,15940)]),(z1366,[(1024,343630),(1024,3664)]),(z1367,[(1024,377422),(1024,15940)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k113 : b113.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b114 : List (List Nat × List (Nat × Nat)) := [(z1368,[(1024,400974),(1024,15940)]),(z1369,[(128,1),(1024,15940),(1024,343630)]),(z1370,[(1024,343630),(1024,3664)]),(z1371,[(168,1),(1024,343630),(1024,3664)]),(z1372,[(168,1),(1024,204369),(1024,3664)]),(z1373,[(128,1),(168,1),(1024,3664),(1024,15940)]),(z1374,[(168,1),(1024,213576),(1024,3664)]),(z1375,[(1024,15940),(1024,204369)]),(z1376,[(168,1),(1024,3664),(1024,15940)]),(z1377,[(168,1),(1024,343630),(1024,3664)]),(z1378,[(128,1),(168,1),(1024,3664),(1024,15940)]),(z1379,[(1024,15940),(1024,213577)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k114 : b114.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b115 : List (List Nat × List (Nat × Nat)) := [(z1380,[(1024,5314),(1024,213577)]),(z1381,[(1024,213576),(1024,2640)]),(z1382,[(1024,205393),(1024,15940)]),(z1383,[(1024,213577),(1024,5700)]),(z1384,[(1024,213576),(1024,5700)]),(z1385,[(128,1),(1024,3664),(1024,15940)]),(z1386,[(1024,15940),(1024,343630)]),(z1387,[(1024,607630),(1024,15940)]),(z1388,[(1024,5314),(1024,213391)]),(z1389,[(1024,5700),(1024,213391)]),(z1390,[(1024,15940),(1024,343630)]),(z1391,[(1024,5314),(1024,407761)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k115 : b115.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b116 : List (List Nat × List (Nat × Nat)) := [(z1392,[(1024,5314),(1024,598225)]),(z1393,[(1024,607630),(1024,213391)]),(z1394,[(168,1),(1024,607630),(1024,15940)]),(z1395,[(1024,607630),(1024,3664)]),(z1396,[(1024,607630),(1024,15940)]),(z1397,[(1024,343630),(1024,3664)]),(z1398,[(1024,597201),(1024,3664)]),(z1399,[(168,1),(1024,343630),(1024,3664)]),(z1400,[(128,1),(168,1),(1024,343630),(1024,3664)]),(z1401,[(1024,407122),(1024,15940)]),(z1402,[(1024,607630),(1024,15940)]),(z1403,[(128,1),(1024,607630),(1024,15940)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k116 : b116.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b117 : List (List Nat × List (Nat × Nat)) := [(z1404,[(1024,607630),(1024,3664)]),(z1405,[(1024,205393),(1024,1616)]),(z1406,[(1024,213577),(1024,343630)]),(z1407,[(1024,204369),(1024,1616)]),(z1408,[(1024,213391),(1024,343630)]),(z1409,[(1024,377039),(1024,15940)]),(z1410,[(1024,205393),(1024,1222)]),(z1411,[(1024,1222),(1024,15940)]),(z1412,[(1024,204369),(1024,1222)]),(z1413,[(1024,1222),(1024,15940)]),(z1414,[(1024,205393),(1024,3664)]),(z1415,[(1024,1222),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k117 : b117.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b118 : List (List Nat × List (Nat × Nat)) := [(z1416,[(1024,213577),(1024,1222)]),(z1417,[(1024,606409),(1024,3664)]),(z1418,[(1024,343630),(1024,15940)]),(z1419,[(1024,213577),(1024,1222)]),(z1420,[(1024,15940),(1024,213577)]),(z1421,[(1024,213576),(1024,1222)]),(z1422,[(1024,343630),(1024,3664)]),(z1423,[(1024,606408),(1024,3664)]),(z1424,[(1024,1222),(1024,5314)]),(z1425,[(1024,606409),(1024,15940)]),(z1426,[(1024,1222),(1024,5314)]),(z1427,[(1024,598216),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k118 : b118.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b119 : List (List Nat × List (Nat × Nat)) := [(z1428,[(1024,213577),(1024,1222)]),(z1429,[(1024,607630),(1024,15940)]),(z1430,[(1024,4681),(1024,5700)]),(z1431,[]),(z1432,[(97,1)]),(z1433,[(128,1),(1024,3657),(1024,8772)]),(z1434,[(96,1),(128,1),(1024,4678),(1024,15940)]),(z1435,[(1024,336462),(1024,4681)]),(z1436,[(128,1),(1024,3654),(1024,5700)]),(z1437,[(1024,3654),(1024,5700)]),(z1438,[(96,1),(1024,213577),(1024,5700)]),(z1439,[(128,1),(1024,411214),(1024,4681)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k119 : b119.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b120 : List (List Nat × List (Nat × Nat)) := [(z1440,[(1024,3654),(1024,5700)]),(z1441,[(1024,3654),(1024,5700)]),(z1442,[(128,1),(1024,202321),(1024,3654)]),(z1443,[(96,1),(128,1),(1024,3664),(1024,15940)]),(z1444,[(1024,3654),(1024,5700)]),(z1445,[(128,1),(1024,4681),(1024,5700)]),(z1446,[(1024,5700),(1024,202321)]),(z1447,[(96,1),(1024,3654),(1024,5700)]),(z1448,[(128,1),(1024,3654),(1024,5700)]),(z1449,[(1024,4681),(1024,5700)]),(z1450,[(168,1),(1024,213577),(1024,333390)]),(z1451,[(168,1),(1024,202321),(1024,2630)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k120 : b120.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b121 : List (List Nat × List (Nat × Nat)) := [(z1452,[(96,1),(1024,15940),(1024,343630)]),(z1453,[(96,1),(168,1),(1024,3664),(1024,15940)]),(z1454,[(1024,4841),(1024,5860)]),(z1455,[(1024,377422),(1024,2633)]),(z1456,[(168,1),(1024,407122),(1024,2633)]),(z1457,[(1024,377422),(1024,5700)]),(z1458,[(1024,407122),(1024,5700)]),(z1459,[(96,1),(1024,4681),(1024,5700)]),(z1460,[(96,1),(1024,3654),(1024,5700)]),(z1461,[(1024,607630),(1024,4681)]),(z1462,[(1024,2633),(1024,5700)]),(z1463,[(1024,2633),(1024,5700)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k121 : b121.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b122 : List (List Nat × List (Nat × Nat)) := [(z1464,[(128,1),(1024,2633),(1024,333390)]),(z1465,[(96,1),(1024,15940),(1024,343630)]),(z1466,[(1024,2793),(1024,5860)]),(z1467,[(1024,4681),(1024,5700)]),(z1468,[(1024,5700),(1024,333390)]),(z1469,[(96,1),(1024,607630),(1024,2633)]),(z1470,[(1024,2633),(1024,5700)]),(z1471,[(1024,4681),(1024,5700)]),(z1472,[(168,1),(1024,2633),(1024,8771)]),(z1473,[(96,1),(168,1),(1024,607630),(1024,2630)]),(z1474,[(168,1),(1024,3654),(1024,5700)]),(z1475,[(1024,3654),(1024,5700)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k122 : b122.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b123 : List (List Nat × List (Nat × Nat)) := [(z1476,[(96,1),(1024,213577),(1024,5700)]),(z1477,[(128,1),(1024,333390),(1024,3654)]),(z1478,[(1024,407122),(1024,2633)]),(z1479,[(128,1),(1024,607630),(1024,2633)]),(z1480,[(1024,607630),(1024,3654)]),(z1481,[(1024,333390),(1024,1609)]),(z1482,[(1024,333390),(1024,1606)]),(z1483,[(1024,333390),(1024,1609)]),(z1484,[(1024,2633),(1024,5700)]),(z1485,[(1024,4681),(1024,5700)]),(z1486,[(1024,3654),(1024,5700)]),(z1487,[(1024,4681),(1024,5700)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k123 : b123.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b124 : List (List Nat × List (Nat × Nat)) := [(z1488,[(1024,4681),(1024,5700)]),(z1489,[(1024,4681),(1024,5700)]),(z1490,[(1024,3654),(1024,5700)]),(z1491,[(1024,3654),(1024,5700)]),(z1492,[(1024,606406),(1024,3654)]),(z1493,[(1024,213577),(1024,5700)]),(z1494,[(1024,377422),(1024,2633)]),(z1495,[(1024,2633),(1024,5700)]),(z1496,[(1024,607630),(1024,2633)]),(z1497,[(1024,15940),(1024,213327)]),(z1498,[(96,1),(1024,2633),(1024,5700)]),(z1499,[(1024,343790),(1024,16100)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k124 : b124.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b125 : List (List Nat × List (Nat × Nat)) := [(z1500,[(1024,605582),(1024,16100)]),(z1501,[(1024,4305),(1024,5314)]),(z1502,[(1024,2257),(1024,5314)]),(z1503,[(1024,1222),(1024,5314)]),(z1504,[(1024,1222),(1024,5314)]),(z1505,[(128,1),(1024,3664),(1024,15940)]),(z1506,[(1024,15940),(1024,201730)]),(z1507,[(168,1),(1024,3664),(1024,15940)]),(z1508,[(1024,201730),(1024,15940)]),(z1509,[(1024,3664),(1024,15940)]),(z1510,[(72,1),(1024,4681),(1024,5700)]),(z1511,[(72,1),(1024,3654),(1024,5700)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k125 : b125.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b126 : List (List Nat × List (Nat × Nat)) := [(z1512,[(1024,4305),(1024,15940)]),(z1513,[(1024,15940),(1024,201730)]),(z1514,[(96,1),(1024,15940),(1024,201730)]),(z1515,[(72,1),(1024,598021),(1024,5700)]),(z1516,[(128,1),(1024,4305),(1024,5314)]),(z1517,[(1024,5314),(1024,201730)]),(z1518,[(1024,15940),(1024,201730)]),(z1519,[(72,1),(1024,605188),(1024,15940)]),(z1520,[(96,1),(1024,605188),(1024,15940)]),(z1521,[(72,1),(1024,3654),(1024,5700)]),(z1522,[(72,1),(1024,594948),(1024,3654)]),(z1523,[(72,1),(96,1),(1024,343630),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k126 : b126.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b127 : List (List Nat × List (Nat × Nat)) := [(z1524,[(96,1),(1024,3664),(1024,15940)]),(z1525,[(1024,3664),(1024,15940)]),(z1526,[(1024,15940),(1024,201730)]),(z1527,[(128,1),(1024,605188),(1024,15940)]),(z1528,[(96,1),(1024,605188),(1024,3664)]),(z1529,[(72,1),(1024,15940),(1024,212995)]),(z1530,[(72,1),(168,1),(1024,3664),(1024,15940)]),(z1531,[(1024,15940),(1024,343630)]),(z1532,[(168,1),(1024,3664),(1024,15940)]),(z1533,[(1024,343630),(1024,15940)]),(z1534,[(1024,15940),(1024,201730)]),(z1535,[(1024,15940),(1024,201730)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k127 : b127.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b128 : List (List Nat × List (Nat × Nat)) := [(z1536,[(1024,15940),(1024,201730)]),(z1537,[(1024,21220),(1024,201730)]),(z1538,[(72,1),(1024,15940),(1024,212995)]),(z1539,[(1024,15940),(1024,201730)]),(z1540,[(96,1),(1024,15940),(1024,201730)]),(z1541,[(1024,15940),(1024,201730)]),(z1542,[(1024,15940),(1024,213577)]),(z1543,[(1024,15940),(1024,201730)]),(z1544,[(72,1),(1024,605188),(1024,15940)]),(z1545,[(1024,15940),(1024,201730)]),(z1546,[(96,1),(1024,605188),(1024,15940)]),(z1547,[(1024,343630),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k128 : b128.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b129 : List (List Nat × List (Nat × Nat)) := [(z1548,[(1024,3664),(1024,15940)]),(z1549,[(128,1),(1024,605188),(1024,15940)]),(z1550,[(128,1),(1024,605188),(1024,3664)]),(z1551,[(1024,15940),(1024,201730)]),(z1552,[(1024,15940),(1024,201730)]),(z1553,[(1024,21220),(1024,201730)]),(z1554,[(1024,5314),(1024,201730)]),(z1555,[(72,1),(1024,15940),(1024,212997)]),(z1556,[(1024,605188),(1024,15940)]),(z1557,[(1024,607630),(1024,15940)]),(z1558,[(72,1),(1024,2633),(1024,5700)]),(z1559,[(128,1),(1024,15940),(1024,201730)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k129 : b129.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b130 : List (List Nat × List (Nat × Nat)) := [(z1560,[(1024,2257),(1024,15940)]),(z1561,[(72,1),(1024,377422),(1024,5700)]),(z1562,[(96,1),(1024,2257),(1024,5314)]),(z1563,[(1024,5314),(1024,201730)]),(z1564,[(72,1),(1024,15940),(1024,212997)]),(z1565,[(1024,15940),(1024,343630)]),(z1566,[(1024,15940),(1024,201730)]),(z1567,[(128,1),(1024,15940),(1024,201730)]),(z1568,[(1024,605188),(1024,15940)]),(z1569,[(1024,607630),(1024,15940)]),(z1570,[(1024,15940),(1024,201730)]),(z1571,[(1024,15940),(1024,201730)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k130 : b130.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b131 : List (List Nat × List (Nat × Nat)) := [(z1572,[(1024,15940),(1024,201730)]),(z1573,[(1024,201730),(1024,15940)]),(z1574,[(1024,1222),(1024,5314)]),(z1575,[(1024,1222),(1024,15940)]),(z1576,[(1024,1222),(1024,15940)]),(z1577,[(168,1),(1024,212995),(1024,1222)]),(z1578,[(1024,201730),(1024,15940)]),(z1579,[(128,1),(1024,15940),(1024,201730)]),(z1580,[(1024,1222),(1024,15940)]),(z1581,[(1024,343630),(1024,3664)]),(z1582,[(1024,377422),(1024,213577)]),(z1583,[(1024,343630),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k131 : b131.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b132 : List (List Nat × List (Nat × Nat)) := [(z1584,[(1024,377422),(1024,213391)]),(z1585,[(1024,333390),(1024,4681)]),(z1586,[(1024,202321),(1024,3654)]),(z1587,[(1024,333390),(1024,2633)]),(z1588,[(1024,343630),(1024,201730)]),(z1589,[(1024,343630),(1024,201730)]),(z1590,[(112,0),(128,1),(144,0),(168,1),(184,0),(216,1)]),(z1591,[(112,0),(128,1),(144,0),(168,1),(184,0),(216,1)]),(z1592,[(96,1),(128,1),(1024,15940),(1024,343625)]),(z1593,[(96,1),(128,1),(1024,15940),(1024,213577)]),(z1594,[(96,1),(128,1),(168,1),(1024,343630),(1024,3664)]),(z1595,[(96,1),(128,1),(168,1),(1024,213577),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k132 : b132.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b133 : List (List Nat × List (Nat × Nat)) := [(z1596,[(96,1),(168,1),(1024,15940),(1024,343630)]),(z1597,[(96,1),(168,1),(1024,15940),(1024,343624)]),(z1598,[(96,1),(168,1),(1024,15940),(1024,213577)]),(z1599,[(1024,15940),(1024,201730)]),(z1600,[(1024,15940),(1024,201730)]),(z1601,[(1024,15940),(1024,201730)]),(z1602,[(80,0),(176,0)]),(z1603,[(80,0),(136,0)]),(z1604,[(80,0),(104,0),(136,0)]),(z1605,[]),(z1606,[(80,0),(104,0),(136,0)]),(z1607,[(80,0),(136,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k133 : b133.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b134 : List (List Nat × List (Nat × Nat)) := [(z1608,[(1024,401622),(1024,5314)]),(z1609,[(1024,607438),(1024,5314)]),(z1610,[(104,0),(1024,598225),(1024,4310)]),(z1611,[(1024,5314),(1024,201730)]),(z1612,[(1024,213577),(1024,5700)]),(z1613,[(1024,213577),(1024,3664)]),(z1614,[(1024,609606),(1024,598352)]),(z1615,[(1024,5314),(1024,598225)]),(z1616,[(1024,343630),(1024,3664)]),(z1617,[(128,1),(1024,343630),(1024,3664)]),(z1618,[(1024,407122),(1024,3664)]),(z1619,[(1024,603472),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k134 : b134.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b135 : List (List Nat × List (Nat × Nat)) := [(z1620,[(1024,213577),(1024,3664)]),(z1621,[(1024,598225),(1024,3664)]),(z1622,[(1024,598225),(1024,3664)]),(z1623,[(1024,603472),(1024,15940)]),(z1624,[(128,1),(1024,343630),(1024,3664)]),(z1625,[(128,1),(1024,603472),(1024,3664)]),(z1626,[(1024,607630),(1024,15940)]),(z1627,[(128,1),(1024,15940),(1024,343630)]),(z1628,[(1024,603472),(1024,607630)]),(z1629,[(1024,603538),(1024,15940)]),(z1630,[(128,1),(1024,607558),(1024,597328)]),(z1631,[(1024,5314),(1024,598225)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k135 : b135.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b136 : List (List Nat × List (Nat × Nat)) := [(z1632,[(1024,213354),(1024,1222)]),(z1633,[(1024,4681),(1024,5700)]),(z1634,[(128,1),(1024,3654),(1024,5700)]),(z1635,[(1024,603462),(1024,3654)]),(z1636,[(128,1),(1024,2633),(1024,5700)]),(z1637,[(1024,603538),(1024,2633)]),(z1638,[(1024,15940),(1024,201730)]),(z1639,[(128,1),(1024,15940),(1024,201730)]),(z1640,[(1024,201730),(1024,603472)]),(z1641,[(1024,15940),(1024,201730)]),(z1642,[(1024,201730),(1024,595280)]),(z1643,[(128,1),(1024,15940),(1024,201730)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k136 : b136.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b137 : List (List Nat × List (Nat × Nat)) := [(z1644,[(1024,15940),(1024,201730)]),(z1645,[(1024,5314),(1024,201730)]),(z1646,[(1024,213572),(1024,5314)]),(z1647,[(1024,205393),(1024,3664)]),(z1648,[(1024,213577),(1024,5314)]),(z1649,[(1024,5314),(1024,2640)]),(z1650,[(1024,5314),(1024,213577)]),(z1651,[(1024,213571),(1024,5314)]),(z1652,[(1024,213577),(1024,1222)]),(z1653,[(1024,1222),(1024,5314)]),(z1654,[(1024,213577),(1024,1222)]),(z1655,[(1024,213346),(1024,5314)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k137 : b137.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b138 : List (List Nat × List (Nat × Nat)) := [(z1656,[(1024,5314),(1024,3664)]),(z1657,[(1024,377026),(1024,197638)]),(z1658,[(1024,213346),(1024,1222)]),(z1659,[(1024,5314),(1024,197638)]),(z1660,[(144,0)]),(z1661,[(112,0),(224,1)]),(z1662,[(184,0)]),(z1663,[(1024,15940),(1024,3664)]),(z1664,[(1024,15940),(1024,213577)]),(z1665,[(176,1),(1024,15940),(1024,3664)]),(z1666,[(1024,15940),(1024,213391)]),(z1667,[(1024,5700),(1024,4681)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k138 : b138.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b139 : List (List Nat × List (Nat × Nat)) := [(z1668,[(1024,5700),(1024,3654)]),(z1669,[(1024,5700),(1024,2633)]),(z1670,[(1024,15940),(1024,201730)]),(z1671,[(1024,15940),(1024,201730)]),(z1672,[(80,2),(184,1),(288,1)]),(z1673,[(80,2),(288,1)]),(z1674,[(80,0),(176,0)]),(z1675,[(104,0)]),(z1676,[(80,2),(104,0),(136,0),(288,1)]),(z1677,[(80,2),(288,1)]),(z1678,[]),(z1679,[(104,0),(316,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k139 : b139.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b140 : List (List Nat × List (Nat × Nat)) := [(z1680,[]),(z1681,[(104,0)]),(z1682,[(104,0),(105,0),(154,1),(225,0),(241,0),(262,0)]),(z1683,[(1024,348910),(1024,2640)]),(z1684,[(1024,197638),(1024,199701)]),(z1685,[(1024,1222),(1024,5314)]),(z1686,[(1024,1222),(1024,5314)]),(z1687,[(1024,197638),(1024,199701)]),(z1688,[(1024,333550),(1024,1769)]),(z1689,[(136,0),(224,0)]),(z1690,[(136,0),(137,0),(154,1),(225,0),(249,0),(262,0),(1024,1609)]),(z1691,[(1024,333550),(1024,1616)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k140 : b140.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b141 : List (List Nat × List (Nat × Nat)) := [(z1692,[(1024,776590),(1024,1769)]),(z1693,[(1024,1222),(1024,5314)]),(z1694,[(136,1),(1024,213577),(1024,5700)]),(z1695,[(176,1),(1024,213577),(1024,5700)]),(z1696,[(176,1),(1024,213577),(1024,5699)]),(z1697,[(136,1),(1024,213577),(1024,5519)]),(z1698,[(1024,198217),(1024,5700)]),(z1699,[(1024,198217),(1024,5698)]),(z1700,[(1024,607630),(1024,5700)]),(z1701,[(1024,213577),(1024,5322)]),(z1702,[(1024,213577),(1024,5320)]),(z1703,[(1024,3664),(1024,15940)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k141 : b141.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b142 : List (List Nat × List (Nat × Nat)) := [(z1704,[(176,1),(1024,5314),(1024,593105)]),(z1705,[(152,1),(1024,343630),(1024,3664)]),(z1706,[(1024,343630),(1024,3664)]),(z1707,[(1024,407122),(1024,3664)]),(z1708,[(1024,598225),(1024,3664)]),(z1709,[(1024,15940),(1024,213577)]),(z1710,[(192,1),(1024,3664),(1024,15940)]),(z1711,[(1024,213577),(1024,5314)]),(z1712,[(1024,213577),(1024,2640)]),(z1713,[(1024,213577),(1024,15940)]),(z1714,[(1024,5314),(1024,598225)]),(z1715,[(1024,343630),(1024,15940)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k142 : b142.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b143 : List (List Nat × List (Nat × Nat)) := [(z1716,[(136,1),(152,1),(1024,343630),(1024,2640)]),(z1717,[(1024,598225),(1024,2640)]),(z1718,[(1024,598225),(1024,2640)]),(z1719,[(6,1),(14,1),(81,1),(114,1),(137,1),(153,1),(1024,2640),(1024,205393),(1024,15939)]),(z1720,[(1024,607630),(1024,15940)]),(z1721,[(1024,5314),(1024,213577)]),(z1722,[(1024,5314),(1024,598225)]),(z1723,[(1024,15759),(1024,343630)]),(z1724,[(176,1),(1024,607426),(1024,592081)]),(z1725,[(104,1),(136,1),(1024,15940),(1024,198217)]),(z1726,[(104,1),(136,1),(1024,15938),(1024,1616)]),(z1727,[(1024,343630),(1024,15940)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k143 : b143.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b144 : List (List Nat × List (Nat × Nat)) := [(z1728,[(136,1),(176,1),(1024,15938),(1024,1616)]),(z1729,[(1024,598210),(1024,1616)]),(z1730,[(136,1),(176,1),(1024,204356),(1024,198217)]),(z1731,[(1024,598210),(1024,15940)]),(z1732,[(80,1),(1024,213577),(1024,1222)]),(z1733,[(1024,213577),(1024,1222)]),(z1734,[(1024,213577),(1024,1222)]),(z1735,[(1024,1222),(1024,5314)]),(z1736,[(1024,598225),(1024,1222)]),(z1737,[(1024,1222),(1024,5314)]),(z1738,[(1024,213577),(1024,1222)]),(z1739,[(1024,213577),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k144 : b144.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b145 : List (List Nat × List (Nat × Nat)) := [(z1740,[(1024,213577),(1024,1222)]),(z1741,[(1024,1222),(1024,5314)]),(z1742,[(1024,598225),(1024,1222)]),(z1743,[(6,1),(105,1),(114,1),(146,1),(1024,1609),(1024,333390),(1024,5700)]),(z1744,[(1024,1609),(1024,5700)]),(z1745,[(6,1),(105,1),(114,1),(137,1),(146,1),(1024,1606),(1024,333390),(1024,5698)]),(z1746,[(6,1),(58,1),(114,1),(137,1),(146,1),(1024,1609),(1024,5700),(1024,333390)]),(z1747,[(112,2),(144,0),(184,0),(216,1),(296,1)]),(z1748,[(1024,15940),(1024,213577)]),(z1749,[(168,1),(1024,15940),(1024,3664)]),(z1750,[(96,1),(1024,395849),(1024,15940)]),(z1751,[(1024,213577),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k145 : b145.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b146 : List (List Nat × List (Nat × Nat)) := [(z1752,[(1024,607586),(1024,592208)]),(z1753,[(1024,607438),(1024,5314)]),(z1754,[(1024,607426),(1024,592081)]),(z1755,[(1024,213577),(1024,343630)]),(z1756,[(72,1),(152,0),(168,1),(192,0),(216,1),(240,0),(272,1)]),(z1757,[(128,1),(168,1),(216,1),(1024,15940),(1024,201730)]),(z1758,[(72,1),(144,0),(184,1),(200,2),(216,1),(248,0),(272,1),(376,1)]),(z1759,[(72,1),(144,1),(168,1),(1024,343630),(1024,15940)]),(z1760,[(72,1),(168,1),(1024,15940),(1024,213577)]),(z1761,[(152,2),(168,1),(192,0),(216,1),(240,0),(272,1),(360,0),(368,1)]),(z1762,[(152,2),(168,1),(192,0),(216,1),(240,0),(272,1),(368,1)]),(z1763,[(152,1),(168,1),(192,0),(216,1),(240,0),(248,1),(272,1),(368,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k146 : b146.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b147 : List (List Nat × List (Nat × Nat)) := [(z1764,[(152,1),(168,1),(216,1)]),(z1765,[(152,1),(168,1),(216,1)]),(z1766,[(152,1),(168,1),(216,1),(272,1),(368,1)]),(z1767,[(152,2),(168,1),(216,1),(272,1),(368,1)]),(z1768,[(72,1),(152,2),(168,1),(192,0),(216,1),(240,0),(272,1),(368,1)]),(z1769,[(152,2),(168,1),(192,0),(216,1),(272,1),(368,1)]),(z1770,[(152,2),(168,1),(192,0),(240,0),(272,1),(368,1)]),(z1771,[(152,2),(168,1),(192,0),(240,0),(272,1),(368,1)]),(z1772,[(152,1),(168,1),(272,1),(296,0)]),(z1773,[(73,1),(138,1),(152,1),(154,1),(168,1),(169,1),(181,1),(193,1),(217,1),(297,0),(314,1)]),(z1774,[(152,2),(168,1),(216,1),(240,0),(272,1),(368,1)]),(z1775,[(152,0),(192,0),(216,1),(240,0),(272,1),(368,1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k147 : b147.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b148 : List (List Nat × List (Nat × Nat)) := [(z1776,[(168,1),(192,0),(272,1),(296,0)]),(z1777,[(73,1),(168,1),(169,1),(192,0),(193,0),(217,1),(285,1),(297,0)]),(z1778,[(128,1),(168,1),(1024,343630),(1024,15940)]),(z1779,[(128,1),(168,1),(216,1),(272,1),(360,1)]),(z1780,[(73,1),(106,1),(128,1),(129,1),(141,1),(168,1),(169,1),(178,1),(202,1),(216,1),(217,1),(226,1),(296,1),(297,1),(306,1),(1024,603472)]),(z1781,[(72,1),(128,1),(168,1),(1024,213577),(1024,343630)]),(z1782,[(72,1),(128,1),(168,1),(1024,15940),(1024,213577)]),(z1783,[(128,1),(168,1),(192,1),(1024,343630),(1024,3664)]),(z1784,[(128,1),(168,1),(192,1),(1024,411214),(1024,15940)]),(z1785,[(128,1),(168,1),(1024,343630),(1024,3664)]),(z1786,[(128,1),(168,1),(216,1),(1024,343630),(1024,3664)]),(z1787,[(72,1),(128,1),(168,1),(216,1),(1024,205393),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k148 : b148.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b149 : List (List Nat × List (Nat × Nat)) := [(z1788,[(72,1),(128,1),(168,1),(216,1),(1024,407122),(1024,3664)]),(z1789,[(128,1),(168,1),(192,1),(1024,15940),(1024,205393)]),(z1790,[(128,1),(168,1),(192,1),(216,1),(1024,343630),(1024,3664)]),(z1791,[(128,1),(168,1),(1024,343630),(1024,15940)]),(z1792,[(128,1),(168,1),(216,1),(1024,213577),(1024,343630)]),(z1793,[(128,1),(168,1),(216,1),(1024,205393),(1024,2640)]),(z1794,[(128,1),(1024,348910),(1024,21220)]),(z1795,[(128,1),(240,1),(1024,377422),(1024,15940)]),(z1796,[(128,1),(216,1),(240,1),(1024,205393),(1024,15940)]),(z1797,[(128,1),(192,1),(1024,607630),(1024,15940)]),(z1798,[(128,1),(1024,607630),(1024,15940)]),(z1799,[(128,1),(216,1),(1024,15940),(1024,213577)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k149 : b149.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b150 : List (List Nat × List (Nat × Nat)) := [(z1800,[(72,1),(128,1),(168,1),(216,1),(1024,213577),(1024,343630)]),(z1801,[(128,1),(1024,348910),(1024,21220)]),(z1802,[(128,1),(192,1),(1024,15940),(1024,213577)]),(z1803,[(128,1),(192,1),(1024,343630),(1024,15940)]),(z1804,[(128,1),(1024,343630),(1024,15940)]),(z1805,[(72,1),(128,1),(216,1),(1024,213577),(1024,343630)]),(z1806,[(128,1),(216,1),(240,1),(1024,3664),(1024,15940)]),(z1807,[(128,1),(168,1),(192,1),(216,1),(1024,343630),(1024,3664)]),(z1808,[(128,1),(168,1),(1024,407122),(1024,15940)]),(z1809,[(128,1),(168,1),(192,1),(1024,607630),(1024,15940)]),(z1810,[(128,1),(168,1),(1024,607630),(1024,3664)]),(z1811,[(128,1),(168,1),(216,1),(1024,213577),(1024,343630)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k150 : b150.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b151 : List (List Nat × List (Nat × Nat)) := [(z1812,[(128,1),(168,1),(216,1),(1024,343630),(1024,1616)]),(z1813,[(128,1),(168,1),(216,1),(1024,213577),(1024,343630)]),(z1814,[(128,1),(216,1),(1024,15940),(1024,213577)]),(z1815,[(168,1),(1024,348910),(1024,21220)]),(z1816,[(216,1),(1024,213737),(1024,21220)]),(z1817,[(168,1),(1024,343630),(1024,1222)]),(z1818,[(168,1),(216,1),(1024,205393),(1024,1222)]),(z1819,[(216,1),(1024,1222),(1024,15940)]),(z1820,[(128,1),(168,1),(1024,343630),(1024,15940)]),(z1821,[(128,1),(168,1),(216,1),(1024,3664),(1024,15940)]),(z1822,[(128,1),(1024,343630),(1024,15940)]),(z1823,[(128,1),(1024,213577),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k151 : b151.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b152 : List (List Nat × List (Nat × Nat)) := [(z1824,[(128,1),(216,1),(1024,213577),(1024,1222)]),(z1825,[(72,1),(128,1),(168,1),(216,1),(1024,213577),(1024,1222)]),(z1826,[(128,1),(1024,218857),(1024,1222)]),(z1827,[(128,1),(1024,15940),(1024,213577)]),(z1828,[(128,1),(216,1),(1024,213577),(1024,1222)]),(z1829,[(128,1),(1024,343630),(1024,1222)]),(z1830,[(128,1),(1024,343630),(1024,15940)]),(z1831,[(72,1),(128,1),(216,1),(1024,213577),(1024,1222)]),(z1832,[(128,1),(216,1),(1024,3664),(1024,15940)]),(z1833,[(128,1),(216,1),(1024,343630),(1024,1222)]),(z1834,[(128,1),(168,1),(216,1),(1024,343630),(1024,3664)]),(z1835,[(128,1),(168,1),(1024,205393),(1024,1222)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k152 : b152.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b153 : List (List Nat × List (Nat × Nat)) := [(z1836,[(128,1),(168,1),(1024,606409),(1024,1222)]),(z1837,[(128,1),(168,1),(1024,606409),(1024,3664)]),(z1838,[(128,1),(168,1),(216,1),(1024,213577),(1024,1222)]),(z1839,[(128,1),(216,1),(1024,213577),(1024,1222)]),(z1840,[(216,1),(1024,218857),(1024,1222)]),(z1841,[(216,1),(1024,213577),(1024,15940)]),(z1842,[(180,1),(216,1),(1024,377422),(1024,15940)]),(z1843,[(216,1),(1024,411214),(1024,1222)]),(z1844,[(168,1),(216,1),(1024,15940),(1024,213577)]),(z1845,[(168,1),(216,1),(1024,213577),(1024,1222)]),(z1846,[(168,1),(228,1),(1024,343630),(1024,1222)]),(z1847,[(168,1),(1024,343630),(1024,15940)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k153 : b153.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b154 : List (List Nat × List (Nat × Nat)) := [(z1848,[(72,1),(128,1),(216,1),(1024,1222),(1024,15940)]),(z1849,[(1024,218857),(1024,1222)]),(z1850,[(216,1),(1024,343630),(1024,1222)]),(z1851,[(96,1),(216,1),(1024,343630),(1024,1222)]),(z1852,[(96,1),(1024,1222),(1024,15940)]),(z1853,[(1024,1222),(1024,15940)]),(z1854,[(216,1),(1024,213577),(1024,343630)]),(z1855,[(216,1),(1024,205393),(1024,3664)]),(z1856,[(168,1),(216,1),(1024,213577),(1024,343630)]),(z1857,[(168,1),(216,1),(1024,213577),(1024,1222)]),(z1858,[(1024,343630),(1024,201730)]),(z1859,[(112,2),(144,0),(184,0),(216,1),(360,1),(388,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k154 : b154.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b155 : List (List Nat × List (Nat × Nat)) := [(z1860,[(216,1)]),(z1861,[(112,2),(144,0),(184,0),(272,1),(360,1)]),(z1862,[(112,2),(113,0),(114,1),(129,1),(141,1),(144,0),(145,2),(169,1),(184,0),(185,0),(202,1),(217,1),(289,0),(296,1),(297,2),(305,0),(306,1),(313,0),(326,0)]),(z1863,[(1024,348910),(1024,3664)]),(z1864,[(1024,607630),(1024,603472)]),(z1865,[(1024,1222),(1024,603472)]),(z1866,[(1024,343630),(1024,15940)]),(z1867,[(168,1),(233,1),(1024,603472),(1024,343630),(1024,592912),(1024,598225)]),(z1868,[(96,1),(128,1),(1024,603472),(1024,15940)]),(z1869,[(96,1),(128,1),(168,1),(1024,343630),(1024,3664)]),(z1870,[(168,1),(1024,407122),(1024,3664)]),(z1871,[(96,1),(128,1),(168,1),(1024,603472),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k155 : b155.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b156 : List (List Nat × List (Nat × Nat)) := [(z1872,[(2,1),(10,1),(57,1),(82,1),(97,1),(113,1),(129,1),(138,1),(145,1),(154,1),(169,1),(178,1),(1024,3664),(1024,205393),(1024,15940)]),(z1873,[(96,1),(168,1),(1024,15940),(1024,213577)]),(z1874,[(128,1),(168,1),(1024,603472),(1024,607630)]),(z1875,[(96,1),(168,1),(1024,603538),(1024,15940)]),(z1876,[(96,1),(168,1),(1024,1222),(1024,15940)]),(z1877,[(128,1),(168,1),(1024,1222),(1024,603472)]),(z1878,[(96,1),(168,1),(1024,603505),(1024,1222)]),(z1879,[(1024,5314),(1024,213577)]),(z1880,[(1024,205393),(1024,3664)]),(z1881,[(1024,5314),(1024,213577)]),(z1882,[(1024,213577),(1024,1222)]),(z1883,[(1024,5314),(1024,201730)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k156 : b156.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b157 : List (List Nat × List (Nat × Nat)) := [(z1884,[(152,0),(168,1),(192,0),(216,1),(240,0),(272,1)]),(z1885,[(128,1),(168,1),(1024,15940),(1024,213577)]),(z1886,[(128,1),(168,1),(216,1),(1024,407122),(1024,3664)]),(z1887,[(128,1),(216,1),(1024,15940),(1024,213577)]),(z1888,[(128,1),(216,1),(1024,213577),(1024,1222)]),(z1889,[(56,1),(1024,15940),(1024,201730)]),(z1890,[(112,0),(232,0)]),(z1891,[(112,0),(184,0),(272,1)]),(z1892,[(112,0),(144,0),(184,0),(388,0)]),(z1893,[(112,0),(184,0)]),(z1894,[(144,0),(272,1)]),(z1895,[(129,1),(144,0),(145,0),(289,0),(297,0),(305,0),(313,0),(326,0),(1024,597328)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k157 : b157.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b158 : List (List Nat × List (Nat × Nat)) := [(z1896,[(1024,348910),(1024,3664)]),(z1897,[(1024,21220),(1024,218857)]),(z1898,[(112,0),(216,1),(272,1),(288,0)]),(z1899,[(112,0),(113,0),(129,1),(145,0),(216,1),(217,1),(289,0),(297,0),(326,0),(1024,15940)]),(z1900,[(216,1),(1024,348910),(1024,3664)]),(z1901,[(1024,776590),(1024,21220)]),(z1902,[(1024,407766),(1024,5314)]),(z1903,[(1024,5314),(1024,598225)]),(z1904,[(1024,1222),(1024,5314)]),(z1905,[(184,0),(1024,1222),(1024,5314)]),(z1906,[(1024,4841),(1024,5860)]),(z1907,[(184,0),(288,0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k158 : b158.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b159 : List (List Nat × List (Nat × Nat)) := [(z1908,[(129,1),(145,0),(184,0),(185,0),(289,0),(313,0),(326,0),(1024,4681)]),(z1909,[(1024,3814),(1024,5860)]),(z1910,[(1024,2793),(1024,5860)]),(z1911,[(1024,21220),(1024,201730)]),(z1912,[(144,0),(168,1),(1024,4310),(1024,5314)]),(z1913,[(1024,5314),(1024,201730)]),(z1914,[(1024,21220),(1024,201730)]),(z1915,[(128,1),(184,0),(1024,2262),(1024,5314)]),(z1916,[(184,0),(1024,5314),(1024,201730)]),(z1917,[(112,0),(184,0),(1024,1222),(1024,5314)]),(z1918,[(1024,213577),(1024,5700)]),(z1919,[(1024,205393),(1024,5700)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k159 : b159.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b160 : List (List Nat × List (Nat × Nat)) := [(z1920,[(1024,377422),(1024,5700)]),(z1921,[(1024,213577),(1024,5700)]),(z1922,[(1024,15940),(1024,213577)]),(z1923,[(216,1),(1024,3664),(1024,15940)]),(z1924,[(1024,213577),(1024,15940)]),(z1925,[(1024,5314),(1024,598225)]),(z1926,[(1024,15940),(1024,343630)]),(z1927,[(1024,343630),(1024,3664)]),(z1928,[(1024,407122),(1024,3664)]),(z1929,[(1024,598225),(1024,3664)]),(z1930,[(2,1),(97,1),(169,1),(1024,3664),(1024,205393),(1024,15940)]),(z1931,[(2,1),(97,1),(129,1),(1024,15940),(1024,213577),(1024,343630)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k160 : b160.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b161 : List (List Nat × List (Nat × Nat)) := [(z1932,[(216,1),(1024,377422),(1024,15940)]),(z1933,[(2,1),(97,1),(129,1),(168,1),(169,1),(1024,3664),(1024,204369),(1024,15940)]),(z1934,[(1024,15940),(1024,213577)]),(z1935,[(1024,5314),(1024,598225)]),(z1936,[(1024,15940),(1024,343630)]),(z1937,[(2,1),(97,1),(169,1),(197,1),(1024,15940),(1024,213391),(1024,343630)]),(z1938,[(1024,213577),(1024,1222)]),(z1939,[(1024,213577),(1024,1222)]),(z1940,[(1024,1222),(1024,5314)]),(z1941,[(1024,598225),(1024,1222)]),(z1942,[(2,1),(97,1),(129,1),(1024,4681),(1024,333390),(1024,5700)]),(z1943,[(1024,333390),(1024,5700)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k161 : b161.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b162 : List (List Nat × List (Nat × Nat)) := [(z1944,[(2,1),(97,1),(129,1),(169,1),(1024,3654),(1024,202321),(1024,5700)]),(z1945,[(2,1),(97,1),(118,1),(169,1),(1024,411214),(1024,2633),(1024,5700)]),(z1946,[(96,1),(1024,343630),(1024,15940)]),(z1947,[(168,1),(1024,15940),(1024,201730)]),(z1948,[(1024,5314),(1024,201730)]),(z1949,[(1024,15940),(1024,201730)]),(z1950,[(2,1),(73,1),(97,1),(169,1),(1024,201730),(1024,15940),(1024,212997)]),(z1951,[(2,1),(73,1),(97,1),(169,1),(1024,201730),(1024,15940),(1024,212995)]),(z1952,[(1024,609606),(1024,598352)]),(z1953,[(80,0),(136,0),(1024,598225),(1024,5314)]),(z1954,[(1024,407122),(1024,3664)]),(z1955,[(1024,598225),(1024,3664)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k162 : b162.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b163 : List (List Nat × List (Nat × Nat)) := [(z1956,[(1024,607630),(1024,603472)]),(z1957,[(168,1),(1024,607558),(1024,597328)]),(z1958,[(176,0),(1024,5314),(1024,598225)]),(z1959,[(1024,201730),(1024,603472)]),(z1960,[(1024,201730),(1024,595280)]),(z1961,[(176,0),(1024,201730),(1024,5314)]),(z1962,[(80,2),(232,1),(1024,5314),(1024,593105)]),(z1963,[(1024,407122),(1024,3664)]),(z1964,[(1024,598225),(1024,5314)]),(z1965,[(1024,598225),(1024,2640)]),(z1966,[(1024,5314),(1024,598225)]),(z1967,[(80,2),(232,1),(1024,607426),(1024,592081)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k163 : b163.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b164 : List (List Nat × List (Nat × Nat)) := [(z1968,[(104,0),(1024,1222),(1024,5314)]),(z1969,[(80,0),(1024,1222),(1024,5314)]),(z1970,[(176,0),(1024,1222),(1024,5314)]),(z1971,[(152,1),(168,1),(216,1),(1024,348910),(1024,21220)]),(z1972,[(152,2),(168,1),(192,0),(216,1),(240,0),(272,1),(336,1),(360,0),(440,1)]),(z1973,[(73,1),(138,1),(152,2),(153,0),(154,1),(168,1),(169,1),(181,1),(192,0),(193,2),(216,1),(217,1),(226,1),(240,0),(241,0),(258,1),(272,1),(273,1),(282,1),(361,0),(368,1),(369,2),(377,0),(378,1),(385,0),(398,0),(1024,15940),(1024,603472)]),(z1974,[(168,1),(216,1),(272,1),(1024,348910),(1024,3664)]),(z1975,[(152,1),(168,1),(272,1),(1024,21220),(1024,218857)]),(z1976,[(168,1),(272,1),(1024,218857),(1024,1222)]),(z1977,[(2,1),(14,1),(57,1),(73,1),(82,1),(106,1),(128,1),(129,1),(153,1),(168,1),(169,1),(178,1),(193,1),(202,1),(226,1),(241,1),(250,1),(1024,15940),(1024,213577),(1024,343630)]),(z1978,[(128,1),(168,1),(272,1),(1024,343630),(1024,15940)]),(z1979,[(2,1),(14,1),(57,1),(73,1),(82,1),(106,1),(128,1),(129,1),(153,1),(168,1),(169,1),(178,1),(193,1),(202,1),(216,1),(217,1),(226,1),(241,1),(250,1),(1024,3664),(1024,205393),(1024,15940)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k164 : b164.all (fun a => P_ a.1 a.2) = true := by decide +kernel
def b165 : List (List Nat × List (Nat × Nat)) := [(z1980,[(2,1),(14,1),(57,1),(73,1),(82,1),(106,1),(114,1),(128,1),(129,1),(142,1),(153,1),(178,1),(193,1),(202,1),(216,1),(217,1),(226,1),(241,1),(250,1),(1024,15940),(1024,213577),(1024,343630)]),(z1981,[(2,1),(14,1),(57,1),(73,1),(82,1),(128,1),(129,1),(142,1),(216,1),(217,1),(1024,1222),(1024,15940),(1024,213577)]),(z1982,[(216,1),(1024,603472),(1024,767317)]),(z1983,[(216,1),(1024,407122),(1024,3664)]),(z1984,[(168,1),(216,1),(232,0),(1024,607630),(1024,603472)]),(z1985,[(168,1),(216,1),(232,0),(1024,1222),(1024,603472)]),(z1986,[(112,0),(184,0),(1024,5314),(1024,598225)]),(z1987,[(1024,407122),(1024,3664)]),(z1988,[(112,0),(232,0),(1024,5314),(1024,598225)]),(z1989,[(112,0),(144,0),(232,0),(1024,1222),(1024,5314)]),(z1990,[(144,0),(232,0),(1024,5314),(1024,201730)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k165 : b165.all (fun a => P_ a.1 a.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows_in_order : T_.toList = ((((((((b0 ++ b1) ++ (b2 ++ (b3 ++ b4))) ++ ((b5 ++ b6) ++ (b7 ++ (b8 ++ b9)))) ++ (((b10 ++ b11) ++ (b12 ++ (b13 ++ b14))) ++ ((b15 ++ b16) ++ (b17 ++ (b18 ++ b19))))) ++ ((((b20 ++ b21) ++ (b22 ++ (b23 ++ b24))) ++ ((b25 ++ b26) ++ (b27 ++ (b28 ++ b29)))) ++ (((b30 ++ b31) ++ (b32 ++ (b33 ++ b34))) ++ ((b35 ++ (b36 ++ b37)) ++ (b38 ++ (b39 ++ b40)))))) ++ (((((b41 ++ b42) ++ (b43 ++ (b44 ++ b45))) ++ ((b46 ++ b47) ++ (b48 ++ (b49 ++ b50)))) ++ (((b51 ++ b52) ++ (b53 ++ (b54 ++ b55))) ++ ((b56 ++ (b57 ++ b58)) ++ (b59 ++ (b60 ++ b61))))) ++ ((((b62 ++ b63) ++ (b64 ++ (b65 ++ b66))) ++ ((b67 ++ b68) ++ (b69 ++ (b70 ++ b71)))) ++ (((b72 ++ b73) ++ (b74 ++ (b75 ++ b76))) ++ ((b77 ++ (b78 ++ b79)) ++ (b80 ++ (b81 ++ b82))))))) ++ ((((((b83 ++ b84) ++ (b85 ++ (b86 ++ b87))) ++ ((b88 ++ b89) ++ (b90 ++ (b91 ++ b92)))) ++ (((b93 ++ b94) ++ (b95 ++ (b96 ++ b97))) ++ ((b98 ++ b99) ++ (b100 ++ (b101 ++ b102))))) ++ ((((b103 ++ b104) ++ (b105 ++ (b106 ++ b107))) ++ ((b108 ++ b109) ++ (b110 ++ (b111 ++ b112)))) ++ (((b113 ++ b114) ++ (b115 ++ (b116 ++ b117))) ++ ((b118 ++ (b119 ++ b120)) ++ (b121 ++ (b122 ++ b123)))))) ++ (((((b124 ++ b125) ++ (b126 ++ (b127 ++ b128))) ++ ((b129 ++ b130) ++ (b131 ++ (b132 ++ b133)))) ++ (((b134 ++ b135) ++ (b136 ++ (b137 ++ b138))) ++ ((b139 ++ (b140 ++ b141)) ++ (b142 ++ (b143 ++ b144))))) ++ ((((b145 ++ b146) ++ (b147 ++ (b148 ++ b149))) ++ ((b150 ++ b151) ++ (b152 ++ (b153 ++ b154)))) ++ (((b155 ++ b156) ++ (b157 ++ (b158 ++ b159))) ++ ((b160 ++ (b161 ++ b162)) ++ (b163 ++ (b164 ++ b165))))))))).map Prod.fst := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table_ok : ∀ x, T_.mem x = true → ∃ h, P_ x h = true := cover _ _ rows_in_order (all_app (all_app (all_app (all_app (all_app (all_app (all_app k0 k1) (all_app k2 (all_app k3 k4))) (all_app (all_app k5 k6) (all_app k7 (all_app k8 k9)))) (all_app (all_app (all_app k10 k11) (all_app k12 (all_app k13 k14))) (all_app (all_app k15 k16) (all_app k17 (all_app k18 k19))))) (all_app (all_app (all_app (all_app k20 k21) (all_app k22 (all_app k23 k24))) (all_app (all_app k25 k26) (all_app k27 (all_app k28 k29)))) (all_app (all_app (all_app k30 k31) (all_app k32 (all_app k33 k34))) (all_app (all_app k35 (all_app k36 k37)) (all_app k38 (all_app k39 k40)))))) (all_app (all_app (all_app (all_app (all_app k41 k42) (all_app k43 (all_app k44 k45))) (all_app (all_app k46 k47) (all_app k48 (all_app k49 k50)))) (all_app (all_app (all_app k51 k52) (all_app k53 (all_app k54 k55))) (all_app (all_app k56 (all_app k57 k58)) (all_app k59 (all_app k60 k61))))) (all_app (all_app (all_app (all_app k62 k63) (all_app k64 (all_app k65 k66))) (all_app (all_app k67 k68) (all_app k69 (all_app k70 k71)))) (all_app (all_app (all_app k72 k73) (all_app k74 (all_app k75 k76))) (all_app (all_app k77 (all_app k78 k79)) (all_app k80 (all_app k81 k82))))))) (all_app (all_app (all_app (all_app (all_app (all_app k83 k84) (all_app k85 (all_app k86 k87))) (all_app (all_app k88 k89) (all_app k90 (all_app k91 k92)))) (all_app (all_app (all_app k93 k94) (all_app k95 (all_app k96 k97))) (all_app (all_app k98 k99) (all_app k100 (all_app k101 k102))))) (all_app (all_app (all_app (all_app k103 k104) (all_app k105 (all_app k106 k107))) (all_app (all_app k108 k109) (all_app k110 (all_app k111 k112)))) (all_app (all_app (all_app k113 k114) (all_app k115 (all_app k116 k117))) (all_app (all_app k118 (all_app k119 k120)) (all_app k121 (all_app k122 k123)))))) (all_app (all_app (all_app (all_app (all_app k124 k125) (all_app k126 (all_app k127 k128))) (all_app (all_app k129 k130) (all_app k131 (all_app k132 k133)))) (all_app (all_app (all_app k134 k135) (all_app k136 (all_app k137 k138))) (all_app (all_app k139 (all_app k140 k141)) (all_app k142 (all_app k143 k144))))) (all_app (all_app (all_app (all_app k145 k146) (all_app k147 (all_app k148 k149))) (all_app (all_app k150 k151) (all_app k152 (all_app k153 k154)))) (all_app (all_app (all_app k155 k156) (all_app k157 (all_app k158 k159))) (all_app (all_app k160 (all_app k161 k162)) (all_app k163 (all_app k164 k165))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (8657985 : ℕ).testBit (5 * u.val + v.val)) C) :=
  signed_rep_lb 8657985 9 0 1 PD_ PM_ XS_ G_ T_ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) table_ok (by decide +kernel)
end PEqualNP.Outside.L_meta_69904

open PEqualNP.Outside.L_meta_69904 in
theorem PEqualNP.Outside.L_meta_69904 : ¬ (
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8657985 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hfan, _hback, hsize, hrep⟩
  exact result ⟨C, hfan, hsize, hrep⟩
