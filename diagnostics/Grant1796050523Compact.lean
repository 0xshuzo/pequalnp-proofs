import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19524_aux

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
def urootHint (ws : List Nat) : Nat := (([] : List (List Nat × Nat)).lookup (isort ws)).getD 0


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




def quadPi (i : Nat) : List Nat :=
  let z := i-1
  [z/32768,(z/1024)%32,(z/32)%32,z%32]
def xPass (S : BT) (M Y t : Nat) (ws : List Nat) (i : Nat) : Bool :=
  if i = 0 then true else
  if actL (quadPi i) M = 15 ∧ actL (quadPi i) Y = 5 then
    !(S.mem (t :: isort (ws.map (actL (quadPi i)))))
  else true
theorem xPass_sound {M Y t ws} (S : BT)
    (hs : ∀ t es, NatRun 15 5 t es → S.mem (t :: isort es) = false)
    (h : NatRun M Y t ws) (i : Nat) : xPass S M Y t ws i = true := by
  unfold xPass
  split
  · rfl
  · split
    · rename_i hc
      have hi : ∀ a, actL (quadPi i) (a ^^^ M) = actL (quadPi i) a ^^^ 15 := by
        intro a
        rw [actL_xor, hc.1]
      have hx := Run.map (actL (quadPi i)) (inv' := (· ^^^ 15))
        (meet' := (· &&& ·)) (join' := (· ||| ·)) hi (actL_and (quadPi i)) (actL_or (quadPi i)) h
      rw [hc.2] at hx
      simp [hs _ _ hx]
    · rfl
def xGood (S : BT) (M Y t : Nat) (ws : List Nat) (hin : List (Nat × Nat)) : Bool :=
  if t ≤ ws.length+1 then hin.all (fun x => x.1 != 1025 || xPass S M Y t ws x.2) else true
theorem xGood_sound {M Y t ws} (S : BT)
    (hs : ∀ t es, NatRun 15 5 t es → S.mem (t :: isort es) = false)
    (h : NatRun M Y t ws) (hin : List (Nat × Nat)) : xGood S M Y t ws hin = true := by
  unfold xGood
  split
  · apply List.all_eq_true.mpr
    intro x _
    simp [xPass_sound S hs h]
  · rfl
def spd : List (Nat × Nat) := [(1,7),(3,1)]
def spm : List (Nat × Nat) := [(1,5),(3,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sT : BT := (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf [2,3,6] .lf) [2,3,9] .lf) [2,6,12] (.nd .lf [2,9,12] .lf)) [3,0,3,6] (.nd (.nd .lf [3,0,3,9] .lf) [3,0,6,12] (.nd .lf [3,0,9,12] .lf))) [3,3,3,6] (.nd (.nd (.nd (.nd .lf [3,3,3,9] .lf) [3,3,6] .lf) [3,3,6,6] (.nd .lf [3,3,6,15] .lf)) [3,3,9] (.nd (.nd .lf [3,3,9,9] .lf) [3,3,9,15] (.nd .lf [3,6,6,12] .lf)))) [3,6,12] (.nd (.nd (.nd (.nd (.nd .lf [3,6,12,12] .lf) [3,6,12,15] .lf) [3,9,9,12] (.nd .lf [3,9,12] .lf)) [3,9,12,12] (.nd (.nd .lf [3,9,12,15] .lf) [4,0,0,3,6] (.nd .lf [4,0,0,3,9] .lf))) [4,0,0,6,12] (.nd (.nd (.nd .lf [4,0,0,9,12] .lf) [4,0,3,3,6] (.nd .lf [4,0,3,3,9] .lf)) [4,0,3,6] (.nd (.nd .lf [4,0,3,6,6] .lf) [4,0,3,6,15] (.nd .lf [4,0,3,9] .lf))))) [4,0,3,9,9] (.nd (.nd (.nd (.nd (.nd (.nd .lf [4,0,3,9,15] .lf) [4,0,6,6,12] .lf) [4,0,6,12] (.nd .lf [4,0,6,12,12] .lf)) [4,0,6,12,15] (.nd (.nd .lf [4,0,9,9,12] .lf) [4,0,9,12] (.nd .lf [4,0,9,12,12] .lf))) [4,0,9,12,15] (.nd (.nd (.nd .lf [4,3,3,6,15] .lf) [4,3,3,9,15] (.nd .lf [4,3,6,6,15] .lf)) [4,3,6,15] (.nd (.nd .lf [4,3,6,15,15] .lf) [4,3,9,9,15] (.nd .lf [4,3,9,15] .lf)))) [4,3,9,15,15] (.nd (.nd (.nd (.nd (.nd .lf [4,6,6,12,15] .lf) [4,6,12,12,15] .lf) [4,6,12,15] (.nd .lf [4,6,12,15,15] .lf)) [4,9,9,12,15] (.nd (.nd .lf [4,9,12,12,15] .lf) [4,9,12,15] (.nd .lf [4,9,12,15,15] .lf))) [5,0,0,0,3,6] (.nd (.nd (.nd .lf [5,0,0,0,3,9] .lf) [5,0,0,0,6,12] (.nd .lf [5,0,0,0,9,12] .lf)) [5,0,0,3,3,6] (.nd (.nd .lf [5,0,0,3,3,9] .lf) [5,0,0,3,6] (.nd .lf [5,0,0,3,6,6] .lf)))))) [5,0,0,3,6,15] (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf [5,0,0,3,9] .lf) [5,0,0,3,9,9] .lf) [5,0,0,3,9,15] (.nd .lf [5,0,0,6,6,12] .lf)) [5,0,0,6,12] (.nd (.nd .lf [5,0,0,6,12,12] .lf) [5,0,0,6,12,15] (.nd .lf [5,0,0,9,9,12] .lf))) [5,0,0,9,12] (.nd (.nd (.nd (.nd .lf [5,0,0,9,12,12] .lf) [5,0,0,9,12,15] .lf) [5,0,3,3,6,15] (.nd .lf [5,0,3,3,9,15] .lf)) [5,0,3,6,6,15] (.nd (.nd .lf [5,0,3,6,15] .lf) [5,0,3,6,15,15] (.nd .lf [5,0,3,9,9,15] .lf)))) [5,0,3,9,15] (.nd (.nd (.nd (.nd (.nd .lf [5,0,3,9,15,15] .lf) [5,0,6,6,12,15] .lf) [5,0,6,12,12,15] (.nd .lf [5,0,6,12,15] .lf)) [5,0,6,12,15,15] (.nd (.nd .lf [5,0,9,9,12,15] .lf) [5,0,9,12,12,15] (.nd .lf [5,0,9,12,15] .lf))) [5,0,9,12,15,15] (.nd (.nd (.nd .lf [5,3,3,6,15,15] .lf) [5,3,3,9,15,15] (.nd .lf [5,3,6,6,15,15] .lf)) [5,3,6,15,15] (.nd (.nd .lf [5,3,6,15,15,15] .lf) [5,3,9,9,15,15] (.nd .lf [5,3,9,15,15] .lf))))) [5,3,9,15,15,15] (.nd (.nd (.nd (.nd (.nd (.nd .lf [5,6,6,12,15,15] .lf) [5,6,12,12,15,15] .lf) [5,6,12,15,15] (.nd .lf [5,6,12,15,15,15] .lf)) [5,9,9,12,15,15] (.nd (.nd .lf [5,9,12,12,15,15] .lf) [5,9,12,15,15] (.nd .lf [5,9,12,15,15,15] .lf))) [6,0,0,0,0,3,6] (.nd (.nd (.nd .lf [6,0,0,0,0,3,9] .lf) [6,0,0,0,0,6,12] (.nd .lf [6,0,0,0,0,9,12] .lf)) [6,0,0,0,3,3,6] (.nd (.nd .lf [6,0,0,0,3,3,9] .lf) [6,0,0,0,3,6] (.nd .lf [6,0,0,0,3,6,6] .lf)))) [6,0,0,0,3,6,15] (.nd (.nd (.nd (.nd (.nd .lf [6,0,0,0,3,9] .lf) [6,0,0,0,3,9,9] .lf) [6,0,0,0,3,9,15] (.nd .lf [6,0,0,0,6,6,12] .lf)) [6,0,0,0,6,12] (.nd (.nd .lf [6,0,0,0,6,12,12] .lf) [6,0,0,0,6,12,15] (.nd .lf [6,0,0,0,9,9,12] .lf))) [6,0,0,0,9,12] (.nd (.nd (.nd .lf [6,0,0,0,9,12,12] .lf) [6,0,0,0,9,12,15] (.nd .lf [6,0,0,3,3,6,15] .lf)) [6,0,0,3,3,9,15] (.nd (.nd .lf [6,0,0,3,6,6,15] .lf) [6,0,0,3,6,15] (.nd .lf [6,0,0,3,6,15,15] .lf))))))) [6,0,0,3,9,9,15] (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf [6,0,0,3,9,15] .lf) [6,0,0,3,9,15,15] .lf) [6,0,0,6,6,12,15] (.nd .lf [6,0,0,6,12,12,15] .lf)) [6,0,0,6,12,15] (.nd (.nd .lf [6,0,0,6,12,15,15] .lf) [6,0,0,9,9,12,15] (.nd .lf [6,0,0,9,12,12,15] .lf))) [6,0,0,9,12,15] (.nd (.nd (.nd (.nd .lf [6,0,0,9,12,15,15] .lf) [6,0,3,3,6,15,15] .lf) [6,0,3,3,9,15,15] (.nd .lf [6,0,3,6,6,15,15] .lf)) [6,0,3,6,15,15] (.nd (.nd .lf [6,0,3,6,15,15,15] .lf) [6,0,3,9,9,15,15] (.nd .lf [6,0,3,9,15,15] .lf)))) [6,0,3,9,15,15,15] (.nd (.nd (.nd (.nd (.nd .lf [6,0,6,6,12,15,15] .lf) [6,0,6,12,12,15,15] .lf) [6,0,6,12,15,15] (.nd .lf [6,0,6,12,15,15,15] .lf)) [6,0,9,9,12,15,15] (.nd (.nd .lf [6,0,9,12,12,15,15] .lf) [6,0,9,12,15,15] (.nd .lf [6,0,9,12,15,15,15] .lf))) [6,3,3,6,15,15,15] (.nd (.nd (.nd .lf [6,3,3,9,15,15,15] .lf) [6,3,6,6,15,15,15] (.nd .lf [6,3,6,15,15,15] .lf)) [6,3,6,15,15,15,15] (.nd (.nd .lf [6,3,9,9,15,15,15] .lf) [6,3,9,15,15,15] (.nd .lf [6,3,9,15,15,15,15] .lf))))) [6,6,6,12,15,15,15] (.nd (.nd (.nd (.nd (.nd (.nd .lf [6,6,12,12,15,15,15] .lf) [6,6,12,15,15,15] .lf) [6,6,12,15,15,15,15] (.nd .lf [6,9,9,12,15,15,15] .lf)) [6,9,12,12,15,15,15] (.nd (.nd .lf [6,9,12,15,15,15] .lf) [6,9,12,15,15,15,15] (.nd .lf [7,0,0,0,0,0,3,6] .lf))) [7,0,0,0,0,0,3,9] (.nd (.nd (.nd .lf [7,0,0,0,0,0,6,12] .lf) [7,0,0,0,0,0,9,12] (.nd .lf [7,0,0,0,0,3,3,6] .lf)) [7,0,0,0,0,3,3,9] (.nd (.nd .lf [7,0,0,0,0,3,6] .lf) [7,0,0,0,0,3,6,6] (.nd .lf [7,0,0,0,0,3,6,15] .lf)))) [7,0,0,0,0,3,9] (.nd (.nd (.nd (.nd (.nd .lf [7,0,0,0,0,3,9,9] .lf) [7,0,0,0,0,3,9,15] .lf) [7,0,0,0,0,6,6,12] (.nd .lf [7,0,0,0,0,6,12] .lf)) [7,0,0,0,0,6,12,12] (.nd (.nd .lf [7,0,0,0,0,6,12,15] .lf) [7,0,0,0,0,9,9,12] (.nd .lf [7,0,0,0,0,9,12] .lf))) [7,0,0,0,0,9,12,12] (.nd (.nd (.nd .lf [7,0,0,0,0,9,12,15] .lf) [7,0,0,0,3,3,6,15] (.nd .lf [7,0,0,0,3,3,9,15] .lf)) [7,0,0,0,3,6,6,15] (.nd (.nd .lf [7,0,0,0,3,6,15] .lf) [7,0,0,0,3,6,15,15] (.nd .lf [7,0,0,0,3,9,9,15] .lf)))))) [7,0,0,0,3,9,15] (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf [7,0,0,0,3,9,15,15] .lf) [7,0,0,0,6,6,12,15] .lf) [7,0,0,0,6,12,12,15] (.nd .lf [7,0,0,0,6,12,15] .lf)) [7,0,0,0,6,12,15,15] (.nd (.nd .lf [7,0,0,0,9,9,12,15] .lf) [7,0,0,0,9,12,12,15] (.nd .lf [7,0,0,0,9,12,15] .lf))) [7,0,0,0,9,12,15,15] (.nd (.nd (.nd .lf [7,0,0,3,3,6,15,15] .lf) [7,0,0,3,3,9,15,15] (.nd .lf [7,0,0,3,6,6,15,15] .lf)) [7,0,0,3,6,15,15] (.nd (.nd .lf [7,0,0,3,6,15,15,15] .lf) [7,0,0,3,9,9,15,15] (.nd .lf [7,0,0,3,9,15,15] .lf)))) [7,0,0,3,9,15,15,15] (.nd (.nd (.nd (.nd (.nd .lf [7,0,0,6,6,12,15,15] .lf) [7,0,0,6,12,12,15,15] .lf) [7,0,0,6,12,15,15] (.nd .lf [7,0,0,6,12,15,15,15] .lf)) [7,0,0,9,9,12,15,15] (.nd (.nd .lf [7,0,0,9,12,12,15,15] .lf) [7,0,0,9,12,15,15] (.nd .lf [7,0,0,9,12,15,15,15] .lf))) [7,0,3,3,6,15,15,15] (.nd (.nd (.nd .lf [7,0,3,3,9,15,15,15] .lf) [7,0,3,6,6,15,15,15] (.nd .lf [7,0,3,6,15,15,15] .lf)) [7,0,3,6,15,15,15,15] (.nd (.nd .lf [7,0,3,9,9,15,15,15] .lf) [7,0,3,9,15,15,15] (.nd .lf [7,0,3,9,15,15,15,15] .lf))))) [7,0,6,6,12,15,15,15] (.nd (.nd (.nd (.nd (.nd (.nd .lf [7,0,6,12,12,15,15,15] .lf) [7,0,6,12,15,15,15] .lf) [7,0,6,12,15,15,15,15] (.nd .lf [7,0,9,9,12,15,15,15] .lf)) [7,0,9,12,12,15,15,15] (.nd (.nd .lf [7,0,9,12,15,15,15] .lf) [7,0,9,12,15,15,15,15] (.nd .lf [7,3,3,6,15,15,15,15] .lf))) [7,3,3,9,15,15,15,15] (.nd (.nd (.nd .lf [7,3,6,6,15,15,15,15] .lf) [7,3,6,15,15,15,15] (.nd .lf [7,3,6,15,15,15,15,15] .lf)) [7,3,9,9,15,15,15,15] (.nd (.nd .lf [7,3,9,15,15,15,15] .lf) [7,3,9,15,15,15,15,15] (.nd .lf [7,6,6,12,15,15,15,15] .lf)))) [7,6,12,12,15,15,15,15] (.nd (.nd (.nd (.nd (.nd .lf [7,6,12,15,15,15,15] .lf) [7,6,12,15,15,15,15,15] .lf) [7,9,9,12,15,15,15,15] (.nd .lf [7,9,12,12,15,15,15,15] .lf)) [7,9,12,15,15,15,15] (.nd (.nd .lf [7,9,12,15,15,15,15,15] .lf) [8,0,0,0,0,0,0,3,6] (.nd .lf [8,0,0,0,0,0,0,3,9] .lf))) [8,0,0,0,0,0,0,6,12] (.nd (.nd (.nd .lf [8,0,0,0,0,0,0,9,12] .lf) [8,0,0,0,0,0,3,3,6] (.nd .lf [8,0,0,0,0,0,3,3,9] .lf)) [8,0,0,0,0,0,3,6] (.nd (.nd .lf [8,0,0,0,0,0,3,6,6] .lf) [8,0,0,0,0,0,3,6,15] (.nd .lf [8,0,0,0,0,0,3,9] .lf)))))))) [8,0,0,0,0,0,3,9,9] (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf [8,0,0,0,0,0,3,9,15] .lf) [8,0,0,0,0,0,6,6,12] .lf) [8,0,0,0,0,0,6,12] (.nd .lf [8,0,0,0,0,0,6,12,12] .lf)) [8,0,0,0,0,0,6,12,15] (.nd (.nd .lf [8,0,0,0,0,0,9,9,12] .lf) [8,0,0,0,0,0,9,12] (.nd .lf [8,0,0,0,0,0,9,12,12] .lf))) [8,0,0,0,0,0,9,12,15] (.nd (.nd (.nd (.nd .lf [8,0,0,0,0,3,3,6,15] .lf) [8,0,0,0,0,3,3,9,15] .lf) [8,0,0,0,0,3,6,6,15] (.nd .lf [8,0,0,0,0,3,6,15] .lf)) [8,0,0,0,0,3,6,15,15] (.nd (.nd .lf [8,0,0,0,0,3,9,9,15] .lf) [8,0,0,0,0,3,9,15] (.nd .lf [8,0,0,0,0,3,9,15,15] .lf)))) [8,0,0,0,0,6,6,12,15] (.nd (.nd (.nd (.nd (.nd .lf [8,0,0,0,0,6,12,12,15] .lf) [8,0,0,0,0,6,12,15] .lf) [8,0,0,0,0,6,12,15,15] (.nd .lf [8,0,0,0,0,9,9,12,15] .lf)) [8,0,0,0,0,9,12,12,15] (.nd (.nd .lf [8,0,0,0,0,9,12,15] .lf) [8,0,0,0,0,9,12,15,15] (.nd .lf [8,0,0,0,3,3,6,15,15] .lf))) [8,0,0,0,3,3,9,15,15] (.nd (.nd (.nd .lf [8,0,0,0,3,6,6,15,15] .lf) [8,0,0,0,3,6,15,15] (.nd .lf [8,0,0,0,3,6,15,15,15] .lf)) [8,0,0,0,3,9,9,15,15] (.nd (.nd .lf [8,0,0,0,3,9,15,15] .lf) [8,0,0,0,3,9,15,15,15] (.nd .lf [8,0,0,0,6,6,12,15,15] .lf))))) [8,0,0,0,6,12,12,15,15] (.nd (.nd (.nd (.nd (.nd (.nd .lf [8,0,0,0,6,12,15,15] .lf) [8,0,0,0,6,12,15,15,15] .lf) [8,0,0,0,9,9,12,15,15] (.nd .lf [8,0,0,0,9,12,12,15,15] .lf)) [8,0,0,0,9,12,15,15] (.nd (.nd .lf [8,0,0,0,9,12,15,15,15] .lf) [8,0,0,3,3,6,15,15,15] (.nd .lf [8,0,0,3,3,9,15,15,15] .lf))) [8,0,0,3,6,6,15,15,15] (.nd (.nd (.nd .lf [8,0,0,3,6,15,15,15] .lf) [8,0,0,3,6,15,15,15,15] (.nd .lf [8,0,0,3,9,9,15,15,15] .lf)) [8,0,0,3,9,15,15,15] (.nd (.nd .lf [8,0,0,3,9,15,15,15,15] .lf) [8,0,0,6,6,12,15,15,15] (.nd .lf [8,0,0,6,12,12,15,15,15] .lf)))) [8,0,0,6,12,15,15,15] (.nd (.nd (.nd (.nd (.nd .lf [8,0,0,6,12,15,15,15,15] .lf) [8,0,0,9,9,12,15,15,15] .lf) [8,0,0,9,12,12,15,15,15] (.nd .lf [8,0,0,9,12,15,15,15] .lf)) [8,0,0,9,12,15,15,15,15] (.nd (.nd .lf [8,0,3,3,6,15,15,15,15] .lf) [8,0,3,3,9,15,15,15,15] (.nd .lf [8,0,3,6,6,15,15,15,15] .lf))) [8,0,3,6,15,15,15,15] (.nd (.nd (.nd .lf [8,0,3,6,15,15,15,15,15] .lf) [8,0,3,9,9,15,15,15,15] (.nd .lf [8,0,3,9,15,15,15,15] .lf)) [8,0,3,9,15,15,15,15,15] (.nd (.nd .lf [8,0,6,6,12,15,15,15,15] .lf) [8,0,6,12,12,15,15,15,15] (.nd .lf [8,0,6,12,15,15,15,15] .lf)))))) [8,0,6,12,15,15,15,15,15] (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf [8,0,9,9,12,15,15,15,15] .lf) [8,0,9,12,12,15,15,15,15] .lf) [8,0,9,12,15,15,15,15] (.nd .lf [8,0,9,12,15,15,15,15,15] .lf)) [8,3,3,6,15,15,15,15,15] (.nd (.nd .lf [8,3,3,9,15,15,15,15,15] .lf) [8,3,6,6,15,15,15,15,15] (.nd .lf [8,3,6,15,15,15,15,15] .lf))) [8,3,6,15,15,15,15,15,15] (.nd (.nd (.nd .lf [8,3,9,9,15,15,15,15,15] .lf) [8,3,9,15,15,15,15,15] (.nd .lf [8,3,9,15,15,15,15,15,15] .lf)) [8,6,6,12,15,15,15,15,15] (.nd (.nd .lf [8,6,12,12,15,15,15,15,15] .lf) [8,6,12,15,15,15,15,15] (.nd .lf [8,6,12,15,15,15,15,15,15] .lf)))) [8,9,9,12,15,15,15,15,15] (.nd (.nd (.nd (.nd (.nd .lf [8,9,12,12,15,15,15,15,15] .lf) [8,9,12,15,15,15,15,15] .lf) [8,9,12,15,15,15,15,15,15] (.nd .lf [9,0,0,0,0,0,0,0,3,6] .lf)) [9,0,0,0,0,0,0,0,3,9] (.nd (.nd .lf [9,0,0,0,0,0,0,0,6,12] .lf) [9,0,0,0,0,0,0,0,9,12] (.nd .lf [9,0,0,0,0,0,0,3,3,6] .lf))) [9,0,0,0,0,0,0,3,3,9] (.nd (.nd (.nd .lf [9,0,0,0,0,0,0,3,6] .lf) [9,0,0,0,0,0,0,3,6,6] (.nd .lf [9,0,0,0,0,0,0,3,6,15] .lf)) [9,0,0,0,0,0,0,3,9] (.nd (.nd .lf [9,0,0,0,0,0,0,3,9,9] .lf) [9,0,0,0,0,0,0,3,9,15] (.nd .lf [9,0,0,0,0,0,0,6,6,12] .lf))))) [9,0,0,0,0,0,0,6,12] (.nd (.nd (.nd (.nd (.nd (.nd .lf [9,0,0,0,0,0,0,6,12,12] .lf) [9,0,0,0,0,0,0,6,12,15] .lf) [9,0,0,0,0,0,0,9,9,12] (.nd .lf [9,0,0,0,0,0,0,9,12] .lf)) [9,0,0,0,0,0,0,9,12,12] (.nd (.nd .lf [9,0,0,0,0,0,0,9,12,15] .lf) [9,0,0,0,0,0,3,3,6,15] (.nd .lf [9,0,0,0,0,0,3,3,9,15] .lf))) [9,0,0,0,0,0,3,6,6,15] (.nd (.nd (.nd .lf [9,0,0,0,0,0,3,6,15] .lf) [9,0,0,0,0,0,3,6,15,15] (.nd .lf [9,0,0,0,0,0,3,9,9,15] .lf)) [9,0,0,0,0,0,3,9,15] (.nd (.nd .lf [9,0,0,0,0,0,3,9,15,15] .lf) [9,0,0,0,0,0,6,6,12,15] (.nd .lf [9,0,0,0,0,0,6,12,12,15] .lf)))) [9,0,0,0,0,0,6,12,15] (.nd (.nd (.nd (.nd (.nd .lf [9,0,0,0,0,0,6,12,15,15] .lf) [9,0,0,0,0,0,9,9,12,15] .lf) [9,0,0,0,0,0,9,12,12,15] (.nd .lf [9,0,0,0,0,0,9,12,15] .lf)) [9,0,0,0,0,0,9,12,15,15] (.nd (.nd .lf [9,0,0,0,0,3,3,6,15,15] .lf) [9,0,0,0,0,3,3,9,15,15] (.nd .lf [9,0,0,0,0,3,6,6,15,15] .lf))) [9,0,0,0,0,3,6,15,15] (.nd (.nd (.nd .lf [9,0,0,0,0,3,6,15,15,15] .lf) [9,0,0,0,0,3,9,9,15,15] (.nd .lf [9,0,0,0,0,3,9,15,15] .lf)) [9,0,0,0,0,3,9,15,15,15] (.nd (.nd .lf [9,0,0,0,0,6,6,12,15,15] .lf) [9,0,0,0,0,6,12,12,15,15] (.nd .lf [9,0,0,0,0,6,12,15,15] .lf))))))) [9,0,0,0,0,6,12,15,15,15] (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf [9,0,0,0,0,9,9,12,15,15] .lf) [9,0,0,0,0,9,12,12,15,15] .lf) [9,0,0,0,0,9,12,15,15] (.nd .lf [9,0,0,0,0,9,12,15,15,15] .lf)) [9,0,0,0,3,3,6,15,15,15] (.nd (.nd .lf [9,0,0,0,3,3,9,15,15,15] .lf) [9,0,0,0,3,6,6,15,15,15] (.nd .lf [9,0,0,0,3,6,15,15,15] .lf))) [9,0,0,0,3,6,15,15,15,15] (.nd (.nd (.nd (.nd .lf [9,0,0,0,3,9,9,15,15,15] .lf) [9,0,0,0,3,9,15,15,15] .lf) [9,0,0,0,3,9,15,15,15,15] (.nd .lf [9,0,0,0,6,6,12,15,15,15] .lf)) [9,0,0,0,6,12,12,15,15,15] (.nd (.nd .lf [9,0,0,0,6,12,15,15,15] .lf) [9,0,0,0,6,12,15,15,15,15] (.nd .lf [9,0,0,0,9,9,12,15,15,15] .lf)))) [9,0,0,0,9,12,12,15,15,15] (.nd (.nd (.nd (.nd (.nd .lf [9,0,0,0,9,12,15,15,15] .lf) [9,0,0,0,9,12,15,15,15,15] .lf) [9,0,0,3,3,6,15,15,15,15] (.nd .lf [9,0,0,3,3,9,15,15,15,15] .lf)) [9,0,0,3,6,6,15,15,15,15] (.nd (.nd .lf [9,0,0,3,6,15,15,15,15] .lf) [9,0,0,3,6,15,15,15,15,15] (.nd .lf [9,0,0,3,9,9,15,15,15,15] .lf))) [9,0,0,3,9,15,15,15,15] (.nd (.nd (.nd .lf [9,0,0,3,9,15,15,15,15,15] .lf) [9,0,0,6,6,12,15,15,15,15] (.nd .lf [9,0,0,6,12,12,15,15,15,15] .lf)) [9,0,0,6,12,15,15,15,15] (.nd (.nd .lf [9,0,0,6,12,15,15,15,15,15] .lf) [9,0,0,9,9,12,15,15,15,15] (.nd .lf [9,0,0,9,12,12,15,15,15,15] .lf))))) [9,0,0,9,12,15,15,15,15] (.nd (.nd (.nd (.nd (.nd (.nd .lf [9,0,0,9,12,15,15,15,15,15] .lf) [9,0,3,3,6,15,15,15,15,15] .lf) [9,0,3,3,9,15,15,15,15,15] (.nd .lf [9,0,3,6,6,15,15,15,15,15] .lf)) [9,0,3,6,15,15,15,15,15] (.nd (.nd .lf [9,0,3,6,15,15,15,15,15,15] .lf) [9,0,3,9,9,15,15,15,15,15] (.nd .lf [9,0,3,9,15,15,15,15,15] .lf))) [9,0,3,9,15,15,15,15,15,15] (.nd (.nd (.nd .lf [9,0,6,6,12,15,15,15,15,15] .lf) [9,0,6,12,12,15,15,15,15,15] (.nd .lf [9,0,6,12,15,15,15,15,15] .lf)) [9,0,6,12,15,15,15,15,15,15] (.nd (.nd .lf [9,0,9,9,12,15,15,15,15,15] .lf) [9,0,9,12,12,15,15,15,15,15] (.nd .lf [9,0,9,12,15,15,15,15,15] .lf)))) [9,0,9,12,15,15,15,15,15,15] (.nd (.nd (.nd (.nd (.nd .lf [9,3,3,6,15,15,15,15,15,15] .lf) [9,3,3,9,15,15,15,15,15,15] .lf) [9,3,6,6,15,15,15,15,15,15] (.nd .lf [9,3,6,15,15,15,15,15,15] .lf)) [9,3,6,15,15,15,15,15,15,15] (.nd (.nd .lf [9,3,9,9,15,15,15,15,15,15] .lf) [9,3,9,15,15,15,15,15,15] (.nd .lf [9,3,9,15,15,15,15,15,15,15] .lf))) [9,6,6,12,15,15,15,15,15,15] (.nd (.nd (.nd .lf [9,6,12,12,15,15,15,15,15,15] .lf) [9,6,12,15,15,15,15,15,15] (.nd .lf [9,6,12,15,15,15,15,15,15,15] .lf)) [9,9,9,12,15,15,15,15,15,15] (.nd (.nd .lf [9,9,12,12,15,15,15,15,15,15] .lf) [9,9,12,15,15,15,15,15,15] (.nd .lf [9,9,12,15,15,15,15,15,15,15] .lf)))))) [10,0,0,0,0,0,0,0,0,3,6] (.nd (.nd (.nd (.nd (.nd (.nd (.nd .lf [10,0,0,0,0,0,0,0,0,3,9] .lf) [10,0,0,0,0,0,0,0,0,6,12] .lf) [10,0,0,0,0,0,0,0,0,9,12] (.nd .lf [10,0,0,0,0,0,0,0,3,6] .lf)) [10,0,0,0,0,0,0,0,3,6,15] (.nd (.nd .lf [10,0,0,0,0,0,0,0,3,9] .lf) [10,0,0,0,0,0,0,0,3,9,15] (.nd .lf [10,0,0,0,0,0,0,0,6,12] .lf))) [10,0,0,0,0,0,0,0,6,12,15] (.nd (.nd (.nd .lf [10,0,0,0,0,0,0,0,9,12] .lf) [10,0,0,0,0,0,0,0,9,12,15] (.nd .lf [10,0,0,0,0,0,0,3,6,15] .lf)) [10,0,0,0,0,0,0,3,6,15,15] (.nd (.nd .lf [10,0,0,0,0,0,0,3,9,15] .lf) [10,0,0,0,0,0,0,3,9,15,15] (.nd .lf [10,0,0,0,0,0,0,6,12,15] .lf)))) [10,0,0,0,0,0,0,6,12,15,15] (.nd (.nd (.nd (.nd (.nd .lf [10,0,0,0,0,0,0,9,12,15] .lf) [10,0,0,0,0,0,0,9,12,15,15] .lf) [10,0,0,0,0,0,3,6,15,15] (.nd .lf [10,0,0,0,0,0,3,6,15,15,15] .lf)) [10,0,0,0,0,0,3,9,15,15] (.nd (.nd .lf [10,0,0,0,0,0,3,9,15,15,15] .lf) [10,0,0,0,0,0,6,12,15,15] (.nd .lf [10,0,0,0,0,0,6,12,15,15,15] .lf))) [10,0,0,0,0,0,9,12,15,15] (.nd (.nd (.nd .lf [10,0,0,0,0,0,9,12,15,15,15] .lf) [10,0,0,0,0,3,6,15,15,15] (.nd .lf [10,0,0,0,0,3,6,15,15,15,15] .lf)) [10,0,0,0,0,3,9,15,15,15] (.nd (.nd .lf [10,0,0,0,0,3,9,15,15,15,15] .lf) [10,0,0,0,0,6,12,15,15,15] (.nd .lf [10,0,0,0,0,6,12,15,15,15,15] .lf))))) [10,0,0,0,0,9,12,15,15,15] (.nd (.nd (.nd (.nd (.nd (.nd .lf [10,0,0,0,0,9,12,15,15,15,15] .lf) [10,0,0,0,3,6,15,15,15,15] .lf) [10,0,0,0,3,6,15,15,15,15,15] (.nd .lf [10,0,0,0,3,9,15,15,15,15] .lf)) [10,0,0,0,3,9,15,15,15,15,15] (.nd (.nd .lf [10,0,0,0,6,12,15,15,15,15] .lf) [10,0,0,0,6,12,15,15,15,15,15] (.nd .lf [10,0,0,0,9,12,15,15,15,15] .lf))) [10,0,0,0,9,12,15,15,15,15,15] (.nd (.nd (.nd .lf [10,0,0,3,6,15,15,15,15,15] .lf) [10,0,0,3,6,15,15,15,15,15,15] (.nd .lf [10,0,0,3,9,15,15,15,15,15] .lf)) [10,0,0,3,9,15,15,15,15,15,15] (.nd (.nd .lf [10,0,0,6,12,15,15,15,15,15] .lf) [10,0,0,6,12,15,15,15,15,15,15] (.nd .lf [10,0,0,9,12,15,15,15,15,15] .lf)))) [10,0,0,9,12,15,15,15,15,15,15] (.nd (.nd (.nd (.nd (.nd .lf [10,0,3,6,15,15,15,15,15,15] .lf) [10,0,3,6,15,15,15,15,15,15,15] .lf) [10,0,3,9,15,15,15,15,15,15] (.nd .lf [10,0,3,9,15,15,15,15,15,15,15] .lf)) [10,0,6,12,15,15,15,15,15,15] (.nd (.nd .lf [10,0,6,12,15,15,15,15,15,15,15] .lf) [10,0,9,12,15,15,15,15,15,15] (.nd .lf [10,0,9,12,15,15,15,15,15,15,15] .lf))) [10,3,6,15,15,15,15,15,15,15] (.nd (.nd (.nd .lf [10,3,6,15,15,15,15,15,15,15,15] .lf) [10,3,9,15,15,15,15,15,15,15] (.nd .lf [10,3,9,15,15,15,15,15,15,15,15] .lf)) [10,6,12,15,15,15,15,15,15,15] (.nd (.nd .lf [10,6,12,15,15,15,15,15,15,15,15] .lf) [10,9,12,15,15,15,15,15,15,15] (.nd .lf [10,9,12,15,15,15,15,15,15,15,15] .lf)))))))))
def sP := stepOK 15 5 spd spm [] sT
def sb0 : List (List Nat × List (Nat × Nat)) := [([2,3,6],[]),([2,3,9],[]),([2,6,12],[]),([2,9,12],[]),([3,0,3,6],[]),([3,0,3,9],[]),([3,0,6,12],[]),([3,0,9,12],[]),([3,3,3,6],[]),([3,3,3,9],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc0 : sb0.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb1 : List (List Nat × List (Nat × Nat)) := [([3,3,6],[]),([3,3,6,6],[]),([3,3,6,15],[]),([3,3,9],[]),([3,3,9,9],[]),([3,3,9,15],[]),([3,6,6,12],[]),([3,6,12],[]),([3,6,12,12],[]),([3,6,12,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc1 : sb1.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb2 : List (List Nat × List (Nat × Nat)) := [([3,9,9,12],[]),([3,9,12],[]),([3,9,12,12],[]),([3,9,12,15],[]),([4,0,0,3,6],[]),([4,0,0,3,9],[]),([4,0,0,6,12],[]),([4,0,0,9,12],[]),([4,0,3,3,6],[]),([4,0,3,3,9],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc2 : sb2.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb3 : List (List Nat × List (Nat × Nat)) := [([4,0,3,6],[]),([4,0,3,6,6],[]),([4,0,3,6,15],[]),([4,0,3,9],[]),([4,0,3,9,9],[]),([4,0,3,9,15],[]),([4,0,6,6,12],[]),([4,0,6,12],[]),([4,0,6,12,12],[]),([4,0,6,12,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc3 : sb3.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb4 : List (List Nat × List (Nat × Nat)) := [([4,0,9,9,12],[]),([4,0,9,12],[]),([4,0,9,12,12],[]),([4,0,9,12,15],[]),([4,3,3,6,15],[]),([4,3,3,9,15],[]),([4,3,6,6,15],[]),([4,3,6,15],[]),([4,3,6,15,15],[]),([4,3,9,9,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc4 : sb4.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb5 : List (List Nat × List (Nat × Nat)) := [([4,3,9,15],[]),([4,3,9,15,15],[]),([4,6,6,12,15],[]),([4,6,12,12,15],[]),([4,6,12,15],[]),([4,6,12,15,15],[]),([4,9,9,12,15],[]),([4,9,12,12,15],[]),([4,9,12,15],[]),([4,9,12,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc5 : sb5.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb6 : List (List Nat × List (Nat × Nat)) := [([5,0,0,0,3,6],[]),([5,0,0,0,3,9],[]),([5,0,0,0,6,12],[]),([5,0,0,0,9,12],[]),([5,0,0,3,3,6],[]),([5,0,0,3,3,9],[]),([5,0,0,3,6],[]),([5,0,0,3,6,6],[]),([5,0,0,3,6,15],[]),([5,0,0,3,9],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc6 : sb6.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb7 : List (List Nat × List (Nat × Nat)) := [([5,0,0,3,9,9],[]),([5,0,0,3,9,15],[]),([5,0,0,6,6,12],[]),([5,0,0,6,12],[]),([5,0,0,6,12,12],[]),([5,0,0,6,12,15],[]),([5,0,0,9,9,12],[]),([5,0,0,9,12],[]),([5,0,0,9,12,12],[]),([5,0,0,9,12,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc7 : sb7.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb8 : List (List Nat × List (Nat × Nat)) := [([5,0,3,3,6,15],[]),([5,0,3,3,9,15],[]),([5,0,3,6,6,15],[]),([5,0,3,6,15],[]),([5,0,3,6,15,15],[]),([5,0,3,9,9,15],[]),([5,0,3,9,15],[]),([5,0,3,9,15,15],[]),([5,0,6,6,12,15],[]),([5,0,6,12,12,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc8 : sb8.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb9 : List (List Nat × List (Nat × Nat)) := [([5,0,6,12,15],[]),([5,0,6,12,15,15],[]),([5,0,9,9,12,15],[]),([5,0,9,12,12,15],[]),([5,0,9,12,15],[]),([5,0,9,12,15,15],[]),([5,3,3,6,15,15],[]),([5,3,3,9,15,15],[]),([5,3,6,6,15,15],[]),([5,3,6,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc9 : sb9.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb10 : List (List Nat × List (Nat × Nat)) := [([5,3,6,15,15,15],[]),([5,3,9,9,15,15],[]),([5,3,9,15,15],[]),([5,3,9,15,15,15],[]),([5,6,6,12,15,15],[]),([5,6,12,12,15,15],[]),([5,6,12,15,15],[]),([5,6,12,15,15,15],[]),([5,9,9,12,15,15],[]),([5,9,12,12,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc10 : sb10.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb11 : List (List Nat × List (Nat × Nat)) := [([5,9,12,15,15],[]),([5,9,12,15,15,15],[]),([6,0,0,0,0,3,6],[]),([6,0,0,0,0,3,9],[]),([6,0,0,0,0,6,12],[]),([6,0,0,0,0,9,12],[]),([6,0,0,0,3,3,6],[]),([6,0,0,0,3,3,9],[]),([6,0,0,0,3,6],[]),([6,0,0,0,3,6,6],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc11 : sb11.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb12 : List (List Nat × List (Nat × Nat)) := [([6,0,0,0,3,6,15],[]),([6,0,0,0,3,9],[]),([6,0,0,0,3,9,9],[]),([6,0,0,0,3,9,15],[]),([6,0,0,0,6,6,12],[]),([6,0,0,0,6,12],[]),([6,0,0,0,6,12,12],[]),([6,0,0,0,6,12,15],[]),([6,0,0,0,9,9,12],[]),([6,0,0,0,9,12],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc12 : sb12.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb13 : List (List Nat × List (Nat × Nat)) := [([6,0,0,0,9,12,12],[]),([6,0,0,0,9,12,15],[]),([6,0,0,3,3,6,15],[]),([6,0,0,3,3,9,15],[]),([6,0,0,3,6,6,15],[]),([6,0,0,3,6,15],[]),([6,0,0,3,6,15,15],[]),([6,0,0,3,9,9,15],[]),([6,0,0,3,9,15],[]),([6,0,0,3,9,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc13 : sb13.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb14 : List (List Nat × List (Nat × Nat)) := [([6,0,0,6,6,12,15],[]),([6,0,0,6,12,12,15],[]),([6,0,0,6,12,15],[]),([6,0,0,6,12,15,15],[]),([6,0,0,9,9,12,15],[]),([6,0,0,9,12,12,15],[]),([6,0,0,9,12,15],[]),([6,0,0,9,12,15,15],[]),([6,0,3,3,6,15,15],[]),([6,0,3,3,9,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc14 : sb14.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb15 : List (List Nat × List (Nat × Nat)) := [([6,0,3,6,6,15,15],[]),([6,0,3,6,15,15],[]),([6,0,3,6,15,15,15],[]),([6,0,3,9,9,15,15],[]),([6,0,3,9,15,15],[]),([6,0,3,9,15,15,15],[]),([6,0,6,6,12,15,15],[]),([6,0,6,12,12,15,15],[]),([6,0,6,12,15,15],[]),([6,0,6,12,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc15 : sb15.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb16 : List (List Nat × List (Nat × Nat)) := [([6,0,9,9,12,15,15],[]),([6,0,9,12,12,15,15],[]),([6,0,9,12,15,15],[]),([6,0,9,12,15,15,15],[]),([6,3,3,6,15,15,15],[]),([6,3,3,9,15,15,15],[]),([6,3,6,6,15,15,15],[]),([6,3,6,15,15,15],[]),([6,3,6,15,15,15,15],[]),([6,3,9,9,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc16 : sb16.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb17 : List (List Nat × List (Nat × Nat)) := [([6,3,9,15,15,15],[]),([6,3,9,15,15,15,15],[]),([6,6,6,12,15,15,15],[]),([6,6,12,12,15,15,15],[]),([6,6,12,15,15,15],[]),([6,6,12,15,15,15,15],[]),([6,9,9,12,15,15,15],[]),([6,9,12,12,15,15,15],[]),([6,9,12,15,15,15],[]),([6,9,12,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc17 : sb17.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb18 : List (List Nat × List (Nat × Nat)) := [([7,0,0,0,0,0,3,6],[]),([7,0,0,0,0,0,3,9],[]),([7,0,0,0,0,0,6,12],[]),([7,0,0,0,0,0,9,12],[]),([7,0,0,0,0,3,3,6],[]),([7,0,0,0,0,3,3,9],[]),([7,0,0,0,0,3,6],[]),([7,0,0,0,0,3,6,6],[]),([7,0,0,0,0,3,6,15],[]),([7,0,0,0,0,3,9],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc18 : sb18.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb19 : List (List Nat × List (Nat × Nat)) := [([7,0,0,0,0,3,9,9],[]),([7,0,0,0,0,3,9,15],[]),([7,0,0,0,0,6,6,12],[]),([7,0,0,0,0,6,12],[]),([7,0,0,0,0,6,12,12],[]),([7,0,0,0,0,6,12,15],[]),([7,0,0,0,0,9,9,12],[]),([7,0,0,0,0,9,12],[]),([7,0,0,0,0,9,12,12],[]),([7,0,0,0,0,9,12,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc19 : sb19.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb20 : List (List Nat × List (Nat × Nat)) := [([7,0,0,0,3,3,6,15],[]),([7,0,0,0,3,3,9,15],[]),([7,0,0,0,3,6,6,15],[]),([7,0,0,0,3,6,15],[]),([7,0,0,0,3,6,15,15],[]),([7,0,0,0,3,9,9,15],[]),([7,0,0,0,3,9,15],[]),([7,0,0,0,3,9,15,15],[]),([7,0,0,0,6,6,12,15],[]),([7,0,0,0,6,12,12,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc20 : sb20.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb21 : List (List Nat × List (Nat × Nat)) := [([7,0,0,0,6,12,15],[]),([7,0,0,0,6,12,15,15],[]),([7,0,0,0,9,9,12,15],[]),([7,0,0,0,9,12,12,15],[]),([7,0,0,0,9,12,15],[]),([7,0,0,0,9,12,15,15],[]),([7,0,0,3,3,6,15,15],[]),([7,0,0,3,3,9,15,15],[]),([7,0,0,3,6,6,15,15],[]),([7,0,0,3,6,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc21 : sb21.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb22 : List (List Nat × List (Nat × Nat)) := [([7,0,0,3,6,15,15,15],[]),([7,0,0,3,9,9,15,15],[]),([7,0,0,3,9,15,15],[]),([7,0,0,3,9,15,15,15],[]),([7,0,0,6,6,12,15,15],[]),([7,0,0,6,12,12,15,15],[]),([7,0,0,6,12,15,15],[]),([7,0,0,6,12,15,15,15],[]),([7,0,0,9,9,12,15,15],[]),([7,0,0,9,12,12,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc22 : sb22.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb23 : List (List Nat × List (Nat × Nat)) := [([7,0,0,9,12,15,15],[]),([7,0,0,9,12,15,15,15],[]),([7,0,3,3,6,15,15,15],[]),([7,0,3,3,9,15,15,15],[]),([7,0,3,6,6,15,15,15],[]),([7,0,3,6,15,15,15],[]),([7,0,3,6,15,15,15,15],[]),([7,0,3,9,9,15,15,15],[]),([7,0,3,9,15,15,15],[]),([7,0,3,9,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc23 : sb23.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb24 : List (List Nat × List (Nat × Nat)) := [([7,0,6,6,12,15,15,15],[]),([7,0,6,12,12,15,15,15],[]),([7,0,6,12,15,15,15],[]),([7,0,6,12,15,15,15,15],[]),([7,0,9,9,12,15,15,15],[]),([7,0,9,12,12,15,15,15],[]),([7,0,9,12,15,15,15],[]),([7,0,9,12,15,15,15,15],[]),([7,3,3,6,15,15,15,15],[]),([7,3,3,9,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc24 : sb24.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb25 : List (List Nat × List (Nat × Nat)) := [([7,3,6,6,15,15,15,15],[]),([7,3,6,15,15,15,15],[]),([7,3,6,15,15,15,15,15],[]),([7,3,9,9,15,15,15,15],[]),([7,3,9,15,15,15,15],[]),([7,3,9,15,15,15,15,15],[]),([7,6,6,12,15,15,15,15],[]),([7,6,12,12,15,15,15,15],[]),([7,6,12,15,15,15,15],[]),([7,6,12,15,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc25 : sb25.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb26 : List (List Nat × List (Nat × Nat)) := [([7,9,9,12,15,15,15,15],[]),([7,9,12,12,15,15,15,15],[]),([7,9,12,15,15,15,15],[]),([7,9,12,15,15,15,15,15],[]),([8,0,0,0,0,0,0,3,6],[]),([8,0,0,0,0,0,0,3,9],[]),([8,0,0,0,0,0,0,6,12],[]),([8,0,0,0,0,0,0,9,12],[]),([8,0,0,0,0,0,3,3,6],[]),([8,0,0,0,0,0,3,3,9],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc26 : sb26.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb27 : List (List Nat × List (Nat × Nat)) := [([8,0,0,0,0,0,3,6],[]),([8,0,0,0,0,0,3,6,6],[]),([8,0,0,0,0,0,3,6,15],[]),([8,0,0,0,0,0,3,9],[]),([8,0,0,0,0,0,3,9,9],[]),([8,0,0,0,0,0,3,9,15],[]),([8,0,0,0,0,0,6,6,12],[]),([8,0,0,0,0,0,6,12],[]),([8,0,0,0,0,0,6,12,12],[]),([8,0,0,0,0,0,6,12,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc27 : sb27.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb28 : List (List Nat × List (Nat × Nat)) := [([8,0,0,0,0,0,9,9,12],[]),([8,0,0,0,0,0,9,12],[]),([8,0,0,0,0,0,9,12,12],[]),([8,0,0,0,0,0,9,12,15],[]),([8,0,0,0,0,3,3,6,15],[]),([8,0,0,0,0,3,3,9,15],[]),([8,0,0,0,0,3,6,6,15],[]),([8,0,0,0,0,3,6,15],[]),([8,0,0,0,0,3,6,15,15],[]),([8,0,0,0,0,3,9,9,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc28 : sb28.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb29 : List (List Nat × List (Nat × Nat)) := [([8,0,0,0,0,3,9,15],[]),([8,0,0,0,0,3,9,15,15],[]),([8,0,0,0,0,6,6,12,15],[]),([8,0,0,0,0,6,12,12,15],[]),([8,0,0,0,0,6,12,15],[]),([8,0,0,0,0,6,12,15,15],[]),([8,0,0,0,0,9,9,12,15],[]),([8,0,0,0,0,9,12,12,15],[]),([8,0,0,0,0,9,12,15],[]),([8,0,0,0,0,9,12,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc29 : sb29.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb30 : List (List Nat × List (Nat × Nat)) := [([8,0,0,0,3,3,6,15,15],[]),([8,0,0,0,3,3,9,15,15],[]),([8,0,0,0,3,6,6,15,15],[]),([8,0,0,0,3,6,15,15],[]),([8,0,0,0,3,6,15,15,15],[]),([8,0,0,0,3,9,9,15,15],[]),([8,0,0,0,3,9,15,15],[]),([8,0,0,0,3,9,15,15,15],[]),([8,0,0,0,6,6,12,15,15],[]),([8,0,0,0,6,12,12,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc30 : sb30.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb31 : List (List Nat × List (Nat × Nat)) := [([8,0,0,0,6,12,15,15],[]),([8,0,0,0,6,12,15,15,15],[]),([8,0,0,0,9,9,12,15,15],[]),([8,0,0,0,9,12,12,15,15],[]),([8,0,0,0,9,12,15,15],[]),([8,0,0,0,9,12,15,15,15],[]),([8,0,0,3,3,6,15,15,15],[]),([8,0,0,3,3,9,15,15,15],[]),([8,0,0,3,6,6,15,15,15],[]),([8,0,0,3,6,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc31 : sb31.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb32 : List (List Nat × List (Nat × Nat)) := [([8,0,0,3,6,15,15,15,15],[]),([8,0,0,3,9,9,15,15,15],[]),([8,0,0,3,9,15,15,15],[]),([8,0,0,3,9,15,15,15,15],[]),([8,0,0,6,6,12,15,15,15],[]),([8,0,0,6,12,12,15,15,15],[]),([8,0,0,6,12,15,15,15],[]),([8,0,0,6,12,15,15,15,15],[]),([8,0,0,9,9,12,15,15,15],[]),([8,0,0,9,12,12,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc32 : sb32.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb33 : List (List Nat × List (Nat × Nat)) := [([8,0,0,9,12,15,15,15],[]),([8,0,0,9,12,15,15,15,15],[]),([8,0,3,3,6,15,15,15,15],[]),([8,0,3,3,9,15,15,15,15],[]),([8,0,3,6,6,15,15,15,15],[]),([8,0,3,6,15,15,15,15],[]),([8,0,3,6,15,15,15,15,15],[]),([8,0,3,9,9,15,15,15,15],[]),([8,0,3,9,15,15,15,15],[]),([8,0,3,9,15,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc33 : sb33.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb34 : List (List Nat × List (Nat × Nat)) := [([8,0,6,6,12,15,15,15,15],[]),([8,0,6,12,12,15,15,15,15],[]),([8,0,6,12,15,15,15,15],[]),([8,0,6,12,15,15,15,15,15],[]),([8,0,9,9,12,15,15,15,15],[]),([8,0,9,12,12,15,15,15,15],[]),([8,0,9,12,15,15,15,15],[]),([8,0,9,12,15,15,15,15,15],[]),([8,3,3,6,15,15,15,15,15],[]),([8,3,3,9,15,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc34 : sb34.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb35 : List (List Nat × List (Nat × Nat)) := [([8,3,6,6,15,15,15,15,15],[]),([8,3,6,15,15,15,15,15],[]),([8,3,6,15,15,15,15,15,15],[]),([8,3,9,9,15,15,15,15,15],[]),([8,3,9,15,15,15,15,15],[]),([8,3,9,15,15,15,15,15,15],[]),([8,6,6,12,15,15,15,15,15],[]),([8,6,12,12,15,15,15,15,15],[]),([8,6,12,15,15,15,15,15],[]),([8,6,12,15,15,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc35 : sb35.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb36 : List (List Nat × List (Nat × Nat)) := [([8,9,9,12,15,15,15,15,15],[]),([8,9,12,12,15,15,15,15,15],[]),([8,9,12,15,15,15,15,15],[]),([8,9,12,15,15,15,15,15,15],[]),([9,0,0,0,0,0,0,0,3,6],[]),([9,0,0,0,0,0,0,0,3,9],[]),([9,0,0,0,0,0,0,0,6,12],[]),([9,0,0,0,0,0,0,0,9,12],[]),([9,0,0,0,0,0,0,3,3,6],[]),([9,0,0,0,0,0,0,3,3,9],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc36 : sb36.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb37 : List (List Nat × List (Nat × Nat)) := [([9,0,0,0,0,0,0,3,6],[]),([9,0,0,0,0,0,0,3,6,6],[]),([9,0,0,0,0,0,0,3,6,15],[]),([9,0,0,0,0,0,0,3,9],[]),([9,0,0,0,0,0,0,3,9,9],[]),([9,0,0,0,0,0,0,3,9,15],[]),([9,0,0,0,0,0,0,6,6,12],[]),([9,0,0,0,0,0,0,6,12],[]),([9,0,0,0,0,0,0,6,12,12],[]),([9,0,0,0,0,0,0,6,12,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc37 : sb37.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb38 : List (List Nat × List (Nat × Nat)) := [([9,0,0,0,0,0,0,9,9,12],[]),([9,0,0,0,0,0,0,9,12],[]),([9,0,0,0,0,0,0,9,12,12],[]),([9,0,0,0,0,0,0,9,12,15],[]),([9,0,0,0,0,0,3,3,6,15],[]),([9,0,0,0,0,0,3,3,9,15],[]),([9,0,0,0,0,0,3,6,6,15],[]),([9,0,0,0,0,0,3,6,15],[]),([9,0,0,0,0,0,3,6,15,15],[]),([9,0,0,0,0,0,3,9,9,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc38 : sb38.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb39 : List (List Nat × List (Nat × Nat)) := [([9,0,0,0,0,0,3,9,15],[]),([9,0,0,0,0,0,3,9,15,15],[]),([9,0,0,0,0,0,6,6,12,15],[]),([9,0,0,0,0,0,6,12,12,15],[]),([9,0,0,0,0,0,6,12,15],[]),([9,0,0,0,0,0,6,12,15,15],[]),([9,0,0,0,0,0,9,9,12,15],[]),([9,0,0,0,0,0,9,12,12,15],[]),([9,0,0,0,0,0,9,12,15],[]),([9,0,0,0,0,0,9,12,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc39 : sb39.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb40 : List (List Nat × List (Nat × Nat)) := [([9,0,0,0,0,3,3,6,15,15],[]),([9,0,0,0,0,3,3,9,15,15],[]),([9,0,0,0,0,3,6,6,15,15],[]),([9,0,0,0,0,3,6,15,15],[]),([9,0,0,0,0,3,6,15,15,15],[]),([9,0,0,0,0,3,9,9,15,15],[]),([9,0,0,0,0,3,9,15,15],[]),([9,0,0,0,0,3,9,15,15,15],[]),([9,0,0,0,0,6,6,12,15,15],[]),([9,0,0,0,0,6,12,12,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc40 : sb40.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb41 : List (List Nat × List (Nat × Nat)) := [([9,0,0,0,0,6,12,15,15],[]),([9,0,0,0,0,6,12,15,15,15],[]),([9,0,0,0,0,9,9,12,15,15],[]),([9,0,0,0,0,9,12,12,15,15],[]),([9,0,0,0,0,9,12,15,15],[]),([9,0,0,0,0,9,12,15,15,15],[]),([9,0,0,0,3,3,6,15,15,15],[]),([9,0,0,0,3,3,9,15,15,15],[]),([9,0,0,0,3,6,6,15,15,15],[]),([9,0,0,0,3,6,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc41 : sb41.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb42 : List (List Nat × List (Nat × Nat)) := [([9,0,0,0,3,6,15,15,15,15],[]),([9,0,0,0,3,9,9,15,15,15],[]),([9,0,0,0,3,9,15,15,15],[]),([9,0,0,0,3,9,15,15,15,15],[]),([9,0,0,0,6,6,12,15,15,15],[]),([9,0,0,0,6,12,12,15,15,15],[]),([9,0,0,0,6,12,15,15,15],[]),([9,0,0,0,6,12,15,15,15,15],[]),([9,0,0,0,9,9,12,15,15,15],[]),([9,0,0,0,9,12,12,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc42 : sb42.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb43 : List (List Nat × List (Nat × Nat)) := [([9,0,0,0,9,12,15,15,15],[]),([9,0,0,0,9,12,15,15,15,15],[]),([9,0,0,3,3,6,15,15,15,15],[]),([9,0,0,3,3,9,15,15,15,15],[]),([9,0,0,3,6,6,15,15,15,15],[]),([9,0,0,3,6,15,15,15,15],[]),([9,0,0,3,6,15,15,15,15,15],[]),([9,0,0,3,9,9,15,15,15,15],[]),([9,0,0,3,9,15,15,15,15],[]),([9,0,0,3,9,15,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc43 : sb43.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb44 : List (List Nat × List (Nat × Nat)) := [([9,0,0,6,6,12,15,15,15,15],[]),([9,0,0,6,12,12,15,15,15,15],[]),([9,0,0,6,12,15,15,15,15],[]),([9,0,0,6,12,15,15,15,15,15],[]),([9,0,0,9,9,12,15,15,15,15],[]),([9,0,0,9,12,12,15,15,15,15],[]),([9,0,0,9,12,15,15,15,15],[]),([9,0,0,9,12,15,15,15,15,15],[]),([9,0,3,3,6,15,15,15,15,15],[]),([9,0,3,3,9,15,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc44 : sb44.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb45 : List (List Nat × List (Nat × Nat)) := [([9,0,3,6,6,15,15,15,15,15],[]),([9,0,3,6,15,15,15,15,15],[]),([9,0,3,6,15,15,15,15,15,15],[]),([9,0,3,9,9,15,15,15,15,15],[]),([9,0,3,9,15,15,15,15,15],[]),([9,0,3,9,15,15,15,15,15,15],[]),([9,0,6,6,12,15,15,15,15,15],[]),([9,0,6,12,12,15,15,15,15,15],[]),([9,0,6,12,15,15,15,15,15],[]),([9,0,6,12,15,15,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc45 : sb45.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb46 : List (List Nat × List (Nat × Nat)) := [([9,0,9,9,12,15,15,15,15,15],[]),([9,0,9,12,12,15,15,15,15,15],[]),([9,0,9,12,15,15,15,15,15],[]),([9,0,9,12,15,15,15,15,15,15],[]),([9,3,3,6,15,15,15,15,15,15],[]),([9,3,3,9,15,15,15,15,15,15],[]),([9,3,6,6,15,15,15,15,15,15],[]),([9,3,6,15,15,15,15,15,15],[]),([9,3,6,15,15,15,15,15,15,15],[]),([9,3,9,9,15,15,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc46 : sb46.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb47 : List (List Nat × List (Nat × Nat)) := [([9,3,9,15,15,15,15,15,15],[]),([9,3,9,15,15,15,15,15,15,15],[]),([9,6,6,12,15,15,15,15,15,15],[]),([9,6,12,12,15,15,15,15,15,15],[]),([9,6,12,15,15,15,15,15,15],[]),([9,6,12,15,15,15,15,15,15,15],[]),([9,9,9,12,15,15,15,15,15,15],[]),([9,9,12,12,15,15,15,15,15,15],[]),([9,9,12,15,15,15,15,15,15],[]),([9,9,12,15,15,15,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc47 : sb47.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb48 : List (List Nat × List (Nat × Nat)) := [([10,0,0,0,0,0,0,0,0,3,6],[]),([10,0,0,0,0,0,0,0,0,3,9],[]),([10,0,0,0,0,0,0,0,0,6,12],[]),([10,0,0,0,0,0,0,0,0,9,12],[]),([10,0,0,0,0,0,0,0,3,6],[]),([10,0,0,0,0,0,0,0,3,6,15],[]),([10,0,0,0,0,0,0,0,3,9],[]),([10,0,0,0,0,0,0,0,3,9,15],[]),([10,0,0,0,0,0,0,0,6,12],[]),([10,0,0,0,0,0,0,0,6,12,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc48 : sb48.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb49 : List (List Nat × List (Nat × Nat)) := [([10,0,0,0,0,0,0,0,9,12],[]),([10,0,0,0,0,0,0,0,9,12,15],[]),([10,0,0,0,0,0,0,3,6,15],[]),([10,0,0,0,0,0,0,3,6,15,15],[]),([10,0,0,0,0,0,0,3,9,15],[]),([10,0,0,0,0,0,0,3,9,15,15],[]),([10,0,0,0,0,0,0,6,12,15],[]),([10,0,0,0,0,0,0,6,12,15,15],[]),([10,0,0,0,0,0,0,9,12,15],[]),([10,0,0,0,0,0,0,9,12,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc49 : sb49.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb50 : List (List Nat × List (Nat × Nat)) := [([10,0,0,0,0,0,3,6,15,15],[]),([10,0,0,0,0,0,3,6,15,15,15],[]),([10,0,0,0,0,0,3,9,15,15],[]),([10,0,0,0,0,0,3,9,15,15,15],[]),([10,0,0,0,0,0,6,12,15,15],[]),([10,0,0,0,0,0,6,12,15,15,15],[]),([10,0,0,0,0,0,9,12,15,15],[]),([10,0,0,0,0,0,9,12,15,15,15],[]),([10,0,0,0,0,3,6,15,15,15],[]),([10,0,0,0,0,3,6,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc50 : sb50.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb51 : List (List Nat × List (Nat × Nat)) := [([10,0,0,0,0,3,9,15,15,15],[]),([10,0,0,0,0,3,9,15,15,15,15],[]),([10,0,0,0,0,6,12,15,15,15],[]),([10,0,0,0,0,6,12,15,15,15,15],[]),([10,0,0,0,0,9,12,15,15,15],[]),([10,0,0,0,0,9,12,15,15,15,15],[]),([10,0,0,0,3,6,15,15,15,15],[]),([10,0,0,0,3,6,15,15,15,15,15],[]),([10,0,0,0,3,9,15,15,15,15],[]),([10,0,0,0,3,9,15,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc51 : sb51.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb52 : List (List Nat × List (Nat × Nat)) := [([10,0,0,0,6,12,15,15,15,15],[]),([10,0,0,0,6,12,15,15,15,15,15],[]),([10,0,0,0,9,12,15,15,15,15],[]),([10,0,0,0,9,12,15,15,15,15,15],[]),([10,0,0,3,6,15,15,15,15,15],[]),([10,0,0,3,6,15,15,15,15,15,15],[]),([10,0,0,3,9,15,15,15,15,15],[]),([10,0,0,3,9,15,15,15,15,15,15],[]),([10,0,0,6,12,15,15,15,15,15],[]),([10,0,0,6,12,15,15,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc52 : sb52.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb53 : List (List Nat × List (Nat × Nat)) := [([10,0,0,9,12,15,15,15,15,15],[]),([10,0,0,9,12,15,15,15,15,15,15],[]),([10,0,3,6,15,15,15,15,15,15],[]),([10,0,3,6,15,15,15,15,15,15,15],[]),([10,0,3,9,15,15,15,15,15,15],[]),([10,0,3,9,15,15,15,15,15,15,15],[]),([10,0,6,12,15,15,15,15,15,15],[]),([10,0,6,12,15,15,15,15,15,15,15],[]),([10,0,9,12,15,15,15,15,15,15],[]),([10,0,9,12,15,15,15,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc53 : sb53.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
def sb54 : List (List Nat × List (Nat × Nat)) := [([10,3,6,15,15,15,15,15,15,15],[]),([10,3,6,15,15,15,15,15,15,15,15],[]),([10,3,9,15,15,15,15,15,15,15],[]),([10,3,9,15,15,15,15,15,15,15,15],[]),([10,6,12,15,15,15,15,15,15,15],[]),([10,6,12,15,15,15,15,15,15,15,15],[]),([10,9,12,15,15,15,15,15,15,15],[]),([10,9,12,15,15,15,15,15,15,15,15],[])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sc54 : sb54.all (fun kh => sP kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem srows : sT.toList = ((((((sb0 ++ (sb1 ++ sb2)) ++ (sb3 ++ (sb4 ++ sb5))) ++ ((sb6 ++ (sb7 ++ sb8)) ++ ((sb9 ++ sb10) ++ (sb11 ++ sb12)))) ++ (((sb13 ++ (sb14 ++ sb15)) ++ ((sb16 ++ sb17) ++ (sb18 ++ sb19))) ++ ((sb20 ++ (sb21 ++ sb22)) ++ ((sb23 ++ sb24) ++ (sb25 ++ sb26))))) ++ ((((sb27 ++ (sb28 ++ sb29)) ++ ((sb30 ++ sb31) ++ (sb32 ++ sb33))) ++ ((sb34 ++ (sb35 ++ sb36)) ++ ((sb37 ++ sb38) ++ (sb39 ++ sb40)))) ++ (((sb41 ++ (sb42 ++ sb43)) ++ ((sb44 ++ sb45) ++ (sb46 ++ sb47))) ++ ((sb48 ++ (sb49 ++ sb50)) ++ ((sb51 ++ sb52) ++ (sb53 ++ sb54))))))).map Prod.fst := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sgood : ∀ x, sT.mem x = true → ∃ h, sP x h = true := cover _ _ srows (all_app (all_app (all_app (all_app (all_app sc0 (all_app sc1 sc2)) (all_app sc3 (all_app sc4 sc5))) (all_app (all_app sc6 (all_app sc7 sc8)) (all_app (all_app sc9 sc10) (all_app sc11 sc12)))) (all_app (all_app (all_app sc13 (all_app sc14 sc15)) (all_app (all_app sc16 sc17) (all_app sc18 sc19))) (all_app (all_app sc20 (all_app sc21 sc22)) (all_app (all_app sc23 sc24) (all_app sc25 sc26))))) (all_app (all_app (all_app (all_app sc27 (all_app sc28 sc29)) (all_app (all_app sc30 sc31) (all_app sc32 sc33))) (all_app (all_app sc34 (all_app sc35 sc36)) (all_app (all_app sc37 sc38) (all_app sc39 sc40)))) (all_app (all_app (all_app sc41 (all_app sc42 sc43)) (all_app (all_app sc44 sc45) (all_app sc46 sc47))) (all_app (all_app sc48 (all_app sc49 sc50)) (all_app (all_app sc51 sc52) (all_app sc53 sc54))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallClosed : ∀ t ws, NatRun 15 5 t ws → sT.mem (t :: isort ws) = false := closure_sound sT (pD := spd) (pM := spm) (G := []) (by decide +kernel) (by decide +kernel) sgood
def bigUHint (ws : List Nat) : Nat := (([] : List (List Nat × Nat)).lookup (isort ws)).getD 0
def bigXHint (ws : List Nat) : Nat := (([] : List (List Nat × Nat)).lookup (isort ws)).getD 0
def bigStep (m y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) :
    List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => false
  | 0 :: _, _ => false
  | (t + 1) :: es, h => !(next m (t + 2 - es.length) es
      (fun tag ys => qvia y pD pM t ys && ugood m y t ys h && xGood sT m y t ys h && !T.mem (t :: isort ys) && !hfind G T t h tag ys))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bigClosure {m y : ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} (T : BT)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, bigStep m y pD pM G T x h = true) :
    ∀ t ws, NatRun m y t ws → T.mem (t :: isort ws) = false := by
  intro t
  induction t with
  | zero =>
    intro ws _
    cases hm : T.mem (0 :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp [bigStep] at hs
  | succ t ih =>
    intro ws hw
    cases hm : T.mem ((t + 1) :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp only [bigStep, Bool.not_eq_true'] at hs
      have hperm : (isort ws).Perm ws := List.perm_insertionSort _ _
      have hr : NatRun m y (t + 1) (isort ws) := Run.perm hperm.symm hw
      have hn := next_complete hr t rfl (isort ws) (List.Perm.refl _)
        (fun tag ys => qvia y pD pM t ys && ugood m y t ys h && xGood sT m y t ys h && !T.mem (t :: isort ys) && !hfind G T t h tag ys)
        (fun tag ys hys => by simp [qvia_sound hp hys, ugood_sound hys, xGood_sound sT smallClosed hys, ih ys hys, hfind_false hG T t ih h tag hys])
      rw [hn] at hs; cases hs

def bigRoot (m y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap : ℕ) (zs : List ℕ) : Bool :=
  !qvia y pD pM cap zs || !ucheck m y cap zs (bigUHint zs) || !xPass sT m y cap zs (bigXHint zs) || T.mem (cap :: isort zs) || G.any (fun pi => T.mem (cap :: isort (zs.map (actL pi))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bigCore {m y : ℕ} {xs : List ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} {T : BT} {cap : ℕ}
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, bigStep m y pD pM G T x h = true)
    (hi : xs.sublists.all (bigRoot m y pD pM G T cap) = true)
    {s' : ℕ} (hs' : s' ≤ cap) {ws : List ℕ} (hsub : ws.Sublist xs) (hr : NatRun m y s' ws) : False := by
  have hmem := List.all_eq_true.1 hi _ (List.mem_sublists.2 hsub)
  revert hr hmem
  cases ws with
  | nil => intro hr _; exact run_nil hr
  | cons a r =>
    intro hr hmem
    have hcap : NatRun m y cap (a :: r) := extend_run hr hs'
    have hd := qvia_sound hp hcap
    have hc := bigClosure T hp hG hT cap (a :: r) hcap
    have hg : (G.any fun pi => T.mem (cap :: isort ((a :: r).map (actL pi)))) = false := by
      rw [List.any_eq_false]
      intro pi hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hpi
      rw [bigClosure T hp hG hT cap _ (run_act pi hm hy hcap)]
      simp
    unfold bigRoot at hmem
    rw [hd, ucheck_sound hcap, xPass_sound sT smallClosed hcap, hc, hg] at hmem
    simp at hmem

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bigLB {n : ℕ} (f : BFn n) (l : List ℕ) (m y : ℕ) (xs : List ℕ)
    (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap lb : ℕ)
    (hlb : cap + 1 = lb)
    (hm : m = 2 ^ l.length - 1)
    (hy : encL f l = y)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map
      (fun a => encL a l) = xs)
    (hnc : ∃ a b : Fin n → Bool, f a ≠ f b)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, bigStep m y pD pM G T x h = true)
    (hi : xs.sublists.all (bigRoot m y pD pM G T cap) = true) :
    ∀ s, HasCircuitSize n f s → lb ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hr : NatRun m (encL f l) s' (ws.map fun a => encL a l) :=
    Run.map (fun a : BFn n => encL a l) (fun a => by rw [hm]; exact encL_inv a l)
      (fun a b => encL_and a b l) (fun a b => encL_or a b l) hrun
  rw [hy] at hr
  have hsub' : (ws.map fun a => encL a l).Sublist xs := by rw [← hxs]; exact hsub.map _
  exact bigCore hp hG hT hi (by omega) hsub' hr


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bigSigned (M s one zer : ℕ) (PD PM : List (ℕ × ℕ)) (XS : List ℕ)
    (G : List (List ℕ)) (T : BT)
    (hM : M < 2 ^ 25) (h1 : M.testBit one = true) (h0 : M.testBit zer = false)
    (h1' : one < 25) (h0' : zer < 25)
    (hxs : (List.ofFn fun (i : Fin 10) => (fun x : Fin 10 → Bool => x i)).map
      (fun a => encL a ohPts) = XS)
    (hp : prsOK 33554431 M PD PM = true) (hG : symOK 33554431 M G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, bigStep 33554431 M PD PM G T x h = true)
    (hi : XS.sublists.all (bigRoot 33554431 M PD PM G T s) = true) :
    ¬ ∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧ PEqualNP.Represents.Represents
      (fun u v : Fin 5 => M.testBit (5 * u.val + v.val)) C := by
  rintro ⟨C, hfan, hsize, hrep⟩
  have hnc : ∃ a b : Fin 10 → Bool, (fun x : Fin 10 → Bool => C.eval (List.ofFn x)) a ≠
      (fun x : Fin 10 → Bool => C.eval (List.ofFn x)) b := by
    refine ⟨pt 10 (code one), pt 10 (code zer), ?_⟩
    simp only [rep_val M C hrep one h1', rep_val M C hrep zer h0', h1, h0]
    decide
  have hl := bigLB (fun x : Fin 10 → Bool => C.eval (List.ofFn x)) ohPts 33554431 M XS PD PM G T s
    (s + 1) rfl (by rw [ohPts_length]; decide) (enc_rep M hM C hrep) hxs hnc hp hG hT hi s
    ⟨C, hfan, hsize, fun _ => rfl⟩
  omega



def Y_ : Nat := 12063829
def XS_ : List Nat := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
def PD_ : List (Nat × Nat) := [(1,14950015),(2,1446208),(3,3086047),(4,1283344),(5,906487),(6,193540),(7,91261),(8,44097),(9,18527),(10,14928),(11,855),(12,8148),(13,405),(14,1717),(15,293),(16,237),(17,9),(18,123),(19,2),(20,30),(22,7),(24,1)]
def PM_ : List (Nat × Nat) := [(1,12063829),(3,12063829),(5,12063829),(7,12063829),(8,12063829),(9,12063829),(11,12063829),(13,12063829),(14,12063829),(15,12063829),(16,12063829),(17,12063829),(18,12063829),(22,12063829),(24,12063829)]
def G_ : List (List Nat) := []

abbrev Hints := List (Nat × Nat)
abbrev Row := List Nat × Hints
def localTree (a : Array Row) : Nat → Nat → Nat → BT
  | 0, _, _ => .lf
  | f+1, i, n =>
    if n = 0 then .lf else
    let h := n / 2
    let k := (a[i+h]?.getD ([],[])).1
    .nd (localTree a f i h) k (localTree a f (i+h+1) (n-h-1))
def blockTree (rs : List Row) : BT := localTree rs.toArray 9 0 rs.length
def Covered (p : List Nat → Hints → Bool) (T : BT) : Prop :=
  ∀ x, T.mem x = true → ∃ h, p x h = true
theorem coveredNode {p : List Nat → Hints → Bool} {l r : BT} {k : List Nat} {h : Hints}
    (hl : Covered p l) (hr : Covered p r) (hk : p k h = true) : Covered p (.nd l k r) := by
  intro x hx
  simp only [BT.mem, Bool.or_eq_true] at hx
  rcases hx with hx | hx
  · rw [leqL_eq x k hx]
    exact ⟨h, hk⟩
  · split at hx
    · exact hl x hx
    · exact hr x hx
theorem coveredBlock {p : List Nat → Hints → Bool} (rs : List Row)
    (hk : (blockTree rs).toList = rs.map Prod.fst)
    (hv : rs.all (fun kh => p kh.1 kh.2) = true) : Covered p (blockTree rs) :=
  cover _ _ hk hv


def b0 : List Row := [([3,524368,1082401,10845535,32641156],[]),([4,31744,524368,1082401,10824031,32641156],[]),([4,31744,1082401,4330468,11077727,33047056],[]),([4,31744,2164831,4330468,9995297,33047056],[]),([4,31744,2164831,5412837,10462505,33047056],[]),([4,524368,1082401,2164831,8682760,32641156],[]),([4,524368,1082401,2194527,8659208,32641156],[]),([4,524368,1082401,4329604,10845535,32505856],[]),([4,1082401,2194527,4330468,11512159,33047056],[]),([4,1082401,2689119,8682760,17318896,32641156],[]),([4,1082401,3115103,10845535,17318896,32641156],[]),([5,31,31744,1082401,4329604,11512138,33047120],[]),([5,31,31744,1082401,4330468,11077698,33047056],[]),([5,31,31744,2065441,4329604,10824010,33047120],[]),([5,31,31744,2065441,4329668,10824010,33047056],[]),([5,31,31744,2065441,4330468,10553410,33047056],[]),([5,31,31744,2164802,4330468,9995297,33047056],[]),([5,31,31744,2164802,4330468,10454049,33047056],[]),([5,31,31744,2164802,5412837,10462505,33047056],[]),([5,31,1015808,1082401,10845514,17318416,32641220],[]),([5,31,1015808,1082465,10845514,17318416,32641156],[]),([5,31,1082401,2194498,4330468,11512138,33047056],[]),([5,31,1082401,2194498,9412872,32642020,33047056],[])]
def b1 : List Row := [([5,31,1082401,3115074,8682760,32641156,33047536],[]),([5,31,1082401,3115074,10845514,17318896,32641156],[]),([5,31,1082401,5214340,10824010,17333776,32505920],[]),([5,31,1082465,5214340,10824010,17333776,32505856],[]),([5,31,1083361,2194498,9412872,32641156,33047056],[]),([5,31,2065441,4329604,10824010,17333776,32505920],[]),([5,31,2065441,4329668,10824010,17333776,32505856],[]),([5,31,2164802,6263973,9742313,17333776,32505856],[]),([5,31,2194498,5412837,10462505,17318416,32505856],[]),([5,992,31744,1082401,4329604,11077727,33047056],[]),([5,992,31744,2164831,4329604,9995297,33047056],[]),([5,992,31744,2164831,5412005,10462505,33047056],[]),([5,992,524304,1082401,2164802,8682783,32641156],[]),([5,992,524304,1082401,2164831,8682760,32641156],[]),([5,992,524304,1082401,2194498,8659231,32641156],[]),([5,992,524304,1082401,2194527,8659208,32641156],[]),([5,992,1082401,2194498,9183519,17318416,32641156],[]),([5,992,1082401,2194527,4329604,11512159,33047056],[]),([5,992,1082401,2689119,8682760,17318416,32641156],[]),([5,992,1082401,3115103,10845535,17318416,32641156],[]),([5,992,1606689,2164831,8682760,17318416,32641156],[]),([5,992,1606689,2194498,8659231,17318416,32641156],[])]
def t0 : BT := .nd (blockTree b0) [5,31,1082401,2689090,8682760,17318896,32641156] (blockTree b1)
def b2 : List Row := [([5,31744,524368,1082401,4329604,10824031,32505856],[]),([5,31744,1015808,1082401,4329604,10824031,33047120],[]),([5,31744,1015808,1082401,4329668,10824031,33047056],[]),([5,31744,1015808,1082401,4330468,10553439,33047056],[]),([5,31744,1015808,1082401,10553439,17318896,32641156],[]),([5,31744,1015808,1082401,10824031,17318416,32641220],[]),([5,31744,1015808,1082401,10824031,17318480,32641156],[]),([5,31744,1015808,1082465,4329604,10824031,33047056],[]),([5,31744,1015808,1082465,10824031,17318416,32641156],[]),([5,31744,1015808,2164831,4330468,9471009,33047056],[]),([5,31744,1015808,2164831,5412837,9741609,33047056],[]),([5,31744,1015808,2164831,9471009,17318896,32641156],[]),([5,31744,1082401,2164802,4330468,8912927,33047056],[]),([5,31744,1082401,2164831,4329604,9412872,33047120],[]),([5,31744,1082401,2164831,4329668,9412872,33047056],[]),([5,31744,1082401,2164831,4330468,8912896,33047056],[]),([5,31744,1082401,2164831,4330468,9183496,33047056],[]),([5,31744,1082401,2164831,4330468,9404416,33047056],[]),([5,31744,1082401,2164831,4330468,9412872,33047056],[]),([5,31744,1082401,2164831,4330468,9412895,33047056],[]),([5,31744,1082401,2164831,4330468,10462505,33047056],[]),([5,31744,1082401,2164831,4330468,11512138,33047056],[])]
def b3 : List Row := [([5,31744,1082401,2164831,5412837,9412872,33047056],[]),([5,31744,1082401,2164831,9412872,32642020,33047056],[]),([5,31744,1082401,2621504,4329604,8659231,33047056],[]),([5,31744,1082401,2689119,4330468,8659208,33047056],[]),([5,31744,1082401,2689119,8659208,17318896,32641156],[]),([5,31744,1082401,3115074,4329604,8659231,33047120],[]),([5,31744,1082401,3115103,4330468,10824031,33047056],[]),([5,31744,1082401,3115103,10824031,17318896,32641156],[]),([5,31744,1082465,2164831,4329604,9412872,33047056],[]),([5,31744,1083361,2164831,4329604,10462505,33047056],[]),([5,31744,1083361,2164831,5412005,9412872,33047056],[]),([5,31744,1083361,2164831,9412872,32641156,33047056],[]),([5,31744,1606689,2164831,4330468,8659208,33047056],[]),([5,31744,2065441,2164802,4330468,8388639,33047056],[]),([5,31744,2065441,2164831,4330468,8659231,33047056],[]),([5,31744,2065441,2164831,4330468,9741609,33047056],[]),([5,31744,2065441,2164831,5412837,8659208,33047056],[]),([5,31744,2164831,5412837,10462505,17318416,32505856],[]),([5,31775,1082401,2164802,4330468,9412895,33047056],[]),([5,31775,1082401,2164831,4330468,9412872,33047056],[]),([5,31775,2065441,2164802,4330468,8659231,33047056],[]),([5,31775,2065441,2164831,4330468,8659208,33047056],[])]
def t1 : BT := .nd (blockTree b2) [5,31744,1082401,2164831,4330468,11512159,33047056] (blockTree b3)
def t2 : BT := .nd t0 [5,31744,524368,1082401,2164831,8659208,32641156] t1
def b4 : List Row := [([5,524304,1082401,2194527,4330468,8659208,32505856],[]),([5,524304,1083361,2194527,4329604,8659208,32505856],[]),([5,524319,1082401,2164802,8682760,17318896,32641156],[]),([5,524368,1082401,2164831,4329604,8682760,32505856],[]),([5,524368,1082401,2194527,4329604,8659208,32505856],[]),([5,1015808,1082401,2164831,8420352,17318896,32641156],[]),([5,1015808,1082401,2164831,8682760,17318416,32641220],[]),([5,1015808,1082401,2164831,8682760,17318480,32641156],[]),([5,1015808,1082401,2164831,8682760,17318896,32641156],[]),([5,1015808,1082401,2164831,8682760,32641156,33047536],[]),([5,1015808,1082401,2164831,8682783,17318896,32641156],[]),([5,1015808,1082401,2164831,10845514,17318896,32641156],[]),([5,1015808,1082401,2164831,10845535,17318896,32641156],[]),([5,1015808,1082401,2194498,8659231,17318416,32641220],[]),([5,1015808,1082401,2194527,4330468,10824031,33047056],[]),([5,1015808,1082401,2194527,10824031,17318896,32641156],[]),([5,1015808,1082465,2164831,8682760,17318416,32641156],[]),([5,1015808,1082465,2194498,8659231,17318416,32641156],[]),([5,1015839,1082401,2164802,8682783,17318896,32641156],[]),([5,1015839,1082401,2164831,8682760,17318896,32641156],[]),([5,1082401,2164831,2194498,4330468,9412872,33047056],[]),([5,1082401,2164831,2194527,4330468,9412872,33047056],[]),([5,1082401,2164831,3115074,8682760,17318896,32641156],[])]
def b5 : List Row := [([5,1082401,2194527,3115103,4330468,8659208,33047056],[]),([5,1082401,2194527,3115103,8659208,17318896,32641156],[]),([5,1082401,2194527,4330468,9412895,17318416,32505856],[]),([5,1082401,2194527,4330468,11512159,17318416,32505856],[]),([5,1082401,2689119,4329604,8682760,17318896,32505856],[]),([5,1082401,3115103,4329604,8682783,17318896,32505856],[]),([5,1082401,3115103,4329604,10845535,17318896,32505856],[]),([5,1083361,2065441,2164831,8682760,17318416,32641156],[]),([5,1083361,2065441,2194498,8659231,17318416,32641156],[]),([5,1083361,2194527,4329604,9412895,17318416,32505856],[]),([5,1083361,2194527,4329604,11512159,17318416,32505856],[]),([6,31,64,31744,1082401,4329604,11512138,33047056],[]),([6,31,64,31744,2065441,4329604,10824010,33047056],[]),([6,31,64,1015808,1082401,10845514,17318416,32641156],[]),([6,31,64,1082401,5214340,10824010,17333776,32505856],[]),([6,31,64,2065441,4329604,10824010,17333776,32505856],[]),([6,31,992,31744,1082401,4329604,11077698,33047056],[]),([6,31,992,31744,1082401,4329604,11503682,33047056],[]),([6,31,992,31744,2065441,4329604,10553410,33047056],[]),([6,31,992,31744,2164802,4329604,9995297,33047056],[]),([6,31,992,31744,2164802,4329604,10454049,33047056],[]),([6,31,992,31744,2164802,5412005,10462505,33047056],[])]
def t3 : BT := .nd (blockTree b4) [5,1082401,2164831,3115103,8682760,17318896,32641156] (blockTree b5)
def b6 : List Row := [([6,31,992,31744,3115074,4329604,9471009,33047056],[]),([6,31,992,31744,3115074,5412005,9741609,33047056],[]),([6,31,992,524304,1082401,2164802,8682760,32641156],[]),([6,31,992,524304,1082401,2194498,8659208,32641156],[]),([6,31,992,1015808,1082401,10583106,17318416,32641156],[]),([6,31,992,1015808,2194498,9471009,17318416,32641156],[]),([6,31,992,1082401,2194498,4329604,11512138,33047056],[]),([6,31,992,1082401,2194498,9183496,17318416,32641156],[]),([6,31,992,1082401,2194498,9412872,32641156,33047056],[]),([6,31,992,1082401,2689090,8682760,17318416,32641156],[]),([6,31,992,1082401,3115074,8682760,32641156,33047056],[]),([6,31,992,1082401,3115074,10845514,17318416,32641156],[]),([6,31,992,1082401,5214340,10553410,17333776,32505856],[]),([6,31,992,1606689,2164802,8682760,17318416,32641156],[]),([6,31,992,1606689,2194498,8659208,17318416,32641156],[]),([6,31,992,2065441,2194498,9741609,17318416,32641156],[]),([6,31,992,2065441,4329604,10553410,17333776,32505856],[]),([6,31,992,2164802,4329604,10454049,17333776,32505856],[]),([6,31,992,2164802,5214340,9471009,17333776,32505856],[]),([6,31,992,2164802,6263973,9741609,17333776,32505856],[]),([6,31,992,2164802,6263973,10462505,17333776,32505856],[]),([6,31,992,2194498,5412005,10462505,17318416,32505856],[])]
def b7 : List Row := [([6,31,31744,1015808,1082401,4329668,10824010,33047056],[]),([6,31,31744,1015808,1082401,4330468,10553410,33047056],[]),([6,31,31744,1015808,1082401,10553410,17318896,32641156],[]),([6,31,31744,1015808,1082401,10824010,17318416,32641220],[]),([6,31,31744,1015808,1082401,10824010,17318480,32641156],[]),([6,31,31744,1015808,1082465,4329604,10824010,33047056],[]),([6,31,31744,1015808,1082465,10824010,17318416,32641156],[]),([6,31,31744,1015808,2164802,4330468,9471009,33047056],[]),([6,31,31744,1015808,2164802,5412837,9741609,33047056],[]),([6,31,31744,1015808,2164802,9471009,17318896,32641156],[]),([6,31,31744,1082401,2097216,4329604,9412872,33047056],[]),([6,31,31744,1082401,2164802,4329604,9412872,33047120],[]),([6,31,31744,1082401,2164802,4329668,9412872,33047056],[]),([6,31,31744,1082401,2164802,4330468,8912896,33047056],[]),([6,31,31744,1082401,2164802,4330468,9183496,33047056],[]),([6,31,31744,1082401,2164802,4330468,9404416,33047056],[]),([6,31,31744,1082401,2164802,4330468,9412872,33047056],[]),([6,31,31744,1082401,2164802,4330468,9412895,33047056],[]),([6,31,31744,1082401,2164802,4330468,10462505,33047056],[]),([6,31,31744,1082401,2164802,4330468,11512138,33047056],[]),([6,31,31744,1082401,2164802,5412837,9412872,33047056],[]),([6,31,31744,1082401,2164802,9412872,32642020,33047056],[])]
def t4 : BT := .nd (blockTree b6) [6,31,31744,1015808,1082401,4329604,10824010,33047120] (blockTree b7)
def t5 : BT := .nd t3 [6,31,992,31744,2164802,6263973,10462505,33047056] t4
def t6 : BT := .nd t2 [5,524288,1082401,2164831,8682760,17318896,32641156] t5
def b8 : List Row := [([6,31,31744,1082401,2621504,4329604,8659208,33047056],[]),([6,31,31744,1082401,2689090,4330468,8659208,33047056],[]),([6,31,31744,1082401,2689090,8659208,17318896,32641156],[]),([6,31,31744,1082401,3115074,4329604,8659208,33047120],[]),([6,31,31744,1082401,3115074,4330468,10824010,33047056],[]),([6,31,31744,1082401,3115074,8659208,32641156,33047536],[]),([6,31,31744,1082401,3115074,10824010,17318896,32641156],[]),([6,31,31744,1082401,4329604,11503682,17318896,32505856],[]),([6,31,31744,1082401,4329604,11512138,17318416,32505920],[]),([6,31,31744,1082401,4329604,11512138,17318480,32505856],[]),([6,31,31744,1082401,5214340,10824010,17318416,32505920],[]),([6,31,31744,1082401,5214340,10824010,17318480,32505856],[]),([6,31,31744,1082465,2164802,4329604,9412872,33047056],[]),([6,31,31744,1082465,5214340,10824010,17318416,32505856],[]),([6,31,31744,1083361,2164802,4329604,10462505,33047056],[]),([6,31,31744,1083361,2164802,5412005,9412872,33047056],[]),([6,31,31744,1083361,2164802,9412872,32641156,33047056],[]),([6,31,31744,1083361,5214340,10553410,17318416,32505856],[]),([6,31,31744,1606689,2164802,4330468,8659208,33047056],[]),([6,31,31744,2065441,2097216,4329604,8659208,33047056],[]),([6,31,31744,2065441,2164802,4329604,8659208,33047120],[]),([6,31,31744,2065441,2164802,4329604,8659272,33047056],[]),([6,31,31744,2065441,2164802,4329668,8659208,33047056],[])]
def b9 : List Row := [([6,31,31744,2065441,2164802,4330468,8659208,33047056],[]),([6,31,31744,2065441,2164802,4330468,8659231,33047056],[]),([6,31,31744,2065441,2164802,4330468,9412872,33047056],[]),([6,31,31744,2065441,2164802,4330468,9741609,33047056],[]),([6,31,31744,2065441,2164802,4330468,10462505,33047056],[]),([6,31,31744,2065441,2164802,4330468,10824010,33047056],[]),([6,31,31744,2065441,2164802,5412837,8659208,33047056],[]),([6,31,31744,2065441,2164802,8659208,32642020,33047056],[]),([6,31,31744,2065441,2164802,8659944,32641156,33047056],[]),([6,31,31744,2065441,2164831,4330468,8659208,33047056],[]),([6,31,31744,2065441,4329604,10824010,17318416,32505920],[]),([6,31,31744,2065441,4329604,10824010,17318480,32505856],[]),([6,31,31744,2065441,4329668,10824010,17318416,32505856],[]),([6,31,31744,2065441,4330468,10553410,17318416,32505856],[]),([6,31,31744,2164802,4330468,10454049,17318416,32505856],[]),([6,31,31744,2164802,5214340,9471969,17318416,32505856],[]),([6,31,31744,2164802,5412837,10462505,17318416,32505856],[]),([6,31,31744,2164802,6263973,9742313,17318416,32505856],[]),([6,31,31744,3115074,4329604,9471009,17318896,32505856],[]),([6,31,31744,3115074,5412005,9741609,17318896,32505856],[]),([6,31,31775,1082401,2164802,4330468,9412872,33047056],[]),([6,31,31775,2065441,2164802,4330468,8659208,33047056],[])]
def t7 : BT := .nd (blockTree b8) [6,31,31744,2065441,2164802,4330468,8388608,33047056] (blockTree b9)
def b10 : List Row := [([6,31,524304,1082401,2194498,4330468,8659208,32505856],[]),([6,31,524304,1083361,2194498,4329604,8659208,32505856],[]),([6,31,980925,1082401,5214340,17333776],[(1024,5314),(1024,68817)]),([6,31,1015808,1082401,2097216,8682760,17318416,32641156],[]),([6,31,1015808,1082401,2164802,8420352,17318896,32641156],[]),([6,31,1015808,1082401,2164802,8682760,17318416,32641220],[]),([6,31,1015808,1082401,2164802,8682760,17318480,32641156],[]),([6,31,1015808,1082401,2164802,8682760,17318896,32641156],[]),([6,31,1015808,1082401,2164802,8682760,32641156,33047536],[]),([6,31,1015808,1082401,2164802,8682783,17318896,32641156],[]),([6,31,1015808,1082401,2164802,10845514,17318896,32641156],[]),([6,31,1015808,1082401,2164831,8682760,17318896,32641156],[]),([6,31,1015808,1082401,2194498,4330468,10824010,33047056],[]),([6,31,1015808,1082401,2194498,8659208,17318416,32641220],[]),([6,31,1015808,1082401,2194498,8659208,32642020,33047056],[]),([6,31,1015808,1082401,2194498,10824010,17318896,32641156],[]),([6,31,1015808,1082401,4329604,10824010,17333776,32505920],[]),([6,31,1015808,1082401,4329604,10845514,17318416,32505920],[]),([6,31,1015808,1082401,4329668,10824010,17333776,32505856],[]),([6,31,1015808,1082401,4329668,10845514,17318416,32505856],[]),([6,31,1015808,1082401,4330468,10583106,17318416,32505856],[]),([6,31,1015808,1082465,2164802,8682760,17318416,32641156],[])]
def b11 : List Row := [([6,31,1015808,1082465,4329604,10824010,17333776,32505856],[]),([6,31,1015808,1082465,4329604,10845514,17318416,32505856],[]),([6,31,1015808,1083361,2194498,8659208,32641156,33047056],[]),([6,31,1015808,1083361,2194498,9741609,17318416,32641156],[]),([6,31,1015808,1083361,4329604,10583106,17318416,32505856],[]),([6,31,1015808,2164802,5412005,9742313,17333776,32505856],[]),([6,31,1015808,2194498,4329604,9471969,17318416,32505856],[]),([6,31,1015808,2194498,4330468,9471009,17318416,32505856],[]),([6,31,1015808,2194498,5412837,9741609,17318416,32505856],[]),([6,31,1015808,2194498,5412837,9742313,17318416,32505856],[]),([6,31,1015839,1082401,2164802,8682760,17318896,32641156],[]),([6,31,1082401,2097216,5214340,8659208,17333776,32505856],[]),([6,31,1082401,2164802,2194498,4330468,9412872,33047056],[]),([6,31,1082401,2164802,3115074,8682760,17318896,32641156],[]),([6,31,1082401,2164802,4853892,8659944,17333776,32505856],[]),([6,31,1082401,2164802,5214340,8389600,17333776,32505856],[]),([6,31,1082401,2164802,5214340,8659208,17333776,32505920],[]),([6,31,1082401,2164802,5214340,8659272,17333776,32505856],[]),([6,31,1082401,2164802,5214340,8659944,17333776,32505856],[]),([6,31,1082401,2164802,5214340,9742313,17333776,32505856],[]),([6,31,1082401,2164802,6263973,8659944,17333776,32505856],[]),([6,31,1082401,2194498,3115074,4330468,8659208,33047056],[])]
def t8 : BT := .nd (blockTree b10) [6,31,1015808,1082465,2194498,8659208,17318416,32641156] (blockTree b11)
def t9 : BT := .nd t7 [6,31,524288,1082401,2164802,8682760,17318896,32641156] t8
def b12 : List Row := [([6,31,1082401,2194498,4329604,9412872,17318416,32505920],[]),([6,31,1082401,2194498,4329604,9412872,32506848,33047056],[]),([6,31,1082401,2194498,4329668,9412872,17318416,32505856],[]),([6,31,1082401,2194498,4330468,9183496,17318416,32505856],[]),([6,31,1082401,2194498,4330468,9404416,17318416,32505856],[]),([6,31,1082401,2194498,4330468,9412872,17318416,32505856],[]),([6,31,1082401,2194498,4330468,9412872,32505856,33047056],[]),([6,31,1082401,2194498,4330468,9412895,17318416,32505856],[]),([6,31,1082401,2194498,4330468,10462505,17318416,32505856],[]),([6,31,1082401,2194498,4330468,11512138,17318416,32505856],[]),([6,31,1082401,2194498,5412837,9412872,17318416,32505856],[]),([6,31,1082401,2194498,9412872,17318416,32505856,32642020],[]),([6,31,1082401,2194498,9412872,17318416,32506848,32641156],[]),([6,31,1082401,2194527,4330468,9412872,17318416,32505856],[]),([6,31,1082401,2689090,4329604,8682760,17318896,32505856],[]),([6,31,1082401,3115074,4329604,8420352,17318896,32505856],[]),([6,31,1082401,3115074,4329604,8682760,17318416,32505920],[]),([6,31,1082401,3115074,4329604,8682760,17318480,32505856],[]),([6,31,1082401,3115074,4329604,8682760,17318896,32505856],[]),([6,31,1082401,3115074,4329604,8682760,32505856,33047536],[]),([6,31,1082401,3115074,4329604,8682760,32506848,33047056],[]),([6,31,1082401,3115074,4329604,8682783,17318896,32505856],[])]
def b13 : List Row := [([6,31,1082401,3115074,5412005,8682760,17318896,32505856],[]),([6,31,1082401,3115074,8682760,17318416,32506848,32641156],[]),([6,31,1082401,3115074,8682760,17318896,32505856,32641156],[]),([6,31,1082401,3115103,4329604,8682760,17318896,32505856],[]),([6,31,1082401,5214340,16220655,32573506],[(1024,5314),(1024,68817)]),([6,31,1082401,5214340,17333776,32505920],[(1024,132313),(1024,66775)]),([6,31,1082401,5214340,17333776,32573506],[(1024,5314),(1024,68817)]),([6,31,1082401,6263973,17333776,32573506],[(1024,68817),(1024,5314)]),([6,31,1082401,17333776,28340091,32573506],[(1024,5314),(1024,134348)]),([6,31,1082465,2164802,5214340,8659208,17333776,32505856],[]),([6,31,1082465,2194498,4329604,9412872,17318416,32505856],[]),([6,31,1083361,2065441,2164802,8682760,17318416,32641156],[]),([6,31,1083361,2065441,2194498,8659208,17318416,32641156],[]),([6,31,1083361,2164802,5214340,8420352,17318416,32505856],[]),([6,31,1083361,2164802,5214340,8682760,17333776,32505856],[]),([6,31,1083361,2164802,5214340,9741609,17333776,32505856],[]),([6,31,1083361,2164802,6263973,8659208,17333776,32505856],[]),([6,31,1083361,2194498,4329604,9183496,17318416,32505856],[]),([6,31,1083361,2194498,4329604,9404416,17318416,32505856],[]),([6,31,1083361,2194498,4329604,9412872,17318416,32505856],[]),([6,31,1083361,2194498,4329604,9412872,32505856,33047056],[]),([6,31,1083361,2194498,4329604,9412895,17318416,32505856],[])]
def t10 : BT := .nd (blockTree b12) [6,31,1082401,3115074,4329604,10845514,17318896,32505856] (blockTree b13)
def b14 : List Row := [([6,31,1083361,2194498,4329604,11512138,17318416,32505856],[]),([6,31,1083361,2194498,4330468,9412872,17318416,32505856],[]),([6,31,1083361,2194498,4853892,8659208,17318416,32505856],[]),([6,31,1083361,2194498,5214340,8659208,17333776,32505856],[]),([6,31,1083361,2194498,5214340,8682760,17318416,32505856],[]),([6,31,1083361,2194498,5412005,9412872,17318416,32505856],[]),([6,31,1083361,2194498,5412837,9412872,17318416,32505856],[]),([6,31,1083361,2194498,9412872,17318416,32505856,32641156],[]),([6,31,1083361,2194527,4329604,9412872,17318416,32505856],[]),([6,31,1606689,2164802,4329604,8659944,17333776,32505856],[]),([6,31,1606689,2194498,4330468,8659208,17318416,32505856],[]),([6,31,2065441,2097216,4329604,8659208,17333776,32505856],[]),([6,31,2065441,2164802,4329604,8389600,17333776,32505856],[]),([6,31,2065441,2164802,4329604,8659208,17333776,32505920],[]),([6,31,2065441,2164802,4329604,8659272,17333776,32505856],[]),([6,31,2065441,2164802,4329604,8659944,17333776,32505856],[]),([6,31,2065441,2164802,4329604,9742313,17333776,32505856],[]),([6,31,2065441,2164802,4329668,8659208,17333776,32505856],[]),([6,31,2065441,2164802,4330468,8420352,17318416,32505856],[]),([6,31,2065441,2164802,4330468,8682760,17333776,32505856],[]),([6,31,2065441,2164802,5214340,8659944,17333776,32505856],[]),([6,31,2065441,2164802,5412005,8659944,17333776,32505856],[])]
def b15 : List Row := [([6,31,2065441,2194498,4330468,8659208,17333776,32505856],[]),([6,31,2065441,2194498,4330468,8682760,17318416,32505856],[]),([6,31,2065441,2194498,4330468,9741609,17318416,32505856],[]),([6,31,2065441,2194498,5412837,8659208,17318416,32505856],[]),([6,31,2065441,4329604,17333776,32505920],[(1024,132313),(1024,66775)]),([6,31,2065441,5214340,17333776,32573506],[(1024,5314),(1024,68823)]),([6,31,5214340,5412005,17333776,32573506],[(1024,134348),(1024,5314)]),([6,31,5214340,6263973,17333776,32573506],[(1024,5314),(1024,134348)]),([6,31,5214340,17333776,32472030,32573506],[(1024,5314),(1024,68817)]),([6,64,31744,1015808,1082401,4329604,10824031,33047056],[]),([6,64,31744,1015808,1082401,10824031,17318416,32641156],[]),([6,64,31744,1082401,2164831,4329604,9412872,33047056],[]),([6,64,31744,1082401,3115074,4329604,8659231,33047056],[]),([6,64,1015808,1082401,2164831,8682760,17318416,32641156],[]),([6,64,1015808,1082401,2194498,8659231,17318416,32641156],[]),([6,992,31744,524304,1082401,2164802,8659231,32641156],[]),([6,992,31744,524304,1082401,2164831,8659208,32641156],[]),([6,992,31744,1015808,1082401,4329604,10553439,33047056],[]),([6,992,31744,1015808,1082401,10553439,17318416,32641156],[]),([6,992,31744,1015808,2164831,4329604,9471009,33047056],[]),([6,992,31744,1015808,2164831,5412005,9741609,33047056],[]),([6,992,31744,1015808,2164831,9471009,17318416,32641156],[])]
def t11 : BT := .nd (blockTree b14) [6,31,2065441,2164802,6263973,8659944,17333776,32505856] (blockTree b15)
def t12 : BT := .nd t10 [6,31,1083361,2194498,4329604,10462505,17318416,32505856] t11
def t13 : BT := .nd t9 [6,31,1082401,2194498,3115074,8659208,17318896,32641156] t12
def t14 : BT := .nd t6 [6,31,31744,1082401,2164831,4330468,9412872,33047056] t13
def b16 : List Row := [([6,992,31744,1082401,2164802,4329604,9183519,33047056],[]),([6,992,31744,1082401,2164802,9183519,17318416,32641156],[]),([6,992,31744,1082401,2164831,4329604,8912896,33047056],[]),([6,992,31744,1082401,2164831,4329604,9183496,33047056],[]),([6,992,31744,1082401,2164831,4329604,9404416,33047056],[]),([6,992,31744,1082401,2164831,4329604,9412872,33047056],[]),([6,992,31744,1082401,2164831,4329604,9412895,33047056],[]),([6,992,31744,1082401,2164831,4329604,10462505,33047056],[]),([6,992,31744,1082401,2164831,4329604,11512138,33047056],[]),([6,992,31744,1082401,2164831,4329604,11512159,33047056],[]),([6,992,31744,1082401,2164831,4330468,9412872,33047056],[]),([6,992,31744,1082401,2164831,5412005,9412872,33047056],[]),([6,992,31744,1082401,2164831,9183496,17318416,32641156],[]),([6,992,31744,1082401,2164831,9412872,32641156,33047056],[]),([6,992,31744,1082401,2689090,4329604,8659231,33047056],[]),([6,992,31744,1082401,2689090,8659231,17318416,32641156],[]),([6,992,31744,1082401,2689119,4329604,8659208,33047056],[]),([6,992,31744,1082401,2689119,8659208,17318416,32641156],[]),([6,992,31744,1082401,3115074,4329604,8388639,33047056],[]),([6,992,31744,1082401,3115074,4329604,8659231,33047056],[]),([6,992,31744,1082401,3115074,4329604,10824031,33047056],[]),([6,992,31744,1082401,3115074,5412005,8659231,33047056],[]),([6,992,31744,1082401,3115074,8659231,32641156,33047056],[])]
def b17 : List Row := [([6,992,31744,1082401,3115103,4329604,8659231,33047056],[]),([6,992,31744,1082401,3115103,4329604,10824031,33047056],[]),([6,992,31744,1082401,3115103,10824031,17318416,32641156],[]),([6,992,31744,1606689,2164802,4329604,8659231,33047056],[]),([6,992,31744,1606689,2164802,8659231,17318416,32641156],[]),([6,992,31744,1606689,2164831,4329604,8659208,33047056],[]),([6,992,31744,1606689,2164831,8659208,17318416,32641156],[]),([6,992,31744,2065441,2164802,4329604,8388639,33047056],[]),([6,992,31744,2065441,2164802,5412005,8659231,33047056],[]),([6,992,31744,2065441,2164831,4329604,8659231,33047056],[]),([6,992,31744,2065441,2164831,4329604,9741609,33047056],[]),([6,992,31744,2065441,2164831,5412005,8659208,33047056],[]),([6,992,31744,2065441,2164831,9741609,17318416,32641156],[]),([6,992,31744,2164831,5412005,10462505,17318416,32505856],[]),([6,992,31775,524304,1082401,2164802,8659208,32641156],[]),([6,992,31775,1082401,2164802,4329604,9412895,33047056],[]),([6,992,31775,1082401,2164831,4329604,9412872,33047056],[]),([6,992,31775,1082401,3115074,4329604,8659231,33047056],[]),([6,992,31775,1082401,3115103,4329604,8659208,33047056],[]),([6,992,31775,2065441,2164802,4329604,8659231,33047056],[]),([6,992,31775,2065441,2164831,4329604,8659208,33047056],[]),([6,992,524288,1082401,2164831,8682760,17318416,32641156],[])]
def t15 : BT := .nd (blockTree b16) [6,992,31744,1082401,3115074,10824031,17318416,32641156] (blockTree b17)
def b18 : List Row := [([6,992,524304,1082401,2164802,4329604,8682783,32505856],[]),([6,992,524304,1082401,2164831,4329604,8682760,32505856],[]),([6,992,524304,1082401,2194498,4329604,8659231,32505856],[]),([6,992,524304,1082401,2194527,4329604,8659208,32505856],[]),([6,992,524319,1082401,2164802,8682760,17318416,32641156],[]),([6,992,524319,1082401,2194498,8659208,17318416,32641156],[]),([6,992,1015808,1082401,2164831,8420352,17318416,32641156],[]),([6,992,1015808,1082401,2164831,8682760,17318416,32641156],[]),([6,992,1015808,1082401,2164831,8682760,17318896,32641156],[]),([6,992,1015808,1082401,2164831,8682760,32641156,33047056],[]),([6,992,1015808,1082401,2164831,8682783,17318416,32641156],[]),([6,992,1015808,1082401,2164831,10845514,17318416,32641156],[]),([6,992,1015808,1082401,2164831,10845535,17318416,32641156],[]),([6,992,1015808,1082401,2194498,4329604,10824031,33047056],[]),([6,992,1015808,1082401,2194498,8388639,17318416,32641156],[]),([6,992,1015808,1082401,2194498,8659231,17318416,32641156],[]),([6,992,1015808,1082401,2194498,8659231,32641156,33047056],[]),([6,992,1015808,1082401,2194498,10824031,17318416,32641156],[]),([6,992,1015808,1082401,2194527,4329604,10824031,33047056],[]),([6,992,1015808,1082401,2194527,8659231,17318416,32641156],[]),([6,992,1015808,1082401,2194527,10824031,17318416,32641156],[]),([6,992,1015839,1082401,2164802,8682783,17318416,32641156],[])]
def b19 : List Row := [([6,992,1015839,1082401,2194498,8659231,17318416,32641156],[]),([6,992,1015839,1082401,2194527,8659208,17318416,32641156],[]),([6,992,1082401,2065441,2164831,8682760,17318416,32641156],[]),([6,992,1082401,2065441,2194498,8659231,17318416,32641156],[]),([6,992,1082401,2164802,4329604,8682783,9412895,33047056],[]),([6,992,1082401,2164802,5214340,8388639,17333776,32505856],[]),([6,992,1082401,2164802,8682783,9412895,17318416,32641156],[]),([6,992,1082401,2164831,2194498,4329604,9412872,33047056],[]),([6,992,1082401,2164831,2194527,4329604,9412872,33047056],[]),([6,992,1082401,2164831,3115074,8682760,17318416,32641156],[]),([6,992,1082401,2164831,3115103,8682760,17318416,32641156],[]),([6,992,1082401,2164831,4329604,8682760,9412872,33047056],[]),([6,992,1082401,2164831,4329604,9412872,17333776,33047056],[]),([6,992,1082401,2164831,4853892,8682760,17318416,32505856],[]),([6,992,1082401,2164831,5214340,8659231,17333776,32505856],[]),([6,992,1082401,2164831,5214340,8682760,17318416,32641156],[]),([6,992,1082401,2164831,8682760,9412872,17318416,32641156],[]),([6,992,1082401,2194498,3115074,4329604,8659231,33047056],[]),([6,992,1082401,2194498,3115074,8659231,17318416,32641156],[]),([6,992,1082401,2194498,4329604,9183519,17318416,32505856],[]),([6,992,1082401,2194498,4853892,8659231,17318416,32505856],[]),([6,992,1082401,2194498,5214340,8659231,17318416,32641156],[])]
def t16 : BT := .nd (blockTree b18) [6,992,1015839,1082401,2164831,8682760,17318416,32641156] (blockTree b19)
def t17 : BT := .nd t15 [6,992,524288,1082401,2194498,8659231,17318416,32641156] t16
def b20 : List Row := [([6,992,1082401,2194498,8659231,9412895,17318416,32641156],[]),([6,992,1082401,2194527,3115103,4329604,8659208,33047056],[]),([6,992,1082401,2194527,3115103,8659208,17318416,32641156],[]),([6,992,1082401,2194527,4329604,9412895,17318416,32505856],[]),([6,992,1082401,2194527,4329604,11512159,17318416,32505856],[]),([6,992,1082401,2689119,4329604,8682760,17318416,32505856],[]),([6,992,1082401,3115074,4329604,8659231,8682760,33047056],[]),([6,992,1082401,3115074,4329604,8659231,8682783,33047056],[]),([6,992,1082401,3115074,4329604,8659231,17333776,33047056],[]),([6,992,1082401,3115103,4329604,8682783,17318416,32505856],[]),([6,992,1082401,3115103,4329604,10845535,17318416,32505856],[]),([6,992,1606689,2164831,4329604,8682760,17318416,32505856],[]),([6,992,1606689,2194498,4329604,8659231,17318416,32505856],[]),([6,992,2065441,2164802,4329604,8388639,17333776,32505856],[]),([6,992,2065441,2164831,4329604,8659231,17333776,32505856],[]),([6,992,2065441,2164831,5412005,8682760,17318416,32505856],[]),([6,992,2065441,2194498,5412005,8659231,17318416,32505856],[]),([6,31744,524288,1082401,2164831,4330468,8659208,33047056],[]),([6,31744,524288,1082401,2164831,8659208,17318896,32641156],[]),([6,31744,524304,1082401,2164831,4330468,8659208,32505856],[]),([6,31744,524304,1083361,2164831,4329604,8659208,32505856],[]),([6,31744,524319,1082401,2164802,4330468,8659208,33047056],[])]
def b21 : List Row := [([6,31744,524368,1082401,2164831,4329604,8659208,32505856],[]),([6,31744,1015808,1082401,2097216,4329604,8659231,33047056],[]),([6,31744,1015808,1082401,2097216,8659231,17318416,32641156],[]),([6,31744,1015808,1082401,2164802,4329604,8659231,33047120],[]),([6,31744,1015808,1082401,2164802,4329668,8659231,33047056],[]),([6,31744,1015808,1082401,2164802,4330468,8388639,33047056],[]),([6,31744,1015808,1082401,2164802,8388639,17318896,32641156],[]),([6,31744,1015808,1082401,2164802,8659231,17318416,32641220],[]),([6,31744,1015808,1082401,2164802,8659231,17318480,32641156],[]),([6,31744,1015808,1082401,2164831,4329604,8659208,33047120],[]),([6,31744,1015808,1082401,2164831,4329668,8659208,33047056],[]),([6,31744,1015808,1082401,2164831,4330468,8388608,33047056],[]),([6,31744,1015808,1082401,2164831,4330468,8659208,33047056],[]),([6,31744,1015808,1082401,2164831,4330468,8659231,33047056],[]),([6,31744,1015808,1082401,2164831,4330468,9412872,33047056],[]),([6,31744,1015808,1082401,2164831,4330468,9741609,33047056],[]),([6,31744,1015808,1082401,2164831,4330468,10824010,33047056],[]),([6,31744,1015808,1082401,2164831,4330468,10824031,33047056],[]),([6,31744,1015808,1082401,2164831,5412837,8659208,33047056],[]),([6,31744,1015808,1082401,2164831,8388608,17318896,32641156],[]),([6,31744,1015808,1082401,2164831,8659208,17318416,32641220],[]),([6,31744,1015808,1082401,2164831,8659208,17318480,32641156],[])]
def t18 : BT := .nd (blockTree b20) [6,31744,524319,1082401,2164802,8659208,17318896,32641156] (blockTree b21)
def b22 : List Row := [([6,31744,1015808,1082401,2164831,8659208,32641156,33047536],[]),([6,31744,1015808,1082401,2164831,8659208,32642020,33047056],[]),([6,31744,1015808,1082401,2164831,8659231,17318896,32641156],[]),([6,31744,1015808,1082401,2164831,8682760,17318896,32641156],[]),([6,31744,1015808,1082401,2164831,9741609,17318896,32641156],[]),([6,31744,1015808,1082401,2164831,10824010,17318896,32641156],[]),([6,31744,1015808,1082401,2164831,10824031,17318896,32641156],[]),([6,31744,1015808,1082401,4329604,10553439,17318896,32505856],[]),([6,31744,1015808,1082401,4329604,10824031,17318416,32505920],[]),([6,31744,1015808,1082401,4329604,10824031,17318480,32505856],[]),([6,31744,1015808,1082401,4329668,10824031,17318416,32505856],[]),([6,31744,1015808,1082401,4330468,10553439,17318416,32505856],[]),([6,31744,1015808,1082465,2164802,4329604,8659231,33047056],[]),([6,31744,1015808,1082465,2164802,8659231,17318416,32641156],[]),([6,31744,1015808,1082465,2164831,4329604,8659208,33047056],[]),([6,31744,1015808,1082465,2164831,8659208,17318416,32641156],[]),([6,31744,1015808,1082465,4329604,10824031,17318416,32505856],[]),([6,31744,1015808,1083361,2164802,5412005,8659231,33047056],[]),([6,31744,1015808,1083361,2164831,4329604,9741609,33047056],[]),([6,31744,1015808,1083361,2164831,5412005,8659208,33047056],[]),([6,31744,1015808,1083361,2164831,8659208,32641156,33047056],[]),([6,31744,1015808,1083361,2164831,9741609,17318416,32641156],[])]
def b23 : List Row := [([6,31744,1015808,2164831,4329604,9471009,17318896,32505856],[]),([6,31744,1015808,2164831,4329604,9471969,17318416,32505856],[]),([6,31744,1015808,2164831,4330468,9471009,17318416,32505856],[]),([6,31744,1015808,2164831,5412005,9741609,17318896,32505856],[]),([6,31744,1015808,2164831,5412837,9741609,17318416,32505856],[]),([6,31744,1015808,2164831,5412837,9742313,17318416,32505856],[]),([6,31744,1015839,1082401,2164802,4330468,8659231,33047056],[]),([6,31744,1015839,1082401,2164802,8659231,17318896,32641156],[]),([6,31744,1015839,1082401,2164831,4330468,8659208,33047056],[]),([6,31744,1015839,1082401,2164831,8659208,17318896,32641156],[]),([6,31744,1082401,1083361,2164831,4329604,9412872,33047056],[]),([6,31744,1082401,2065441,2164831,4330468,8659208,33047056],[]),([6,31744,1082401,2164802,2164831,4330468,9412872,33047056],[]),([6,31744,1082401,2164831,3115074,4330468,8659208,33047056],[]),([6,31744,1082401,2164831,3115074,8659208,17318896,32641156],[]),([6,31744,1082401,2164831,3115103,4330468,8659208,33047056],[]),([6,31744,1082401,2164831,3115103,8659208,17318896,32641156],[]),([6,31744,1082401,2164831,4329604,4330468,9412872,33047056],[]),([6,31744,1082401,2164831,4329604,9404416,17318896,32505856],[]),([6,31744,1082401,2164831,4329604,9412872,17318416,32505920],[]),([6,31744,1082401,2164831,4329604,9412872,17318480,32505856],[]),([6,31744,1082401,2164831,4329604,9412872,17318896,33047056],[])]
def t19 : BT := .nd (blockTree b22) [6,31744,1015808,1083361,4329604,10553439,17318416,32505856] (blockTree b23)
def t20 : BT := .nd t18 [6,31744,1015808,1082401,2164831,8659208,17318896,32641156] t19
def t21 : BT := .nd t17 [6,992,1082401,2194498,8659231,9412872,17318416,32641156] t20
def b24 : List Row := [([6,31744,1082401,2164831,4329604,9412872,33047056,33047536],[]),([6,31744,1082401,2164831,4329668,9412872,17318416,32505856],[]),([6,31744,1082401,2164831,4330468,8659208,9412872,33047056],[]),([6,31744,1082401,2164831,4330468,9183496,17318416,32505856],[]),([6,31744,1082401,2164831,4330468,9404416,17318416,32505856],[]),([6,31744,1082401,2164831,4330468,9412872,17318416,32505856],[]),([6,31744,1082401,2164831,4330468,9412872,17318416,33047056],[]),([6,31744,1082401,2164831,4330468,9412872,32505856,33047056],[]),([6,31744,1082401,2164831,4330468,9412872,33047056],[]),([6,31744,1082401,2164831,4330468,9412895,17318416,32505856],[]),([6,31744,1082401,2164831,4330468,10462505,17318416,32505856],[]),([6,31744,1082401,2164831,4330468,11512138,17318416,32505856],[]),([6,31744,1082401,2164831,4330468,11512159,17318416,32505856],[]),([6,31744,1082401,2164831,5412837,9412872,17318416,32505856],[]),([6,31744,1082401,2164831,9412872,17318416,32505856,32642020],[]),([6,31744,1082401,2164831,9412872,17318416,32506848,32641156],[]),([6,31744,1082401,2689119,4329604,8659208,17318896,32505856],[]),([6,31744,1082401,2689119,4330468,8659208,17318416,32505856],[]),([6,31744,1082401,3115074,4329604,8388639,17318896,32505856],[]),([6,31744,1082401,3115074,4329604,8659231,17318416,32505920],[]),([6,31744,1082401,3115074,4329604,8659231,17318480,32505856],[]),([6,31744,1082401,3115074,4329604,8659231,17318896,33047056],[]),([6,31744,1082401,3115074,4329604,8659231,32506848,33047056],[])]
def b25 : List Row := [([6,31744,1082401,3115074,8659231,17318416,32506848,32641156],[]),([6,31744,1082401,3115103,4329604,8659231,17318896,32505856],[]),([6,31744,1082401,3115103,4329604,10824031,17318896,32505856],[]),([6,31744,1082401,3115103,4330468,10824031,17318416,32505856],[]),([6,31744,1082465,2164831,4329604,9412872,17318416,32505856],[]),([6,31744,1083361,2065441,2164802,4329604,8659231,33047056],[]),([6,31744,1083361,2065441,2164802,8659231,17318416,32641156],[]),([6,31744,1083361,2065441,2164831,4329604,8659208,33047056],[]),([6,31744,1083361,2065441,2164831,8659208,17318416,32641156],[]),([6,31744,1083361,2164802,5214340,8388639,17318416,32505856],[]),([6,31744,1083361,2164831,4329604,9183496,17318416,32505856],[]),([6,31744,1083361,2164831,4329604,9404416,17318416,32505856],[]),([6,31744,1083361,2164831,4329604,9412872,17318416,32505856],[]),([6,31744,1083361,2164831,4329604,9412872,32505856,33047056],[]),([6,31744,1083361,2164831,4329604,9412895,17318416,32505856],[]),([6,31744,1083361,2164831,4329604,10462505,17318416,32505856],[]),([6,31744,1083361,2164831,4329604,11512138,17318416,32505856],[]),([6,31744,1083361,2164831,4329604,11512159,17318416,32505856],[]),([6,31744,1083361,2164831,4330468,9412872,17318416,32505856],[]),([6,31744,1083361,2164831,4853892,8659208,17318416,32505856],[]),([6,31744,1083361,2164831,5214340,8659231,17318416,32505856],[]),([6,31744,1083361,2164831,5412005,9412872,17318416,32505856],[])]
def t22 : BT := .nd (blockTree b24) [6,31744,1082401,3115074,4329604,8659231,33047056,33047536] (blockTree b25)
def b26 : List Row := [([6,31744,1083361,2164831,9412872,17318416,32505856,32641156],[]),([6,31744,1083361,2689119,4329604,8659208,17318416,32505856],[]),([6,31744,1083361,3115103,4329604,10824031,17318416,32505856],[]),([6,31744,1606689,2164831,4330468,8659208,17318416,32505856],[]),([6,31744,2065441,2164802,4330468,8388639,17318416,32505856],[]),([6,31744,2065441,2164831,4330468,8659231,17318416,32505856],[]),([6,31744,2065441,2164831,4330468,9741609,17318416,32505856],[]),([6,31744,2065441,2164831,5412837,8659208,17318416,32505856],[]),([6,31744,5214340,8659944,17318431,32573506],[(1024,81231),(1024,201730)]),([6,31775,524304,1082401,2164802,4329604,8659944,32505856],[]),([6,31775,524304,1082401,2164802,4330468,8659208,32505856],[]),([6,31775,524304,1083361,2164802,4329604,8659208,32505856],[]),([6,31775,1015808,1082401,2164802,4330468,8659231,33047056],[]),([6,31775,1015808,1082401,2164802,8659231,17318896,32641156],[]),([6,31775,1015808,1082401,2164831,4330468,8659208,33047056],[]),([6,31775,1015808,1082401,2164831,8659208,17318896,32641156],[]),([6,31775,1015839,1082401,2164802,4330468,8659208,33047056],[]),([6,31775,1015839,1082401,2164802,8659208,17318896,32641156],[]),([6,31775,1082401,2164802,4330468,9412895,17318416,32505856],[]),([6,31775,1082401,2164831,4330468,9412872,17318416,32505856],[]),([6,31775,1082401,3115074,4329604,8659231,17318896,32505856],[]),([6,31775,1082401,3115103,4329604,8659208,17318896,32505856],[])]
def b27 : List Row := [([6,31775,1083361,2164802,5214340,8659231,17318416,32505856],[]),([6,31775,1083361,2164831,4329604,9412872,17318416,32505856],[]),([6,31775,1083361,2164831,5214340,8659208,17318416,32505856],[]),([6,31775,2065441,2164802,4330468,8659231,17318416,32505856],[]),([6,31775,2065441,2164831,4330468,8659208,17318416,32505856],[]),([6,524288,1082401,2164831,4329604,8682760,17318896,32505856],[]),([6,524319,1082401,2164802,4329604,8659944,17333776,32505856],[]),([6,524319,1082401,2164802,4329604,8682760,17318896,32505856],[]),([6,524319,1082401,2194498,4330468,8659208,17318416,32505856],[]),([6,524319,1083361,2194498,4329604,8659208,17318416,32505856],[]),([6,1015808,1082401,1083361,2164831,8682760,17318416,32641156],[]),([6,1015808,1082401,1083361,2194498,8659231,17318416,32641156],[]),([6,1015808,1082401,2164802,2164831,8682760,17318896,32641156],[]),([6,1015808,1082401,2164831,2194498,4330468,8659208,33047056],[]),([6,1015808,1082401,2164831,2194498,8659208,17318896,32641156],[]),([6,1015808,1082401,2164831,2194527,4330468,8659208,33047056],[]),([6,1015808,1082401,2164831,2194527,8659208,17318896,32641156],[]),([6,1015808,1082401,2164831,4329604,8420352,17318896,32505856],[]),([6,1015808,1082401,2164831,4329604,8682760,17318416,32505920],[]),([6,1015808,1082401,2164831,4329604,8682760,17318480,32505856],[]),([6,1015808,1082401,2164831,4329604,8682760,17318896,32505856],[]),([6,1015808,1082401,2164831,4329604,8682760,17318896,32641156],[])]
def t23 : BT := .nd (blockTree b26) [6,31775,1083361,2164802,4329604,9412895,17318416,32505856] (blockTree b27)
def t24 : BT := .nd t22 [6,31744,1083361,2164831,5412837,9412872,17318416,32505856] t23
def b28 : List Row := [([6,1015808,1082401,2164831,4329604,8682760,32506848,33047056],[]),([6,1015808,1082401,2164831,4329604,8682783,17318896,32505856],[]),([6,1015808,1082401,2164831,4329604,10845514,17318896,32505856],[]),([6,1015808,1082401,2164831,4329604,10845535,17318896,32505856],[]),([6,1015808,1082401,2164831,4329668,8682760,17318416,32505856],[]),([6,1015808,1082401,2164831,4330468,8420352,17318416,32505856],[]),([6,1015808,1082401,2164831,4330468,8682760,17318416,32641156],[]),([6,1015808,1082401,2164831,5412005,8682760,17318896,32505856],[]),([6,1015808,1082401,2164831,8659208,8682760,17318896,32641156],[]),([6,1015808,1082401,2164831,8682760,17318416,17318896,32641156],[]),([6,1015808,1082401,2164831,8682760,17318416,32506848,32641156],[]),([6,1015808,1082401,2164831,8682760,17318416,32641156,32642020],[]),([6,1015808,1082401,2164831,8682760,17318896,32505856,32641156],[]),([6,1015808,1082401,2164831,8682760,17318896,32641156],[]),([6,1015808,1082401,2194498,4329604,8659231,17318416,32505920],[]),([6,1015808,1082401,2194498,4329604,8659231,32506848,33047056],[]),([6,1015808,1082401,2194498,4329668,8659231,17318416,32505856],[]),([6,1015808,1082401,2194498,4330468,8388639,17318416,32505856],[]),([6,1015808,1082401,2194498,4330468,8659231,17318416,32641156],[]),([6,1015808,1082401,2194498,8659231,17318416,32506848,32641156],[]),([6,1015808,1082401,2194498,8659231,17318416,32641156,32642020],[]),([6,1015808,1082401,2194527,4329604,10824031,17318896,32505856],[])]
def b29 : List Row := [([6,1015808,1082401,2194527,4330468,10824031,17318416,32505856],[]),([6,1015808,1082465,2164831,4329604,8682760,17318416,32505856],[]),([6,1015808,1082465,2194498,4329604,8659231,17318416,32505856],[]),([6,1015808,1083361,2164831,4329604,8420352,17318416,32505856],[]),([6,1015808,1083361,2164831,5412005,8682760,17318416,32505856],[]),([6,1015808,1083361,2194498,4329604,8388639,17318416,32505856],[]),([6,1015808,1083361,2194498,5412005,8659231,17318416,32505856],[]),([6,1015808,1083361,2194527,4329604,8659231,17318416,32505856],[]),([6,1015808,1083361,2194527,4329604,10824031,17318416,32505856],[]),([6,1015839,1082401,2164802,4329604,8682783,17318896,32505856],[]),([6,1015839,1082401,2164831,4329604,8682760,17318896,32505856],[]),([6,1015839,1082401,2194498,4330468,8659231,17318416,32505856],[]),([6,1015839,1082401,2194527,4330468,8659208,17318416,32505856],[]),([6,1015839,1083361,2194498,4329604,8659231,17318416,32505856],[]),([6,1015839,1083361,2194527,4329604,8659208,17318416,32505856],[]),([6,1082401,2164831,2194498,4330468,9412872,17318416,32505856],[]),([6,1082401,2164831,2194527,4330468,9412872,17318416,32505856],[]),([6,1082401,2164831,3115074,4329604,8682760,17318896,32505856],[]),([6,1082401,2164831,3115103,4329604,8682760,17318896,32505856],[]),([6,1082401,2164831,4329604,9412872,17318896,17333776,32505856],[]),([6,1082401,2164831,4330468,5214340,8682760,17318416,32505856],[]),([6,1082401,2194498,4330468,5214340,8659231,17318416,32505856],[])]
def t25 : BT := .nd (blockTree b28) [6,1015808,1082401,2194527,4330468,8659231,17318416,32505856] (blockTree b29)
def b30 : List Row := [([6,1082401,2194527,3115103,4330468,8659208,17318416,32505856],[]),([6,1082401,3115074,4329604,8659231,17318896,17333776,32505856],[]),([6,1082401,5214340,17333776,32573506,33554400],[(1024,134348),(1024,68817)]),([6,1083361,2065441,2164831,4329604,8682760,17318416,32505856],[]),([6,1083361,2065441,2194498,4329604,8659231,17318416,32505856],[]),([6,1083361,2164831,2194498,4329604,9412872,17318416,32505856],[]),([6,1083361,2164831,2194527,4329604,9412872,17318416,32505856],[]),([6,1083361,2194527,3115103,4329604,8659208,17318416,32505856],[]),([6,3115074,4357252,8659208,17318896,32506848],[(1024,623695),(1024,201730)]),([6,3115074,4357252,8659944,17318896,32505856],[(1024,215119),(1024,80083)]),([6,3115103,4329604,11512138,17318896,32505856],[(1024,689559),(1024,197958)]),([7,31,64,31744,1015808,1082401,4329604,10824010,33047056],[]),([7,31,64,31744,1015808,1082401,10824010,17318416,32641156],[]),([7,31,64,31744,1082401,2164802,4329604,9412872,33047056],[]),([7,31,64,31744,1082401,3115074,4329604,8659208,33047056],[]),([7,31,64,31744,1082401,4329604,11512138,17318416,32505856],[]),([7,31,64,31744,1082401,5214340,10824010,17318416,32505856],[]),([7,31,64,31744,2065441,2164802,4329604,8659208,33047056],[]),([7,31,64,31744,2065441,4329604,10824010,17318416,32505856],[]),([7,31,64,1015808,1082401,2164802,8682760,17318416,32641156],[]),([7,31,64,1015808,1082401,2194498,8659208,17318416,32641156],[]),([7,31,64,1015808,1082401,4329604,10824010,17333776,32505856],[])]
def b31 : List Row := [([7,31,64,1082401,2164802,5214340,8659208,17333776,32505856],[]),([7,31,64,1082401,2194498,4329604,9412872,17318416,32505856],[]),([7,31,64,1082401,3115074,4329604,8682760,17318416,32505856],[]),([7,31,64,1082401,5214340,17333776,32505856],[(1024,132793),(1024,67255)]),([7,31,64,2065441,2164802,4329604,8659208,17333776,32505856],[]),([7,31,64,2065441,4329604,17333776,32505856],[(1024,132793),(1024,67255)]),([7,31,992,31744,524304,1082401,2164802,8659208,32641156],[]),([7,31,992,31744,1015808,1082401,4329604,10553410,33047056],[]),([7,31,992,31744,1015808,1082401,10553410,17318416,32641156],[]),([7,31,992,31744,1015808,2164802,4329604,9471009,33047056],[]),([7,31,992,31744,1015808,2164802,5412005,9741609,33047056],[]),([7,31,992,31744,1015808,2164802,9471009,17318416,32641156],[]),([7,31,992,31744,1082401,2164802,4329604,8912896,33047056],[]),([7,31,992,31744,1082401,2164802,4329604,9183496,33047056],[]),([7,31,992,31744,1082401,2164802,4329604,9404416,33047056],[]),([7,31,992,31744,1082401,2164802,4329604,9412872,33047056],[]),([7,31,992,31744,1082401,2164802,4329604,9412895,33047056],[]),([7,31,992,31744,1082401,2164802,4329604,10462505,33047056],[]),([7,31,992,31744,1082401,2164802,4329604,11512138,33047056],[]),([7,31,992,31744,1082401,2164802,4330468,9412872,33047056],[]),([7,31,992,31744,1082401,2164802,5214340,9412872,33047056],[]),([7,31,992,31744,1082401,2164802,5412005,9412872,33047056],[])]
def t26 : BT := .nd (blockTree b30) [7,31,64,1015808,1082401,4329604,10845514,17318416,32505856] (blockTree b31)
def t27 : BT := .nd t25 [6,1082401,2194527,3115103,4329604,8659208,17318896,32505856] t26
def t28 : BT := .nd t24 [6,1015808,1082401,2164831,4329604,8682760,32505856,33047536] t27
def t29 : BT := .nd t21 [6,31744,1082401,2164831,4329604,9412872,32506848,33047056] t28
def t30 : BT := .nd t14 [6,992,31744,1082401,2164802,4329604,8912927,33047056] t29
def b32 : List Row := [([7,31,992,31744,1082401,2164802,9412872,32641156,33047056],[]),([7,31,992,31744,1082401,2164831,4329604,9412872,33047056],[]),([7,31,992,31744,1082401,2689090,4329604,8659208,33047056],[]),([7,31,992,31744,1082401,2689090,8659208,17318416,32641156],[]),([7,31,992,31744,1082401,3115074,4329604,8388608,33047056],[]),([7,31,992,31744,1082401,3115074,4329604,8659208,33047056],[]),([7,31,992,31744,1082401,3115074,4329604,8659231,33047056],[]),([7,31,992,31744,1082401,3115074,4329604,9412872,33047056],[]),([7,31,992,31744,1082401,3115074,4329604,9741609,33047056],[]),([7,31,992,31744,1082401,3115074,4329604,10824010,33047056],[]),([7,31,992,31744,1082401,3115074,4329604,11512138,33047056],[]),([7,31,992,31744,1082401,3115074,4330468,8659208,33047056],[]),([7,31,992,31744,1082401,3115074,5214340,8659208,33047056],[]),([7,31,992,31744,1082401,3115074,5412005,8659208,33047056],[]),([7,31,992,31744,1082401,3115074,8659208,32641156,33047056],[]),([7,31,992,31744,1082401,3115074,10824010,17318416,32641156],[]),([7,31,992,31744,1082401,3115103,4329604,8659208,33047056],[]),([7,31,992,31744,1082401,4329604,11503682,17318416,32505856],[]),([7,31,992,31744,1082401,5214340,10553410,17318416,32505856],[]),([7,31,992,31744,1606689,2164802,4329604,8659208,33047056],[]),([7,31,992,31744,1606689,2164802,8659208,17318416,32641156],[]),([7,31,992,31744,2065441,2164802,4329604,8388608,33047056],[]),([7,31,992,31744,2065441,2164802,4329604,8659208,33047056],[])]
def b33 : List Row := [([7,31,992,31744,2065441,2164802,4329604,9412872,33047056],[]),([7,31,992,31744,2065441,2164802,4329604,9741609,33047056],[]),([7,31,992,31744,2065441,2164802,4329604,10462505,33047056],[]),([7,31,992,31744,2065441,2164802,4329604,10824010,33047056],[]),([7,31,992,31744,2065441,2164802,4330468,8659208,33047056],[]),([7,31,992,31744,2065441,2164802,5214340,8659208,33047056],[]),([7,31,992,31744,2065441,2164802,5412005,8659208,33047056],[]),([7,31,992,31744,2065441,2164802,6263973,8659208,33047056],[]),([7,31,992,31744,2065441,2164802,8659208,32641156,33047056],[]),([7,31,992,31744,2065441,2164802,9741609,17318416,32641156],[]),([7,31,992,31744,2065441,2164831,4329604,8659208,33047056],[]),([7,31,992,31744,2065441,3115074,4329604,8659208,33047056],[]),([7,31,992,31744,2065441,4329604,10553410,17318416,32505856],[]),([7,31,992,31744,2164802,4329604,10454049,17318416,32505856],[]),([7,31,992,31744,2164802,5214340,9471009,17318416,32505856],[]),([7,31,992,31744,2164802,5412005,10462505,17318416,32505856],[]),([7,31,992,31744,2164802,6263973,9741609,17318416,32505856],[]),([7,31,992,31744,2164802,6263973,10462505,17318416,32505856],[]),([7,31,992,31744,3115074,4329604,9471009,17318416,32505856],[]),([7,31,992,31744,3115074,5412005,9741609,17318416,32505856],[]),([7,31,992,31775,1082401,2164802,4329604,9412872,33047056],[]),([7,31,992,31775,1082401,3115074,4329604,8659208,33047056],[])]
def t31 : BT := .nd (blockTree b32) [7,31,992,31744,2065441,2164802,4329604,8659231,33047056] (blockTree b33)
def b34 : List Row := [([7,31,992,524288,1082401,2164802,8682760,17318416,32641156],[]),([7,31,992,524288,1082401,2194498,8659208,17318416,32641156],[]),([7,31,992,524304,1082401,2164802,4329604,8682760,32505856],[]),([7,31,992,524304,1082401,2194498,4329604,8659208,32505856],[]),([7,31,992,1015808,1082401,2164802,8420352,17318416,32641156],[]),([7,31,992,1015808,1082401,2164802,8682760,17318416,32641156],[]),([7,31,992,1015808,1082401,2164802,8682760,17318896,32641156],[]),([7,31,992,1015808,1082401,2164802,8682760,17333776,32641156],[]),([7,31,992,1015808,1082401,2164802,8682760,32641156,33047056],[]),([7,31,992,1015808,1082401,2164802,8682783,17318416,32641156],[]),([7,31,992,1015808,1082401,2164802,10845514,17318416,32641156],[]),([7,31,992,1015808,1082401,2164831,8682760,17318416,32641156],[]),([7,31,992,1015808,1082401,2194498,4329604,10824010,33047056],[]),([7,31,992,1015808,1082401,2194498,8388608,17318416,32641156],[]),([7,31,992,1015808,1082401,2194498,8659208,17318416,32641156],[]),([7,31,992,1015808,1082401,2194498,8659208,17318896,32641156],[]),([7,31,992,1015808,1082401,2194498,8659208,17333776,32641156],[]),([7,31,992,1015808,1082401,2194498,8659208,32641156,33047056],[]),([7,31,992,1015808,1082401,2194498,8659231,17318416,32641156],[]),([7,31,992,1015808,1082401,2194498,8682760,17318416,32641156],[]),([7,31,992,1015808,1082401,2194498,9741609,17318416,32641156],[]),([7,31,992,1015808,1082401,2194498,10824010,17318416,32641156],[])]
def b35 : List Row := [([7,31,992,1015808,1082401,2194527,8659208,17318416,32641156],[]),([7,31,992,1015808,1082401,4329604,10553410,17333776,32505856],[]),([7,31,992,1015808,1082401,4329604,10583106,17318416,32505856],[]),([7,31,992,1015808,2164802,4329604,9471009,17333776,32505856],[]),([7,31,992,1015808,2164802,5412005,9741609,17333776,32505856],[]),([7,31,992,1015808,2194498,4329604,9471009,17318416,32505856],[]),([7,31,992,1015808,2194498,5412005,9741609,17318416,32505856],[]),([7,31,992,1015839,1082401,2164802,8682760,17318416,32641156],[]),([7,31,992,1015839,1082401,2194498,8659208,17318416,32641156],[]),([7,31,992,1082401,2065441,2164802,8682760,17318416,32641156],[]),([7,31,992,1082401,2065441,2194498,8659208,17318416,32641156],[]),([7,31,992,1082401,2164802,2194498,4329604,9412872,33047056],[]),([7,31,992,1082401,2164802,3115074,8682760,17318416,32641156],[]),([7,31,992,1082401,2164802,4329604,8682760,9412872,33047056],[]),([7,31,992,1082401,2164802,4329604,9404416,17333776,32505856],[]),([7,31,992,1082401,2164802,4329604,9412872,17333776,33047056],[]),([7,31,992,1082401,2164802,4357252,17809936,32776456],[]),([7,31,992,1082401,2164802,4853892,8659208,17333776,32505856],[]),([7,31,992,1082401,2164802,4853892,8682760,17318416,32505856],[]),([7,31,992,1082401,2164802,5214340,8388608,17333776,32505856],[]),([7,31,992,1082401,2164802,5214340,8420352,17318416,32505856],[]),([7,31,992,1082401,2164802,5214340,8659208,17333776,32505856],[])]
def t32 : BT := .nd (blockTree b34) [7,31,992,1015808,1082401,2194498,10845514,17318416,32641156] (blockTree b35)
def t33 : BT := .nd t31 [7,31,992,31775,2065441,2164802,4329604,8659208,33047056] t32
def b36 : List Row := [([7,31,992,1082401,2164802,5214340,8659208,17333776,33047056],[]),([7,31,992,1082401,2164802,5214340,8659231,17333776,32505856],[]),([7,31,992,1082401,2164802,5214340,8659944,17333776,32505856],[]),([7,31,992,1082401,2164802,5214340,8682760,17318416,32641156],[]),([7,31,992,1082401,2164802,5214340,8682760,17333776,32505856],[]),([7,31,992,1082401,2164802,5214340,9412872,17333776,32505856],[]),([7,31,992,1082401,2164802,5214340,9741609,17333776,32505856],[]),([7,31,992,1082401,2164802,5214340,10824010,17333776,32505856],[]),([7,31,992,1082401,2164802,6263973,8659208,17333776,32505856],[]),([7,31,992,1082401,2164802,8682760,9412872,17318416,32641156],[]),([7,31,992,1082401,2164831,5214340,8659208,17333776,32505856],[]),([7,31,992,1082401,2194498,3115074,4329604,8659208,33047056],[]),([7,31,992,1082401,2194498,3115074,8659208,17318416,32641156],[]),([7,31,992,1082401,2194498,4329604,9183496,17318416,32505856],[]),([7,31,992,1082401,2194498,4329604,9404416,17318416,32505856],[]),([7,31,992,1082401,2194498,4329604,9412872,17318416,32505856],[]),([7,31,992,1082401,2194498,4329604,9412872,32505856,33047056],[]),([7,31,992,1082401,2194498,4329604,9412895,17318416,32505856],[]),([7,31,992,1082401,2194498,4329604,10462505,17318416,32505856],[]),([7,31,992,1082401,2194498,4329604,11512138,17318416,32505856],[]),([7,31,992,1082401,2194498,4330468,9412872,17318416,32505856],[]),([7,31,992,1082401,2194498,4853892,8659208,17318416,32505856],[])]
def b37 : List Row := [([7,31,992,1082401,2194498,5214340,8659208,17333776,32505856],[]),([7,31,992,1082401,2194498,5214340,8682760,17318416,32505856],[]),([7,31,992,1082401,2194498,5412005,9412872,17318416,32505856],[]),([7,31,992,1082401,2194498,8659208,9412872,17318416,32641156],[]),([7,31,992,1082401,2194498,9412872,17318416,32505856,32641156],[]),([7,31,992,1082401,2194527,4329604,9412872,17318416,32505856],[]),([7,31,992,1082401,2689090,4329604,8682760,17318416,32505856],[]),([7,31,992,1082401,3115074,4329604,8420352,17318416,32505856],[]),([7,31,992,1082401,3115074,4329604,8659208,8682760,33047056],[]),([7,31,992,1082401,3115074,4329604,8659208,17333776,33047056],[]),([7,31,992,1082401,3115074,4329604,8682760,17318416,32505856],[]),([7,31,992,1082401,3115074,4329604,8682760,17318896,32505856],[]),([7,31,992,1082401,3115074,4329604,8682760,32505856,33047056],[]),([7,31,992,1082401,3115074,4329604,8682783,17318416,32505856],[]),([7,31,992,1082401,3115074,4329604,9412872,17333776,32505856],[]),([7,31,992,1082401,3115074,4329604,10845514,17318416,32505856],[]),([7,31,992,1082401,3115074,5214340,8659208,17333776,32505856],[]),([7,31,992,1082401,3115074,5412005,8682760,17318416,32505856],[]),([7,31,992,1082401,3115074,8682760,17318416,32505856,32641156],[]),([7,31,992,1082401,3115103,4329604,8682760,17318416,32505856],[]),([7,31,992,1082401,4357252,8659208,17809936,32573506],[(1024,205196)]),([7,31,992,1082401,5214340,17333776,32573506],[(1024,83618),(1024,69297)])]
def t34 : BT := .nd (blockTree b36) [7,31,992,1082401,2194498,5214340,8659208,17318416,32641156] (blockTree b37)
def b38 : List Row := [([7,31,992,1083361,2194498,4329604,9412872,17318416,32505856],[]),([7,31,992,1606689,2164802,4329604,8659208,17333776,32505856],[]),([7,31,992,1606689,2164802,4329604,8682760,17318416,32505856],[]),([7,31,992,1606689,2194498,4329604,8659208,17318416,32505856],[]),([7,31,992,2065441,2164802,4329604,8388608,17333776,32505856],[]),([7,31,992,2065441,2164802,4329604,8420352,17318416,32505856],[]),([7,31,992,2065441,2164802,4329604,8659208,17333776,32505856],[]),([7,31,992,2065441,2164802,4329604,8659208,17333776,33047056],[]),([7,31,992,2065441,2164802,4329604,8659231,17333776,32505856],[]),([7,31,992,2065441,2164802,4329604,8659944,17333776,32505856],[]),([7,31,992,2065441,2164802,4329604,8682760,17333776,32505856],[]),([7,31,992,2065441,2164802,4329604,9412872,17333776,32505856],[]),([7,31,992,2065441,2164802,4329604,9741609,17333776,32505856],[]),([7,31,992,2065441,2164802,4329604,10462505,17333776,32505856],[]),([7,31,992,2065441,2164802,4329604,10824010,17333776,32505856],[]),([7,31,992,2065441,2164802,5214340,8659208,17333776,32505856],[]),([7,31,992,2065441,2164802,5412005,8659208,17333776,32505856],[]),([7,31,992,2065441,2164802,5412005,8682760,17318416,32505856],[]),([7,31,992,2065441,2164802,6263973,8659208,17333776,32505856],[]),([7,31,992,2065441,2164831,4329604,8659208,17333776,32505856],[]),([7,31,992,2065441,2194498,4329604,8659208,17333776,32505856],[]),([7,31,992,2065441,2194498,4329604,8682760,17318416,32505856],[])]
def b39 : List Row := [([7,31,992,2065441,2194498,5412005,8659208,17318416,32505856],[]),([7,31,992,2065441,3115074,4329604,8659208,17333776,32505856],[]),([7,31,31744,524288,1082401,2164802,4330468,8659208,33047056],[]),([7,31,31744,524288,1082401,2164802,8659208,17318896,32641156],[]),([7,31,31744,524304,1082401,2164802,4329604,8659944,32505856],[]),([7,31,31744,524304,1082401,2164802,4330468,8659208,32505856],[]),([7,31,31744,524304,1083361,2164802,4329604,8659208,32505856],[]),([7,31,31744,980925,1082401,5214340,17318416],[(1024,5314),(1024,68817)]),([7,31,31744,1015808,1082401,2097216,4329604,8659208,33047056],[]),([7,31,31744,1015808,1082401,2097216,8659208,17318416,32641156],[]),([7,31,31744,1015808,1082401,2164802,4329604,8659208,33047120],[]),([7,31,31744,1015808,1082401,2164802,4329604,8659272,33047056],[]),([7,31,31744,1015808,1082401,2164802,4329668,8659208,33047056],[]),([7,31,31744,1015808,1082401,2164802,4330468,8388608,33047056],[]),([7,31,31744,1015808,1082401,2164802,4330468,8659208,33047056],[]),([7,31,31744,1015808,1082401,2164802,4330468,8659231,33047056],[]),([7,31,31744,1015808,1082401,2164802,4330468,9412872,33047056],[]),([7,31,31744,1015808,1082401,2164802,4330468,9741609,33047056],[]),([7,31,31744,1015808,1082401,2164802,4330468,10824010,33047056],[]),([7,31,31744,1015808,1082401,2164802,5412837,8659208,33047056],[]),([7,31,31744,1015808,1082401,2164802,8388608,17318896,32641156],[]),([7,31,31744,1015808,1082401,2164802,8659208,17318416,32641220],[])]
def t35 : BT := .nd (blockTree b38) [7,31,992,2065441,2194498,4329604,9741609,17318416,32505856] (blockTree b39)
def t36 : BT := .nd t34 [7,31,992,1082401,5214340,17333776,32776456] t35
def t37 : BT := .nd t33 [7,31,992,1082401,2164802,5214340,8659208,17333776,32641156] t36
def b40 : List Row := [([7,31,31744,1015808,1082401,2164802,8659208,17318896,32641156],[]),([7,31,31744,1015808,1082401,2164802,8659208,32641156,33047536],[]),([7,31,31744,1015808,1082401,2164802,8659208,32642020,33047056],[]),([7,31,31744,1015808,1082401,2164802,8659231,17318896,32641156],[]),([7,31,31744,1015808,1082401,2164802,8659272,17318416,32641156],[]),([7,31,31744,1015808,1082401,2164802,8659944,32641156,33047056],[]),([7,31,31744,1015808,1082401,2164802,8682760,17318896,32641156],[]),([7,31,31744,1015808,1082401,2164802,9741609,17318896,32641156],[]),([7,31,31744,1015808,1082401,2164802,10824010,17318896,32641156],[]),([7,31,31744,1015808,1082401,2164831,4330468,8659208,33047056],[]),([7,31,31744,1015808,1082401,2164831,8659208,17318896,32641156],[]),([7,31,31744,1015808,1082401,4329604,10553410,17318896,32505856],[]),([7,31,31744,1015808,1082401,4329604,10824010,17318416,32505920],[]),([7,31,31744,1015808,1082401,4329604,10824010,17318480,32505856],[]),([7,31,31744,1015808,1082401,4329668,10824010,17318416,32505856],[]),([7,31,31744,1015808,1082401,4330468,10553410,17318416,32505856],[]),([7,31,31744,1015808,1082465,2164802,4329604,8659208,33047056],[]),([7,31,31744,1015808,1082465,2164802,8659208,17318416,32641156],[]),([7,31,31744,1015808,1082465,4329604,10824010,17318416,32505856],[]),([7,31,31744,1015808,1083361,2164802,4329604,9741609,33047056],[]),([7,31,31744,1015808,1083361,2164802,5412005,8659208,33047056],[]),([7,31,31744,1015808,1083361,2164802,8659208,32641156,33047056],[]),([7,31,31744,1015808,1083361,2164802,9741609,17318416,32641156],[])]
def b41 : List Row := [([7,31,31744,1015808,2065441,2164802,4330468,8659208,33047056],[]),([7,31,31744,1015808,2164802,4329604,9471009,17318896,32505856],[]),([7,31,31744,1015808,2164802,4329604,9471969,17318416,32505856],[]),([7,31,31744,1015808,2164802,4330468,9471009,17318416,32505856],[]),([7,31,31744,1015808,2164802,5412005,9741609,17318896,32505856],[]),([7,31,31744,1015808,2164802,5412005,9742313,17318416,32505856],[]),([7,31,31744,1015808,2164802,5412837,9741609,17318416,32505856],[]),([7,31,31744,1015808,2164802,5412837,9742313,17318416,32505856],[]),([7,31,31744,1015808,5412005,21648020,32573506],[(1024,3698),(1024,5314)]),([7,31,31744,1015839,1082401,2164802,4330468,8659208,33047056],[]),([7,31,31744,1015839,1082401,2164802,8659208,17318896,32641156],[]),([7,31,31744,1082401,1083361,2164802,4329604,9412872,33047056],[]),([7,31,31744,1082401,2065441,2164802,4330468,8659208,33047056],[]),([7,31,31744,1082401,2097216,4329604,9412872,17318416,32505856],[]),([7,31,31744,1082401,2097216,5214340,8659208,17318416,32505856],[]),([7,31,31744,1082401,2164802,3115074,4330468,8659208,33047056],[]),([7,31,31744,1082401,2164802,3115074,8659208,17318896,32641156],[]),([7,31,31744,1082401,2164802,4329604,4330468,9412872,33047056],[]),([7,31,31744,1082401,2164802,4329604,8659944,9412872,33047056],[]),([7,31,31744,1082401,2164802,4329604,9404416,17318896,32505856],[]),([7,31,31744,1082401,2164802,4329604,9412872,17318416,32505920],[]),([7,31,31744,1082401,2164802,4329604,9412872,17318480,32505856],[])]
def t38 : BT := .nd (blockTree b40) [7,31,31744,1015808,1083361,4329604,10553410,17318416,32505856] (blockTree b41)
def b42 : List Row := [([7,31,31744,1082401,2164802,4329604,9412872,32506848,33047056],[]),([7,31,31744,1082401,2164802,4329604,9412872,33047056,33047536],[]),([7,31,31744,1082401,2164802,4329668,9412872,17318416,32505856],[]),([7,31,31744,1082401,2164802,4330468,8659208,9412872,33047056],[]),([7,31,31744,1082401,2164802,4330468,9183496,17318416,32505856],[]),([7,31,31744,1082401,2164802,4330468,9404416,17318416,32505856],[]),([7,31,31744,1082401,2164802,4330468,9412872,17318416,32505856],[]),([7,31,31744,1082401,2164802,4330468,9412872,17318416,33047056],[]),([7,31,31744,1082401,2164802,4330468,9412872,32505856,33047056],[]),([7,31,31744,1082401,2164802,4330468,9412872,33047056],[]),([7,31,31744,1082401,2164802,4330468,9412895,17318416,32505856],[]),([7,31,31744,1082401,2164802,4330468,10462505,17318416,32505856],[]),([7,31,31744,1082401,2164802,4330468,11512138,17318416,32505856],[]),([7,31,31744,1082401,2164802,4853892,8659944,17318416,32505856],[]),([7,31,31744,1082401,2164802,5214340,8389600,17318416,32505856],[]),([7,31,31744,1082401,2164802,5214340,8659208,17318416,32505920],[]),([7,31,31744,1082401,2164802,5214340,8659208,17318480,32505856],[]),([7,31,31744,1082401,2164802,5214340,8659208,17318896,33047056],[]),([7,31,31744,1082401,2164802,5214340,8659272,17318416,32505856],[]),([7,31,31744,1082401,2164802,5214340,8659944,17318416,32505856],[]),([7,31,31744,1082401,2164802,5214340,8659944,17333776,32505856],[]),([7,31,31744,1082401,2164802,5214340,9412872,17318896,32505856],[])]
def b43 : List Row := [([7,31,31744,1082401,2164802,5412837,9412872,17318416,32505856],[]),([7,31,31744,1082401,2164802,6263973,8659944,17318416,32505856],[]),([7,31,31744,1082401,2164802,8659944,9412872,17318416,32641156],[]),([7,31,31744,1082401,2164802,9412872,17318416,32505856,32642020],[]),([7,31,31744,1082401,2164802,9412872,17318416,32506848,32641156],[]),([7,31,31744,1082401,2164831,4330468,9412872,17318416,32505856],[]),([7,31,31744,1082401,2194498,4330468,9412872,17318416,32505856],[]),([7,31,31744,1082401,2689090,4329604,8659208,17318896,32505856],[]),([7,31,31744,1082401,2689090,4329604,8659944,17318416,32505856],[]),([7,31,31744,1082401,2689090,4330468,8659208,17318416,32505856],[]),([7,31,31744,1082401,3115074,4329604,8388608,17318896,32505856],[]),([7,31,31744,1082401,3115074,4329604,8389600,17318416,32505856],[]),([7,31,31744,1082401,3115074,4329604,8659208,17318416,32505920],[]),([7,31,31744,1082401,3115074,4329604,8659208,17318480,32505856],[]),([7,31,31744,1082401,3115074,4329604,8659208,17318896,32505856],[]),([7,31,31744,1082401,3115074,4329604,8659208,17318896,33047056],[]),([7,31,31744,1082401,3115074,4329604,8659208,32505856,33047536],[]),([7,31,31744,1082401,3115074,4329604,8659208,32506848,33047056],[]),([7,31,31744,1082401,3115074,4329604,8659208,33047056,33047536],[]),([7,31,31744,1082401,3115074,4329604,8659231,17318896,32505856],[]),([7,31,31744,1082401,3115074,4329604,8659944,17318896,32505856],[]),([7,31,31744,1082401,3115074,4329604,8682760,17318896,32505856],[])]
def t39 : BT := .nd (blockTree b42) [7,31,31744,1082401,2164802,5214340,9742313,17318416,32505856] (blockTree b43)
def t40 : BT := .nd t38 [7,31,31744,1082401,2164802,4329604,9412872,17318896,33047056] t39
def b44 : List Row := [([7,31,31744,1082401,3115074,4329604,9741609,17318896,32505856],[]),([7,31,31744,1082401,3115074,4329604,10824010,17318896,32505856],[]),([7,31,31744,1082401,3115074,4329604,11512138,17318896,32505856],[]),([7,31,31744,1082401,3115074,4330468,8659208,17318896,32505856],[]),([7,31,31744,1082401,3115074,4330468,8659944,17318416,32505856],[]),([7,31,31744,1082401,3115074,4330468,10824010,17318416,32505856],[]),([7,31,31744,1082401,3115074,5214340,8659208,17318896,32505856],[]),([7,31,31744,1082401,3115074,5412005,8659208,17318896,32505856],[]),([7,31,31744,1082401,3115074,8659208,17318416,32506848,32641156],[]),([7,31,31744,1082401,3115074,8659208,17318896,32505856,32641156],[]),([7,31,31744,1082401,3115103,4329604,8659208,17318896,32505856],[]),([7,31,31744,1082401,5214340,16236015,32573506],[(1024,221316),(1024,5314)]),([7,31,31744,1082401,5214340,17318416,32505920],[(1024,66775),(1024,132313)]),([7,31,31744,1082401,5214340,17318416,32573506],[(1024,5314),(1024,68817)]),([7,31,31744,1082401,5214340,17333776,32573506],[(1024,5314),(1024,68817),(1025,416505)]),([7,31,31744,1082401,5214340,18400817,32573506],[(1024,134361),(1024,5314)]),([7,31,31744,1082401,6263973,17318416,32573506],[(1024,68817),(1024,5314)]),([7,31,31744,1082401,17318416,28340091,32573506],[(1024,213060),(1024,5314)]),([7,31,31744,1082465,2164802,4329604,9412872,17318416,32505856],[]),([7,31,31744,1082465,2164802,5214340,8659208,17318416,32505856],[]),([7,31,31744,1083361,2065441,2164802,4329604,8659208,33047056],[]),([7,31,31744,1083361,2065441,2164802,8659208,17318416,32641156],[])]
def b45 : List Row := [([7,31,31744,1083361,2164802,4329604,9404416,17318416,32505856],[]),([7,31,31744,1083361,2164802,4329604,9412872,17318416,32505856],[]),([7,31,31744,1083361,2164802,4329604,9412872,32505856,33047056],[]),([7,31,31744,1083361,2164802,4329604,9412895,17318416,32505856],[]),([7,31,31744,1083361,2164802,4329604,10462505,17318416,32505856],[]),([7,31,31744,1083361,2164802,4329604,11512138,17318416,32505856],[]),([7,31,31744,1083361,2164802,4330468,9412872,17318416,32505856],[]),([7,31,31744,1083361,2164802,4853892,8659208,17318416,32505856],[]),([7,31,31744,1083361,2164802,5214340,8388608,17318416,32505856],[]),([7,31,31744,1083361,2164802,5214340,8659208,17318416,32505856],[]),([7,31,31744,1083361,2164802,5214340,8659208,17333776,32505856],[]),([7,31,31744,1083361,2164802,5214340,8659231,17318416,32505856],[]),([7,31,31744,1083361,2164802,5214340,8659944,17318416,32505856],[]),([7,31,31744,1083361,2164802,5214340,8682760,17318416,32505856],[]),([7,31,31744,1083361,2164802,5214340,9412872,17318416,32505856],[]),([7,31,31744,1083361,2164802,5214340,9741609,17318416,32505856],[]),([7,31,31744,1083361,2164802,5214340,9742313,17318416,32505856],[]),([7,31,31744,1083361,2164802,5214340,10824010,17318416,32505856],[]),([7,31,31744,1083361,2164802,5412005,9412872,17318416,32505856],[]),([7,31,31744,1083361,2164802,5412837,9412872,17318416,32505856],[]),([7,31,31744,1083361,2164802,6263973,8659208,17318416,32505856],[]),([7,31,31744,1083361,2164802,9412872,17318416,32505856,32641156],[])]
def t41 : BT := .nd (blockTree b44) [7,31,31744,1083361,2164802,4329604,9183496,17318416,32505856] (blockTree b45)
def b46 : List Row := [([7,31,31744,1083361,2164831,5214340,8659208,17318416,32505856],[]),([7,31,31744,1083361,2194498,4329604,9412872,17318416,32505856],[]),([7,31,31744,1083361,2194498,5214340,8659208,17318416,32505856],[]),([7,31,31744,1083361,2689090,4329604,8659208,17318416,32505856],[]),([7,31,31744,1083361,3115074,4329604,8659208,17318896,32505856],[]),([7,31,31744,1083361,3115074,4329604,8659944,17318416,32505856],[]),([7,31,31744,1083361,3115074,4329604,10824010,17318416,32505856],[]),([7,31,31744,1083361,3115074,4330468,8659208,17318416,32505856],[]),([7,31,31744,1083361,5214340,17318416,32573506],[(1024,5794),(1024,69297)]),([7,31,31744,1606689,2164802,4329604,8659944,17318416,32505856],[]),([7,31,31744,1606689,2164802,4330468,8659208,17318416,32505856],[]),([7,31,31744,2065441,2097216,4329604,8659208,17318416,32505856],[]),([7,31,31744,2065441,2164802,4329604,4330468,8659208,33047056],[]),([7,31,31744,2065441,2164802,4329604,8389600,17318416,32505856],[]),([7,31,31744,2065441,2164802,4329604,8659208,8659944,33047056],[]),([7,31,31744,2065441,2164802,4329604,8659208,17318416,32505920],[]),([7,31,31744,2065441,2164802,4329604,8659208,17318480,32505856],[]),([7,31,31744,2065441,2164802,4329604,8659208,17318896,33047056],[]),([7,31,31744,2065441,2164802,4329604,8659208,32506848,33047056],[]),([7,31,31744,2065441,2164802,4329604,8659208,33047056,33047536],[]),([7,31,31744,2065441,2164802,4329604,8659272,17318416,32505856],[]),([7,31,31744,2065441,2164802,4329604,8659944,17318416,32505856],[])]
def b47 : List Row := [([7,31,31744,2065441,2164802,4329604,8659944,32505856,33047056],[]),([7,31,31744,2065441,2164802,4329604,9412872,17318896,32505856],[]),([7,31,31744,2065441,2164802,4329604,9742313,17318416,32505856],[]),([7,31,31744,2065441,2164802,4329668,8659208,17318416,32505856],[]),([7,31,31744,2065441,2164802,4330468,8388608,17318416,32505856],[]),([7,31,31744,2065441,2164802,4330468,8659208,17318416,32505856],[]),([7,31,31744,2065441,2164802,4330468,8659208,17318416,33047056],[]),([7,31,31744,2065441,2164802,4330468,8659208,17333776,32505856],[]),([7,31,31744,2065441,2164802,4330468,8659208,32505856,33047056],[]),([7,31,31744,2065441,2164802,4330468,8659208,33047056],[]),([7,31,31744,2065441,2164802,4330468,8659231,17318416,32505856],[]),([7,31,31744,2065441,2164802,4330468,8659944,17318416,32505856],[]),([7,31,31744,2065441,2164802,4330468,8682760,17318416,32505856],[]),([7,31,31744,2065441,2164802,4330468,9412872,17318416,32505856],[]),([7,31,31744,2065441,2164802,4330468,9741609,17318416,32505856],[]),([7,31,31744,2065441,2164802,4330468,10462505,17318416,32505856],[]),([7,31,31744,2065441,2164802,4330468,10824010,17318416,32505856],[]),([7,31,31744,2065441,2164802,5214340,8659208,17318896,32505856],[]),([7,31,31744,2065441,2164802,5214340,8659944,17318416,32505856],[]),([7,31,31744,2065441,2164802,5412005,8659944,17318416,32505856],[]),([7,31,31744,2065441,2164802,5412837,8659208,17318416,32505856],[]),([7,31,31744,2065441,2164802,6263973,8659944,17318416,32505856],[])]
def t42 : BT := .nd (blockTree b46) [7,31,31744,2065441,2164802,4329604,8659944,17333776,32505856] (blockTree b47)
def t43 : BT := .nd t41 [7,31,31744,1083361,2164831,4329604,9412872,17318416,32505856] t42
def t44 : BT := .nd t40 [7,31,31744,1082401,3115074,4329604,9412872,17318896,32505856] t43
def t45 : BT := .nd t37 [7,31,31744,1015808,1082401,2164802,8659208,17318480,32641156] t44
def b48 : List Row := [([7,31,31744,2065441,2164802,8659208,17318416,32506848,32641156],[]),([7,31,31744,2065441,2164802,8659944,17318416,32505856,32641156],[]),([7,31,31744,2065441,2164802,10824010,33047056],[(1024,762948),(1024,5314),(1025,132857)]),([7,31,31744,2065441,2164802,21648020,33047056],[(1024,69354),(1024,3281)]),([7,31,31744,2065441,2164831,4330468,8659208,17318416,32505856],[]),([7,31,31744,2065441,2194498,4330468,8659208,17318416,32505856],[]),([7,31,31744,2065441,3115074,4329604,8659208,17318896,32505856],[]),([7,31,31744,2065441,4329604,17318416,32505920],[(1024,66775),(1024,132313)]),([7,31,31744,2065441,5214340,17318416,32573506],[(1024,5314),(1024,68823)]),([7,31,31744,2164802,5215204,9412872,17318416],[(1024,631812),(1024,71330)]),([7,31,31744,3115074,4330468,9412872,17318416],[(1024,201730),(1024,71330)]),([7,31,31744,3115074,5214340,8659208,17318896],[(1024,201730),(1024,88738)]),([7,31,31744,4329604,17318416,32540641,32573506],[(1024,3690),(1024,68823),(1025,82679),(1025,410359)]),([7,31,31744,5214340,5412005,17318416,32573506],[(1024,5314),(1024,134361)]),([7,31,31744,5214340,6263973,17318416,32573506],[(1024,5314),(1024,134361)]),([7,31,31744,5214340,8659944,17318416,32573506],[(1024,201730),(1024,81538)]),([7,31,31744,5214340,10824010,17318416,32573506],[(1024,5314),(1024,333004)]),([7,31,31744,5214340,17318416,18400817,32573506],[(1024,5314),(1024,68817)]),([7,31,31744,5214340,17318416,32472030,32573506],[(1024,68817),(1024,5314)]),([7,31,31744,5214340,17318416,32539681,32573506],[(1024,5314),(1024,68817),(1025,333561)]),([7,31,31744,5214340,17318416,32573506,32844106],[(1024,5314),(1024,333004)]),([7,31,31775,1015808,1082401,2164802,4330468,8659208,33047056],[]),([7,31,31775,1015808,1082401,2164802,8659208,17318896,32641156],[])]
def b49 : List Row := [([7,31,31775,1082401,2164802,5214340,8659944,17318416,32505856],[]),([7,31,31775,1082401,3115074,4329604,8659208,17318896,32505856],[]),([7,31,31775,1082401,5214340,17318416,32573506],[(1024,400588),(1024,68817),(1025,77559)]),([7,31,31775,1083361,2164802,4329604,9412872,17318416,32505856],[]),([7,31,31775,1083361,2164802,5214340,8659208,17318416,32505856],[]),([7,31,31775,2065441,2164802,4329604,8659944,17318416,32505856],[]),([7,31,31775,2065441,2164802,4330468,8659208,17318416,32505856],[]),([7,31,524288,1082401,2164802,4329604,8659944,17333776,32505856],[]),([7,31,524288,1082401,2164802,4329604,8682760,17318896,32505856],[]),([7,31,524288,1082401,2194498,4330468,8659208,17318416,32505856],[]),([7,31,524288,1083361,2194498,4329604,8659208,17318416,32505856],[]),([7,31,980925,1015808,1082401,4329604,17333776],[(1024,134348),(1024,5314)]),([7,31,1015808,1082401,1083361,2164802,8682760,17318416,32641156],[]),([7,31,1015808,1082401,1083361,2194498,8659208,17318416,32641156],[]),([7,31,1015808,1082401,2097216,4329604,8659208,17333776,32505856],[]),([7,31,1015808,1082401,2097216,4329604,8682760,17318416,32505856],[]),([7,31,1015808,1082401,2164802,2194498,4330468,8659208,33047056],[]),([7,31,1015808,1082401,2164802,2194498,8659208,17318896,32641156],[]),([7,31,1015808,1082401,2164802,4329604,8389600,17333776,32505856],[]),([7,31,1015808,1082401,2164802,4329604,8420352,17318896,32505856],[]),([7,31,1015808,1082401,2164802,4329604,8659208,17333776,32505920],[]),([7,31,1015808,1082401,2164802,4329604,8659272,17333776,32505856],[])]
def t46 : BT := .nd (blockTree b48) [7,31,31775,1082401,2164802,4330468,9412872,17318416,32505856] (blockTree b49)
def b50 : List Row := [([7,31,1015808,1082401,2164802,4329604,8659944,17333776,32505856],[]),([7,31,1015808,1082401,2164802,4329604,8682760,17318416,32505920],[]),([7,31,1015808,1082401,2164802,4329604,8682760,17318480,32505856],[]),([7,31,1015808,1082401,2164802,4329604,8682760,17318896,32505856],[]),([7,31,1015808,1082401,2164802,4329604,8682760,17318896,32641156],[]),([7,31,1015808,1082401,2164802,4329604,8682760,32505856,33047536],[]),([7,31,1015808,1082401,2164802,4329604,8682760,32506848,33047056],[]),([7,31,1015808,1082401,2164802,4329604,8682783,17318896,32505856],[]),([7,31,1015808,1082401,2164802,4329604,9742313,17333776,32505856],[]),([7,31,1015808,1082401,2164802,4329604,10845514,17318896,32505856],[]),([7,31,1015808,1082401,2164802,4329668,8659208,17333776,32505856],[]),([7,31,1015808,1082401,2164802,4329668,8682760,17318416,32505856],[]),([7,31,1015808,1082401,2164802,4330468,8420352,17318416,32505856],[]),([7,31,1015808,1082401,2164802,4330468,8659208,17333776,32641156],[]),([7,31,1015808,1082401,2164802,4330468,8682760,17318416,32641156],[]),([7,31,1015808,1082401,2164802,4330468,8682760,17333776,32505856],[]),([7,31,1015808,1082401,2164802,5214340,8659944,17333776,32505856],[]),([7,31,1015808,1082401,2164802,5412005,8659944,17333776,32505856],[]),([7,31,1015808,1082401,2164802,5412005,8682760,17318896,32505856],[]),([7,31,1015808,1082401,2164802,8659208,8682760,17318896,32641156],[]),([7,31,1015808,1082401,2164802,8659944,8682760,17318416,32641156],[]),([7,31,1015808,1082401,2164802,8682760,17318416,17318896,32641156],[])]
def b51 : List Row := [([7,31,1015808,1082401,2164802,8682760,17318416,32641156,32642020],[]),([7,31,1015808,1082401,2164802,8682760,17318896,32505856,32641156],[]),([7,31,1015808,1082401,2164802,8682760,17318896,32641156],[]),([7,31,1015808,1082401,2164831,4329604,8682760,17318896,32505856],[]),([7,31,1015808,1082401,2194498,4329604,8389600,17318416,32505856],[]),([7,31,1015808,1082401,2194498,4329604,8659208,17318416,32505920],[]),([7,31,1015808,1082401,2194498,4329604,8659208,32506848,33047056],[]),([7,31,1015808,1082401,2194498,4329604,8659944,17318896,32505856],[]),([7,31,1015808,1082401,2194498,4329604,10824010,17318896,32505856],[]),([7,31,1015808,1082401,2194498,4329668,8659208,17318416,32505856],[]),([7,31,1015808,1082401,2194498,4330468,8388608,17318416,32505856],[]),([7,31,1015808,1082401,2194498,4330468,8659208,17318416,32505856],[]),([7,31,1015808,1082401,2194498,4330468,8659208,17318416,32641156],[]),([7,31,1015808,1082401,2194498,4330468,8659208,17318896,32505856],[]),([7,31,1015808,1082401,2194498,4330468,8659208,17333776,32505856],[]),([7,31,1015808,1082401,2194498,4330468,8659208,32505856,33047056],[]),([7,31,1015808,1082401,2194498,4330468,8659231,17318416,32505856],[]),([7,31,1015808,1082401,2194498,4330468,8659944,17318416,32505856],[]),([7,31,1015808,1082401,2194498,4330468,8682760,17318416,32505856],[]),([7,31,1015808,1082401,2194498,4330468,9412872,17318416,32505856],[]),([7,31,1015808,1082401,2194498,4330468,9741609,17318416,32505856],[]),([7,31,1015808,1082401,2194498,4330468,10824010,17318416,32505856],[])]
def t47 : BT := .nd (blockTree b50) [7,31,1015808,1082401,2164802,8682760,17318416,32506848,32641156] (blockTree b51)
def t48 : BT := .nd t46 [7,31,1015808,1082401,2164802,4329604,8659944,8682760,33047056] t47
def b52 : List Row := [([7,31,1015808,1082401,2194498,5412837,8659208,17318416,32505856],[]),([7,31,1015808,1082401,2194498,8659208,17318416,32505856,32642020],[]),([7,31,1015808,1082401,2194498,8659208,17318416,32506848,32641156],[]),([7,31,1015808,1082401,2194498,8659208,17318416,32641156,32642020],[]),([7,31,1015808,1082401,2194527,4330468,8659208,17318416,32505856],[]),([7,31,1015808,1082401,3115074,4329604,8682760,17318896,32505856],[]),([7,31,1015808,1082401,4329604,16220655,32573506],[(1024,208004),(1024,5314)]),([7,31,1015808,1082401,4329604,17333776,32505920],[(1024,132313),(1024,66775)]),([7,31,1015808,1082401,4329604,17333776,32573506],[(1024,134348),(1024,5314)]),([7,31,1015808,1082401,5214340,17333776,32573506],[(1024,5314),(1024,68823),(1025,645881)]),([7,31,1015808,1082401,5412005,17333776,32573506],[(1024,68823),(1024,5314),(1025,672503)]),([7,31,1015808,1082401,17333776,29224827,32573506],[(1024,134348),(1024,5314)]),([7,31,1015808,1082465,2164802,4329604,8659208,17333776,32505856],[]),([7,31,1015808,1082465,2164802,4329604,8682760,17318416,32505856],[]),([7,31,1015808,1082465,2194498,4329604,8659208,17318416,32505856],[]),([7,31,1015808,1083361,2164802,4329604,8420352,17318416,32505856],[]),([7,31,1015808,1083361,2164802,4329604,8682760,17333776,32505856],[]),([7,31,1015808,1083361,2164802,4329604,9741609,17333776,32505856],[]),([7,31,1015808,1083361,2164802,5412005,8659208,17333776,32505856],[]),([7,31,1015808,1083361,2164802,5412005,8682760,17318416,32505856],[]),([7,31,1015808,1083361,2194498,4329604,8388608,17318416,32505856],[]),([7,31,1015808,1083361,2194498,4329604,8659208,17318416,32505856],[])]
def b53 : List Row := [([7,31,1015808,1083361,2194498,4329604,8659208,17333776,32505856],[]),([7,31,1015808,1083361,2194498,4329604,8659208,32505856,33047056],[]),([7,31,1015808,1083361,2194498,4329604,8659231,17318416,32505856],[]),([7,31,1015808,1083361,2194498,4329604,8659944,17318416,32505856],[]),([7,31,1015808,1083361,2194498,4329604,8682760,17318416,32505856],[]),([7,31,1015808,1083361,2194498,4329604,9412872,17318416,32505856],[]),([7,31,1015808,1083361,2194498,4329604,9741609,17318416,32505856],[]),([7,31,1015808,1083361,2194498,4329604,9742313,17318416,32505856],[]),([7,31,1015808,1083361,2194498,4329604,10824010,17318416,32505856],[]),([7,31,1015808,1083361,2194498,4329604,10845514,17318416,32505856],[]),([7,31,1015808,1083361,2194498,4330468,8659208,17318416,32505856],[]),([7,31,1015808,1083361,2194498,5412005,8659208,17318416,32505856],[]),([7,31,1015808,1083361,2194498,5412837,8659208,17318416,32505856],[]),([7,31,1015808,1083361,2194498,8659208,17318416,32505856,32641156],[]),([7,31,1015808,1083361,2194527,4329604,8659208,17318416,32505856],[]),([7,31,1015808,2065441,2164802,4329604,8659944,17333776,32505856],[]),([7,31,1015808,2065441,4329604,17333776,32573506],[(1024,5314),(1024,68823)]),([7,31,1015808,2164802,4357252,17318896,32776456],[(1024,638280),(1024,136836)]),([7,31,1015808,2194498,4330468,17318416,32539681],[(1024,69254),(1024,134809)]),([7,31,1015808,4329604,5412005,17333776,32573506],[(1024,5314),(1024,134348)]),([7,31,1015808,4329604,17333776,32472030,32573506],[(1024,134348),(1024,5314)]),([7,31,1015808,4357252,8659944,17318416,32573506],[(1024,201730),(1024,638287)])]
def t49 : BT := .nd (blockTree b52) [7,31,1015808,1083361,2194498,4329604,8659208,17318896,32505856] (blockTree b53)
def b54 : List Row := [([7,31,1015839,1082401,2164802,4329604,8682760,17318896,32505856],[]),([7,31,1015839,1082401,2194498,4330468,8659208,17318416,32505856],[]),([7,31,1015839,1082401,4329604,17333776,32573506],[(1024,632017),(1024,68823),(1025,82679)]),([7,31,1015839,1083361,2194498,4329604,8659208,17318416,32505856],[]),([7,31,1048575,1082401,2164802,5214340,17333776],[(1024,5314),(1024,68817)]),([7,31,1048575,2065441,2164802,4329604,17333776],[(1024,5314),(1024,3281)]),([7,31,1082401,1083361,2164802,5214340,8659208,17333776,32505856],[]),([7,31,1082401,1083361,2194498,4329604,9412872,17318416,32505856],[]),([7,31,1082401,2065441,2164802,4329604,8659944,17333776,32505856],[]),([7,31,1082401,2065441,2194498,4330468,8659208,17318416,32505856],[]),([7,31,1082401,2065441,4329604,17333776,32573506],[(1024,632017),(1024,5314),(1025,672503)]),([7,31,1082401,2164802,2194498,4330468,9412872,17318416,32505856],[]),([7,31,1082401,2164802,3115074,4329604,8682760,17318896,32505856],[]),([7,31,1082401,2164802,4329604,5214340,8659944,17333776,32505856],[]),([7,31,1082401,2164802,4329604,9412872,17318896,17333776,32505856],[]),([7,31,1082401,2164802,4330468,5214340,8659208,17333776,32505856],[]),([7,31,1082401,2164802,4330468,5214340,8682760,17318416,32505856],[]),([7,31,1082401,2164802,5214340,8659208,8659944,17333776,32505856],[]),([7,31,1082401,2164802,5214340,8659208,17318896,17333776,32505856],[]),([7,31,1082401,2164802,5214340,8659208,17333776,32505856,32506848],[]),([7,31,1082401,2164802,5214340,8659944,17318416,17333776,32505856],[]),([7,31,1082401,2164802,5214340,8659944,17333776,32505856],[(1024,408247)])]
def b55 : List Row := [([7,31,1082401,2164802,5214340,17333776,32505856],[(1024,5314),(1024,68817)]),([7,31,1082401,2164802,5214340,17333776,32573506],[(1024,134905),(1024,5314),(1025,1702)]),([7,31,1082401,2164802,6263973,17333776,32505856],[(1024,68817),(1024,5314),(1025,1233)]),([7,31,1082401,2164802,17333776,28340091,32505856],[(1024,213060),(1024,5314)]),([7,31,1082401,2165730,4357252,8659208,17809936,32505856],[]),([7,31,1082401,2165730,5214340,8659208,17333776],[(1024,410826),(1024,83138)]),([7,31,1082401,2194498,3115074,4329604,8659208,17318896,32505856],[]),([7,31,1082401,2194498,3115074,4329604,8659944,17318416,32505856],[]),([7,31,1082401,2194498,3115074,4330468,8659208,17318416,32505856],[]),([7,31,1082401,2194498,4329604,4330468,9412872,17318416,32505856],[]),([7,31,1082401,2194498,4329604,9412872,17318416,32505856,32506848],[]),([7,31,1082401,2194498,4330468,5214340,8659208,17318416,32505856],[]),([7,31,1082401,2194498,4330468,8659208,9412872,17318416,32505856],[]),([7,31,1082401,2194498,4330468,9412872,17318416,32505856],[]),([7,31,1082401,3115074,4329604,8659208,8682760,17318896,32505856],[]),([7,31,1082401,3115074,4329604,8659208,17318896,17333776,32505856],[]),([7,31,1082401,3115074,4329604,8682760,17318416,17318896,32505856],[]),([7,31,1082401,3115074,4329604,8682760,17318416,32505856,32506848],[]),([7,31,1082401,3115074,4329604,8682760,17318896,32505856],[]),([7,31,1082401,4329604,5214340,17333776,32573506],[(1024,134348),(1024,5314),(1025,67319)]),([7,31,1082401,4329604,17333776,32538623,32573506],[(1024,5314),(1024,68823)]),([7,31,1082401,5214340,8659208,17333776,32573506],[(1024,400588),(1024,5314)])]
def t50 : BT := .nd (blockTree b54) [7,31,1082401,2164802,5214340,16220655,32505856] (blockTree b55)
def t51 : BT := .nd t49 [7,31,1015839,1082401,2164802,4329604,8659944,17333776,32505856] t50
def t52 : BT := .nd t48 [7,31,1015808,1082401,2194498,4330468,10845514,17318416,32505856] t51
def b56 : List Row := [([7,31,1082401,5214340,17318416,32573506,33522687],[(1024,5314),(1024,68817)]),([7,31,1082401,5214340,17333776,31389629,32505856],[(1024,134905),(1024,5314)]),([7,31,1082401,5214340,17333776,32505856,32573506],[(1024,5314),(1024,68817),(1025,333561)]),([7,31,1082401,5214340,17333776,32573506],[(1024,5314),(1024,68817),(1024,134348),(1025,645881),(1025,1766),(1025,69367)]),([7,31,1083361,2065441,2164802,4329604,8659208,17333776,32505856],[]),([7,31,1083361,2065441,2164802,4329604,8682760,17318416,32505856],[]),([7,31,1083361,2065441,2194498,4329604,8659208,17318416,32505856],[]),([7,31,1083361,2164802,2194498,4329604,9412872,17318416,32505856],[]),([7,31,1083361,2194498,3115074,4329604,8659208,17318416,32505856],[]),([7,31,1083361,2194498,4329604,5214340,8659208,17318416,32505856],[]),([7,31,1083361,2194498,4329604,8659208,9412872,17318416,32505856],[]),([7,31,1083361,2194498,4329604,9412872,17318416,32505856],[]),([7,31,1113121,2165730,4329604,8659208,17809936,32505856],[]),([7,31,1113121,3115074,8659208,17318896,32505856],[(1024,203842),(1024,213318)]),([7,31,2065441,2164802,4329604,4330468,8659208,17333776,32505856],[]),([7,31,2065441,2164802,4329604,8659208,8659944,17333776,32505856],[]),([7,31,2065441,2164802,4329604,8659208,17318896,17333776,32505856],[]),([7,31,2065441,2164802,4329604,8659208,17333776,32505856,32506848],[]),([7,31,2065441,2164802,4329604,8659944,17318416,17333776,32505856],[]),([7,31,2065441,2164802,4329604,8659944,17333776,32505856],[(1024,67255)]),([7,31,2065441,2164802,4329604,16220655,32505856],[(1024,208004),(1024,3281)]),([7,31,2065441,2164802,4329604,17333776,32505856],[(1024,3281),(1024,5314)]),([7,31,2065441,2164802,4329604,17333776,32573506],[(1024,3281),(1024,5314)])]
def b57 : List Row := [([7,31,2065441,2164802,5214340,17333776,32505856],[(1024,5314),(1024,69367)]),([7,31,2065441,2164802,5412005,17333776,32505856],[(1024,69367),(1024,5314),(1025,672503)]),([7,31,2065441,2164802,6263973,17333776,32505856],[(1024,69367),(1024,5314),(1025,1235)]),([7,31,2065441,2164802,17333776,29224827,32505856],[(1024,3281),(1024,5314)]),([7,31,2065441,4329604,17333776,31389629,32505856],[(1024,134905),(1024,3281)]),([7,31,2065441,4329604,17333776,32505856,32573506],[(1024,3281),(1024,5314)]),([7,31,2164802,4329604,6263973,17333776,32505856],[(1024,3281),(1024,5314),(1025,66770)]),([7,31,2164802,4329604,17333776,31488990,32505856],[(1024,212996),(1024,5314)]),([7,31,2164802,5214340,5412005,17333776,32505856],[(1024,134348),(1024,5314)]),([7,31,2164802,5214340,6263973,17333776,32505856],[(1024,5314),(1024,134348),(1025,66771)]),([7,31,2164802,5214340,8659208,17318896,17333776],[(1024,409260),(1024,81570)]),([7,31,2164802,5214340,17333776,32472030,32505856],[(1024,5314),(1024,68817)]),([7,31,2194498,4329604,17318416,32505856,32540641],[(1024,3690),(1024,69271),(1025,69367),(1025,410359)]),([7,31,2194498,4330468,17318416,32505856,32539681],[(1024,69226),(1024,134809),(1025,69367),(1025,410359)]),([7,31,3115074,4329604,5412005,17318896,32505856],[(1024,205136),(1024,134470),(1025,134536)]),([7,31,3115074,4329604,8659208,17318896,33047536],[(1024,699799),(1024,201730),(1025,411257)]),([7,31,3115074,4329604,11512138,17318896,32505856],[(1024,208198),(1024,699799),(1025,401011)]),([7,31,3115074,4329604,17318896,25977848,32505856],[(1024,215801),(1024,201730),(1025,408178)]),([7,31,3115074,4329604,17318896,32505856,32539681],[(1024,69271),(1024,134470),(1025,69367)]),([7,31,3115074,4357252,8659208,17318896,32505856],[(1024,201730),(1024,212296)]),([7,64,31744,1015808,1082401,2164802,4329604,8659231,33047056],[]),([7,64,31744,1015808,1082401,2164802,8659231,17318416,32641156],[])]
def t53 : BT := .nd (blockTree b56) [7,31,2065441,2164802,4329604,17333776,33047056] (blockTree b57)
def b58 : List Row := [([7,64,31744,1015808,1082401,2164831,8659208,17318416,32641156],[]),([7,64,31744,1015808,1082401,4329604,10824031,17318416,32505856],[]),([7,64,31744,1082401,2164831,4329604,9412872,17318416,32505856],[]),([7,64,31744,1082401,3115074,4329604,8659231,17318416,32505856],[]),([7,64,1015808,1082401,2164831,4329604,8682760,17318416,32505856],[]),([7,64,1015808,1082401,2194498,4329604,8659231,17318416,32505856],[]),([7,992,31744,524288,1082401,2164802,4329604,8659231,33047056],[]),([7,992,31744,524288,1082401,2164802,8659231,17318416,32641156],[]),([7,992,31744,524288,1082401,2164831,4329604,8659208,33047056],[]),([7,992,31744,524288,1082401,2164831,8659208,17318416,32641156],[]),([7,992,31744,524304,1082401,2164802,4329604,8659231,32505856],[]),([7,992,31744,524304,1082401,2164831,4329604,8659208,32505856],[]),([7,992,31744,524319,1082401,2164802,4329604,8659208,33047056],[]),([7,992,31744,524319,1082401,2164802,8659208,17318416,32641156],[]),([7,992,31744,1015808,1082401,2164802,4329604,8388639,33047056],[]),([7,992,31744,1015808,1082401,2164802,4329604,8659231,33047056],[]),([7,992,31744,1015808,1082401,2164802,4329604,10824031,33047056],[]),([7,992,31744,1015808,1082401,2164802,5412005,8659231,33047056],[]),([7,992,31744,1015808,1082401,2164802,8388639,17318416,32641156],[]),([7,992,31744,1015808,1082401,2164802,8659231,17318416,32641156],[]),([7,992,31744,1015808,1082401,2164802,8659231,32641156,33047056],[]),([7,992,31744,1015808,1082401,2164802,10824031,17318416,32641156],[])]
def b59 : List Row := [([7,992,31744,1015808,1082401,2164831,4329604,8659208,33047056],[]),([7,992,31744,1015808,1082401,2164831,4329604,8659231,33047056],[]),([7,992,31744,1015808,1082401,2164831,4329604,9412872,33047056],[]),([7,992,31744,1015808,1082401,2164831,4329604,9741609,33047056],[]),([7,992,31744,1015808,1082401,2164831,4329604,10824010,33047056],[]),([7,992,31744,1015808,1082401,2164831,4329604,10824031,33047056],[]),([7,992,31744,1015808,1082401,2164831,4330468,8659208,33047056],[]),([7,992,31744,1015808,1082401,2164831,5412005,8659208,33047056],[]),([7,992,31744,1015808,1082401,2164831,8388608,17318416,32641156],[]),([7,992,31744,1015808,1082401,2164831,8659208,17318416,32641156],[]),([7,992,31744,1015808,1082401,2164831,8659208,17318896,32641156],[]),([7,992,31744,1015808,1082401,2164831,8659208,32641156,33047056],[]),([7,992,31744,1015808,1082401,2164831,8659231,17318416,32641156],[]),([7,992,31744,1015808,1082401,2164831,8682760,17318416,32641156],[]),([7,992,31744,1015808,1082401,2164831,9741609,17318416,32641156],[]),([7,992,31744,1015808,1082401,2164831,10824010,17318416,32641156],[]),([7,992,31744,1015808,1082401,2164831,10824031,17318416,32641156],[]),([7,992,31744,1015808,1082401,2194498,8659231,17318416,32641156],[]),([7,992,31744,1015808,1082401,3115074,4329604,8659231,33047056],[]),([7,992,31744,1015808,1082401,4329604,10553439,17318416,32505856],[]),([7,992,31744,1015808,2164831,4329604,9471009,17318416,32505856],[]),([7,992,31744,1015808,2164831,5412005,9741609,17318416,32505856],[])]
def t54 : BT := .nd (blockTree b58) [7,992,31744,1015808,1082401,2164831,4329604,8388608,33047056] (blockTree b59)
def t55 : BT := .nd t53 [7,64,31744,1015808,1082401,2164831,4329604,8659208,33047056] t54
def b60 : List Row := [([7,992,31744,1015839,1082401,2164802,8659231,17318416,32641156],[]),([7,992,31744,1015839,1082401,2164831,4329604,8659208,33047056],[]),([7,992,31744,1015839,1082401,2164831,8659208,17318416,32641156],[]),([7,992,31744,1082401,2065441,2164802,4329604,8659231,33047056],[]),([7,992,31744,1082401,2065441,2164802,8659231,17318416,32641156],[]),([7,992,31744,1082401,2065441,2164831,4329604,8659208,33047056],[]),([7,992,31744,1082401,2065441,2164831,8659208,17318416,32641156],[]),([7,992,31744,1082401,2164802,2164831,4329604,9412872,33047056],[]),([7,992,31744,1082401,2164802,3115074,4329604,8659231,33047056],[]),([7,992,31744,1082401,2164802,3115074,8659231,17318416,32641156],[]),([7,992,31744,1082401,2164802,4329604,8659231,9412872,33047056],[]),([7,992,31744,1082401,2164802,4329604,8659231,9412895,33047056],[]),([7,992,31744,1082401,2164802,4329604,9183519,17318416,32505856],[]),([7,992,31744,1082401,2164802,4853892,8659231,17318416,32505856],[]),([7,992,31744,1082401,2164802,5214340,8388639,17318416,32505856],[]),([7,992,31744,1082401,2164802,5214340,8659231,17318416,32641156],[]),([7,992,31744,1082401,2164802,8659231,9412872,17318416,32641156],[]),([7,992,31744,1082401,2164802,8659231,9412895,17318416,32641156],[]),([7,992,31744,1082401,2164831,3115074,4329604,8659208,33047056],[]),([7,992,31744,1082401,2164831,3115074,8659208,17318416,32641156],[]),([7,992,31744,1082401,2164831,3115103,4329604,8659208,33047056],[]),([7,992,31744,1082401,2164831,3115103,8659208,17318416,32641156],[])]
def b61 : List Row := [([7,992,31744,1082401,2164831,4329604,9183496,17318416,32505856],[]),([7,992,31744,1082401,2164831,4329604,9404416,17318416,32505856],[]),([7,992,31744,1082401,2164831,4329604,9412872,17318416,32505856],[]),([7,992,31744,1082401,2164831,4329604,9412872,17318416,33047056],[]),([7,992,31744,1082401,2164831,4329604,9412872,32505856,33047056],[]),([7,992,31744,1082401,2164831,4329604,9412872,33047056],[]),([7,992,31744,1082401,2164831,4329604,9412895,17318416,32505856],[]),([7,992,31744,1082401,2164831,4329604,10462505,17318416,32505856],[]),([7,992,31744,1082401,2164831,4329604,11512138,17318416,32505856],[]),([7,992,31744,1082401,2164831,4329604,11512159,17318416,32505856],[]),([7,992,31744,1082401,2164831,4330468,9412872,17318416,32505856],[]),([7,992,31744,1082401,2164831,4853892,8659208,17318416,32505856],[]),([7,992,31744,1082401,2164831,5214340,8659208,17318416,32641156],[]),([7,992,31744,1082401,2164831,5214340,8659231,17318416,32505856],[]),([7,992,31744,1082401,2164831,5412005,9412872,17318416,32505856],[]),([7,992,31744,1082401,2164831,8659208,9412872,17318416,32641156],[]),([7,992,31744,1082401,2164831,9412872,17318416,32505856,32641156],[]),([7,992,31744,1082401,2689090,4329604,8659231,17318416,32505856],[]),([7,992,31744,1082401,2689119,4329604,8659208,17318416,32505856],[]),([7,992,31744,1082401,3115074,4329604,8388639,17318416,32505856],[]),([7,992,31744,1082401,3115074,4329604,8659208,8659231,33047056],[]),([7,992,31744,1082401,3115074,4329604,8659231,17318416,32505856],[])]
def t56 : BT := .nd (blockTree b60) [7,992,31744,1082401,2164831,4329604,8659208,9412872,33047056] (blockTree b61)
def b62 : List Row := [([7,992,31744,1082401,3115074,4329604,8659231,32505856,33047056],[]),([7,992,31744,1082401,3115074,4329604,8659231,33047056],[]),([7,992,31744,1082401,3115074,4329604,10824031,17318416,32505856],[]),([7,992,31744,1082401,3115074,5412005,8659231,17318416,32505856],[]),([7,992,31744,1082401,3115074,8659231,17318416,32505856,32641156],[]),([7,992,31744,1082401,3115103,4329604,8659231,17318416,32505856],[]),([7,992,31744,1082401,3115103,4329604,10824031,17318416,32505856],[]),([7,992,31744,1082431,2164802,9412872,33047056],[(1024,640399),(1024,203778)]),([7,992,31744,1082431,3115074,8659208,33047056],[(1024,203778),(1024,212998)]),([7,992,31744,1083361,2164831,4329604,9412872,17318416,32505856],[]),([7,992,31744,1606689,2164802,4329604,8659231,17318416,32505856],[]),([7,992,31744,1606689,2164831,4329604,8659208,17318416,32505856],[]),([7,992,31744,2065441,2164802,4329604,8388639,17318416,32505856],[]),([7,992,31744,2065441,2164802,5412005,8659231,17318416,32505856],[]),([7,992,31744,2065441,2164831,4329604,8659231,17318416,32505856],[]),([7,992,31744,2065441,2164831,4329604,9741609,17318416,32505856],[]),([7,992,31744,2065441,2164831,5412005,8659208,17318416,32505856],[]),([7,992,31744,2164802,5214340,17318431,32776456],[(1024,81231),(1024,201730)]),([7,992,31744,5214340,8659208,17318431,32573506],[(1024,81231),(1024,201730)]),([7,992,31775,524304,1082401,2164802,4329604,8659208,32505856],[]),([7,992,31775,1015808,1082401,2164802,4329604,8659231,33047056],[]),([7,992,31775,1015808,1082401,2164802,8659231,17318416,32641156],[])]
def b63 : List Row := [([7,992,31775,1015808,1082401,2164831,8659208,17318416,32641156],[]),([7,992,31775,1015839,1082401,2164802,4329604,8659208,33047056],[]),([7,992,31775,1015839,1082401,2164802,8659208,17318416,32641156],[]),([7,992,31775,1082401,2164802,4329604,9412895,17318416,32505856],[]),([7,992,31775,1082401,2164802,5214340,8659231,17318416,32505856],[]),([7,992,31775,1082401,2164831,4329604,9412872,17318416,32505856],[]),([7,992,31775,1082401,2164831,5214340,8659208,17318416,32505856],[]),([7,992,31775,1082401,3115074,4329604,8659231,17318416,32505856],[]),([7,992,31775,1082401,3115103,4329604,8659208,17318416,32505856],[]),([7,992,31775,2065441,2164802,4329604,8659231,17318416,32505856],[]),([7,992,31775,2065441,2164831,4329604,8659208,17318416,32505856],[]),([7,992,524288,1082401,2164831,4329604,8682760,17318416,32505856],[]),([7,992,524288,1082401,2194498,4329604,8659231,17318416,32505856],[]),([7,992,524319,1082401,2164802,4329604,8659208,17333776,32505856],[]),([7,992,524319,1082401,2164802,4329604,8682760,17318416,32505856],[]),([7,992,524319,1082401,2194498,4329604,8659208,17318416,32505856],[]),([7,992,1015808,1082401,2164802,2164831,8682760,17318416,32641156],[]),([7,992,1015808,1082401,2164802,2194498,4329604,8659231,33047056],[]),([7,992,1015808,1082401,2164802,2194498,8659231,17318416,32641156],[]),([7,992,1015808,1082401,2164802,4329604,8388639,17333776,32505856],[]),([7,992,1015808,1082401,2164802,4329604,8659231,8682760,33047056],[]),([7,992,1015808,1082401,2164802,4329604,8659231,8682783,33047056],[])]
def t57 : BT := .nd (blockTree b62) [7,992,31775,1015808,1082401,2164831,4329604,8659208,33047056] (blockTree b63)
def t58 : BT := .nd t56 [7,992,31744,1082401,3115074,4329604,8659231,17318416,33047056] t57
def t59 : BT := .nd t55 [7,992,31744,1015839,1082401,2164802,4329604,8659231,33047056] t58
def t60 : BT := .nd t52 [7,31,1082401,5214340,17318416,17333776,32573506] t59
def t61 : BT := .nd t45 [7,31,31744,2065441,2164802,8659208,17318416,32505856,32642020] t60
def t62 : BT := .nd t30 [7,31,992,31744,1082401,2164802,9183496,17318416,32641156] t61
def b64 : List Row := [([7,992,1015808,1082401,2164802,8659231,8682760,17318416,32641156],[]),([7,992,1015808,1082401,2164802,8659231,8682783,17318416,32641156],[]),([7,992,1015808,1082401,2164831,2194498,4329604,8659208,33047056],[]),([7,992,1015808,1082401,2164831,2194498,8659208,17318416,32641156],[]),([7,992,1015808,1082401,2164831,2194527,4329604,8659208,33047056],[]),([7,992,1015808,1082401,2164831,2194527,8659208,17318416,32641156],[]),([7,992,1015808,1082401,2164831,4329604,8420352,17318416,32505856],[]),([7,992,1015808,1082401,2164831,4329604,8659208,8682760,33047056],[]),([7,992,1015808,1082401,2164831,4329604,8659208,17333776,33047056],[]),([7,992,1015808,1082401,2164831,4329604,8659231,17333776,32505856],[]),([7,992,1015808,1082401,2164831,4329604,8682760,17318416,32505856],[]),([7,992,1015808,1082401,2164831,4329604,8682760,17318416,32641156],[]),([7,992,1015808,1082401,2164831,4329604,8682760,17318896,32505856],[]),([7,992,1015808,1082401,2164831,4329604,8682760,32505856,33047056],[]),([7,992,1015808,1082401,2164831,4329604,8682783,17318416,32505856],[]),([7,992,1015808,1082401,2164831,4329604,10845514,17318416,32505856],[]),([7,992,1015808,1082401,2164831,4329604,10845535,17318416,32505856],[]),([7,992,1015808,1082401,2164831,5412005,8682760,17318416,32505856],[]),([7,992,1015808,1082401,2164831,8659208,8682760,17318416,32641156],[]),([7,992,1015808,1082401,2164831,8682760,17318416,32505856,32641156],[]),([7,992,1015808,1082401,2164831,8682760,17318416,32641156],[]),([7,992,1015808,1082401,2194498,4329604,8388639,17318416,32505856],[]),([7,992,1015808,1082401,2194498,4329604,8659231,17318416,32505856],[])]
def b65 : List Row := [([7,992,1015808,1082401,2194498,4329604,8659231,32505856,33047056],[]),([7,992,1015808,1082401,2194498,4329604,10824031,17318416,32505856],[]),([7,992,1015808,1082401,2194498,5412005,8659231,17318416,32505856],[]),([7,992,1015808,1082401,2194498,8659208,8659231,17318416,32641156],[]),([7,992,1015808,1082401,2194498,8659231,17318416,32505856,32641156],[]),([7,992,1015808,1082401,2194498,8659231,17318416,32641156],[]),([7,992,1015808,1082401,2194527,4329604,8659231,17318416,32505856],[]),([7,992,1015808,1082401,2194527,4329604,10824031,17318416,32505856],[]),([7,992,1015839,1082401,2164802,4329604,8659231,17333776,32505856],[]),([7,992,1015839,1082401,2164802,4329604,8682783,17318416,32505856],[]),([7,992,1015839,1082401,2164831,4329604,8659208,17333776,32505856],[]),([7,992,1015839,1082401,2164831,4329604,8682760,17318416,32505856],[]),([7,992,1015839,1082401,2194498,4329604,8659231,17318416,32505856],[]),([7,992,1015839,1082401,2194527,4329604,8659208,17318416,32505856],[]),([7,992,1082401,2065441,2164831,4329604,8682760,17318416,32505856],[]),([7,992,1082401,2065441,2194498,4329604,8659231,17318416,32505856],[]),([7,992,1082401,2164802,4329604,8682783,9412895,17318416,32505856],[]),([7,992,1082401,2164831,2194498,4329604,9412872,17318416,32505856],[]),([7,992,1082401,2164831,2194527,4329604,9412872,17318416,32505856],[]),([7,992,1082401,2164831,3115074,4329604,8682760,17318416,32505856],[]),([7,992,1082401,2164831,3115103,4329604,8682760,17318416,32505856],[]),([7,992,1082401,2164831,4329604,5214340,8682760,17318416,32505856],[])]
def t63 : BT := .nd (blockTree b64) [7,992,1015808,1082401,2194498,4329604,8659231,17318416,32641156] (blockTree b65)
def b66 : List Row := [([7,992,1082401,2164831,4329604,9412872,17318416,17333776,32505856],[]),([7,992,1082401,2164831,4329604,9412872,33047056],[(1024,636311),(1024,197958)]),([7,992,1082401,2164831,8682760,17318416,32641156],[(1024,67193),(1024,198250)]),([7,992,1082401,2194498,3115074,4329604,8659231,17318416,32505856],[]),([7,992,1082401,2194498,4329604,5214340,8659231,17318416,32505856],[]),([7,992,1082401,2194498,4329604,8659231,9412872,17318416,32505856],[]),([7,992,1082401,2194498,4329604,8659231,9412895,17318416,32505856],[]),([7,992,1082401,2194498,8659231,17318416,32641156],[(1024,69241),(1024,208490)]),([7,992,1082401,2194527,3115103,4329604,8659208,17318416,32505856],[]),([7,992,1082401,3115074,4329604,8659231,8682760,17318416,32505856],[]),([7,992,1082401,3115074,4329604,8659231,8682783,17318416,32505856],[]),([7,992,1082401,3115074,4329604,8659231,17318416,17333776,32505856],[]),([7,992,1082401,3115074,4329604,8659231,33047056],[(1024,634263),(1024,208198)]),([7,992,1082431,2164802,4329604,9412872,33047056],[(1024,636311),(1024,207878)]),([7,992,1082431,2164802,9412872,33047056],[(1024,204172),(1024,636303),(1024,207878),(1025,412409),(1025,204172)]),([7,992,1082431,3115074,4329604,8659208,33047056],[(1024,634263),(1024,207878)]),([7,992,1082431,3115074,8659208,33047056],[(1024,204172),(1024,634255),(1024,207878),(1025,407289),(1025,204178)]),([7,992,2164802,4329604,8682760,17809936,32539681],[(1024,330839),(1024,197638)]),([7,992,2164802,4357252,9412872,17318416,32506848],[(1024,689239),(1024,201730),(1025,208279),(1025,631539)]),([7,992,2164802,4357252,9412872,17318896,32505856],[(1024,625743),(1024,201730),(1025,208271),(1025,631539)]),([7,992,2164802,4357252,9413608,17318416,32505856],[(1024,625743),(1024,201730),(1025,208274)]),([7,992,2164802,4357252,11512138,17318416,32505856],[(1024,625743),(1024,197638),(1025,204178)])]
def b67 : List Row := [([7,992,2194498,4329604,11512138,17318416,32505856],[(1024,204943),(1024,197638),(1025,204178)]),([7,992,3115074,4329631,5412005,17318416,32505856],[(1024,146071),(1024,134905),(1025,134536)]),([7,992,3115074,4329631,11512138,17318416,32505856],[(1024,146071),(1024,207880),(1025,204179)]),([7,992,3115074,4357252,8659208,17318416,32506848],[(1024,689239),(1024,201730),(1025,214423)]),([7,992,3115074,4357252,8659208,17318896,32505856],[(1024,623695),(1024,201730),(1025,211346)]),([7,992,3115074,4357252,8659944,17318416,32505856],[(1024,201730),(1024,623695),(1025,210322)]),([7,992,3115074,4357252,10824010,17318416,32505856],[(1024,204816),(1024,197638)]),([7,992,3115074,4357252,11512138,17318416,32505856],[(1024,623695),(1024,197638),(1025,204179)]),([7,992,3115103,4329604,11512138,17318416,32505856],[(1024,197958),(1024,623951),(1025,204179)]),([7,31744,31775,1082401,5214340,17318416,32573506],[(1024,72898),(1024,68817),(1025,407287)]),([7,31744,524288,1082401,2164831,4329604,8659208,17318896,32505856],[]),([7,31744,524288,1082401,2164831,4330468,8659208,17318416,32505856],[]),([7,31744,524288,1083361,2164831,4329604,8659208,17318416,32505856],[]),([7,31744,524319,1082401,2164802,4329604,8659208,17318896,32505856],[]),([7,31744,524319,1082401,2164802,4329604,8659944,17318416,32505856],[]),([7,31744,524319,1082401,2164802,4330468,8659208,17318416,32505856],[]),([7,31744,524319,1083361,2164802,4329604,8659208,17318416,32505856],[]),([7,31744,1015808,1082401,1083361,2164802,4329604,8659231,33047056],[]),([7,31744,1015808,1082401,1083361,2164802,8659231,17318416,32641156],[]),([7,31744,1015808,1082401,1083361,2164831,4329604,8659208,33047056],[]),([7,31744,1015808,1082401,1083361,2164831,8659208,17318416,32641156],[]),([7,31744,1015808,1082401,2097216,4329604,8659231,17318416,32505856],[])]
def t64 : BT := .nd (blockTree b66) [7,992,2194498,4329604,8659208,17809936,32539681] (blockTree b67)
def t65 : BT := .nd t63 [7,992,1082401,2164831,4329604,8682760,9412872,17318416,32505856] t64
def b68 : List Row := [([7,31744,1015808,1082401,2164802,2164831,8659208,17318896,32641156],[]),([7,31744,1015808,1082401,2164802,4329604,4330468,8659231,33047056],[]),([7,31744,1015808,1082401,2164802,4329604,8388639,17318896,32505856],[]),([7,31744,1015808,1082401,2164802,4329604,8659231,8659944,33047056],[]),([7,31744,1015808,1082401,2164802,4329604,8659231,17318416,32505920],[]),([7,31744,1015808,1082401,2164802,4329604,8659231,17318480,32505856],[]),([7,31744,1015808,1082401,2164802,4329604,8659231,17318896,33047056],[]),([7,31744,1015808,1082401,2164802,4329604,8659231,32506848,33047056],[]),([7,31744,1015808,1082401,2164802,4329604,8659231,33047056,33047536],[]),([7,31744,1015808,1082401,2164802,4329668,8659231,17318416,32505856],[]),([7,31744,1015808,1082401,2164802,4330468,8388639,17318416,32505856],[]),([7,31744,1015808,1082401,2164802,4330468,8659231,17318416,32641156],[]),([7,31744,1015808,1082401,2164802,8659231,8659944,17318416,32641156],[]),([7,31744,1015808,1082401,2164802,8659231,17318416,17318896,32641156],[]),([7,31744,1015808,1082401,2164802,8659231,17318416,32506848,32641156],[]),([7,31744,1015808,1082401,2164802,8659231,17318416,32641156,32642020],[]),([7,31744,1015808,1082401,2164831,4329604,4330468,8659208,33047056],[]),([7,31744,1015808,1082401,2164831,4329604,8388608,17318896,32505856],[]),([7,31744,1015808,1082401,2164831,4329604,8389600,17318416,32505856],[]),([7,31744,1015808,1082401,2164831,4329604,8659208,17318416,32505920],[]),([7,31744,1015808,1082401,2164831,4329604,8659208,17318480,32505856],[]),([7,31744,1015808,1082401,2164831,4329604,8659208,17318896,32505856],[])]
def b69 : List Row := [([7,31744,1015808,1082401,2164831,4329604,8659208,17318896,33047056],[]),([7,31744,1015808,1082401,2164831,4329604,8659208,32505856,33047536],[]),([7,31744,1015808,1082401,2164831,4329604,8659208,32506848,33047056],[]),([7,31744,1015808,1082401,2164831,4329604,8659208,33047056,33047536],[]),([7,31744,1015808,1082401,2164831,4329604,8659231,17318896,32505856],[]),([7,31744,1015808,1082401,2164831,4329604,8659944,17318896,32505856],[]),([7,31744,1015808,1082401,2164831,4329604,8682760,17318896,32505856],[]),([7,31744,1015808,1082401,2164831,4329604,9412872,17318896,32505856],[]),([7,31744,1015808,1082401,2164831,4329604,9741609,17318896,32505856],[]),([7,31744,1015808,1082401,2164831,4329604,10824010,17318896,32505856],[]),([7,31744,1015808,1082401,2164831,4329604,10824031,17318896,32505856],[]),([7,31744,1015808,1082401,2164831,4329668,8659208,17318416,32505856],[]),([7,31744,1015808,1082401,2164831,4330468,8388608,17318416,32505856],[]),([7,31744,1015808,1082401,2164831,4330468,8659208,17318416,32505856],[]),([7,31744,1015808,1082401,2164831,4330468,8659208,17318416,32641156],[]),([7,31744,1015808,1082401,2164831,4330468,8659208,17318416,33047056],[]),([7,31744,1015808,1082401,2164831,4330468,8659208,17318896,32505856],[]),([7,31744,1015808,1082401,2164831,4330468,8659208,32505856,33047056],[]),([7,31744,1015808,1082401,2164831,4330468,8659208,33047056],[]),([7,31744,1015808,1082401,2164831,4330468,8659231,17318416,32505856],[]),([7,31744,1015808,1082401,2164831,4330468,8659944,17318416,32505856],[]),([7,31744,1015808,1082401,2164831,4330468,8682760,17318416,32505856],[])]
def t66 : BT := .nd (blockTree b68) [7,31744,1015808,1082401,2164831,4329604,8659208,17318896,32641156] (blockTree b69)
def b70 : List Row := [([7,31744,1015808,1082401,2164831,4330468,9741609,17318416,32505856],[]),([7,31744,1015808,1082401,2164831,4330468,10824010,17318416,32505856],[]),([7,31744,1015808,1082401,2164831,4330468,10824031,17318416,32505856],[]),([7,31744,1015808,1082401,2164831,5412005,8659208,17318896,32505856],[]),([7,31744,1015808,1082401,2164831,5412837,8659208,17318416,32505856],[]),([7,31744,1015808,1082401,2164831,8659208,17318416,17318896,32641156],[]),([7,31744,1015808,1082401,2164831,8659208,17318416,32505856,32642020],[]),([7,31744,1015808,1082401,2164831,8659208,17318416,32506848,32641156],[]),([7,31744,1015808,1082401,2164831,8659208,17318416,32641156,32642020],[]),([7,31744,1015808,1082401,2164831,8659208,17318896,32505856,32641156],[]),([7,31744,1015808,1082401,2164831,8659208,17318896,32641156],[]),([7,31744,1015808,1082465,2164802,4329604,8659231,17318416,32505856],[]),([7,31744,1015808,1082465,2164831,4329604,8659208,17318416,32505856],[]),([7,31744,1015808,1083361,2164802,4329604,8388639,17318416,32505856],[]),([7,31744,1015808,1083361,2164802,5412005,8659231,17318416,32505856],[]),([7,31744,1015808,1083361,2164831,4329604,8388608,17318416,32505856],[]),([7,31744,1015808,1083361,2164831,4329604,8659208,17318416,32505856],[]),([7,31744,1015808,1083361,2164831,4329604,8659208,17318896,32505856],[]),([7,31744,1015808,1083361,2164831,4329604,8659208,32505856,33047056],[]),([7,31744,1015808,1083361,2164831,4329604,8659231,17318416,32505856],[]),([7,31744,1015808,1083361,2164831,4329604,8659944,17318416,32505856],[]),([7,31744,1015808,1083361,2164831,4329604,8682760,17318416,32505856],[])]
def b71 : List Row := [([7,31744,1015808,1083361,2164831,4329604,9741609,17318416,32505856],[]),([7,31744,1015808,1083361,2164831,4329604,9742313,17318416,32505856],[]),([7,31744,1015808,1083361,2164831,4329604,10824010,17318416,32505856],[]),([7,31744,1015808,1083361,2164831,4329604,10824031,17318416,32505856],[]),([7,31744,1015808,1083361,2164831,4330468,8659208,17318416,32505856],[]),([7,31744,1015808,1083361,2164831,5412005,8659208,17318416,32505856],[]),([7,31744,1015808,1083361,2164831,5412837,8659208,17318416,32505856],[]),([7,31744,1015808,1083361,2164831,8659208,17318416,32505856,32641156],[]),([7,31744,1015808,2164831,4329604,17318896,32539681],[(1024,641670),(1024,67223)]),([7,31744,1015808,2164831,4330468,17318416,32539681],[(1024,67206),(1024,132761)]),([7,31744,1015808,4329604,8659944,17318431,32573506],[(1024,201730),(1024,638287)]),([7,31744,1015808,4329631,8659944,17318416,32573506],[(1024,201730),(1024,638287)]),([7,31744,1015839,1082401,2164802,4329604,8659231,17318896,32505856],[]),([7,31744,1015839,1082401,2164802,4330468,8659231,17318416,32505856],[]),([7,31744,1015839,1082401,2164831,4329604,8659208,17318896,32505856],[]),([7,31744,1015839,1082401,2164831,4330468,8659208,17318416,32505856],[]),([7,31744,1015839,1083361,2164802,4329604,8659231,17318416,32505856],[]),([7,31744,1015839,1083361,2164831,4329604,8659208,17318416,32505856],[]),([7,31744,1015839,2164802,4330468,9412872,17318416],[(1024,71330),(1024,201730)]),([7,31744,1015839,3115074,4329604,8659208,17318896],[(1024,88738),(1024,201730)]),([7,31744,1082401,1083361,2164831,4329604,9412872,17318416,32505856],[]),([7,31744,1082401,2065441,2164831,4330468,8659208,17318416,32505856],[])]
def t67 : BT := .nd (blockTree b70) [7,31744,1015808,1083361,2164831,4329604,9412872,17318416,32505856] (blockTree b71)
def t68 : BT := .nd t66 [7,31744,1015808,1082401,2164831,4330468,9412872,17318416,32505856] t67
def t69 : BT := .nd t65 [7,31744,1015808,1082401,2164802,2164831,4330468,8659208,33047056] t68
def b72 : List Row := [([7,31744,1082401,2164802,4330468,5214340,8659231,17318416,32505856],[]),([7,31744,1082401,2164831,3115074,4329604,8659208,17318896,32505856],[]),([7,31744,1082401,2164831,3115074,4329604,8659944,17318416,32505856],[]),([7,31744,1082401,2164831,3115074,4330468,8659208,17318416,32505856],[]),([7,31744,1082401,2164831,3115103,4329604,8659208,17318896,32505856],[]),([7,31744,1082401,2164831,3115103,4330468,8659208,17318416,32505856],[]),([7,31744,1082401,2164831,4329604,4330468,9412872,17318416,32505856],[]),([7,31744,1082401,2164831,4329604,9412872,17318416,17318896,32505856],[]),([7,31744,1082401,2164831,4329604,9412872,17318416,32505856,32506848],[]),([7,31744,1082401,2164831,4330468,5214340,8659208,17318416,32505856],[]),([7,31744,1082401,2164831,4330468,8659208,9412872,17318416,32505856],[]),([7,31744,1082401,2164831,4330468,9412872,17318416,32505856],[]),([7,31744,1082401,3115074,4329604,8659231,17318416,17318896,32505856],[]),([7,31744,1082401,3115074,4329604,8659231,17318416,32505856,32506848],[]),([7,31744,1082401,5214340,17318416,32573506,33554400],[(1024,197638),(1024,68817)]),([7,31744,1083361,2065441,2164802,4329604,8659231,17318416,32505856],[]),([7,31744,1083361,2065441,2164831,4329604,8659208,17318416,32505856],[]),([7,31744,1083361,2164802,2164831,4329604,9412872,17318416,32505856],[]),([7,31744,1083361,2164831,3115074,4329604,8659208,17318416,32505856],[]),([7,31744,1083361,2164831,3115103,4329604,8659208,17318416,32505856],[]),([7,31744,1083361,2164831,4329604,5214340,8659208,17318416,32505856],[]),([7,31744,1083361,2164831,4329604,8659208,9412872,17318416,32505856],[]),([7,31744,1083361,2164831,4329604,9412872,17318416,32505856],[])]
def b73 : List Row := [([7,31744,2164802,4330468,9412872,17318416,32506848],[(1024,689305),(1024,201730),(1025,208279)]),([7,31744,2164802,4330468,9412872,17318896,32505856],[(1024,625734),(1024,201730),(1025,208271)]),([7,31744,2164802,4330468,9413608,17318416,32505856],[(1024,213610),(1024,201730),(1025,208274)]),([7,31744,2164802,5214340,8659944,17318431,32505856],[(1024,81231),(1024,201730)]),([7,31744,2164831,4329604,17318416,32505856,32540641],[(1024,1642),(1024,67223),(1025,82679),(1025,407287)]),([7,31744,2164831,4330468,17318416,32505856,32539681],[(1024,67178),(1024,132761),(1025,148217),(1025,407287)]),([7,31744,3115074,4329604,8659208,17318896,32506848],[(1024,624262),(1024,201730)]),([7,31744,3115074,4329604,8659944,17318896,32505856],[(1024,215705),(1024,201730)]),([7,31775,1015808,1082401,2164802,4329604,8659231,17318896,32505856],[]),([7,31775,1015808,1082401,2164802,4330468,8659231,17318416,32505856],[]),([7,31775,1015808,1082401,2164831,4329604,8659208,17318896,32505856],[]),([7,31775,1015808,1082401,2164831,4330468,8659208,17318416,32505856],[]),([7,31775,1015808,1083361,2164802,4329604,8659231,17318416,32505856],[]),([7,31775,1015808,1083361,2164831,4329604,8659208,17318416,32505856],[]),([7,31775,1015839,1082401,2164802,4329604,8659208,17318896,32505856],[]),([7,31775,1015839,1082401,2164802,4329604,8659944,17318416,32505856],[]),([7,31775,1015839,1082401,2164802,4330468,8659208,17318416,32505856],[]),([7,31775,1015839,1082401,4329604,17318416,32573506],[(1024,83148),(1024,68823)]),([7,31775,1015839,1083361,2164802,4329604,8659208,17318416,32505856],[]),([7,31775,1113121,2164802,8659944,17318416,32505856],[(1024,678031),(1024,146071)]),([7,1015808,1015839,1082401,4329604,17333776,32573506],[(1024,5314),(1024,68823),(1025,5776)]),([7,1015808,1082401,1083361,2164831,4329604,8682760,17318416,32505856],[])]
def t70 : BT := .nd (blockTree b72) [7,31744,2065441,2164802,8659944,17318431,32505856] (blockTree b73)
def b74 : List Row := [([7,1015808,1082401,2164802,2164831,4329604,8682760,17318896,32505856],[]),([7,1015808,1082401,2164802,4329604,8659231,17318896,17333776,32505856],[]),([7,1015808,1082401,2164831,2194498,4329604,8659208,17318896,32505856],[]),([7,1015808,1082401,2164831,2194498,4329604,8659944,17318416,32505856],[]),([7,1015808,1082401,2164831,2194498,4330468,8659208,17318416,32505856],[]),([7,1015808,1082401,2164831,2194527,4329604,8659208,17318896,32505856],[]),([7,1015808,1082401,2164831,2194527,4330468,8659208,17318416,32505856],[]),([7,1015808,1082401,2164831,4329604,4330468,8682760,17318416,32505856],[]),([7,1015808,1082401,2164831,4329604,8659208,8682760,17318896,32505856],[]),([7,1015808,1082401,2164831,4329604,8659208,17318896,17333776,32505856],[]),([7,1015808,1082401,2164831,4329604,8682760,17318416,17318896,32505856],[]),([7,1015808,1082401,2164831,4329604,8682760,17318416,32505856,32506848],[]),([7,1015808,1082401,2164831,4329604,8682760,17318896,32505856],[(1024,67223)]),([7,1015808,1082401,2194498,4329604,4330468,8659231,17318416,32505856],[]),([7,1015808,1082401,2194498,4329604,8659231,17318416,32505856,32506848],[]),([7,1015808,1082401,4329604,17333776,32573506,33554400],[(1024,134348),(1024,68823)]),([7,1015808,1082431,2165730,4329604,8659208,17333776],[(1024,88258),(1024,407752)]),([7,1015808,1082431,2165730,4357252,8659208,17318416,32505856],[(1024,641226)]),([7,1015808,1083361,2164831,2194498,4329604,8659208,17318416,32505856],[]),([7,1015808,1083361,2164831,2194527,4329604,8659208,17318416,32505856],[]),([7,1015808,1113121,2165730,4329631,8659208,17318416,32505856],[(1024,641226)]),([7,1015808,2164802,4357252,8659208,17318896,32506848],[(1024,638031),(1024,201730),(1025,631539)])]
def b75 : List Row := [([7,1015808,2164831,4329604,5412005,17318896,32505856],[(1024,641350),(1024,631120),(1025,204172)]),([7,1015808,2164831,4329604,8659208,17318896,32539681],[(1024,1431),(1024,66903)]),([7,1015808,2164831,4329604,17318896,32505856,32539681],[(1024,641350),(1024,67223),(1025,77559),(1025,407287)]),([7,1015808,2164831,4329604,17318896,32539681],[(1024,341399),(1024,66903),(1024,132422),(1025,407287),(1025,77559),(1025,204172)]),([7,1016800,2164802,4357252,8659208,17318416,32506848],[(1024,213079),(1024,201730)]),([7,1016800,2164802,4357252,8659944,17318416,32505856],[(1024,213610),(1024,201730)]),([7,1082401,2164802,4357252,8659944,17809936,32505856],[(1024,197638),(1024,199756)]),([7,1082401,2164802,5214340,17333776,32505856,33554400],[(1024,197638),(1024,68817)]),([7,1113121,2164802,4329604,8659944,17809936,32505856],[(1024,197638),(1024,199692)]),([7,2065441,2164802,4329604,17333776,32505856,33554400],[(1024,197638),(1024,3281)]),([7,2164802,3115074,4357252,8659944,17318416,32505856],[(1024,638031),(1024,197636),(1025,210322)]),([7,2164802,4357252,8659944,9413608,17318416,32505856],[(1024,213610),(1024,199682),(1025,208275)]),([7,3115074,3115103,4329604,8659208,17318896,32505856],[(1024,197958),(1024,689559)]),([8,31,64,31744,1015808,1082401,2164802,4329604,8659208,33047056],[]),([8,31,64,31744,1015808,1082401,2164802,8659208,17318416,32641156],[]),([8,31,64,31744,1015808,1082401,4329604,10824010,17318416,32505856],[]),([8,31,64,31744,1082401,2164802,4329604,9412872,17318416,32505856],[]),([8,31,64,31744,1082401,2164802,5214340,8659208,17318416,32505856],[]),([8,31,64,31744,1082401,3115074,4329604,8659208,17318416,32505856],[]),([8,31,64,31744,1082401,5214340,17318416,32505856],[(1024,67255),(1024,132793)]),([8,31,64,31744,2065441,2164802,4329604,8659208,17318416,32505856],[]),([8,31,64,31744,2065441,4329604,17318416,32505856],[(1024,67255),(1024,132793)])]
def t71 : BT := .nd (blockTree b74) [7,1015808,2164802,4357252,8659944,17318896,32505856] (blockTree b75)
def t72 : BT := .nd t70 [7,1015808,1082401,1083361,2194498,4329604,8659231,17318416,32505856] t71
def b76 : List Row := [([8,31,64,1015808,1082401,2164802,4329604,8682760,17318416,32505856],[]),([8,31,64,1015808,1082401,2194498,4329604,8659208,17318416,32505856],[]),([8,31,64,1015808,1082401,4329604,17333776,32505856],[(1024,132793),(1024,67255)]),([8,31,992,31744,524288,1082401,2164802,4329604,8659208,33047056],[]),([8,31,992,31744,524288,1082401,2164802,8659208,17318416,32641156],[]),([8,31,992,31744,524304,1082401,2164802,4329604,8659208,32505856],[]),([8,31,992,31744,1015808,1082401,2164802,4329604,8388608,33047056],[]),([8,31,992,31744,1015808,1082401,2164802,4329604,8659208,33047056],[]),([8,31,992,31744,1015808,1082401,2164802,4329604,8659231,33047056],[]),([8,31,992,31744,1015808,1082401,2164802,4329604,9412872,33047056],[]),([8,31,992,31744,1015808,1082401,2164802,4329604,9741609,33047056],[]),([8,31,992,31744,1015808,1082401,2164802,4329604,10824010,33047056],[]),([8,31,992,31744,1015808,1082401,2164802,4330468,8659208,33047056],[]),([8,31,992,31744,1015808,1082401,2164802,5214340,8659208,33047056],[]),([8,31,992,31744,1015808,1082401,2164802,5412005,8659208,33047056],[]),([8,31,992,31744,1015808,1082401,2164802,8388608,17318416,32641156],[]),([8,31,992,31744,1015808,1082401,2164802,8659208,17318416,32641156],[]),([8,31,992,31744,1015808,1082401,2164802,8659208,17318896,32641156],[]),([8,31,992,31744,1015808,1082401,2164802,8659208,17333776,32641156],[]),([8,31,992,31744,1015808,1082401,2164802,8659208,32641156,33047056],[]),([8,31,992,31744,1015808,1082401,2164802,8659231,17318416,32641156],[]),([8,31,992,31744,1015808,1082401,2164802,8682760,17318416,32641156],[])]
def b77 : List Row := [([8,31,992,31744,1015808,1082401,2164802,10824010,17318416,32641156],[]),([8,31,992,31744,1015808,1082401,2164831,4329604,8659208,33047056],[]),([8,31,992,31744,1015808,1082401,2164831,8659208,17318416,32641156],[]),([8,31,992,31744,1015808,1082401,2194498,8659208,17318416,32641156],[]),([8,31,992,31744,1015808,1082401,3115074,4329604,8659208,33047056],[]),([8,31,992,31744,1015808,1082401,4329604,10553410,17318416,32505856],[]),([8,31,992,31744,1015808,2065441,2164802,4329604,8659208,33047056],[]),([8,31,992,31744,1015808,2164802,4329604,9471009,17318416,32505856],[]),([8,31,992,31744,1015808,2164802,5412005,9741609,17318416,32505856],[]),([8,31,992,31744,1015839,1082401,2164802,4329604,8659208,33047056],[]),([8,31,992,31744,1015839,1082401,2164802,8659208,17318416,32641156],[]),([8,31,992,31744,1082401,2065441,2164802,4329604,8659208,33047056],[]),([8,31,992,31744,1082401,2065441,2164802,8659208,17318416,32641156],[]),([8,31,992,31744,1082401,2164802,3115074,4329604,8659208,33047056],[]),([8,31,992,31744,1082401,2164802,3115074,8659208,17318416,32641156],[]),([8,31,992,31744,1082401,2164802,4329604,8659208,9412872,33047056],[]),([8,31,992,31744,1082401,2164802,4329604,9183496,17318416,32505856],[]),([8,31,992,31744,1082401,2164802,4329604,9404416,17318416,32505856],[]),([8,31,992,31744,1082401,2164802,4329604,9412872,17318416,32505856],[]),([8,31,992,31744,1082401,2164802,4329604,9412872,17318416,33047056],[]),([8,31,992,31744,1082401,2164802,4329604,9412872,32505856,33047056],[]),([8,31,992,31744,1082401,2164802,4329604,9412872,33047056],[(1024,641423),(1024,203842),(1024,647172)])]
def t73 : BT := .nd (blockTree b76) [8,31,992,31744,1015808,1082401,2164802,9741609,17318416,32641156] (blockTree b77)
def b78 : List Row := [([8,31,992,31744,1082401,2164802,4329604,10462505,17318416,32505856],[]),([8,31,992,31744,1082401,2164802,4329604,11512138,17318416,32505856],[]),([8,31,992,31744,1082401,2164802,4329604,17809936,32776456],[(1024,73444)]),([8,31,992,31744,1082401,2164802,4330468,9412872,17318416,32505856],[]),([8,31,992,31744,1082401,2164802,4853892,8659208,17318416,32505856],[]),([8,31,992,31744,1082401,2164802,5214340,8388608,17318416,32505856],[]),([8,31,992,31744,1082401,2164802,5214340,8659208,17318416,32505856],[]),([8,31,992,31744,1082401,2164802,5214340,8659208,17318416,32641156],[]),([8,31,992,31744,1082401,2164802,5214340,8659208,17318416,33047056],[]),([8,31,992,31744,1082401,2164802,5214340,8659208,17333776,32505856],[]),([8,31,992,31744,1082401,2164802,5214340,8659231,17318416,32505856],[]),([8,31,992,31744,1082401,2164802,5214340,8659944,17318416,32505856],[]),([8,31,992,31744,1082401,2164802,5214340,8682760,17318416,32505856],[]),([8,31,992,31744,1082401,2164802,5214340,9412872,17318416,32505856],[]),([8,31,992,31744,1082401,2164802,5214340,9741609,17318416,32505856],[]),([8,31,992,31744,1082401,2164802,5214340,10824010,17318416,32505856],[]),([8,31,992,31744,1082401,2164802,5412005,9412872,17318416,32505856],[]),([8,31,992,31744,1082401,2164802,6263973,8659208,17318416,32505856],[]),([8,31,992,31744,1082401,2164802,8659208,9412872,17318416,32641156],[]),([8,31,992,31744,1082401,2164802,9412872,17318416,32505856,32641156],[]),([8,31,992,31744,1082401,2164802,9412872,33047056],[(1024,640399),(1024,203842)]),([8,31,992,31744,1082401,2164831,4329604,9412872,17318416,32505856],[])]
def b79 : List Row := [([8,31,992,31744,1082401,2194498,4329604,9412872,17318416,32505856],[]),([8,31,992,31744,1082401,2194498,5214340,8659208,17318416,32505856],[]),([8,31,992,31744,1082401,2689090,4329604,8659208,17318416,32505856],[]),([8,31,992,31744,1082401,3115074,4329604,8388608,17318416,32505856],[]),([8,31,992,31744,1082401,3115074,4329604,8659208,17318416,32505856],[]),([8,31,992,31744,1082401,3115074,4329604,8659208,17318416,33047056],[]),([8,31,992,31744,1082401,3115074,4329604,8659208,17318896,32505856],[]),([8,31,992,31744,1082401,3115074,4329604,8659208,32505856,33047056],[]),([8,31,992,31744,1082401,3115074,4329604,8659208,33047056],[(1024,203842),(1024,212998),(1024,213384)]),([8,31,992,31744,1082401,3115074,4329604,8659231,17318416,32505856],[]),([8,31,992,31744,1082401,3115074,4329604,8659944,17318416,32505856],[]),([8,31,992,31744,1082401,3115074,4329604,8682760,17318416,32505856],[]),([8,31,992,31744,1082401,3115074,4329604,9412872,17318416,32505856],[]),([8,31,992,31744,1082401,3115074,4329604,9741609,17318416,32505856],[]),([8,31,992,31744,1082401,3115074,4329604,10824010,17318416,32505856],[]),([8,31,992,31744,1082401,3115074,4329604,11512138,17318416,32505856],[]),([8,31,992,31744,1082401,3115074,4330468,8659208,17318416,32505856],[]),([8,31,992,31744,1082401,3115074,5214340,8659208,17318416,32505856],[]),([8,31,992,31744,1082401,3115074,5412005,8659208,17318416,32505856],[]),([8,31,992,31744,1082401,3115074,8659208,17318416,32505856,32641156],[]),([8,31,992,31744,1082401,3115074,8659208,33047056],[(1024,639375),(1024,203842)]),([8,31,992,31744,1082401,3115103,4329604,8659208,17318416,32505856],[])]
def t74 : BT := .nd (blockTree b78) [8,31,992,31744,1082401,2164831,5214340,8659208,17318416,32505856] (blockTree b79)
def t75 : BT := .nd t73 [8,31,992,31744,1082401,2164802,4329604,9412895,17318416,32505856] t74
def t76 : BT := .nd t72 [8,31,64,1015808,1082401,2164802,4329604,8659208,17333776,32505856] t75
def t77 : BT := .nd t69 [7,31744,1082401,2164802,2164831,4330468,9412872,17318416,32505856] t76
def b80 : List Row := [([8,31,992,31744,1082401,5214340,17318416,32573506],[(1024,69297),(1024,83618)]),([8,31,992,31744,1082401,5214340,17318416,32776456],[(1024,66760),(1024,1222)]),([8,31,992,31744,1083361,2164802,4329604,9412872,17318416,32505856],[]),([8,31,992,31744,1083361,2164802,5214340,8659208,17318416,32505856],[]),([8,31,992,31744,1083361,3115074,4329604,8659208,17318416,32505856],[]),([8,31,992,31744,1606689,2164802,4329604,8659208,17318416,32505856],[]),([8,31,992,31744,2065441,2164802,4329604,8388608,17318416,32505856],[]),([8,31,992,31744,2065441,2164802,4329604,8659208,17318416,32505856],[]),([8,31,992,31744,2065441,2164802,4329604,8659208,17318416,33047056],[]),([8,31,992,31744,2065441,2164802,4329604,8659208,17333776,32505856],[]),([8,31,992,31744,2065441,2164802,4329604,8659208,32505856,33047056],[]),([8,31,992,31744,2065441,2164802,4329604,8659208,33047056],[(1024,5314)]),([8,31,992,31744,2065441,2164802,4329604,8659231,17318416,32505856],[]),([8,31,992,31744,2065441,2164802,4329604,8659944,17318416,32505856],[]),([8,31,992,31744,2065441,2164802,4329604,8682760,17318416,32505856],[]),([8,31,992,31744,2065441,2164802,4329604,9412872,17318416,32505856],[]),([8,31,992,31744,2065441,2164802,4329604,9741609,17318416,32505856],[]),([8,31,992,31744,2065441,2164802,4329604,10462505,17318416,32505856],[]),([8,31,992,31744,2065441,2164802,4329604,10824010,17318416,32505856],[]),([8,31,992,31744,2065441,2164802,4330468,8659208,17318416,32505856],[]),([8,31,992,31744,2065441,2164802,5214340,8659208,17318416,32505856],[]),([8,31,992,31744,2065441,2164802,5412005,8659208,17318416,32505856],[]),([8,31,992,31744,2065441,2164802,6263973,8659208,17318416,32505856],[])]
def b81 : List Row := [([8,31,992,31744,2065441,2164802,8659208,33047056],[(1024,638351),(1024,203842)]),([8,31,992,31744,2065441,2164831,4329604,8659208,17318416,32505856],[]),([8,31,992,31744,2065441,2194498,4329604,8659208,17318416,32505856],[]),([8,31,992,31744,2065441,3115074,4329604,8659208,17318416,32505856],[]),([8,31,992,31744,2164802,4329604,8659208,17809936,32539681],[(1024,204401),(1024,208490),(1024,341616)]),([8,31,992,31744,2164802,5214340,9412872,17318416],[(1024,416428),(1024,88738),(1025,631539)]),([8,31,992,31744,2164802,5214340,17318416,32539681],[(1024,69264),(1024,134809)]),([8,31,992,31744,2164802,5214340,17318416,32776456],[(1024,409230),(1024,81540)]),([8,31,992,31744,3115074,4329604,9412872,17318416],[(1024,201730),(1024,88738),(1025,631539)]),([8,31,992,31744,3115074,5214340,8659208,17318416],[(1024,201730),(1024,88738)]),([8,31,992,31744,4329604,17318416,32539681,32573506],[(1024,213610),(1024,69271),(1025,82679),(1025,213751),(1025,410359)]),([8,31,992,31744,5214340,8659208,17318416,32539681],[(1024,1222),(1024,66760)]),([8,31,992,31744,5214340,8659208,17318416,32573506],[(1024,201730),(1024,81538)]),([8,31,992,31775,1015808,1082401,2164802,4329604,8659208,33047056],[]),([8,31,992,31775,1015808,1082401,2164802,8659208,17318416,32641156],[]),([8,31,992,31775,1082401,2164802,4329604,9412872,17318416,32505856],[]),([8,31,992,31775,1082401,2164802,5214340,8659208,17318416,32505856],[]),([8,31,992,31775,1082401,3115074,4329604,8659208,17318416,32505856],[]),([8,31,992,31775,2065441,2164802,4329604,8659208,17318416,32505856],[]),([8,31,992,524288,1082401,2164802,4329604,8659208,17333776,32505856],[]),([8,31,992,524288,1082401,2164802,4329604,8682760,17318416,32505856],[]),([8,31,992,524288,1082401,2194498,4329604,8659208,17318416,32505856],[])]
def t78 : BT := .nd (blockTree b80) [8,31,992,31744,2065441,2164802,8659208,17318416,32505856,32641156] (blockTree b81)
def b82 : List Row := [([8,31,992,1015808,1082401,2164802,2194498,8659208,17318416,32641156],[]),([8,31,992,1015808,1082401,2164802,4329604,8388608,17333776,32505856],[]),([8,31,992,1015808,1082401,2164802,4329604,8420352,17318416,32505856],[]),([8,31,992,1015808,1082401,2164802,4329604,8659208,8682760,33047056],[]),([8,31,992,1015808,1082401,2164802,4329604,8659208,17333776,32505856],[]),([8,31,992,1015808,1082401,2164802,4329604,8659208,17333776,32641156],[]),([8,31,992,1015808,1082401,2164802,4329604,8659208,17333776,33047056],[]),([8,31,992,1015808,1082401,2164802,4329604,8659231,17333776,32505856],[]),([8,31,992,1015808,1082401,2164802,4329604,8659944,17333776,32505856],[]),([8,31,992,1015808,1082401,2164802,4329604,8682760,17318416,32505856],[]),([8,31,992,1015808,1082401,2164802,4329604,8682760,17318416,32641156],[]),([8,31,992,1015808,1082401,2164802,4329604,8682760,17318896,32505856],[]),([8,31,992,1015808,1082401,2164802,4329604,8682760,17333776,32505856],[]),([8,31,992,1015808,1082401,2164802,4329604,8682760,32505856,33047056],[]),([8,31,992,1015808,1082401,2164802,4329604,8682783,17318416,32505856],[]),([8,31,992,1015808,1082401,2164802,4329604,9412872,17333776,32505856],[]),([8,31,992,1015808,1082401,2164802,4329604,9741609,17333776,32505856],[]),([8,31,992,1015808,1082401,2164802,4329604,10824010,17333776,32505856],[]),([8,31,992,1015808,1082401,2164802,4329604,10845514,17318416,32505856],[]),([8,31,992,1015808,1082401,2164802,4357252,17318416,32776456],[(1024,141028)]),([8,31,992,1015808,1082401,2164802,5214340,8659208,17333776,32505856],[]),([8,31,992,1015808,1082401,2164802,5412005,8659208,17333776,32505856],[])]
def b83 : List Row := [([8,31,992,1015808,1082401,2164802,8659208,8682760,17318416,32641156],[]),([8,31,992,1015808,1082401,2164802,8682760,17318416,32505856,32641156],[]),([8,31,992,1015808,1082401,2164802,8682760,17318416,32641156],[(1024,341616),(1024,205954)]),([8,31,992,1015808,1082401,2164802,8682760,32641156],[(1024,407154),(1024,205954)]),([8,31,992,1015808,1082401,2164831,4329604,8659208,17333776,32505856],[]),([8,31,992,1015808,1082401,2164831,4329604,8682760,17318416,32505856],[]),([8,31,992,1015808,1082401,2194498,4329604,8388608,17318416,32505856],[]),([8,31,992,1015808,1082401,2194498,4329604,8659208,17318416,32505856],[]),([8,31,992,1015808,1082401,2194498,4329604,8659208,17318416,32641156],[]),([8,31,992,1015808,1082401,2194498,4329604,8659208,17318896,32505856],[]),([8,31,992,1015808,1082401,2194498,4329604,8659208,17333776,32505856],[]),([8,31,992,1015808,1082401,2194498,4329604,8659208,32505856,33047056],[]),([8,31,992,1015808,1082401,2194498,4329604,8659231,17318416,32505856],[]),([8,31,992,1015808,1082401,2194498,4329604,8659944,17318416,32505856],[]),([8,31,992,1015808,1082401,2194498,4329604,8682760,17318416,32505856],[]),([8,31,992,1015808,1082401,2194498,4329604,9412872,17318416,32505856],[]),([8,31,992,1015808,1082401,2194498,4329604,9741609,17318416,32505856],[]),([8,31,992,1015808,1082401,2194498,4329604,10824010,17318416,32505856],[]),([8,31,992,1015808,1082401,2194498,4329604,10845514,17318416,32505856],[]),([8,31,992,1015808,1082401,2194498,4330468,8659208,17318416,32505856],[]),([8,31,992,1015808,1082401,2194498,5412005,8659208,17318416,32505856],[]),([8,31,992,1015808,1082401,2194498,8659208,17318416,32505856,32641156],[])]
def t79 : BT := .nd (blockTree b82) [8,31,992,1015808,1082401,2164802,5412005,8682760,17318416,32505856] (blockTree b83)
def t80 : BT := .nd t78 [8,31,992,1015808,1082401,2164802,2194498,4329604,8659208,33047056] t79
def b84 : List Row := [([8,31,992,1015808,1082401,2194498,8659208,32641156],[(1024,405106),(1024,205954)]),([8,31,992,1015808,1082401,2194527,4329604,8659208,17318416,32505856],[]),([8,31,992,1015808,1082401,3115074,4329604,8659208,17333776,32505856],[]),([8,31,992,1015808,1082401,3115074,4329604,8682760,17318416,32505856],[]),([8,31,992,1015808,1082401,4329604,17333776,32573506],[(1024,134828),(1024,69303)]),([8,31,992,1015808,1082401,4329604,17333776,32776456],[(1024,132298),(1024,1222)]),([8,31,992,1015808,1082401,4357252,8659208,17318416,32573506],[(1024,205196)]),([8,31,992,1015808,1083361,2194498,4329604,8659208,17318416,32505856],[]),([8,31,992,1015808,2065441,2164802,4329604,8659208,17333776,32505856],[]),([8,31,992,1015808,2164802,4357252,17318416,32776456],[(1024,201730),(1024,638287)]),([8,31,992,1015808,2194498,4329604,17318416,32539681],[(1024,208518),(1024,69271)]),([8,31,992,1015808,4329604,8682760,17318416,32539681],[(1024,339142),(1024,66760)]),([8,31,992,1015808,4329604,17318416,32539681,32573506],[(1024,69271),(1024,134809),(1025,77559),(1025,208633)]),([8,31,992,1015808,4357252,8659208,17318416,32573506],[(1024,201730),(1024,638287)]),([8,31,992,1015839,1082401,2164802,4329604,8659208,17333776,32505856],[]),([8,31,992,1015839,1082401,2164802,4329604,8682760,17318416,32505856],[]),([8,31,992,1015839,1082401,2194498,4329604,8659208,17318416,32505856],[]),([8,31,992,1082401,2065441,2164802,4329604,8659208,17333776,32505856],[]),([8,31,992,1082401,2065441,2164802,4329604,8682760,17318416,32505856],[]),([8,31,992,1082401,2065441,2194498,4329604,8659208,17318416,32505856],[]),([8,31,992,1082401,2164802,2194498,4329604,9412872,17318416,32505856],[]),([8,31,992,1082401,2164802,3115074,4329604,8682760,17318416,32505856],[])]
def b85 : List Row := [([8,31,992,1082401,2164802,4329604,5214340,8682760,17318416,32505856],[]),([8,31,992,1082401,2164802,4329604,8682760,9412872,17318416,32505856],[]),([8,31,992,1082401,2164802,4329604,9412872,17318416,17333776,32505856],[]),([8,31,992,1082401,2164802,4329604,9412872,33047056],[(1024,636311),(1024,208198)]),([8,31,992,1082401,2164802,4357252,8659208,17809936,32505856],[(1024,205196)]),([8,31,992,1082401,2164802,5214340,8659208,17318416,17333776,32505856],[]),([8,31,992,1082401,2164802,5214340,8659208,17333776],[(1024,408208),(1024,83618)]),([8,31,992,1082401,2164802,5214340,8659208,17333776,32505856],[(1024,83138),(1024,83618),(1024,83684),(1024,67255)]),([8,31,992,1082401,2164802,5214340,17333776],[(1024,69362),(1024,134828),(1024,83618),(1025,69367),(1025,134905),(1025,645881)]),([8,31,992,1082401,2164802,5214340,17333776,32505856],[(1024,134905),(1024,69367)]),([8,31,992,1082401,2164802,8682760,17318416,32641156],[(1024,407161),(1024,213610)]),([8,31,992,1082401,2164802,8682760,32641156],[(1024,206449),(1024,341616),(1024,213610),(1025,343667),(1025,206449)]),([8,31,992,1082401,2164802,9412872,33047056],[(1024,204172),(1024,636303),(1024,208198),(1025,412409),(1025,204172)]),([8,31,992,1082401,2194498,3115074,4329604,8659208,17318416,32505856],[]),([8,31,992,1082401,2194498,4329604,5214340,8659208,17318416,32505856],[]),([8,31,992,1082401,2194498,4329604,8659208,9412872,17318416,32505856],[]),([8,31,992,1082401,2194498,4329604,9412872,17318416,32505856],[]),([8,31,992,1082401,2194498,8659208,17318416,32641156],[(1024,405113),(1024,208490)]),([8,31,992,1082401,2194498,8659208,32641156],[(1024,206444),(1024,339568),(1024,208490),(1025,343665),(1025,641785)]),([8,31,992,1082401,3115074,4329604,8659208,8682760,17318416,32505856],[]),([8,31,992,1082401,3115074,4329604,8659208,17318416,17333776,32505856],[]),([8,31,992,1082401,3115074,4329604,8659208,33047056],[(1024,634263),(1024,208198)])]
def t81 : BT := .nd (blockTree b84) [8,31,992,1082401,2164802,4329604,5214340,8659208,17333776,32505856] (blockTree b85)
def b86 : List Row := [([8,31,992,1082401,3115074,8659208,33047056],[(1024,204172),(1024,634255),(1024,208198),(1025,407289),(1025,204178)]),([8,31,992,1082401,5214340,8659208,17333776],[(1024,1222),(1024,66760),(1024,82594),(1025,132793),(1025,67255),(1025,645817),(1025,69367)]),([8,31,992,1082401,5214340,8659208,17333776,32505856],[(1024,132298),(1024,1222),(1025,3270)]),([8,31,992,1113121,2164802,4329604,8659208,17809936,32505856],[(1024,205132),(1024,416367)]),([8,31,992,1113121,2164802,9412872,17318416,32505856],[(1024,776526),(1024,203842)]),([8,31,992,1113121,3115074,8659208,17318416,32505856],[(1024,204108),(1024,213318)]),([8,31,992,2065441,2164802,4329604,8659208,17318416,17333776,32505856],[]),([8,31,992,2065441,2164802,4329604,8659208,17333776,32505856],[(1024,15554),(1024,67255)]),([8,31,992,2065441,2164802,4329604,17333776,32505856],[(1024,134905),(1024,69367)]),([8,31,992,2065441,4329604,8659208,17333776,32505856],[(1024,132793),(1024,1222),(1025,3283)]),([8,31,992,2164802,4357252,9412872,17318416,32505856],[(1024,202060),(1024,638287)]),([8,31,992,2164802,5214340,8659208,17318416,17333776],[(1024,409260),(1024,81570),(1025,132793),(1025,134905)]),([8,31,992,2194498,4329604,17318416,32505856,32539681],[(1024,69271),(1024,134809),(1025,69367),(1025,410359)]),([8,31,992,3115074,4329604,5412005,17318416,32505856],[(1024,205136),(1024,134905),(1025,408178)]),([8,31,992,3115074,4329604,11512138,17318416,32505856],[(1024,208198),(1024,634191),(1025,204179)]),([8,31,992,3115074,4329604,17318416,32505856,32539681],[(1024,205136),(1024,69271),(1025,69367)]),([8,31,992,3115074,4357252,8659208,17318416,32505856],[(1024,202060),(1024,212296)]),([8,31,31744,524288,1082401,2164802,4329604,8659208,17318896,32505856],[]),([8,31,31744,524288,1082401,2164802,4329604,8659944,17318416,32505856],[]),([8,31,31744,524288,1082401,2164802,4330468,8659208,17318416,32505856],[]),([8,31,31744,524288,1083361,2164802,4329604,8659208,17318416,32505856],[]),([8,31,31744,980925,1015808,1082401,4329604,17318416],[(1024,5314),(1024,68823)])]
def b87 : List Row := [([8,31,31744,1015808,1082401,1083361,2164802,8659208,17318416,32641156],[]),([8,31,31744,1015808,1082401,2097216,4329604,8659208,17318416,32505856],[]),([8,31,31744,1015808,1082401,2164802,4329604,4330468,8659208,33047056],[]),([8,31,31744,1015808,1082401,2164802,4329604,8388608,17318896,32505856],[]),([8,31,31744,1015808,1082401,2164802,4329604,8389600,17318416,32505856],[]),([8,31,31744,1015808,1082401,2164802,4329604,8659208,8659944,33047056],[]),([8,31,31744,1015808,1082401,2164802,4329604,8659208,17318416,32505920],[]),([8,31,31744,1015808,1082401,2164802,4329604,8659208,17318480,32505856],[]),([8,31,31744,1015808,1082401,2164802,4329604,8659208,17318896,32505856],[]),([8,31,31744,1015808,1082401,2164802,4329604,8659208,17318896,32641156],[]),([8,31,31744,1015808,1082401,2164802,4329604,8659208,17318896,33047056],[]),([8,31,31744,1015808,1082401,2164802,4329604,8659208,32505856,33047536],[]),([8,31,31744,1015808,1082401,2164802,4329604,8659208,32506848,33047056],[]),([8,31,31744,1015808,1082401,2164802,4329604,8659208,33047056,33047536],[]),([8,31,31744,1015808,1082401,2164802,4329604,8659231,17318896,32505856],[]),([8,31,31744,1015808,1082401,2164802,4329604,8659272,17318416,32505856],[]),([8,31,31744,1015808,1082401,2164802,4329604,8659944,17318416,32505856],[]),([8,31,31744,1015808,1082401,2164802,4329604,8659944,17318896,32505856],[]),([8,31,31744,1015808,1082401,2164802,4329604,8659944,17333776,32505856],[]),([8,31,31744,1015808,1082401,2164802,4329604,8659944,32505856,33047056],[]),([8,31,31744,1015808,1082401,2164802,4329604,8682760,17318896,32505856],[]),([8,31,31744,1015808,1082401,2164802,4329604,9412872,17318896,32505856],[])]
def t82 : BT := .nd (blockTree b86) [8,31,31744,1015808,1082401,1083361,2164802,4329604,8659208,33047056] (blockTree b87)
def t83 : BT := .nd t81 [8,31,992,1082401,3115074,4329604,8682760,17318416,32505856] t82
def t84 : BT := .nd t80 [8,31,992,1015808,1082401,2194498,8659208,17318416,32641156] t83
def b88 : List Row := [([8,31,31744,1015808,1082401,2164802,4329604,9742313,17318416,32505856],[]),([8,31,31744,1015808,1082401,2164802,4329604,10824010,17318896,32505856],[]),([8,31,31744,1015808,1082401,2164802,4329668,8659208,17318416,32505856],[]),([8,31,31744,1015808,1082401,2164802,4330468,8388608,17318416,32505856],[]),([8,31,31744,1015808,1082401,2164802,4330468,8659208,17318416,32505856],[]),([8,31,31744,1015808,1082401,2164802,4330468,8659208,17318416,32641156],[]),([8,31,31744,1015808,1082401,2164802,4330468,8659208,17318416,33047056],[]),([8,31,31744,1015808,1082401,2164802,4330468,8659208,17318896,32505856],[]),([8,31,31744,1015808,1082401,2164802,4330468,8659208,17333776,32505856],[]),([8,31,31744,1015808,1082401,2164802,4330468,8659208,32505856,33047056],[]),([8,31,31744,1015808,1082401,2164802,4330468,8659208,33047056],[]),([8,31,31744,1015808,1082401,2164802,4330468,8659231,17318416,32505856],[]),([8,31,31744,1015808,1082401,2164802,4330468,8659944,17318416,32505856],[]),([8,31,31744,1015808,1082401,2164802,4330468,8682760,17318416,32505856],[]),([8,31,31744,1015808,1082401,2164802,4330468,9412872,17318416,32505856],[]),([8,31,31744,1015808,1082401,2164802,4330468,9741609,17318416,32505856],[]),([8,31,31744,1015808,1082401,2164802,4330468,10824010,17318416,32505856],[]),([8,31,31744,1015808,1082401,2164802,5214340,8659208,17318896,32505856],[]),([8,31,31744,1015808,1082401,2164802,5214340,8659944,17318416,32505856],[]),([8,31,31744,1015808,1082401,2164802,5412005,8659208,17318896,32505856],[]),([8,31,31744,1015808,1082401,2164802,5412005,8659944,17318416,32505856],[]),([8,31,31744,1015808,1082401,2164802,5412837,8659208,17318416,32505856],[]),([8,31,31744,1015808,1082401,2164802,8659208,8659944,17318416,32641156],[])]
def b89 : List Row := [([8,31,31744,1015808,1082401,2164802,8659208,17318416,32505856,32642020],[]),([8,31,31744,1015808,1082401,2164802,8659208,17318416,32506848,32641156],[]),([8,31,31744,1015808,1082401,2164802,8659208,17318416,32641156,32642020],[]),([8,31,31744,1015808,1082401,2164802,8659208,17318896,32505856,32641156],[]),([8,31,31744,1015808,1082401,2164802,8659208,17318896,32641156],[(1024,206156)]),([8,31,31744,1015808,1082401,2164802,8659944,17318416,32505856,32641156],[]),([8,31,31744,1015808,1082401,2164802,10824010,32641156],[(1024,760964),(1024,5314),(1025,1222),(1025,67321)]),([8,31,31744,1015808,1082401,2164802,10824010,33047056],[(1024,762948),(1024,5314),(1025,1222),(1025,132857)]),([8,31,31744,1015808,1082401,2164802,21648020,32641156],[(1024,134888),(1024,5314),(1025,67321),(1025,640659)]),([8,31,31744,1015808,1082401,2164802,21648020,33047056],[(1024,69354),(1024,5314),(1025,132857)]),([8,31,31744,1015808,1082401,2164831,4329604,8659208,17318896,32505856],[]),([8,31,31744,1015808,1082401,2164831,4330468,8659208,17318416,32505856],[]),([8,31,31744,1015808,1082401,2194498,4330468,8659208,17318416,32505856],[]),([8,31,31744,1015808,1082401,3115074,4329604,8659208,17318896,32505856],[]),([8,31,31744,1015808,1082401,4329604,8659944,17318416,32573506],[(1024,83618),(1024,146082),(1024,204866),(1024,204930),(1024,205196),(1024,205425)]),([8,31,31744,1015808,1082401,4329604,10824010,32573506],[(1024,221316),(1024,5314),(1025,67321)]),([8,31,31744,1015808,1082401,4329604,16236015,32573506],[(1024,221316),(1024,5314)]),([8,31,31744,1015808,1082401,4329604,17318416,32505920],[(1024,66775),(1024,132313)]),([8,31,31744,1015808,1082401,4329604,17318416,32573506],[(1024,5314),(1024,68823)]),([8,31,31744,1015808,1082401,4329604,17333776,32573506],[(1024,5314),(1024,68823),(1025,416505)]),([8,31,31744,1015808,1082401,4329604,18400817,32573506],[(1024,134361),(1024,5314),(1025,678649)]),([8,31,31744,1015808,1082401,4329604,21648020,32573506],[(1024,134361),(1024,5314),(1025,67321)])]
def t85 : BT := .nd (blockTree b88) [8,31,31744,1015808,1082401,2164802,8659208,17318416,17318896,32641156] (blockTree b89)
def b90 : List Row := [([8,31,31744,1015808,1082401,5412005,17318416,32573506],[(1024,68823),(1024,5314),(1025,672503),(1025,678649)]),([8,31,31744,1015808,1082401,10824010,17318416,32573506],[(1024,219204),(1024,5314),(1025,132857),(1025,672503)]),([8,31,31744,1015808,1082401,17318416,21648020,32573506],[(1024,68823),(1024,5314),(1025,132857),(1025,341391)]),([8,31,31744,1015808,1082401,17318416,29224827,32573506],[(1024,219204),(1024,5314)]),([8,31,31744,1015808,1082465,2164802,4329604,8659208,17318416,32505856],[]),([8,31,31744,1015808,1083361,2164802,4329604,8388608,17318416,32505856],[]),([8,31,31744,1015808,1083361,2164802,4329604,8659208,17318416,32505856],[]),([8,31,31744,1015808,1083361,2164802,4329604,8659208,17318896,32505856],[]),([8,31,31744,1015808,1083361,2164802,4329604,8659208,17333776,32505856],[]),([8,31,31744,1015808,1083361,2164802,4329604,8659208,32505856,33047056],[]),([8,31,31744,1015808,1083361,2164802,4329604,8659231,17318416,32505856],[]),([8,31,31744,1015808,1083361,2164802,4329604,8659944,17318416,32505856],[]),([8,31,31744,1015808,1083361,2164802,4329604,8682760,17318416,32505856],[]),([8,31,31744,1015808,1083361,2164802,4329604,9412872,17318416,32505856],[]),([8,31,31744,1015808,1083361,2164802,4329604,9741609,17318416,32505856],[]),([8,31,31744,1015808,1083361,2164802,4329604,9742313,17318416,32505856],[]),([8,31,31744,1015808,1083361,2164802,4329604,10824010,17318416,32505856],[]),([8,31,31744,1015808,1083361,2164802,4330468,8659208,17318416,32505856],[]),([8,31,31744,1015808,1083361,2164802,5214340,8659208,17318416,32505856],[]),([8,31,31744,1015808,1083361,2164802,5412005,8659208,17318416,32505856],[]),([8,31,31744,1015808,1083361,2164802,5412837,8659208,17318416,32505856],[]),([8,31,31744,1015808,1083361,2164802,8659208,17318416,32505856,32641156],[])]
def b91 : List Row := [([8,31,31744,1015808,1083361,2194498,4329604,8659208,17318416,32505856],[]),([8,31,31744,1015808,1083361,4329604,17318416,32573506],[(1024,5794),(1024,69303)]),([8,31,31744,1015808,2065441,2164802,4329604,8659208,17318896,32505856],[]),([8,31,31744,1015808,2065441,2164802,4329604,8659944,17318416,32505856],[]),([8,31,31744,1015808,2065441,2164802,4330468,8659208,17318416,32505856],[]),([8,31,31744,1015808,2065441,4329604,17318416,32573506],[(1024,5314),(1024,68823)]),([8,31,31744,1015808,2164802,4329604,17318896,32539681],[(1024,641670),(1024,69271)]),([8,31,31744,1015808,2164802,4329604,17318896,32776456],[(1024,136836),(1024,201730)]),([8,31,31744,1015808,2164802,4330468,8659208,17318416,32539681],[(1024,67206),(1024,204401),(1024,208518)]),([8,31,31744,1015808,2164802,4330468,9412872,17318416],[(1024,399020),(1024,71330),(1025,342643)]),([8,31,31744,1015808,2164802,4330468,17318416,32539681],[(1024,69254),(1024,134809)]),([8,31,31744,1015808,2164802,4330468,17318416,32776456],[(1024,71300),(1024,201730)]),([8,31,31744,1015808,2164802,5214340,8659208,17318896],[(1024,416428),(1024,88738),(1025,631539)]),([8,31,31744,1015808,2164802,5215204,8659208,17318416],[(1024,399020),(1024,71330)]),([8,31,31744,1015808,2164802,5412005,21648020,32505856],[(1024,3698),(1024,5314)]),([8,31,31744,1015808,2164802,8659208,17318416,21648372],[(1024,71330),(1024,201730),(1025,134905)]),([8,31,31744,1015808,2164802,8659208,17318896,21648020],[(1024,640399),(1024,88738)]),([8,31,31744,1015808,2164802,8659208,17318896,21648372],[(1024,88738),(1024,201730),(1025,134905)]),([8,31,31744,1015808,3115074,4329604,8659208,17318896],[(1024,201730),(1024,88738),(1025,342641),(1025,631539)]),([8,31,31744,1015808,3115074,4330468,8659208,17318416],[(1024,201730),(1024,71330),(1025,83159),(1025,214423)]),([8,31,31744,1015808,4329604,5412005,17318416,32573506],[(1024,5314),(1024,134361)]),([8,31,31744,1015808,4329604,8659944,17318416,32573506],[(1024,201730),(1024,638287)])]
def t86 : BT := .nd (blockTree b90) [8,31,31744,1015808,1083361,2164831,4329604,8659208,17318416,32505856] (blockTree b91)
def t87 : BT := .nd t85 [8,31,31744,1015808,1082401,5214340,17318416,32573506] t86
def b92 : List Row := [([8,31,31744,1015808,4329604,17318416,18400817,32573506],[(1024,5314),(1024,68823),(1025,341391)]),([8,31,31744,1015808,4329604,17318416,32472030,32573506],[(1024,5314),(1024,68823)]),([8,31,31744,1015808,4329604,17318416,32539681,32573506],[(1024,5314),(1024,69271),(1025,333561)]),([8,31,31744,1015808,4329604,17318416,32573506,32844106],[(1024,5314),(1024,333004)]),([8,31,31744,1015839,1082401,2164802,4329604,8659208,17318896,32505856],[]),([8,31,31744,1015839,1082401,2164802,4329604,8659944,17318416,32505856],[]),([8,31,31744,1015839,1082401,2164802,4330468,8659208,17318416,32505856],[]),([8,31,31744,1015839,1082401,4329604,17318416,32573506],[(1024,632017),(1024,68823),(1025,82679)]),([8,31,31744,1015839,1083361,2164802,4329604,8659208,17318416,32505856],[]),([8,31,31744,1016800,2164802,4329604,9412872,17318416],[(1024,631812),(1024,88738)]),([8,31,31744,1016800,2164802,5214340,8659208,17318416],[(1024,632017),(1024,88738)]),([8,31,31744,1047552,1082401,4329604,17318416,32573506],[(1024,5314),(1024,68823),(1025,140911),(1025,410359)]),([8,31,31744,1048575,1082401,2164802,5214340,17318416],[(1024,5314),(1024,68817)]),([8,31,31744,1048575,2065441,2164802,4329604,17318416],[(1024,3281),(1024,5314)]),([8,31,31744,1082401,1083361,2164802,4329604,9412872,17318416,32505856],[]),([8,31,31744,1082401,1083361,2164802,5214340,8659208,17318416,32505856],[]),([8,31,31744,1082401,2065441,2164802,4329604,8659944,17318416,32505856],[]),([8,31,31744,1082401,2065441,2164802,4330468,8659208,17318416,32505856],[]),([8,31,31744,1082401,2065441,4329604,17318416,32573506],[(1024,632017),(1024,5314),(1025,672503)]),([8,31,31744,1082401,2164802,3115074,4329604,8659208,17318896,32505856],[]),([8,31,31744,1082401,2164802,3115074,4329604,8659944,17318416,32505856],[]),([8,31,31744,1082401,2164802,3115074,4330468,8659208,17318416,32505856],[])]
def b93 : List Row := [([8,31,31744,1082401,2164802,4329604,5214340,8659944,17318416,32505856],[]),([8,31,31744,1082401,2164802,4329604,8659944,9412872,17318416,32505856],[]),([8,31,31744,1082401,2164802,4329604,9412872,17318416,17318896,32505856],[]),([8,31,31744,1082401,2164802,4329604,9412872,17318416,32505856,32506848],[]),([8,31,31744,1082401,2164802,4329604,9412872,33047056],[(1024,632017),(1024,5314)]),([8,31,31744,1082401,2164802,4330468,5214340,8659208,17318416,32505856],[]),([8,31,31744,1082401,2164802,4330468,8659208,9412872,17318416,32505856],[]),([8,31,31744,1082401,2164802,4330468,9412872,17318416,32505856],[]),([8,31,31744,1082401,2164802,5214340,8659208,8659944,17318416,32505856],[]),([8,31,31744,1082401,2164802,5214340,8659208,17318416,17318896,32505856],[]),([8,31,31744,1082401,2164802,5214340,8659208,17318416,32505856,32506848],[]),([8,31,31744,1082401,2164802,5214340,8659944,17318416,32505856],[(1024,640697),(1024,204930)]),([8,31,31744,1082401,2164802,5214340,16236015,32505856],[(1024,778372),(1024,5314)]),([8,31,31744,1082401,2164802,5214340,17318416,32505856],[(1024,5314),(1024,68817)]),([8,31,31744,1082401,2164802,5214340,17318416,32573506],[(1024,5314),(1024,68817),(1025,1702)]),([8,31,31744,1082401,2164802,5214340,17318416,32641156],[(1024,5314),(1024,134905),(1025,67319),(1025,416505)]),([8,31,31744,1082401,2164802,5214340,17333776,32505856],[(1024,5314),(1024,68817),(1025,211345),(1025,416505)]),([8,31,31744,1082401,2164802,5214340,18400817,32505856],[(1024,134905),(1024,5314),(1025,1222)]),([8,31,31744,1082401,2164802,6263973,17318416,32505856],[(1024,68817),(1024,5314),(1025,1233)]),([8,31,31744,1082401,2164802,9412872,33047056],[(1024,72898),(1024,204172),(1024,333004),(1025,66760),(1025,132793),(1025,1222),(1025,204172)]),([8,31,31744,1082401,2164802,17318416,28340091,32505856],[(1024,213060),(1024,5314)]),([8,31,31744,1082401,2165730,4329604,8659208,17809936,32505856],[(1024,341190)])]
def t88 : BT := .nd (blockTree b92) [8,31,31744,1082401,2164802,4329604,4330468,9412872,17318416,32505856] (blockTree b93)
def b94 : List Row := [([8,31,31744,1082401,3115074,4329604,8659208,17318416,17318896,32505856],[]),([8,31,31744,1082401,3115074,4329604,8659208,17318416,32505856,32506848],[]),([8,31,31744,1082401,3115074,4329604,8659208,17318896,32505856],[(1024,206160),(1024,206226)]),([8,31,31744,1082401,3115074,4329604,17318896,32505856],[(1024,69367),(1024,134905)]),([8,31,31744,1082401,3115074,5214340,17318416,32505856],[(1024,5314),(1024,68817),(1025,208499),(1025,645881)]),([8,31,31744,1082401,3115074,8659208,17318896,32505856],[(1024,776260),(1024,203842)]),([8,31,31744,1082401,4329604,5214340,17318416,32573506],[(1024,5314),(1024,134361),(1025,67319)]),([8,31,31744,1082401,4329604,17318416,32506848,32573506],[(1024,68823),(1024,134361),(1025,82679),(1025,410359)]),([8,31,31744,1082401,4329604,17318416,32538623,32573506],[(1024,213610),(1024,5314)]),([8,31,31744,1082401,5214340,8659208,17318416,32573506],[(1024,632017),(1024,5314)]),([8,31,31744,1082401,5214340,17318416,31389629,32505856],[(1024,69367),(1024,5314)]),([8,31,31744,1082401,5214340,17318416,32505856,32573506],[(1024,5314),(1024,68817)]),([8,31,31744,1082401,5214340,17318416,32573506],[(1024,5314),(1024,68817),(1024,134361),(1025,645881),(1025,1766),(1025,69367),(1025,407287)]),([8,31,31744,1083361,2065441,2164802,4329604,8659208,17318416,32505856],[]),([8,31,31744,1083361,2164802,3115074,4329604,8659208,17318416,32505856],[]),([8,31,31744,1083361,2164802,4329604,5214340,8659208,17318416,32505856],[]),([8,31,31744,1083361,2164802,4329604,8659208,9412872,17318416,32505856],[]),([8,31,31744,1083361,2164802,4329604,9412872,17318416,32505856],[]),([8,31,31744,1083361,2164802,5214340,8659208,17318416,32505856],[(1024,5794)]),([8,31,31744,1083361,2164802,5214340,17318416,32505856],[(1024,69367),(1024,134905)]),([8,31,31744,1083361,2164802,9412872,17318416,32505856],[(1024,201794),(1024,640399)]),([8,31,31744,1083361,4329604,17318416,32505856,32573506],[(1024,3690),(1024,69303),(1025,82679),(1025,410359)])]
def b95 : List Row := [([8,31,31744,2065441,2164802,4329604,4330468,8659208,17318416,32505856],[]),([8,31,31744,2065441,2164802,4329604,8659208,8659944,17318416,32505856],[]),([8,31,31744,2065441,2164802,4329604,8659208,17318416,17318896,32505856],[]),([8,31,31744,2065441,2164802,4329604,8659208,17318416,32505856,32506848],[]),([8,31,31744,2065441,2164802,4329604,8659208,33047056],[(1024,632017),(1024,5314)]),([8,31,31744,2065441,2164802,4329604,8659944,17318416,32505856],[(1024,67255),(1024,204930)]),([8,31,31744,2065441,2164802,4329604,16236015,32505856],[(1024,778372),(1024,3281)]),([8,31,31744,2065441,2164802,4329604,17318416,32505856],[(1024,3281),(1024,5314)]),([8,31,31744,2065441,2164802,4329604,17318416,32573506],[(1024,3281),(1024,5314)]),([8,31,31744,2065441,2164802,4329604,17318416,32641156],[(1024,3281),(1024,5314),(1025,416505),(1025,640659)]),([8,31,31744,2065441,2164802,4329604,17318416,33047056],[(1024,3281),(1024,5314)]),([8,31,31744,2065441,2164802,4329604,17333776,32505856],[(1024,3281),(1024,5314),(1025,211281),(1025,416505)]),([8,31,31744,2065441,2164802,4329604,21648020,32505856],[(1024,3281),(1024,5314),(1025,66760),(1025,640659)]),([8,31,31744,2065441,2164802,4330468,8659208,17318416,32505856],[]),([8,31,31744,2065441,2164802,4330468,17318416,32505856],[(1024,69367),(1024,134905)]),([8,31,31744,2065441,2164802,5214340,17318416,32505856],[(1024,5314),(1024,69367)]),([8,31,31744,2065441,2164802,5412005,17318416,32505856],[(1024,69367),(1024,5314),(1025,672503)]),([8,31,31744,2065441,2164802,6263973,17318416,32505856],[(1024,69367),(1024,5314),(1025,1235)]),([8,31,31744,2065441,2164802,8659208,33047056],[(1024,72898),(1024,204172),(1024,333004),(1025,66760),(1025,132793),(1025,204172)]),([8,31,31744,2065441,2164802,8659944,17318416,32505856],[(1024,776260),(1024,203842)]),([8,31,31744,2065441,2164802,10824010,17318416,32505856],[(1024,776260),(1024,5314),(1025,132298),(1025,672503)]),([8,31,31744,2065441,2164802,17318416,21648020,32505856],[(1024,3281),(1024,5314),(1025,132298)])]
def t89 : BT := .nd (blockTree b94) [8,31,31744,1113121,2164802,8659944,17318416,32505856] (blockTree b95)
def t90 : BT := .nd t88 [8,31,31744,1082401,2165730,5214340,8659208,17318416] t89
def t91 : BT := .nd t87 [8,31,31744,1015808,4329604,10824010,17318416,32573506] t90
def t92 : BT := .nd t84 [8,31,31744,1015808,1082401,2164802,4329604,9741609,17318896,32505856] t91
def t93 : BT := .nd t77 [8,31,992,31744,1082401,4329604,8659208,17809936,32573506] t92
def b96 : List Row := [([8,31,31744,2065441,3115074,4329604,17318416,32505856],[(1024,3280),(1024,5314),(1025,208499)]),([8,31,31744,2065441,4329604,17318416,31389629,32505856],[(1024,3281),(1024,5314)]),([8,31,31744,2065441,4329604,17318416,32505856,32573506],[(1024,3281),(1024,5314)]),([8,31,31744,2164802,4329604,6263973,17318416,32505856],[(1024,3281),(1024,5314),(1025,66770)]),([8,31,31744,2164802,4329604,9412872,17318416,32573506],[(1024,631812),(1024,5314)]),([8,31,31744,2164802,4329604,17318416,31488990,32505856],[(1024,212996),(1024,5314)]),([8,31,31744,2164802,4329604,17318416,32505856,32540641],[(1024,3690),(1024,69271),(1025,69367),(1025,407287)]),([8,31,31744,2164802,4330468,9412872,17318416,32505856],[(1024,201730),(1024,638287)]),([8,31,31744,2164802,4330468,17318416,32505856,32539681],[(1024,69226),(1024,134809),(1025,69367),(1025,213751),(1025,407287)]),([8,31,31744,2164802,5214340,5215204,8659208,17318416],[(1024,401068),(1024,73378),(1025,69367)]),([8,31,31744,2164802,5214340,5412005,17318416,32505856],[(1024,5314),(1024,134905)]),([8,31,31744,2164802,5214340,6263973,17318416,32505856],[(1024,5314),(1024,134905),(1025,66771)]),([8,31,31744,2164802,5214340,8659208,17318416,17318896],[(1024,201730),(1024,81570),(1025,134905)]),([8,31,31744,2164802,5214340,8659208,17318416,32573506],[(1024,632471),(1024,5314),(1025,1702)]),([8,31,31744,2164802,5214340,8659944,17318416,32505856],[(1024,201730),(1024,638287)]),([8,31,31744,2164802,5214340,10824010,17318416,32505856],[(1024,5314),(1024,333004),(1025,132298)]),([8,31,31744,2164802,5214340,17318416,18400817,32505856],[(1024,5314),(1024,68817),(1025,132298)]),([8,31,31744,2164802,5214340,17318416,32472030,32505856],[(1024,68817),(1024,5314)]),([8,31,31744,2164802,5214340,17318416,32505856,32539681],[(1024,5314),(1024,68817),(1025,69367),(1025,333561),(1025,407287)]),([8,31,31744,3115074,4329604,8659208,17318896,32505856],[(1024,201730),(1024,212303)]),([8,31,31744,5214340,8659208,17318416,32573506],[(1024,632017),(1024,5314),(1024,201730),(1025,1702),(1025,333484)]),([8,31,31775,1015808,1082401,2164802,4329604,8659208,17318896,32505856],[]),([8,31,31775,1015808,1082401,2164802,4329604,8659944,17318416,32505856],[])]
def b97 : List Row := [([8,31,31775,1015808,1082401,4329604,17318416,32573506],[(1024,400588),(1024,68823),(1025,77559)]),([8,31,31775,1015808,1083361,2164802,4329604,8659208,17318416,32505856],[]),([8,31,31775,1082401,2164802,5214340,17318416,32505856],[(1024,400588),(1024,68817),(1025,69367),(1025,77009)]),([8,31,31775,2065441,2164802,4329604,17318416,32505856],[(1024,333004),(1024,3281),(1025,11473),(1025,69367)]),([8,31,1015808,1047552,1082401,4329604,17318416,32573506],[(1024,5314),(1024,68823),(1025,5456),(1025,333456)]),([8,31,1015808,1048575,1082401,2164802,4329604,17333776],[(1024,134348),(1024,5314)]),([8,31,1015808,1082401,1083361,2164802,4329604,8659208,17333776,32505856],[]),([8,31,1015808,1082401,1083361,2164802,4329604,8682760,17318416,32505856],[]),([8,31,1015808,1082401,1083361,2194498,4329604,8659208,17318416,32505856],[]),([8,31,1015808,1082401,2164802,2194498,4329604,8659208,17318896,32505856],[]),([8,31,1015808,1082401,2164802,2194498,4329604,8659944,17318416,32505856],[]),([8,31,1015808,1082401,2164802,2194498,4330468,8659208,17318416,32505856],[]),([8,31,1015808,1082401,2164802,4329604,4330468,8659208,17333776,32505856],[]),([8,31,1015808,1082401,2164802,4329604,4330468,8682760,17318416,32505856],[]),([8,31,1015808,1082401,2164802,4329604,8659208,8659944,17333776,32505856],[]),([8,31,1015808,1082401,2164802,4329604,8659208,8682760,17318896,32505856],[]),([8,31,1015808,1082401,2164802,4329604,8659208,17318896,17333776,32505856],[]),([8,31,1015808,1082401,2164802,4329604,8659208,17333776,32505856,32506848],[]),([8,31,1015808,1082401,2164802,4329604,8659944,8682760,17318416,32505856],[]),([8,31,1015808,1082401,2164802,4329604,8659944,17318416,17333776,32505856],[]),([8,31,1015808,1082401,2164802,4329604,8659944,17333776,32505856],[(1024,408247),(1024,636944),(1024,204866)]),([8,31,1015808,1082401,2164802,4329604,8682760,17318416,17318896,32505856],[])]
def t94 : BT := .nd (blockTree b96) [8,31,31775,1015808,1082401,2164802,4330468,8659208,17318416,32505856] (blockTree b97)
def b98 : List Row := [([8,31,1015808,1082401,2164802,4329604,8682760,17318896,32505856],[(1024,407191)]),([8,31,1015808,1082401,2164802,4329604,16220655,32505856],[(1024,208004),(1024,5314)]),([8,31,1015808,1082401,2164802,4329604,17333776,32505856],[(1024,134348),(1024,5314)]),([8,31,1015808,1082401,2164802,4329604,17333776,32573506],[(1024,134905),(1024,5314),(1025,1702)]),([8,31,1015808,1082401,2164802,4329604,17333776,33047056],[(1024,333004),(1024,5314),(1025,132857),(1025,645881)]),([8,31,1015808,1082401,2164802,5214340,17333776,32505856],[(1024,5314),(1024,69367),(1025,208499),(1025,645881)]),([8,31,1015808,1082401,2164802,5412005,17333776,32505856],[(1024,69367),(1024,5314),(1025,1222)]),([8,31,1015808,1082401,2164802,8682760,17318416,32641156],[(1024,333004),(1024,5314)]),([8,31,1015808,1082401,2164802,8682760,32641156],[(1024,140482),(1024,206449),(1024,332932),(1025,206449),(1025,1222),(1025,67257),(1025,132298)]),([8,31,1015808,1082401,2164802,17333776,29224827,32505856],[(1024,776260),(1024,5314)]),([8,31,1015808,1082401,2165730,4329604,8659208,17333776],[(1024,415946),(1024,88258)]),([8,31,1015808,1082401,2165730,4357252,8659208,17318416,32505856],[(1024,641226)]),([8,31,1015808,1082401,2194498,4329604,4330468,8659208,17318416,32505856],[]),([8,31,1015808,1082401,2194498,4329604,8659208,17318416,32505856,32506848],[]),([8,31,1015808,1082401,2194498,4329604,17333776,32505856],[(1024,134348),(1024,5314),(1025,211281),(1025,211345),(1025,416505)]),([8,31,1015808,1082401,2194498,4330468,8659208,17318416,32505856],[(1024,204399),(1024,203906),(1024,208518)]),([8,31,1015808,1082401,2194498,4330468,8659208,32505856],[(1024,203906),(1024,208498)]),([8,31,1015808,1082401,2194498,4330468,17318416,32505856],[(1024,69367),(1024,134905)]),([8,31,1015808,1082401,4329604,8659208,17333776,32573506],[(1024,400588),(1024,5314)]),([8,31,1015808,1082401,4329604,17318416,17333776,32573506],[(1024,333004),(1024,5314),(1025,132857)]),([8,31,1015808,1082401,4329604,17318416,32506848,32573506],[(1024,68823),(1024,134361),(1025,77559),(1025,333456)]),([8,31,1015808,1082401,4329604,17318416,32573506,33522687],[(1024,208198),(1024,5314)])]
def b99 : List Row := [([8,31,1015808,1082401,4329604,17333776,32505856,32573506],[(1024,5314),(1024,69303),(1025,333561)]),([8,31,1015808,1082401,4329604,17333776,32573506],[(1024,5314),(1024,68823),(1024,134348),(1025,416505),(1025,1766),(1025,69367),(1025,641785)]),([8,31,1015808,1083361,2164802,2194498,4329604,8659208,17318416,32505856],[]),([8,31,1015808,1083361,2194498,4329604,8659208,17318416,32505856],[(1024,202351),(1024,201858)]),([8,31,1015808,1083361,2194498,4329604,8659208,32505856],[(1024,201858),(1024,208496)]),([8,31,1015808,1083361,2194498,4329604,17318416,32505856],[(1024,69367),(1024,134905)]),([8,31,1015808,1113121,2164802,4329604,8659208,17318896],[(1024,206156),(1024,88738)]),([8,31,1015808,1113121,2164802,8659208,17318896],[(1024,88738),(1024,204108),(1024,350892),(1025,669431),(1025,67255)]),([8,31,1015808,1113121,2164802,8659208,17318896,32505856],[(1024,640326),(1024,203842)]),([8,31,1015808,1113121,2164802,8659944,17318416,32505856],[(1024,776518),(1024,203842)]),([8,31,1015808,1113121,2165730,4329604,8659208,17318416],[(1024,415942),(1024,88258)]),([8,31,1015808,1113121,2165730,4329604,8659208,17318416,32505856],[(1024,641226)]),([8,31,1015808,2065441,2164802,4329604,17333776,32505856],[(1024,5314),(1024,69367),(1025,208499)]),([8,31,1015808,2164802,4329604,5412005,17318896,32505856],[(1024,641350),(1024,631120),(1025,134536),(1025,204172)]),([8,31,1015808,2164802,4329604,5412005,17333776,32505856],[(1024,5314),(1024,134348),(1025,66760)]),([8,31,1015808,2164802,4329604,8659208,17318896,17333776],[(1024,416428),(1024,88738)]),([8,31,1015808,2164802,4329604,8659208,17318896,32539681],[(1024,208198),(1024,632144)]),([8,31,1015808,2164802,4329604,8659208,17318896,33047536],[(1024,699799),(1024,201730),(1025,411257)]),([8,31,1015808,2164802,4329604,17318896,25977848,32505856],[(1024,641785),(1024,201730),(1025,408178)]),([8,31,1015808,2164802,4329604,17318896,32505856,32539681],[(1024,641350),(1024,69271),(1025,69367),(1025,208633),(1025,407287)]),([8,31,1015808,2164802,4329604,17318896,32539681],[(1024,341399),(1024,68951),(1024,134470),(1025,407287),(1025,3479),(1025,69367),(1025,204172),(1025,208633)]),([8,31,1015808,2164802,4329604,17333776,32472030,32505856],[(1024,134348),(1024,5314)])]
def t95 : BT := .nd (blockTree b98) [8,31,1015808,1082401,4329604,17333776,31389629,32505856] (blockTree b99)
def t96 : BT := .nd t94 [8,31,1015808,1082401,2164802,4329604,8682760,17318416,32505856,32506848] t95
def b100 : List Row := [([8,31,1015808,2164802,4357252,8659208,17318896,32505856],[(1024,638280),(1024,201730)]),([8,31,1015808,2164802,4357252,8659944,17318416,32505856],[(1024,202060),(1024,638287)]),([8,31,1015839,1082401,2164802,4329604,17333776,32505856],[(1024,632017),(1024,69367),(1025,69367),(1025,142545)]),([8,31,1047552,1082401,2194498,4329604,17318416,32505856],[(1024,205423),(1024,5314),(1025,410359)]),([8,31,1047552,1082401,3115074,4329604,17318416,32505856],[(1024,333004),(1024,5314),(1025,333456)]),([8,31,1082401,2065441,2164802,4329604,17333776,32505856],[(1024,134348),(1024,5314),(1025,1233)]),([8,31,1082401,2164802,4329604,5214340,17333776,32505856],[(1024,134348),(1024,5314),(1025,66770),(1025,416505)]),([8,31,1082401,2164802,4329604,17333776,32505856,32538623],[(1024,213610),(1024,5314)]),([8,31,1082401,2164802,5214340,8659208,17333776,32505856],[(1024,400588),(1024,5314)]),([8,31,1082401,2164802,5214340,17318416,17333776,32505856],[(1024,333004),(1024,5314),(1025,132303),(1025,645881)]),([8,31,1082401,2164802,5214340,17318416,32505856,33522687],[(1024,208198),(1024,5314)]),([8,31,1082401,2164802,5214340,17333776,32505856],[(1024,5314),(1024,68817),(1024,134348),(1025,1222),(1025,66771),(1025,68817),(1025,69367),(1025,132303),(1025,333561),(1025,645881)]),([8,31,1082401,2194498,4329604,17318416,32505856,32506848],[(1024,208490),(1024,69367),(1025,69367),(1025,410359)]),([8,31,1082401,2194498,4330468,8659208,17318416,32505856],[(1024,204399),(1024,208490)]),([8,31,1082401,2194498,4330468,8659208,32505856],[(1024,204396),(1024,339568),(1024,208488),(1025,343665),(1025,641785)]),([8,31,1082401,2194498,4330468,17318416,32505856],[(1024,641785),(1024,69226),(1024,204399),(1025,641785),(1025,69226),(1025,69367),(1025,342640),(1025,410359)]),([8,31,1082401,3115074,4329604,8659208,17318896,32505856],[(1024,206160),(1024,208198)]),([8,31,1082401,3115074,4329604,17318416,32505856,32506848],[(1024,208198),(1024,69367),(1025,69367),(1025,333456)]),([8,31,1082401,3115074,4329604,17318896,32505856],[(1024,407287),(1024,134470),(1024,205136),(1025,407287),(1025,69367),(1025,134536),(1025,641785)]),([8,31,1082401,3115074,8659208,17318896,32505856],[(1024,204172),(1024,699799),(1024,208198),(1025,407287),(1025,408178)]),([8,31,1082401,5214340,8659208,17333776,32505856],[(1024,1222),(1024,66760),(1024,5314),(1025,1222),(1025,211570)]),([8,31,1083361,2194498,4329604,8659208,17318416,32505856],[(1024,202351),(1024,208490)])]
def b101 : List Row := [([8,31,1083361,2194498,4329604,17318416,32505856],[(1024,641785),(1024,3690),(1024,69367),(1025,641785),(1025,3690),(1025,69367),(1025,408178),(1025,410359)]),([8,31,2065441,2164802,4329604,8659208,17333776,32505856],[(1024,333004),(1024,5314)]),([8,31,2065441,2164802,4329604,17318416,17333776,32505856],[(1024,3281),(1024,5314),(1025,132303)]),([8,31,2065441,2164802,4329604,17318416,32505856,33522687],[(1024,208198),(1024,3281)]),([8,31,2065441,2164802,4329604,17333776,32505856],[(1024,3281),(1024,69367),(1024,5314),(1025,1235),(1025,3281),(1025,66760),(1025,69367),(1025,132303),(1025,416505),(1025,641785)]),([8,31,2065441,4329604,8659208,17333776,32505856],[(1024,1222),(1024,66760),(1024,5314),(1025,1233),(1025,204175)]),([8,31,3115074,4329604,8659208,17318896,32505856],[(1024,202060),(1024,208198),(1024,699799),(1025,342641),(1025,401010),(1025,408178)]),([8,64,31744,1015808,1082401,2164802,4329604,8659231,17318416,32505856],[]),([8,64,31744,1015808,1082401,2164831,4329604,8659208,17318416,32505856],[]),([8,992,31744,524288,1082401,2164802,4329604,8659231,17318416,32505856],[]),([8,992,31744,524288,1082401,2164831,4329604,8659208,17318416,32505856],[]),([8,992,31744,524319,1082401,2164802,4329604,8659208,17318416,32505856],[]),([8,992,31744,1015808,1082401,2164802,2164831,4329604,8659208,33047056],[]),([8,992,31744,1015808,1082401,2164802,2164831,8659208,17318416,32641156],[]),([8,992,31744,1015808,1082401,2164802,4329604,8388639,17318416,32505856],[]),([8,992,31744,1015808,1082401,2164802,4329604,8659208,8659231,33047056],[]),([8,992,31744,1015808,1082401,2164802,4329604,8659231,17318416,32505856],[]),([8,992,31744,1015808,1082401,2164802,4329604,8659231,17318416,32641156],[]),([8,992,31744,1015808,1082401,2164802,4329604,8659231,17318416,33047056],[]),([8,992,31744,1015808,1082401,2164802,4329604,8659231,32505856,33047056],[]),([8,992,31744,1015808,1082401,2164802,4329604,8659231,33047056],[]),([8,992,31744,1015808,1082401,2164802,4329604,10824031,17318416,32505856],[])]
def t97 : BT := .nd (blockTree b100) [8,31,1083361,2194498,4329604,8659208,32505856] (blockTree b101)
def b102 : List Row := [([8,992,31744,1015808,1082401,2164802,4329631,17318416,32776456],[(1024,146148)]),([8,992,31744,1015808,1082401,2164802,5412005,8659231,17318416,32505856],[]),([8,992,31744,1015808,1082401,2164802,8659208,8659231,17318416,32641156],[]),([8,992,31744,1015808,1082401,2164802,8659231,17318416,32505856,32641156],[]),([8,992,31744,1015808,1082401,2164802,8659231,17318416,32641156],[]),([8,992,31744,1015808,1082401,2164831,4329604,8388608,17318416,32505856],[]),([8,992,31744,1015808,1082401,2164831,4329604,8659208,17318416,32505856],[]),([8,992,31744,1015808,1082401,2164831,4329604,8659208,17318416,32641156],[]),([8,992,31744,1015808,1082401,2164831,4329604,8659208,17318416,33047056],[]),([8,992,31744,1015808,1082401,2164831,4329604,8659208,17318896,32505856],[]),([8,992,31744,1015808,1082401,2164831,4329604,8659208,32505856,33047056],[]),([8,992,31744,1015808,1082401,2164831,4329604,8659208,33047056],[]),([8,992,31744,1015808,1082401,2164831,4329604,8659231,17318416,32505856],[]),([8,992,31744,1015808,1082401,2164831,4329604,8659944,17318416,32505856],[]),([8,992,31744,1015808,1082401,2164831,4329604,8682760,17318416,32505856],[]),([8,992,31744,1015808,1082401,2164831,4329604,9412872,17318416,32505856],[]),([8,992,31744,1015808,1082401,2164831,4329604,9741609,17318416,32505856],[]),([8,992,31744,1015808,1082401,2164831,4329604,10824010,17318416,32505856],[]),([8,992,31744,1015808,1082401,2164831,4329604,10824031,17318416,32505856],[]),([8,992,31744,1015808,1082401,2164831,4330468,8659208,17318416,32505856],[]),([8,992,31744,1015808,1082401,2164831,5412005,8659208,17318416,32505856],[]),([8,992,31744,1015808,1082401,2164831,8659208,17318416,32505856,32641156],[])]
def b103 : List Row := [([8,992,31744,1015808,1082401,2194498,4329604,8659231,17318416,32505856],[]),([8,992,31744,1015808,1082401,3115074,4329604,8659231,17318416,32505856],[]),([8,992,31744,1015808,1082401,4329604,8659208,17318431,32573506],[(1024,83618),(1024,204930)]),([8,992,31744,1015808,1082401,4329631,8659208,17318416,32573506],[(1024,146082),(1024,204866)]),([8,992,31744,1015808,1082431,2164802,8659208,32641156],[(1024,88688),(1024,205826)]),([8,992,31744,1015808,1082431,2164802,8659208,33047056],[(1024,640399),(1024,203778)]),([8,992,31744,1015808,1083361,2164831,4329604,8659208,17318416,32505856],[]),([8,992,31744,1015808,2164802,4329604,17318431,32776456],[(1024,638287),(1024,201730)]),([8,992,31744,1015808,2164802,4329631,17318416,32776456],[(1024,201730),(1024,638287)]),([8,992,31744,1015808,2164831,4329604,17318416,32539681],[(1024,67223),(1024,132761)]),([8,992,31744,1015808,4329604,8659208,17318431,32573506],[(1024,201730),(1024,638287)]),([8,992,31744,1015808,4329604,8659231,17318416,32539681],[(1024,1222),(1024,66760)]),([8,992,31744,1015808,4329604,17318416,32539681,32573506],[(1024,69271),(1024,134809),(1025,407287)]),([8,992,31744,1015808,4329631,8659208,17318416,32573506],[(1024,201730),(1024,638287)]),([8,992,31744,1015839,1082401,2164802,4329604,8659231,17318416,32505856],[]),([8,992,31744,1015839,1082401,2164831,4329604,8659208,17318416,32505856],[]),([8,992,31744,1015839,2164802,4329604,9412872,17318416],[(1024,88738),(1024,201730),(1025,631539)]),([8,992,31744,1015839,3115074,4329604,8659208,17318416],[(1024,88738),(1024,201730),(1025,83159)]),([8,992,31744,1082401,2065441,2164802,4329604,8659231,17318416,32505856],[]),([8,992,31744,1082401,2065441,2164831,4329604,8659208,17318416,32505856],[]),([8,992,31744,1082401,2164802,2164831,4329604,9412872,17318416,32505856],[]),([8,992,31744,1082401,2164802,3115074,4329604,8659231,17318416,32505856],[])]
def t98 : BT := .nd (blockTree b102) [8,992,31744,1015808,1082401,2164831,8659208,17318416,32641156] (blockTree b103)
def t99 : BT := .nd t97 [8,992,31744,1015808,1082401,2164802,4329604,17318431,32776456] t98
def t100 : BT := .nd t96 [8,31,1015808,2164802,4330468,8659208,17318416,17333776] t99
def b104 : List Row := [([8,992,31744,1082401,2164802,4329604,8659231,9412872,17318416,32505856],[]),([8,992,31744,1082401,2164802,4329604,8659231,9412895,17318416,32505856],[]),([8,992,31744,1082401,2164802,8659231,17318416,32641156],[(1024,69241),(1024,213610)]),([8,992,31744,1082401,2164831,3115074,4329604,8659208,17318416,32505856],[]),([8,992,31744,1082401,2164831,3115103,4329604,8659208,17318416,32505856],[]),([8,992,31744,1082401,2164831,4329604,5214340,8659208,17318416,32505856],[]),([8,992,31744,1082401,2164831,4329604,8659208,9412872,17318416,32505856],[]),([8,992,31744,1082401,2164831,4329604,9412872,17318416,32505856],[]),([8,992,31744,1082401,2164831,8659208,17318416,32641156],[(1024,67193),(1024,198250)]),([8,992,31744,1082401,3115074,4329604,8659208,8659231,17318416,32505856],[]),([8,992,31744,1082401,3115074,4329604,8659231,17318416,32505856],[]),([8,992,31744,1082431,2164802,4329604,9412872,17318416,32505856],[(1024,203778),(1024,641226),(1024,641423),(1024,647172)]),([8,992,31744,1082431,2164802,9412872,17318416,32505856],[(1024,776196),(1024,203778)]),([8,992,31744,1082431,3115074,8659208,17318416,32505856],[(1024,203778),(1024,212998)]),([8,992,31744,2065441,2164802,8659208,17318431,32505856],[(1024,15759),(1024,203842)]),([8,992,31744,2164802,4329604,8659208,17809936,32539681],[(1024,689239),(1024,197638)]),([8,992,31744,2164802,4329604,9412872,17318416,32506848],[(1024,689305),(1024,201730),(1025,202060),(1025,631539)]),([8,992,31744,2164802,4329604,9412872,17318896,32505856],[(1024,626329),(1024,201730),(1025,208207),(1025,631539)]),([8,992,31744,2164802,4329604,9413608,17318416,32505856],[(1024,213610),(1024,201730),(1025,208206)]),([8,992,31744,2164802,4329604,11512138,17318416,32505856],[(1024,626329),(1024,197638),(1025,72914)]),([8,992,31744,2164802,4329631,9412872,17318416,32505856],[(1024,201730),(1024,638287)]),([8,992,31744,2164802,4330468,9412872,17318416,32505856],[(1024,626329),(1024,201730),(1025,204172)]),([8,992,31744,2164802,5214340,8659208,17318431,32505856],[(1024,81231),(1024,201730)])]
def b105 : List Row := [([8,992,31744,3115074,4329604,8659208,17318416,32506848],[(1024,689305),(1024,201730),(1025,83159),(1025,202060)]),([8,992,31744,3115074,4329604,8659208,17318896,32505856],[(1024,624281),(1024,201730),(1025,74962),(1025,208207)]),([8,992,31744,3115074,4329604,8659944,17318416,32505856],[(1024,201730),(1024,623951),(1025,73938),(1025,208206)]),([8,992,31744,3115074,4329604,10824010,17318416,32505856],[(1024,197638),(1024,204816)]),([8,992,31744,3115074,4329604,11512138,17318416,32505856],[(1024,624281),(1024,197638),(1025,72915),(1025,342643)]),([8,992,31744,3115074,4329604,17318416,32505856,32539681],[(1024,204816),(1024,69271),(1025,407287)]),([8,992,31744,3115074,4329631,8659208,17318416,32505856],[(1024,201730),(1024,211976)]),([8,992,31775,1015808,1082401,2164802,4329604,8659231,17318416,32505856],[]),([8,992,31775,1015808,1082401,2164831,4329604,8659208,17318416,32505856],[]),([8,992,31775,1015839,1082401,2164802,4329604,8659208,17318416,32505856],[]),([8,992,31775,1113121,2164802,8659208,17318416,32505856],[(1024,678031),(1024,203788),(1025,208272)]),([8,992,1015808,1082401,2164802,2164831,4329604,8682760,17318416,32505856],[]),([8,992,1015808,1082401,2164802,2194498,4329604,8659231,17318416,32505856],[]),([8,992,1015808,1082401,2164802,4329604,8659231,8682760,17318416,32505856],[]),([8,992,1015808,1082401,2164802,4329604,8659231,8682783,17318416,32505856],[]),([8,992,1015808,1082401,2164802,4329604,8659231,17318416,17333776,32505856],[]),([8,992,1015808,1082401,2164802,4329604,8659231,33047056],[(1024,134551),(1024,208198)]),([8,992,1015808,1082401,2164831,2194498,4329604,8659208,17318416,32505856],[]),([8,992,1015808,1082401,2164831,2194527,4329604,8659208,17318416,32505856],[]),([8,992,1015808,1082401,2164831,4329604,8659208,8682760,17318416,32505856],[]),([8,992,1015808,1082401,2164831,4329604,8659208,17318416,17333776,32505856],[]),([8,992,1015808,1082401,2164831,4329604,8659208,33047056],[(1024,132503),(1024,197958)])]
def t101 : BT := .nd (blockTree b104) [8,992,31744,2164831,4329604,17318416,32505856,32539681] (blockTree b105)
def b106 : List Row := [([8,992,1015808,1082401,2194498,4329604,8659208,8659231,17318416,32505856],[]),([8,992,1015808,1082401,2194498,4329604,8659231,17318416,32505856],[(1024,69271)]),([8,992,1015808,1082431,2164802,4329604,8659208,17333776],[(1024,88738),(1024,416428)]),([8,992,1015808,1082431,2164802,4329604,8659208,33047056],[(1024,699799),(1024,207878)]),([8,992,1015808,1082431,2164802,4357252,8659208,17318416,32505856],[(1024,204802),(1024,212998),(1024,641423),(1024,647184)]),([8,992,1015808,1082431,2164802,8659208,33047056],[(1024,204172),(1024,636944),(1024,207878),(1025,407289),(1025,204172)]),([8,992,1015808,1113121,2164802,4329631,8659208,17318416,32505856],[(1024,204866),(1024,213064),(1024,641359)]),([8,992,1015808,2164802,4329604,8659231,17318416,32539681],[(1024,3479),(1024,68951)]),([8,992,1015808,2164802,4329604,8682760,17318416,32539681],[(1024,330839),(1024,197638)]),([8,992,1015808,2164802,4329631,5412005,17318416,32505856],[(1024,146071),(1024,134905),(1025,134536),(1025,204172)]),([8,992,1015808,2164802,4357252,8659208,17318416,32506848],[(1024,689239),(1024,201730),(1025,208279)]),([8,992,1015808,2164802,4357252,8659208,17318896,32505856],[(1024,638031),(1024,201730),(1025,208271)]),([8,992,1015808,2164802,4357252,8659944,17318416,32505856],[(1024,638031),(1024,201730),(1025,1225),(1025,208270)]),([8,992,1015808,2164802,4357252,10824010,17318416,32505856],[(1024,638031),(1024,197638),(1025,132298),(1025,204174)]),([8,992,1015808,2164831,4329604,5412005,17318416,32505856],[(1024,197958),(1024,132857),(1025,204172),(1025,408178)]),([8,992,1015808,2164831,4329604,8659208,17318416,32539681],[(1024,1431),(1024,66903)]),([8,992,1015808,2164831,4329604,17318416,32505856,32539681],[(1024,197958),(1024,67223),(1025,77559),(1025,407287)]),([8,992,1015808,2164831,4329604,17318416,32539681],[(1024,341399),(1024,66903),(1024,132441),(1025,407287),(1025,77559),(1025,204172),(1025,408178)]),([8,992,1015808,2194498,4329604,8659208,17318416,32539681],[(1024,328791),(1024,197638)]),([8,992,1015808,2194498,4329604,10824010,17318416,32505856],[(1024,204943),(1024,197638),(1025,204174)]),([8,992,1015808,2194498,4329604,17318416,32505856,32539681],[(1024,204943),(1024,69271),(1025,69367),(1025,407287)]),([8,992,1015808,2194498,4329604,17318416,32539681],[(1024,204943),(1024,3159),(1024,68631),(1025,134905),(1025,69367),(1025,202478)])]
def b107 : List Row := [([8,992,1015808,4329604,8682760,17318416,32539681],[(1024,1111),(1024,66760),(1024,132121),(1025,132298),(1025,67255)]),([8,992,1016800,2164802,4357252,8659208,17318416,32505856],[(1024,638031),(1024,201730),(1025,208274)]),([8,992,1082401,2164802,4329604,8682760,17318431,32505856],[(1024,343172),(1024,213130)]),([8,992,1082401,2164802,4329604,8682760,17809936,32505856],[(1024,396434),(1024,197638)]),([8,992,1082401,2164802,4329631,9412872,17318416,32505856],[(1024,636996),(1024,207944)]),([8,992,1082401,2164802,4357252,8659208,17809936,32505856],[(1024,689239),(1024,197638)]),([8,992,1082401,2164802,4357252,9412872,17318416,32505856],[(1024,625743),(1024,197638)]),([8,992,1082401,2164831,4329604,8682760,17318416,32505856],[(1024,198250),(1024,343663)]),([8,992,1082401,2164831,4329604,9412872,17318416,32505856],[(1024,197958),(1024,637264)]),([8,992,1082401,2194498,4329604,8659208,17318431,32505856],[(1024,343170),(1024,208010)]),([8,992,1082401,2194498,4329604,8659208,17809936,32505856],[(1024,328848),(1024,197638)]),([8,992,1082401,2194498,4329604,8659231,17318416,32505856],[(1024,343663),(1024,208490)]),([8,992,1082401,2194498,4329604,9412872,17318416,32505856],[(1024,197638),(1024,689239)]),([8,992,1082401,2194498,4329604,17318416,17318431,32505856],[(1024,204943),(1024,69367),(1025,3690),(1025,69226),(1025,342640),(1025,408178)]),([8,992,1082401,3115074,4329604,4329631,17318416,32505856],[(1024,204882),(1024,134905),(1025,134536),(1025,408178)]),([8,992,1082401,3115074,4329604,8659231,17318416,32505856],[(1024,637264),(1024,208198)]),([8,992,1082401,3115074,4329604,8682760,17318416,32505856],[(1024,197638),(1024,689239)]),([8,992,1082401,3115074,4329631,8659208,17318416,32505856],[(1024,636994),(1024,207944)]),([8,992,1082401,3115074,4357252,8659208,17318416,32505856],[(1024,623695),(1024,197638)]),([8,992,1082401,4329604,8682760,17318416,17318431,32505856],[(1024,1222),(1024,66760),(1025,342640),(1025,408178)]),([8,992,1082431,2164802,4329604,9412872,17318416,32505856],[(1024,636932),(1024,207878)]),([8,992,1082431,2164802,9412872,17318416,32505856],[(1024,204172),(1024,636303),(1024,207878),(1025,408179),(1025,204172)])]
def t102 : BT := .nd (blockTree b106) [8,992,1015808,4329604,8659231,17318416,32539681] (blockTree b107)
def t103 : BT := .nd t101 [8,992,1015808,1082401,2164831,4329604,8682760,17318416,32505856] t102
def b108 : List Row := [([8,992,1082431,3115074,8659208,17318416,32505856],[(1024,204172),(1024,634255),(1024,207878),(1025,407287),(1025,204178)]),([8,992,1113121,2164802,4329604,8659208,17809936,32505856],[(1024,689239),(1024,197638)]),([8,992,1113121,2164802,4329604,9412872,17318416,32505856],[(1024,625679),(1024,197638)]),([8,992,1113121,2164802,9412872,17318416,32505856],[(1024,625679),(1024,197638),(1024,203788),(1025,84727),(1025,66760)]),([8,992,1113121,3115074,4329604,8659208,17318416,32505856],[(1024,623631),(1024,197638)]),([8,992,1113121,3115074,8659208,17318416,32505856],[(1024,623631),(1024,197638),(1024,203788),(1025,69367),(1025,72914)]),([8,992,2164802,2194498,4329604,9412872,17318416,32505856],[(1024,626329),(1024,197638),(1025,140495),(1025,204172)]),([8,992,2164802,3115074,4357252,8659208,17318416,32505856],[(1024,638031),(1024,197638),(1025,5329),(1025,204178)]),([8,992,2164802,4329631,9412872,17318416,32505856],[(1024,146071),(1024,201730),(1024,207880),(1025,202060),(1025,342643)]),([8,992,2164802,4357252,9412872,17318416,32505856],[(1024,197638),(1024,201730),(1024,625743),(1025,1222),(1025,204172),(1025,132298)]),([8,992,2194498,3115074,4329604,8659208,17318416,32505856],[(1024,197638),(1024,638287),(1025,204178),(1025,210257)]),([8,992,3115074,3115103,4329604,8659208,17318416,32505856],[(1024,197958),(1024,623951),(1025,204178)]),([8,992,3115074,4329631,8659208,17318416,32505856],[(1024,146071),(1024,201730),(1024,207880),(1025,202065),(1025,204178),(1025,342641)]),([8,992,3115074,4357252,8659208,17318416,32505856],[(1024,197638),(1024,201730),(1024,623695),(1025,5329),(1025,204178)]),([8,31744,31775,1015808,1082401,4329604,17318416,32573506],[(1024,72898),(1024,68823),(1025,140911),(1025,407287)]),([8,31744,31775,1082401,2164802,5214340,17318416,32505856],[(1024,72898),(1024,68817),(1025,210321),(1025,407287)]),([8,31744,31775,1082401,2164802,8659944,17318416,32505856],[(1024,705145),(1024,203842),(1025,405175)]),([8,31744,31775,1083361,2164802,8659208,17318416,32505856],[(1024,201794),(1024,213610),(1025,208272),(1025,405175)]),([8,31744,31775,2065441,2164802,4329604,17318416,32505856],[(1024,5314),(1024,3281),(1025,210257),(1025,407287)]),([8,31744,1015808,1015839,1082401,4329604,17318416,32573506],[(1024,5314),(1024,68823),(1025,5456),(1025,5776)]),([8,31744,1015808,1015839,2164802,4329604,8659208,17318896],[(1024,88738),(1024,201730),(1025,83351),(1025,631539)]),([8,31744,1015808,1015839,2164802,4330468,8659208,17318416],[(1024,71330),(1024,201730),(1025,83159),(1025,83351)])]
def b109 : List Row := [([8,31744,1015808,1082401,1083361,2164831,4329604,8659208,17318416,32505856],[]),([8,31744,1015808,1082401,2164802,2164831,4329604,8659208,17318896,32505856],[]),([8,31744,1015808,1082401,2164802,2164831,4329604,8659944,17318416,32505856],[]),([8,31744,1015808,1082401,2164802,2164831,4330468,8659208,17318416,32505856],[]),([8,31744,1015808,1082401,2164802,4329604,4330468,8659231,17318416,32505856],[]),([8,31744,1015808,1082401,2164802,4329604,8659231,8659944,17318416,32505856],[]),([8,31744,1015808,1082401,2164802,4329604,8659231,17318416,17318896,32505856],[]),([8,31744,1015808,1082401,2164802,4329604,8659231,17318416,32505856,32506848],[]),([8,31744,1015808,1082401,2164802,4329604,8659231,33047056],[(1024,5314),(1024,333004)]),([8,31744,1015808,1082401,2164802,4329631,8659944,32505856],[(1024,761943),(1024,204866)]),([8,31744,1015808,1082401,2164802,8659231,17318416,32641156],[(1024,5314),(1024,333004)]),([8,31744,1015808,1082401,2164802,8659944,17318431,32505856],[(1024,760921),(1024,203842)]),([8,31744,1015808,1082401,2164831,4329604,4330468,8659208,17318416,32505856],[]),([8,31744,1015808,1082401,2164831,4329604,8659208,17318416,17318896,32505856],[]),([8,31744,1015808,1082401,2164831,4329604,8659208,17318416,32505856,32506848],[]),([8,31744,1015808,1082401,2164831,4329604,8659208,17318896,32505856],[(1024,67223),(1024,67319)]),([8,31744,1015808,1082401,2164831,4329604,17318896,32505856],[(1024,67319),(1024,132857)]),([8,31744,1015808,1082401,2164831,4330468,8659208,17318416,32505856],[(1024,67178),(1024,67206)]),([8,31744,1015808,1082401,2164831,4330468,17318416,32505856],[(1024,67319),(1024,132857)]),([8,31744,1015808,1082401,2165730,4329604,8659208,17318431,32505856],[(1024,15554),(1024,83138),(1024,341190)]),([8,31744,1015808,1082401,2165730,4329631,8659208,17318416,32505856],[(1024,145602),(1024,641226)]),([8,31744,1015808,1082401,4329604,17318416,32506848,32573506],[(1024,68823),(1024,134361),(1025,5776),(1025,407287)])]
def t104 : BT := .nd (blockTree b108) [8,31744,1015808,1082401,1083361,2164802,4329604,8659231,17318416,32505856] (blockTree b109)
def b110 : List Row := [([8,31744,1015808,1082431,2164802,4329604,8659944,32505856],[(1024,680560),(1024,204802)]),([8,31744,1015808,1082431,2164802,8659944,17318416,32505856],[(1024,776196),(1024,203778)]),([8,31744,1015808,1082431,2165730,4329604,8659208,17318416],[(1024,88258),(1024,415948)]),([8,31744,1015808,1082431,2165730,4329604,8659208,17318416,32505856],[(1024,145602),(1024,641226)]),([8,31744,1015808,1083361,2164802,2164831,4329604,8659208,17318416,32505856],[]),([8,31744,1015808,1083361,2164831,4329604,8659208,17318416,32505856],[(1024,1642)]),([8,31744,1015808,1083361,2164831,4329604,17318416,32505856],[(1024,67319),(1024,132857)]),([8,31744,1015808,2164802,4329604,8659208,17318896,32506848],[(1024,638598),(1024,201730),(1025,631539)]),([8,31744,1015808,2164802,4329604,8659944,17318431,32505856],[(1024,638617),(1024,201730)]),([8,31744,1015808,2164802,4329604,8659944,17318896,32505856],[(1024,638617),(1024,201730)]),([8,31744,1015808,2164802,4329631,8659944,17318416,32505856],[(1024,201730),(1024,638287)]),([8,31744,1015808,2164802,4330468,8659208,17318416,32506848],[(1024,689305),(1024,201730),(1025,83159),(1025,208279)]),([8,31744,1015808,2164802,4330468,8659208,17318896,32505856],[(1024,638022),(1024,201730),(1025,74962),(1025,208271)]),([8,31744,1015808,2164802,4330468,8659944,17318416,32505856],[(1024,638617),(1024,201730),(1025,73938),(1025,208270)]),([8,31744,1015839,1016800,2164802,4329604,8659208,17318416],[(1024,88273),(1024,201730)]),([8,31744,1015839,1082401,2164831,4329604,17318416,32505856],[(1024,632002),(1024,67319),(1025,82679),(1025,142545)]),([8,31744,1015839,1082401,3115074,4329604,17318416,32505856],[(1024,5314),(1024,69367),(1025,5776),(1025,208499)]),([8,31744,1016800,2164802,4329604,8659208,17318416,32506848],[(1024,213145),(1024,201730)]),([8,31744,1016800,2164802,4329604,8659944,17318416,32505856],[(1024,213610),(1024,201730)]),([8,31744,1016800,2164802,4330468,8659208,17318416,32505856],[(1024,213610),(1024,201730),(1025,208274)]),([8,31744,1082401,2164802,4329604,8659944,17318431,32505856],[(1024,204930),(1024,213124)]),([8,31744,1082401,2164802,4329604,8659944,17809936,32505856],[(1024,197638),(1024,199825)])]
def b111 : List Row := [([8,31744,1082401,2164802,8659944,17318416,17318431,32505856],[(1024,203842),(1024,213060),(1025,342640),(1025,408178)]),([8,31744,1082401,2164802,8659944,17318431,32505856],[(1024,83343),(1024,203842),(1024,213060),(1025,408178),(1025,14736),(1025,342640),(1025,405175)]),([8,31744,1082401,2164831,4329604,17318416,32505856,32506848],[(1024,198250),(1024,67319),(1025,82679),(1025,407287)]),([8,31744,1082401,2164831,4330468,8659208,17318416,32505856],[(1024,67178),(1024,343663)]),([8,31744,1082401,2164831,4330468,17318416,32505856],[(1024,641785),(1024,67178),(1024,343663),(1025,641785),(1025,148217),(1025,206449),(1025,342640),(1025,407287)]),([8,31744,1082401,3115074,4329604,17318416,32505856,32506848],[(1024,197638),(1024,69367),(1025,5776),(1025,407287)]),([8,31744,1083361,2164802,8659208,17318416,17318431,32505856],[(1024,213130),(1024,201794)]),([8,31744,1083361,2164831,4329604,8659208,17318416,32505856],[(1024,1642),(1024,333423)]),([8,31744,1083361,2164831,4329604,17318416,32505856],[(1024,641785),(1024,1642),(1024,67319),(1025,641785),(1025,82679),(1025,206449),(1025,407287),(1025,408178)]),([8,31744,2065441,2164802,4329604,17318416,32505856,33554400],[(1024,197638),(1024,3281)]),([8,31744,2164802,3115074,4329604,8659944,17318416,32505856],[(1024,638617),(1024,197636),(1025,72914),(1025,210257)]),([8,31744,2164802,4329604,8659944,9413608,17318416,32505856],[(1024,213610),(1024,199682),(1025,84727),(1025,208211)]),([8,31744,2164802,4329604,8659944,17318416,17318431,32505856],[(1024,201730),(1024,212996),(1025,342640),(1025,408178)]),([8,31744,2164802,4329604,8659944,17318431,32505856],[(1024,15695),(1024,201730),(1024,212996),(1025,638617),(1025,408178),(1025,342640)]),([8,31744,2164802,4330468,8659208,17318416,17318431,32505856],[(1024,213655),(1024,201730)]),([8,31775,1015808,1082401,2164831,4329604,17318416,32505856],[(1024,400578),(1024,67319),(1025,11473),(1025,77009),(1025,77559)]),([8,31775,1015808,1082401,2194498,4329604,17318416,32505856],[(1024,72898),(1024,69367),(1025,210257),(1025,210321),(1025,407287)]),([8,31775,1015839,1082401,2164802,4329604,17318416,32505856],[(1024,83148),(1024,69367)]),([8,1015808,1015839,1082401,2164802,4329604,8659944,32505856],[(1024,408178),(1024,204930),(1025,638617)]),([8,1015808,1015839,1082401,2164802,4329604,17333776,32505856],[(1024,5314),(1024,69367),(1025,5776),(1025,208499)]),([8,1015808,1082401,2164802,4329604,17333776,32505856,33554400],[(1024,197638),(1024,69367)]),([8,1015808,1082401,2164802,4329631,8659944,17318416,32505856],[(1024,204866),(1024,207940)])]
def t105 : BT := .nd (blockTree b110) [8,31744,1082401,2164802,5214340,17318416,32505856,33554400] (blockTree b111)
def t106 : BT := .nd t104 [8,31744,1015808,1082401,4329604,17318416,32573506,33554400] t105
def t107 : BT := .nd t103 [8,992,1082431,3115074,4329604,8659208,17318416,32505856] t106
def t108 : BT := .nd t100 [8,992,31744,1082401,2164802,4329604,5214340,8659231,17318416,32505856] t107
def b112 : List Row := [([8,1015808,1082401,2164802,4357252,8659944,17318416,32505856],[(1024,197704),(1024,199756)]),([8,1015808,1082401,2164831,4329604,8659208,17318896,32505856],[(1024,132422),(1024,632144)]),([8,1015808,1082401,2164831,4329604,17318416,32505856,32506848],[(1024,197958),(1024,67319),(1025,77559),(1025,333456)]),([8,1015808,1082401,2164831,4329604,17318896,32505856],[(1024,407287),(1024,132422),(1024,631120),(1025,407287),(1025,77559),(1025,204172),(1025,641785)]),([8,1015808,1082401,2194498,4329604,17318416,32505856,32506848],[(1024,197638),(1024,69367),(1025,5776),(1025,407287)]),([8,1015808,1082431,2164802,4329604,8659944,17318416,32505856],[(1024,204802),(1024,207876)]),([8,1015808,1082431,2164802,4329604,8659944,32505856],[(1024,14960),(1024,204802),(1024,207876),(1025,342640),(1025,408178),(1025,638617)]),([8,1015808,1082431,2164802,8659944,17318416,32505856],[(1024,637330),(1024,203778),(1024,207876),(1025,408178),(1025,208270)]),([8,1015808,1113121,2164802,4329604,8659944,17318416,32505856],[(1024,197638),(1024,199692)]),([8,1015808,1113121,2164802,8659944,17318416,32505856],[(1024,640015),(1024,197638),(1024,199692),(1025,67255),(1025,74487),(1025,66761)]),([8,1015808,2164802,4329631,8659944,17318416,32505856],[(1024,146071),(1024,201730),(1024,207876),(1025,208206),(1025,342640)]),([8,1015808,2164802,4357252,8659944,17318416,32505856],[(1024,197636),(1024,199682),(1024,638031),(1025,1225),(1025,208270),(1025,132298),(1025,141049)]),([9,31,64,31744,1015808,1082401,2164802,4329604,8659208,17318416,32505856],[]),([9,31,64,31744,1015808,1082401,4329604,17318416,32505856],[(1024,67255),(1024,132793)]),([9,31,992,31744,524288,1082401,2164802,4329604,8659208,17318416,32505856],[]),([9,31,992,31744,1015808,1082401,2164802,4329604,8388608,17318416,32505856],[]),([9,31,992,31744,1015808,1082401,2164802,4329604,8659208,17318416,32505856],[]),([9,31,992,31744,1015808,1082401,2164802,4329604,8659208,17318416,32641156],[]),([9,31,992,31744,1015808,1082401,2164802,4329604,8659208,17318416,33047056],[]),([9,31,992,31744,1015808,1082401,2164802,4329604,8659208,17318896,32505856],[]),([9,31,992,31744,1015808,1082401,2164802,4329604,8659208,17333776,32505856],[]),([9,31,992,31744,1015808,1082401,2164802,4329604,8659208,32505856,33047056],[]),([9,31,992,31744,1015808,1082401,2164802,4329604,8659208,33047056],[(1024,710722),(1024,647184),(1024,647570)])]
def b113 : List Row := [([9,31,992,31744,1015808,1082401,2164802,4329604,8659944,17318416,32505856],[]),([9,31,992,31744,1015808,1082401,2164802,4329604,8682760,17318416,32505856],[]),([9,31,992,31744,1015808,1082401,2164802,4329604,9412872,17318416,32505856],[]),([9,31,992,31744,1015808,1082401,2164802,4329604,9741609,17318416,32505856],[]),([9,31,992,31744,1015808,1082401,2164802,4329604,10824010,17318416,32505856],[]),([9,31,992,31744,1015808,1082401,2164802,4329604,17318416,32776456],[(1024,73444),(1024,83684),(1024,141028),(1024,146148)]),([9,31,992,31744,1015808,1082401,2164802,4330468,8659208,17318416,32505856],[]),([9,31,992,31744,1015808,1082401,2164802,5214340,8659208,17318416,32505856],[]),([9,31,992,31744,1015808,1082401,2164802,5412005,8659208,17318416,32505856],[]),([9,31,992,31744,1015808,1082401,2164802,8659208,17318416,32505856,32641156],[]),([9,31,992,31744,1015808,1082401,2164802,8659208,17318416,32641156],[(1024,678512),(1024,710658),(1024,205954),(1024,710988)]),([9,31,992,31744,1015808,1082401,2164802,8659208,32641156],[(1024,408178),(1024,205954)]),([9,31,992,31744,1015808,1082401,2164802,8659208,33047056],[(1024,640399),(1024,203842)]),([9,31,992,31744,1015808,1082401,2164831,4329604,8659208,17318416,32505856],[]),([9,31,992,31744,1015808,1082401,2194498,4329604,8659208,17318416,32505856],[]),([9,31,992,31744,1015808,1082401,3115074,4329604,8659208,17318416,32505856],[]),([9,31,992,31744,1015808,1082401,4329604,8659208,17318416,32573506],[(1024,5794),(1024,72898),(1024,83618),(1024,146082)]),([9,31,992,31744,1015808,1082401,4329604,17318416,32573506],[(1024,69303),(1024,134841)]),([9,31,992,31744,1015808,1082401,4329604,17318416,32776456],[(1024,1222),(1024,66760)]),([9,31,992,31744,1015808,1083361,2164802,4329604,8659208,17318416,32505856],[]),([9,31,992,31744,1015808,2065441,2164802,4329604,8659208,17318416,32505856],[]),([9,31,992,31744,1015808,2164802,4329604,8659208,17318416,32539681],[(1024,67223),(1024,69271),(1024,405143),(1024,407191),(1024,640665),(1024,632464)])]
def t109 : BT := .nd (blockTree b112) [9,31,992,31744,1015808,1082401,2164802,4329604,8659231,17318416,32505856] (blockTree b113)
def b114 : List Row := [([9,31,992,31744,1015808,2164802,4329604,17318416,32539681],[(1024,69271),(1024,134809)]),([9,31,992,31744,1015808,2164802,4329604,17318416,32776456],[(1024,201730),(1024,638287)]),([9,31,992,31744,1015808,2164802,5214340,8659208,17318416],[(1024,416428),(1024,88738),(1025,645785)]),([9,31,992,31744,1015808,2164802,8659208,17318416,21648020],[(1024,88738),(1024,201730),(1025,132793),(1025,134905)]),([9,31,992,31744,1015808,3115074,4329604,8659208,17318416],[(1024,201730),(1024,88738),(1025,342641)]),([9,31,992,31744,1015808,4329604,8659208,17318416,32539681],[(1024,1222),(1024,66760)]),([9,31,992,31744,1015808,4329604,8659208,17318416,32573506],[(1024,201730),(1024,638287)]),([9,31,992,31744,1015839,1082401,2164802,4329604,8659208,17318416,32505856],[]),([9,31,992,31744,1082401,2065441,2164802,4329604,8659208,17318416,32505856],[]),([9,31,992,31744,1082401,2164802,3115074,4329604,8659208,17318416,32505856],[]),([9,31,992,31744,1082401,2164802,4329604,5214340,8659208,17318416,32505856],[]),([9,31,992,31744,1082401,2164802,4329604,8659208,9412872,17318416,32505856],[]),([9,31,992,31744,1082401,2164802,4329604,8659208,17809936,32505856],[(1024,202353),(1024,204401),(1024,205425),(1024,208490),(1024,341616),(1024,416367)]),([9,31,992,31744,1082401,2164802,4329604,9412872,17318416,32505856],[(1024,638617),(1024,639673),(1024,641423),(1024,203842),(1024,641226),(1024,641359),(1024,772183)]),([9,31,992,31744,1082401,2164802,5214340,8659208,17318416],[(1024,83618),(1024,411308)]),([9,31,992,31744,1082401,2164802,5214340,8659208,17318416,32505856],[(1024,83138),(1024,83618),(1024,83684),(1024,67255),(1024,410767),(1024,640665)]),([9,31,992,31744,1082401,2164802,5214340,17318416],[(1024,69362),(1024,134905),(1024,83618),(1025,69367),(1025,134905),(1025,407287)]),([9,31,992,31744,1082401,2164802,5214340,17318416,32505856],[(1024,69367),(1024,134905)]),([9,31,992,31744,1082401,2164802,8659208,17318416,32641156],[(1024,671353),(1024,213610)]),([9,31,992,31744,1082401,2164802,8659208,32641156],[(1024,206449),(1024,342640),(1024,213610),(1025,342640),(1025,206449)]),([9,31,992,31744,1082401,2164802,9412872,17318416,32505856],[(1024,710722),(1024,640399)]),([9,31,992,31744,1082401,3115074,4329604,8659208,17318416,32505856],[(1024,197770),(1024,213318),(1024,213384),(1024,212998),(1024,213064)])]
def b115 : List Row := [([9,31,992,31744,1082401,3115074,8659208,17318416,32505856],[(1024,776260),(1024,203842)]),([9,31,992,31744,1082401,4329604,9412872,17318416,32505856],[(1024,1222),(1024,66760)]),([9,31,992,31744,1082401,4329604,17318416,32505856,32573506],[(1024,69303),(1024,134841),(1025,82679),(1025,213751),(1025,410359)]),([9,31,992,31744,1082401,5214340,8659208,17318416],[(1024,1222),(1024,66760),(1024,82594),(1025,67255),(1025,132793),(1025,405175),(1025,69367)]),([9,31,992,31744,1082401,5214340,8659208,17318416,32505856],[(1024,1222),(1024,66760),(1025,3270)]),([9,31,992,31744,1113121,2164802,8659208,17318416,32505856],[(1024,705145),(1024,203842),(1025,14736),(1025,208272),(1025,667319)]),([9,31,992,31744,2065441,2164802,4329604,8659208,17318416,32505856],[(1024,15554),(1024,67255),(1024,343183)]),([9,31,992,31744,2065441,2164802,4329604,17318416,32505856],[(1024,69367),(1024,134905)]),([9,31,992,31744,2065441,2164802,8659208,17318416,32505856],[(1024,776260),(1024,203842)]),([9,31,992,31744,2065441,4329604,8659208,17318416,32505856],[(1024,1222),(1024,66760),(1025,3283)]),([9,31,992,31744,2164802,4329604,9412872,17318416,32505856],[(1024,201730),(1024,638287)]),([9,31,992,31744,2164802,4329604,17318416,32505856,32539681],[(1024,69271),(1024,134809),(1025,69367),(1025,407287)]),([9,31,992,31744,2164802,5214340,8659208,17318416],[(1024,638617),(1024,81570),(1024,201730),(1025,645785),(1025,67255),(1025,69367),(1025,132793),(1025,134905)]),([9,31,992,31744,2164802,5214340,8659208,17318416,32505856],[(1024,201730),(1024,638287)]),([9,31,992,31744,3115074,4329604,8659208,17318416,32505856],[(1024,201730),(1024,638287)]),([9,31,992,31775,1015808,1082401,2164802,4329604,8659208,17318416,32505856],[]),([9,31,992,1015808,1082401,2164802,2194498,4329604,8659208,17318416,32505856],[]),([9,31,992,1015808,1082401,2164802,4329604,8659208,8682760,17318416,32505856],[]),([9,31,992,1015808,1082401,2164802,4329604,8659208,17318416,17333776,32505856],[]),([9,31,992,1015808,1082401,2164802,4329604,8659208,17333776],[(1024,88738),(1024,416428)]),([9,31,992,1015808,1082401,2164802,4329604,8659208,17333776,32505856],[(1024,145602),(1024,146082),(1024,146148),(1024,636944),(1024,67255),(1024,637010)]),([9,31,992,1015808,1082401,2164802,4329604,8659208,33047056],[(1024,208198),(1024,637264)])]
def t110 : BT := .nd (blockTree b114) [9,31,992,31744,1082401,3115074,4329604,17318416,32505856] (blockTree b115)
def t111 : BT := .nd t109 [9,31,992,31744,1015808,2164802,4329604,9412872,17318416] t110
def b116 : List Row := [([9,31,992,1015808,1082401,2164802,4329604,8682760,32505856],[(1024,341616),(1024,205954)]),([9,31,992,1015808,1082401,2164802,4329604,17333776],[(1024,69367),(1024,134828),(1024,88738),(1025,69367),(1025,641785)]),([9,31,992,1015808,1082401,2164802,4329604,17333776,32505856],[(1024,134905),(1024,69367)]),([9,31,992,1015808,1082401,2164802,4357252,8659208,17318416,32505856],[(1024,197704),(1024,205196),(1024,206220),(1024,213384),(1024,641423),(1024,647570)]),([9,31,992,1015808,1082401,2164802,8659208,33047056],[(1024,204172),(1024,637264),(1024,208198),(1025,407289),(1025,204172)]),([9,31,992,1015808,1082401,2194498,4329604,8659208,17318416,32505856],[(1024,197638),(1024,208490),(1024,205954),(1024,208010),(1024,208518)]),([9,31,992,1015808,1082401,2194498,4329604,8659208,32505856],[(1024,778372),(1024,205954)]),([9,31,992,1015808,1082401,2194498,4329604,17318416,32505856],[(1024,405239),(1024,134905)]),([9,31,992,1015808,1082401,4329604,8659208,17333776],[(1024,1222),(1024,66760),(1024,88738),(1025,132793),(1025,416441),(1025,67255),(1025,69367)]),([9,31,992,1015808,1082401,4329604,8659208,17333776,32505856],[(1024,132298),(1024,1222),(1025,3270)]),([9,31,992,1015808,1082401,4329604,8682760,17318416,32505856],[(1024,339142),(1024,66760)]),([9,31,992,1015808,1082401,4329604,17318416,32505856,32573506],[(1024,208198),(1024,69303),(1025,77559),(1025,208633),(1025,641785)]),([9,31,992,1015808,1113121,2164802,4329604,8659208,17318416],[(1024,156322),(1024,416428)]),([9,31,992,1015808,1113121,2164802,4329604,8659208,17318416,32505856],[(1024,204108),(1024,205132),(1024,206156),(1024,213318),(1024,641359),(1024,710988)]),([9,31,992,1015808,1113121,2164802,8659208,17318416],[(1024,640335),(1024,88738),(1024,203842),(1025,667319),(1025,69367)]),([9,31,992,1015808,1113121,2164802,8659208,17318416,32505856],[(1024,776526),(1024,203842)]),([9,31,992,1015808,2164802,4329604,5412005,17318416,32505856],[(1024,208198),(1024,134905),(1025,204172),(1025,408178)]),([9,31,992,1015808,2164802,4329604,8659208,17318416,17333776],[(1024,416428),(1024,88738),(1025,132793),(1025,134905)]),([9,31,992,1015808,2164802,4329604,8659208,17318416,32539681],[(1024,208198),(1024,637264)]),([9,31,992,1015808,2164802,4329604,17318416,32505856,32539681],[(1024,208198),(1024,69271),(1025,69367),(1025,407287)]),([9,31,992,1015808,2164802,4329604,17318416,32539681],[(1024,341399),(1024,68951),(1024,134489),(1025,407287),(1025,3479),(1025,69367),(1025,202476),(1025,204172),(1025,408178)]),([9,31,992,1015808,2164802,4357252,8659208,17318416,32505856],[(1024,202060),(1024,638287)])]
def b117 : List Row := [([9,31,992,1082401,2164802,4329604,8682760,17318416,32505856],[(1024,213610),(1024,343663)]),([9,31,992,1082401,2164802,4329604,8682760,32505856],[(1024,206449),(1024,341616),(1024,213610),(1025,343667),(1025,206449)]),([9,31,992,1082401,2164802,4329604,9412872,17318416,32505856],[(1024,208198),(1024,637264)]),([9,31,992,1082401,2164802,9412872,17318416,32505856],[(1024,204172),(1024,636303),(1024,208198),(1025,408179),(1025,204172)]),([9,31,992,1082401,2194498,4329604,8659208,17318416,32505856],[(1024,343663),(1024,208490)]),([9,31,992,1082401,2194498,4329604,8659208,32505856],[(1024,206444),(1024,339568),(1024,208490),(1025,343665),(1025,641785)]),([9,31,992,1082401,2194498,4329604,17318416,32505856],[(1024,641785),(1024,69367),(1024,205423),(1025,641785),(1025,69367),(1025,342640),(1025,408178),(1025,410359)]),([9,31,992,1082401,3115074,4329604,8659208,17318416,32505856],[(1024,637264),(1024,208198)]),([9,31,992,1082401,3115074,4329604,17318416,32505856],[(1024,407287),(1024,134905),(1024,205136),(1025,407287),(1025,69367),(1025,408178),(1025,641785)]),([9,31,992,1082401,3115074,8659208,17318416,32505856],[(1024,204172),(1024,634255),(1024,208198),(1025,407287),(1025,204178)]),([9,31,992,1082401,4329604,8682760,17318416,32505856],[(1024,1222),(1024,66760),(1024,132298),(1025,206449),(1025,639673),(1025,342640),(1025,408178)]),([9,31,992,1082401,4329604,9412872,17318416,32505856],[(1024,208198),(1024,66760),(1024,1222),(1025,202060),(1025,405175)]),([9,31,992,2164802,4329604,9412872,17318416,32505856],[(1024,202060),(1024,208198),(1024,636239),(1025,202060),(1025,342643),(1025,204172)]),([9,31,992,3115074,4329604,8659208,17318416,32505856],[(1024,202060),(1024,634191),(1024,208198),(1025,342641),(1025,202065),(1025,204178)]),([9,31,31744,1015808,1016800,2164802,4329604,8659208,17318416],[(1024,416428),(1024,88738),(1025,342640)]),([9,31,31744,1015808,1048575,1082401,2164802,4329604,17318416],[(1024,5314),(1024,69367)]),([9,31,31744,1015808,1082401,1083361,2164802,4329604,8659208,17318416,32505856],[]),([9,31,31744,1015808,1082401,2164802,4329604,4330468,8659208,17318416,32505856],[]),([9,31,31744,1015808,1082401,2164802,4329604,8659208,8659944,17318416,32505856],[]),([9,31,31744,1015808,1082401,2164802,4329604,8659208,17318416,17318896,32505856],[]),([9,31,31744,1015808,1082401,2164802,4329604,8659208,17318416,32505856,32506848],[]),([9,31,31744,1015808,1082401,2164802,4329604,8659208,17318896],[(1024,140962),(1024,416428)])]
def t112 : BT := .nd (blockTree b116) [9,31,992,1015808,4329604,8659208,17318416,32539681] (blockTree b117)
def b118 : List Row := [([9,31,31744,1015808,1082401,2164802,4329604,8659208,32573506],[(1024,342640),(1024,5314),(1025,1702),(1025,67257),(1025,700153)]),([9,31,31744,1015808,1082401,2164802,4329604,8659208,33047056],[(1024,632017),(1024,5314)]),([9,31,31744,1015808,1082401,2164802,4329604,8659944,17318416,32505856],[(1024,204802),(1024,204866),(1024,204930),(1024,197638),(1024,205132),(1024,67255),(1024,205196),(1024,205425)]),([9,31,31744,1015808,1082401,2164802,4329604,8659944,32505856],[(1024,680560),(1024,204930)]),([9,31,31744,1015808,1082401,2164802,4329604,10824010,32505856],[(1024,342640),(1024,5314),(1025,1222),(1025,66760)]),([9,31,31744,1015808,1082401,2164802,4329604,16236015,32505856],[(1024,778372),(1024,5314)]),([9,31,31744,1015808,1082401,2164802,4329604,17318416,32505856],[(1024,5314),(1024,69367)]),([9,31,31744,1015808,1082401,2164802,4329604,17318416,32573506],[(1024,5314),(1024,69367),(1025,1702)]),([9,31,31744,1015808,1082401,2164802,4329604,17318416,32641156],[(1024,5314),(1024,134905),(1025,67319),(1025,416505)]),([9,31,31744,1015808,1082401,2164802,4329604,17318416,33047056],[(1024,5314),(1024,69367),(1025,132857),(1025,645881)]),([9,31,31744,1015808,1082401,2164802,4329604,17318896],[(1024,69367),(1024,134790),(1024,88738),(1025,69367),(1025,641785)]),([9,31,31744,1015808,1082401,2164802,4329604,17318896,32505856],[(1024,69367),(1024,134905)]),([9,31,31744,1015808,1082401,2164802,4329604,17333776,32505856],[(1024,5314),(1024,69367),(1025,416505)]),([9,31,31744,1015808,1082401,2164802,4329604,18400817,32505856],[(1024,134905),(1024,5314),(1025,1222),(1025,678649)]),([9,31,31744,1015808,1082401,2164802,4329604,21648020,32505856],[(1024,134905),(1024,5314),(1025,66760)]),([9,31,31744,1015808,1082401,2164802,4330468,8659208],[(1024,156322),(1024,204401),(1024,342640),(1025,134905),(1025,638617)]),([9,31,31744,1015808,1082401,2164802,4330468,8659208,17318416],[(1024,647857),(1024,73378)]),([9,31,31744,1015808,1082401,2164802,4330468,8659208,17318416,32505856],[(1024,73378),(1024,401007),(1024,73444),(1024,203906)]),([9,31,31744,1015808,1082401,2164802,4330468,8659208,32505856],[(1024,778372),(1024,203906)]),([9,31,31744,1015808,1082401,2164802,4330468,17318416],[(1024,69352),(1024,134905),(1024,73378),(1025,69367),(1025,641785)]),([9,31,31744,1015808,1082401,2164802,4330468,17318416,32505856],[(1024,69367),(1024,134905)]),([9,31,31744,1015808,1082401,2164802,5214340,17318416,32505856],[(1024,5314),(1024,69367),(1025,645881)])]
def b119 : List Row := [([9,31,31744,1015808,1082401,2164802,8659208,17318416,32573506],[(1024,776260),(1024,5314),(1025,1702),(1025,132793),(1025,672439),(1025,705271)]),([9,31,31744,1015808,1082401,2164802,8659208,17318416,32641156],[(1024,5314),(1024,333004)]),([9,31,31744,1015808,1082401,2164802,8659208,17318896],[(1024,88738),(1024,204172),(1024,416428),(1025,69367),(1025,405175)]),([9,31,31744,1015808,1082401,2164802,8659208,17318896,32505856],[(1024,776260),(1024,203842),(1025,67255)]),([9,31,31744,1015808,1082401,2164802,8659208,32641156],[(1024,140482),(1024,206449),(1024,333004),(1025,132298),(1025,206449),(1025,1222),(1025,67257)]),([9,31,31744,1015808,1082401,2164802,8659208,33047056],[(1024,72898),(1024,204172),(1024,333004),(1025,66760),(1025,132793),(1025,1222),(1025,204172)]),([9,31,31744,1015808,1082401,2164802,8659944,17318416,32505856],[(1024,203842),(1024,640399)]),([9,31,31744,1015808,1082401,2164802,10824010,17318416,32505856],[(1024,776260),(1024,5314),(1025,1222),(1025,132298)]),([9,31,31744,1015808,1082401,2164802,17318416,21648020,32505856],[(1024,69367),(1024,5314),(1025,132298),(1025,341391)]),([9,31,31744,1015808,1082401,2164802,17318416,29224827,32505856],[(1024,776260),(1024,5314)]),([9,31,31744,1015808,1082401,2164831,4329604,17318416,32505856],[(1024,67319),(1024,132857),(1025,3281),(1025,68817),(1025,69367),(1025,134348)]),([9,31,31744,1015808,1082401,2165730,4329604,8659208,17318416],[(1024,88258),(1024,415948)]),([9,31,31744,1015808,1082401,2165730,4329604,8659208,17318416,32505856],[(1024,3270),(1024,15554),(1024,83138),(1024,145602),(1024,341190),(1024,641226)]),([9,31,31744,1015808,1082401,2194498,4329604,17318416,32505856],[(1024,5314),(1024,69367),(1025,210257),(1025,210321),(1025,407287)]),([9,31,31744,1015808,1082401,3115074,4329604,17318416,32505856],[(1024,5314),(1024,69367),(1025,208499),(1025,641785)]),([9,31,31744,1015808,1082401,4329604,8659208,17318416,32573506],[(1024,72898),(1024,333004)]),([9,31,31744,1015808,1082401,4329604,17318416,31389629,32505856],[(1024,5314),(1024,69367)]),([9,31,31744,1015808,1082401,4329604,17318416,32505856,32573506],[(1024,5314),(1024,69303)]),([9,31,31744,1015808,1082401,4329604,17318416,32573506],[(1024,5314),(1024,68823),(1024,134361),(1025,1766),(1025,67319),(1025,69367),(1025,132857),(1025,407287),(1025,641785)]),([9,31,31744,1015808,1083361,2164802,4329604,8659208,17318416,32505856],[(1024,333423),(1024,5794),(1024,201858)]),([9,31,31744,1015808,1083361,2164802,4329604,8659208,32505856],[(1024,778372),(1024,201858)]),([9,31,31744,1015808,1083361,2164802,4329604,17318416,32505856],[(1024,69367),(1024,134905)])]
def t113 : BT := .nd (blockTree b118) [9,31,31744,1015808,1082401,2164802,5412005,17318416,32505856] (blockTree b119)
def t114 : BT := .nd t112 [9,31,31744,1015808,1082401,2164802,4329604,8659208,17318896,32505856] t113
def t115 : BT := .nd t111 [9,31,992,1015808,1082401,2164802,4329604,8682760,17318416,32505856] t114
def b120 : List Row := [([9,31,31744,1015808,2065441,2164802,4329604,17318416,32505856],[(1024,5314),(1024,69367)]),([9,31,31744,1015808,2164802,4329604,5412005,17318416,32505856],[(1024,5314),(1024,134905),(1025,66760)]),([9,31,31744,1015808,2164802,4329604,8659208,17318416,17318896],[(1024,88738),(1024,201730),(1025,134905),(1025,638617)]),([9,31,31744,1015808,2164802,4329604,8659208,17318416,32573506],[(1024,5314),(1024,333004),(1025,1702)]),([9,31,31744,1015808,2164802,4329604,8659208,17318896],[(1024,628368),(1024,88738),(1024,201730),(1025,638617),(1025,134905),(1025,208217),(1025,342640),(1025,631539)]),([9,31,31744,1015808,2164802,4329604,8659208,17318896,32505856],[(1024,638287),(1024,201730),(1025,640665)]),([9,31,31744,1015808,2164802,4329604,8659944,17318416,32505856],[(1024,201730),(1024,638287)]),([9,31,31744,1015808,2164802,4329604,10824010,17318416,32505856],[(1024,5314),(1024,333004),(1025,66760),(1025,132298)]),([9,31,31744,1015808,2164802,4329604,17318416,18400817,32505856],[(1024,5314),(1024,69367),(1025,132298),(1025,341391)]),([9,31,31744,1015808,2164802,4329604,17318416,32472030,32505856],[(1024,5314),(1024,69367)]),([9,31,31744,1015808,2164802,4329604,17318416,32505856,32539681],[(1024,5314),(1024,69271),(1025,69367),(1025,333561),(1025,407287),(1025,641785)]),([9,31,31744,1015808,2164802,4330468,8659208,17318416],[(1024,638617),(1024,71330),(1024,201730),(1025,638617),(1025,132793),(1025,134905),(1025,342640)]),([9,31,31744,1015808,2164802,4330468,8659208,17318416,32505856],[(1024,201730),(1024,638287)]),([9,31,31744,1015808,4329604,8659208,17318416,32573506],[(1024,632017),(1024,5314),(1024,201730),(1025,1702),(1025,67240),(1025,333484)]),([9,31,31744,1015839,1082401,2164802,4329604,17318416,32505856],[(1024,632017),(1024,69367),(1025,69367)]),([9,31,31744,1047552,1082401,2164802,4329604,17318416,32505856],[(1024,5314),(1024,69367),(1025,140911),(1025,407287)]),([9,31,31744,1082401,2065441,2164802,4329604,17318416,32505856],[(1024,632017),(1024,5314),(1025,1233)]),([9,31,31744,1082401,2164802,4329604,5214340,17318416,32505856],[(1024,5314),(1024,134905),(1025,66770)]),([9,31,31744,1082401,2164802,4329604,8659944,17318416,32505856],[(1024,705145),(1024,213610)]),([9,31,31744,1082401,2164802,4329604,8659944,32505856],[(1024,205425),(1024,342640),(1024,213124),(1025,342640),(1025,213619)]),([9,31,31744,1082401,2164802,4329604,9412872,17318416,32505856],[(1024,632017),(1024,5314)]),([9,31,31744,1082401,2164802,4329604,17318416,32505856,32506848],[(1024,69367),(1024,134905),(1025,69367),(1025,407287)]),([9,31,31744,1082401,2164802,4329604,17318416,32505856,32538623],[(1024,213610),(1024,5314)])]
def b121 : List Row := [([9,31,31744,1082401,2164802,4330468,8659208,32505856],[(1024,204401),(1024,342640),(1024,213608),(1025,213618),(1025,342640)]),([9,31,31744,1082401,2164802,4330468,17318416,32505856],[(1024,641785),(1024,69226),(1024,343663),(1025,641785),(1025,69226),(1025,69367),(1025,206449),(1025,213751),(1025,342640),(1025,407287)]),([9,31,31744,1082401,2164802,5214340,8659208,17318416,32505856],[(1024,72898),(1024,333004)]),([9,31,31744,1082401,2164802,5214340,17318416,32505856],[(1024,5314),(1024,68817),(1024,134905),(1025,1222),(1025,66771),(1025,68817),(1025,69367),(1025,132298),(1025,210321),(1025,407287),(1025,645881)]),([9,31,31744,1082401,2164802,8659944,17318416,32505856],[(1024,411247),(1024,203842),(1024,213060),(1025,408178),(1025,206449),(1025,342640),(1025,405175)]),([9,31,31744,1082401,2164802,9412872,17318416,32505856],[(1024,72898),(1024,204172),(1024,333004),(1025,204172),(1025,66760),(1025,1222),(1025,132298),(1025,705271)]),([9,31,31744,1082401,4329604,9412872,17318416,32505856],[(1024,1222),(1024,66760),(1024,5314),(1025,206451),(1025,1222)]),([9,31,31744,1082401,5214340,8659208,17318416,32505856],[(1024,1222),(1024,66760),(1024,5314),(1025,1222),(1025,206450)]),([9,31,31744,1083361,2164802,4329604,8659208,17318416,32505856],[(1024,213610),(1024,333423)]),([9,31,31744,1083361,2164802,4329604,8659208,32505856],[(1024,202353),(1024,333423),(1024,213606),(1025,212593),(1025,408178)]),([9,31,31744,1083361,2164802,4329604,17318416,32505856],[(1024,641785),(1024,3690),(1024,69367),(1025,641785),(1025,3690),(1025,69367),(1025,206449),(1025,407287),(1025,408178)]),([9,31,31744,1083361,2164802,8659208,17318416,32505856],[(1024,411247),(1024,201794),(1024,213610),(1025,408178),(1025,206449),(1025,208272),(1025,405175),(1025,641785)]),([9,31,31744,2065441,2164802,4329604,8659208,17318416,32505856],[(1024,5314),(1024,333004)]),([9,31,31744,2065441,2164802,4329604,17318416,32505856],[(1024,3281),(1024,69367),(1024,5314),(1025,1235),(1025,3281),(1025,66760),(1025,69367),(1025,132298),(1025,210257),(1025,407287),(1025,641785)]),([9,31,31744,2065441,2164802,8659208,17318416,32505856],[(1024,72898),(1024,204172),(1024,333004),(1025,66760),(1025,204172),(1025,132298),(1025,672439)]),([9,31,31744,2065441,4329604,8659208,17318416,32505856],[(1024,1222),(1024,66760),(1024,5314),(1025,206449),(1025,66760)]),([9,31,31744,2164802,4329604,8659944,17318416,32505856],[(1024,201730),(1024,212996),(1024,343663),(1025,342640),(1025,408178),(1025,206449),(1025,638617)]),([9,31,31744,2164802,4329604,9412872,17318416,32505856],[(1024,5314),(1024,202060),(1024,333004),(1025,202060),(1025,1222),(1025,66760),(1025,132298)]),([9,31,31744,2164802,4330468,8659208,17318416,32505856],[(1024,201730),(1024,213610),(1024,343663),(1025,342640),(1025,638617),(1025,206449),(1025,641785)]),([9,31,31744,2164802,5214340,8659208,17318416,32505856],[(1024,5314),(1024,202060),(1024,333004),(1025,1222),(1025,132298),(1025,202060)]),([9,31,31775,1015808,1082401,2164802,4329604,17318416,32505856],[(1024,400588),(1024,69367),(1025,69367)]),([9,31,1015808,1047552,1082401,2164802,4329604,17318416,32505856],[(1024,5314),(1024,69367),(1025,5456),(1025,333456)])]
def t116 : BT := .nd (blockTree b120) [9,31,31744,1082401,2164802,4330468,8659208,17318416,32505856] (blockTree b121)
def b122 : List Row := [([9,31,1015808,1082401,2164802,4329604,8659208,17333776,32505856],[(1024,5314),(1024,333004)]),([9,31,1015808,1082401,2164802,4329604,8659944,17318416,32505856],[(1024,637264),(1024,208198),(1025,342640)]),([9,31,1015808,1082401,2164802,4329604,8659944,32505856],[(1024,342640),(1024,204930),(1024,208004),(1025,408178),(1025,342640),(1025,638617)]),([9,31,1015808,1082401,2164802,4329604,8682760,17318416,32505856],[(1024,333004),(1024,5314)]),([9,31,1015808,1082401,2164802,4329604,8682760,32505856],[(1024,140482),(1024,206449),(1024,332932),(1025,206449),(1025,132298),(1025,1222),(1025,66760),(1025,700153)]),([9,31,1015808,1082401,2164802,4329604,17318416,17333776,32505856],[(1024,333004),(1024,5314),(1025,132303)]),([9,31,1015808,1082401,2164802,4329604,17318416,32505856,32506848],[(1024,208198),(1024,69367),(1025,69367),(1025,333456)]),([9,31,1015808,1082401,2164802,4329604,17318416,32505856,33522687],[(1024,208198),(1024,5314)]),([9,31,1015808,1082401,2164802,4329604,17318896,32505856],[(1024,407287),(1024,134470),(1024,631120),(1025,407287),(1025,69367),(1025,134536),(1025,204172),(1025,208633),(1025,641785)]),([9,31,1015808,1082401,2164802,4329604,17333776,32505856],[(1024,5314),(1024,69367),(1024,134348),(1025,1222),(1025,66760),(1025,69367),(1025,132303),(1025,134348),(1025,208499),(1025,333561),(1025,416505),(1025,641785)]),([9,31,1015808,1082401,2164802,8659208,17318896,32505856],[(1024,204172),(1024,630096),(1024,208198),(1025,407287),(1025,208271)]),([9,31,1015808,1082401,2164802,8659944,17318416,32505856],[(1024,637330),(1024,203842),(1024,207940),(1025,408178),(1025,208270)]),([9,31,1015808,1082401,4329604,8659208,17333776,32505856],[(1024,1222),(1024,66760),(1024,5314),(1025,1222),(1025,204175)]),([9,31,1015808,1082401,4329604,8682760,17318416,32505856],[(1024,1222),(1024,66760),(1024,5314),(1025,202062),(1025,66760)]),([9,31,1015808,2164802,4329604,8659208,17318896,32505856],[(1024,202060),(1024,628048),(1024,208198),(1025,208207),(1025,342640),(1025,408178)]),([9,31,1015808,2164802,4329604,8659944,17318416,32505856],[(1024,202060),(1024,207876),(1024,637264),(1025,342640),(1025,208206),(1025,208270)]),([9,992,31744,31775,1082401,2164802,8659208,17318416,32505856],[(1024,705145),(1024,203842),(1025,204172),(1025,405175)]),([9,992,31744,1015808,1015839,2164802,4329604,8659208,17318416],[(1024,88738),(1024,201730),(1025,83351)]),([9,992,31744,1015808,1082401,2164802,2164831,4329604,8659208,17318416,32505856],[]),([9,992,31744,1015808,1082401,2164802,4329604,8659208,8659231,17318416,32505856],[]),([9,992,31744,1015808,1082401,2164802,4329604,8659208,17318431,32505856],[(1024,208010),(1024,213130),(1024,204930),(1024,343183),(1024,410767),(1024,767129)]),([9,992,31744,1015808,1082401,2164802,4329604,8659231,17318416,32505856],[(1024,3270),(1024,67255),(1024,69271)])]
def b123 : List Row := [([9,992,31744,1015808,1082401,2164802,4329631,8659208,32505856],[(1024,408178),(1024,205890)]),([9,992,31744,1015808,1082401,2164802,8659208,17318431,32505856],[(1024,640399),(1024,203842)]),([9,992,31744,1015808,1082401,2164831,4329604,8659208,17318416,32505856],[(1024,67319),(1024,67223)]),([9,992,31744,1015808,1082401,2164831,4329604,17318416,32505856],[(1024,67319),(1024,132857)]),([9,992,31744,1015808,1082401,4329604,8659231,17318416,32505856],[(1024,1222),(1024,66760)]),([9,992,31744,1015808,1082401,4329604,17318416,32505856,32573506],[(1024,197638),(1024,69303),(1025,407287),(1025,641785)]),([9,992,31744,1015808,1082431,2164802,4329604,8659208],[(1024,408178),(1024,25200),(1024,205826),(1025,638617),(1025,657081),(1025,639673)]),([9,992,31744,1015808,1082431,2164802,4329604,8659208,17318416],[(1024,88738),(1024,416428)]),([9,992,31744,1015808,1082431,2164802,4329604,8659208,17318416,32505856],[(1024,203778),(1024,205826),(1024,204802),(1024,212998),(1024,636944),(1024,647184),(1024,710658)]),([9,992,31744,1015808,1082431,2164802,4329604,8659208,32505856],[(1024,778244),(1024,205826)]),([9,992,31744,1015808,1082431,2164802,8659208,17318416],[(1024,640399),(1024,23202),(1024,203778),(1025,657079),(1025,407287)]),([9,992,31744,1015808,1082431,2164802,8659208,17318416,32505856],[(1024,776196),(1024,203778)]),([9,992,31744,1015808,2164802,4329604,8659208,17318416,32506848],[(1024,689305),(1024,201730),(1025,202060)]),([9,992,31744,1015808,2164802,4329604,8659208,17318416,32539681],[(1024,197638),(1024,689239)]),([9,992,31744,1015808,2164802,4329604,8659208,17318431,32505856],[(1024,638287),(1024,201730)]),([9,992,31744,1015808,2164802,4329604,8659208,17318896,32505856],[(1024,638617),(1024,201730),(1025,208207)]),([9,992,31744,1015808,2164802,4329604,8659944,17318416,32505856],[(1024,638617),(1024,201730),(1025,1225),(1025,208206)]),([9,992,31744,1015808,2164802,4329604,10824010,17318416,32505856],[(1024,197638),(1024,638287),(1025,66760),(1025,132298)]),([9,992,31744,1015808,2164802,4329604,17318416,32505856,32539681],[(1024,197638),(1024,69271),(1025,69367),(1025,407287)]),([9,992,31744,1015808,2164802,4329604,17318416,32539681],[(1024,3159),(1024,134169),(1024,68631),(1025,134905),(1025,69367),(1025,407287),(1025,198374)]),([9,992,31744,1015808,2164802,4329631,8659208,17318416,32505856],[(1024,201730),(1024,638287)]),([9,992,31744,1015808,2164802,4330468,8659208,17318416,32505856],[(1024,638617),(1024,201730),(1025,72914),(1025,204172)])]
def t117 : BT := .nd (blockTree b122) [9,992,31744,1015808,1082401,2164802,4329631,8659208,17318416,32505856] (blockTree b123)
def t118 : BT := .nd t116 [9,31,1015808,1082401,2164802,4329604,8659208,17318896,32505856] t117
def b124 : List Row := [([9,992,31744,1016800,2164802,4329604,8659208,17318416,32505856],[(1024,213610),(1024,201730),(1025,202060)]),([9,992,31744,1082401,2164802,4329604,8659208,17318431,32505856],[(1024,343183),(1024,213130)]),([9,992,31744,1082401,2164802,4329604,8659208,17809936,32505856],[(1024,689239),(1024,197638)]),([9,992,31744,1082401,2164802,4329604,8659231,17318416,32505856],[(1024,213610),(1024,343663)]),([9,992,31744,1082401,2164802,4329604,9412872,17318416,32505856],[(1024,197770),(1024,689239)]),([9,992,31744,1082401,2164802,4329604,17318416,17318431,32505856],[(1024,69367),(1024,213130),(1025,3690),(1025,69226),(1025,206449),(1025,342640),(1025,408178)]),([9,992,31744,1082401,2164802,8659208,17318416,17318431,32505856],[(1024,203842),(1024,213130),(1025,342640),(1025,408178)]),([9,992,31744,1082401,2164802,8659208,17318431,32505856],[(1024,83343),(1024,203842),(1024,213066),(1025,408178),(1025,14736),(1025,204172),(1025,342640),(1025,405175)]),([9,992,31744,1082401,2164802,9412872,17318416,32505856],[(1024,626063),(1024,197638),(1024,203842),(1025,84727),(1025,66760),(1025,204172)]),([9,992,31744,1082401,2164831,4329604,8659208,17318416,32505856],[(1024,198250),(1024,343663)]),([9,992,31744,1082401,2164831,4329604,17318416,32505856],[(1024,198250),(1024,67319),(1024,132857),(1025,641785),(1025,82679),(1025,206449),(1025,342640),(1025,407287),(1025,408178)]),([9,992,31744,1082401,3115074,4329604,8659208,17318416,32505856],[(1024,197770),(1024,689239)]),([9,992,31744,1082401,3115074,4329604,17318416,32505856],[(1024,69367),(1024,134905),(1024,197638),(1025,69367),(1025,407287),(1025,134905),(1025,641785)]),([9,992,31744,1082401,3115074,8659208,17318416,32505856],[(1024,624015),(1024,197638),(1024,203792),(1025,69367),(1025,72914),(1025,204178)]),([9,992,31744,1082401,4329604,8659208,17318416,17318431,32505856],[(1024,1222),(1024,66760),(1025,342640),(1025,408178),(1025,641785)]),([9,992,31744,1082401,4329604,8659231,17318416,32505856],[(1024,1222),(1024,66760),(1024,15561),(1025,206449),(1025,639673),(1025,342640),(1025,408178),(1025,641785)]),([9,992,31744,1082401,4329604,9412872,17318416,32505856],[(1024,1222),(1024,66760),(1024,132298),(1025,1222),(1025,67255),(1025,140492)]),([9,992,31744,2164802,3115074,4329604,8659208,17318416,32505856],[(1024,638617),(1024,197638),(1025,5329),(1025,72914)]),([9,992,31744,2164802,4329604,8659208,17318416,17318431,32505856],[(1024,201730),(1024,213130),(1025,342640),(1025,408178)]),([9,992,31744,2164802,4329604,8659208,17318431,32505856],[(1024,213002),(1024,15695),(1024,201730),(1025,638617),(1025,408178),(1025,342640)]),([9,992,31744,2164802,4329604,9412872,17318416,32505856],[(1024,197638),(1024,201730),(1024,625999),(1025,1222),(1025,66760),(1025,132298),(1025,202060)]),([9,992,31744,3115074,4329604,8659208,17318416,32505856],[(1024,197638),(1024,201730),(1024,623951),(1025,5329),(1025,72914),(1025,202060),(1025,202065),(1025,342641)])]
def b125 : List Row := [([9,992,1015808,1082401,2164802,4329604,4329631,17318416,32505856],[(1024,207944),(1024,134905),(1025,3479),(1025,134536),(1025,204172),(1025,408178)]),([9,992,1015808,1082401,2164802,4329604,8659231,17318416,32505856],[(1024,637264),(1024,208198)]),([9,992,1015808,1082401,2164802,4329604,8682760,17318416,32505856],[(1024,197638),(1024,689239)]),([9,992,1015808,1082401,2164802,4329604,8682760,32505856],[(1024,396914),(1024,197638),(1024,205954),(1025,146169),(1025,132298)]),([9,992,1015808,1082401,2164802,4329631,8659208,17318416,32505856],[(1024,637010),(1024,207944)]),([9,992,1015808,1082401,2164802,4329631,8659208,32505856],[(1024,80498),(1024,205890),(1024,207944),(1025,408178),(1025,206449),(1025,342640),(1025,638617)]),([9,992,1015808,1082401,2164802,4357252,8659208,17318416,32505856],[(1024,689239),(1024,197638)]),([9,992,1015808,1082401,2164831,4329604,8659208,17318416,32505856],[(1024,197958),(1024,637264)]),([9,992,1015808,1082401,2164831,4329604,17318416,32505856],[(1024,407287),(1024,132857),(1024,197958),(1025,407287),(1025,77559),(1025,204172),(1025,408178),(1025,641785)]),([9,992,1015808,1082401,2194498,4329604,8659208,17318416,32505856],[(1024,197638),(1024,689239)]),([9,992,1015808,1082401,2194498,4329604,8659208,32505856],[(1024,394866),(1024,197638),(1024,205954),(1025,134905),(1025,140495)]),([9,992,1015808,1082401,2194498,4329604,17318416,32505856],[(1024,204943),(1024,69367),(1024,134905),(1025,134905),(1025,69367),(1025,407287),(1025,641785)]),([9,992,1015808,1082401,4329604,8659231,17318416,32505856],[(1024,145609),(1024,1222),(1024,66760),(1025,202060),(1025,405175)]),([9,992,1015808,1082401,4329604,8682760,17318416,32505856],[(1024,1222),(1024,66760),(1024,132298),(1025,1222),(1025,67255)]),([9,992,1015808,1082431,2164802,4329604,8659208,17318416,32505856],[(1024,636944),(1024,207878)]),([9,992,1015808,1082431,2164802,4329604,8659208,32505856],[(1024,14960),(1024,205826),(1024,207878),(1025,342640),(1025,408178),(1025,206449),(1025,638617)]),([9,992,1015808,1082431,2164802,8659208,17318416,32505856],[(1024,637330),(1024,203778),(1024,207878),(1025,408178),(1025,204172)]),([9,992,1015808,1113121,2164802,4329604,8659208,17318416,32505856],[(1024,689305),(1024,197638)]),([9,992,1015808,1113121,2164802,8659208,17318416,32505856],[(1024,640015),(1024,197638),(1024,203788),(1025,69367),(1025,66760)]),([9,992,1015808,2164802,2194498,4329604,8659208,17318416,32505856],[(1024,197638),(1024,638287),(1025,140495),(1025,204172),(1025,208206)]),([9,992,1015808,2164802,4329631,8659208,17318416,32505856],[(1024,146071),(1024,201730),(1024,207880),(1025,202060),(1025,342640)]),([9,992,1015808,2164802,4357252,8659208,17318416,32505856],[(1024,197638),(1024,201730),(1024,638031),(1025,1222),(1025,204172),(1025,132298)])]
def t119 : BT := .nd (blockTree b124) [9,992,1015808,1015839,1082401,2164802,4329604,8659208,32505856] (blockTree b125)
def b126 : List Row := [([9,31744,1015808,1015839,1082401,2164802,4329604,17318416,32505856],[(1024,5314),(1024,69367),(1025,5456),(1025,5776)]),([9,31744,1015808,1082401,2164802,4329604,8659231,17318416,32505856],[(1024,5314),(1024,333004)]),([9,31744,1015808,1082401,2164802,4329604,8659944,17318416,32505856],[(1024,689239),(1024,197638),(1025,142542)]),([9,31744,1015808,1082401,2164802,4329604,8659944,32505856],[(1024,408178),(1024,197638),(1024,199810),(1025,141049),(1025,132298),(1025,132793)]),([9,31744,1015808,1082401,2164802,4329604,17318416,32505856,32506848],[(1024,197638),(1024,69367),(1025,5776),(1025,407287)]),([9,31744,1015808,1082401,2164802,4329604,17318416,32505856,33554400],[(1024,197638),(1024,69367)]),([9,31744,1015808,1082401,2164802,8659944,17318416,32505856],[(1024,640399),(1024,197638),(1024,199746),(1025,74487),(1025,66761),(1025,67255),(1025,208270)]),([9,31744,1015808,1082401,4329604,8659231,17318416,32505856],[(1024,1222),(1024,66760),(1024,5314),(1025,5321),(1025,204172)]),([9,31744,1015808,2164802,4329604,8659944,17318416,32505856],[(1024,197636),(1024,199682),(1024,638287),(1025,1225),(1025,66760),(1025,66761),(1025,74487),(1025,132298),(1025,141049),(1025,208206)]),([10,31,992,31744,1015808,1082401,2164802,4329604,8659208],[(1024,408178),(1024,88738),(1024,205954),(1025,132793),(1025,638617)]),([10,31,992,31744,1015808,1082401,2164802,4329604,8659208,17318416],[(1024,88738),(1024,416428)]),([10,31,992,31744,1015808,1082401,2164802,4329604,8659208,17318416,32505856],[(1024,1222),(1024,5314),(1024,88738),(1024,197638),(1024,203842),(1024,208264),(1024,202060),(1024,405175),(1024,69367),(1024,72898),(1024,205954)]),([10,31,992,31744,1015808,1082401,2164802,4329604,8659208,32505856],[(1024,342640),(1024,205954)]),([10,31,992,31744,1015808,1082401,2164802,4329604,17318416],[(1024,69367),(1024,134905),(1024,88738),(1025,69367),(1025,641785)]),([10,31,992,31744,1015808,1082401,2164802,4329604,17318416,32505856],[(1024,69367),(1024,134905)]),([10,31,992,31744,1015808,1082401,2164802,8659208,17318416],[(1024,640399),(1024,88738),(1024,203842),(1025,67255),(1025,407287)]),([10,31,992,31744,1015808,1082401,2164802,8659208,17318416,32505856],[(1024,776260),(1024,203842),(1025,67255)]),([10,31,992,31744,1015808,1082401,4329604,8659208,17318416],[(1024,1222),(1024,66760),(1024,88738),(1025,67255),(1025,639673),(1025,69367)]),([10,31,992,31744,1015808,1082401,4329604,8659208,17318416,32505856],[(1024,1222),(1024,66760),(1025,3270)]),([10,31,992,31744,1015808,2164802,4329604,8659208,17318416],[(1024,638617),(1024,88738),(1024,201730),(1025,638617),(1025,132793),(1025,134905),(1025,342640)]),([10,31,992,31744,1015808,2164802,4329604,8659208,17318416,32505856],[(1024,201730),(1024,638287),(1025,640665)]),([10,31,992,31744,1082401,2164802,4329604,8659208,17318416,32505856],[(1024,213610),(1024,343663)])]
def b127 : List Row := [([10,31,992,31744,1082401,2164802,4329604,17318416,32505856],[(1024,213610),(1024,69367),(1024,134905),(1025,641785),(1025,69367),(1025,206449),(1025,342640),(1025,407287),(1025,408178)]),([10,31,992,31744,1082401,2164802,8659208,17318416,32505856],[(1024,411247),(1024,203842),(1024,213610),(1025,408178),(1025,204172),(1025,206449),(1025,342640),(1025,405175),(1025,641785)]),([10,31,992,31744,1082401,4329604,8659208,17318416,32505856],[(1024,1222),(1024,66760),(1024,132298),(1025,206449),(1025,639673),(1025,641785),(1025,342640),(1025,408178)]),([10,31,992,31744,2164802,4329604,8659208,17318416,32505856],[(1024,213610),(1024,201730),(1024,343663),(1025,638617),(1025,408178),(1025,206449),(1025,342640),(1025,641785)]),([10,31,992,1015808,1082401,2164802,4329604,8659208,17318416,32505856],[(1024,208198),(1024,637264),(1025,342640)]),([10,31,992,1015808,1082401,2164802,4329604,8659208,32505856],[(1024,342640),(1024,205954),(1024,208198),(1025,342640),(1025,408178),(1025,206449),(1025,638617)]),([10,31,992,1015808,1082401,2164802,4329604,17318416,32505856],[(1024,407287),(1024,134905),(1024,208198),(1025,407287),(1025,69367),(1025,204172),(1025,408178),(1025,641785)]),([10,31,992,1015808,1082401,2164802,8659208,17318416,32505856],[(1024,637330),(1024,203842),(1024,208198),(1025,408178),(1025,204172)]),([10,31,992,1015808,1082401,4329604,8659208,17318416,32505856],[(1024,208198),(1024,66760),(1024,1222),(1025,202060),(1025,405175),(1025,202062)]),([10,31,992,1015808,2164802,4329604,8659208,17318416,32505856],[(1024,202060),(1024,208198),(1024,637264),(1025,202060),(1025,342640),(1025,204172)]),([10,31,31744,1015808,1082401,2164802,4329604,8659208,17318416,32505856],[(1024,5314),(1024,333004)]),([10,31,31744,1015808,1082401,2164802,4329604,8659208,32505856],[(1024,140482),(1024,206449),(1024,333004),(1025,132298),(1025,206449),(1025,1222),(1025,66760)]),([10,31,31744,1015808,1082401,2164802,4329604,17318416,32505856],[(1024,5314),(1024,69367),(1024,134905),(1025,1222),(1025,66760),(1025,69367),(1025,132298),(1025,407287),(1025,641785)]),([10,31,31744,1015808,1082401,2164802,8659208,17318416,32505856],[(1024,632017),(1024,5314),(1024,203842),(1025,66760),(1025,204172),(1025,1222),(1025,132298)]),([10,31,31744,1015808,1082401,4329604,8659208,17318416,32505856],[(1024,1222),(1024,66760),(1024,5314),(1025,1222),(1025,204172)]),([10,31,31744,1015808,2164802,4329604,8659208,17318416,32505856],[(1024,632017),(1024,5314),(1024,201730),(1025,1222),(1025,66760),(1025,132298),(1025,202060)]),([10,992,31744,1015808,1082401,2164802,4329604,8659208,17318416,32505856],[(1024,197638),(1024,689239),(1025,140492)]),([10,992,31744,1015808,1082401,2164802,4329604,8659208,32505856],[(1024,408178),(1024,197638),(1024,205954),(1025,134905),(1025,132298)]),([10,992,31744,1015808,1082401,2164802,4329604,17318416,32505856],[(1024,69367),(1024,134905),(1024,197638),(1025,69367),(1025,134905),(1025,407287),(1025,641785)]),([10,992,31744,1015808,1082401,2164802,8659208,17318416,32505856],[(1024,640399),(1024,197638),(1024,203842),(1025,69367),(1025,66760),(1025,204172)]),([10,992,31744,1015808,1082401,4329604,8659208,17318416,32505856],[(1024,1222),(1024,66760),(1024,132298),(1025,1222),(1025,67255),(1025,3270),(1025,140492)]),([10,992,31744,1015808,2164802,4329604,8659208,17318416,32505856],[(1024,197638),(1024,201730),(1024,638287),(1025,1222),(1025,66760),(1025,132298),(1025,202060)])]
def t120 : BT := .nd (blockTree b126) [10,31,992,31744,1082401,2164802,4329604,8659208,32505856] (blockTree b127)
def t121 : BT := .nd t119 [9,31744,31775,1015808,1082401,2164802,4329604,17318416,32505856] t120
def t122 : BT := .nd t118 [9,992,31744,1015808,4329604,8659208,17318416,32539681] t121
def t123 : BT := .nd t115 [9,31,31744,1015808,1083361,2164802,8659208,17318416,32505856] t122
def t124 : BT := .nd t108 [8,1015808,1082401,2164802,4329631,8659944,32505856] t123
def t125 : BT := .nd t93 [8,31,31744,2065441,2164802,17318416,29224827,32505856] t124
def t126 : BT := .nd t62 [7,992,1015808,1082401,2164802,4329604,8659231,17333776,33047056] t125
def mT : BT := t126
def mP := bigStep 33554431 Y_ PD_ PM_ G_ mT
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb0 : Covered mP (blockTree b0) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb1 : Covered mP (blockTree b1) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb2 : Covered mP (blockTree b2) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb3 : Covered mP (blockTree b3) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb4 : Covered mP (blockTree b4) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb5 : Covered mP (blockTree b5) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb6 : Covered mP (blockTree b6) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb7 : Covered mP (blockTree b7) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb8 : Covered mP (blockTree b8) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb9 : Covered mP (blockTree b9) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb10 : Covered mP (blockTree b10) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb11 : Covered mP (blockTree b11) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb12 : Covered mP (blockTree b12) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb13 : Covered mP (blockTree b13) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb14 : Covered mP (blockTree b14) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb15 : Covered mP (blockTree b15) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb16 : Covered mP (blockTree b16) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb17 : Covered mP (blockTree b17) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb18 : Covered mP (blockTree b18) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb19 : Covered mP (blockTree b19) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb20 : Covered mP (blockTree b20) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb21 : Covered mP (blockTree b21) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb22 : Covered mP (blockTree b22) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb23 : Covered mP (blockTree b23) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb24 : Covered mP (blockTree b24) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb25 : Covered mP (blockTree b25) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb26 : Covered mP (blockTree b26) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb27 : Covered mP (blockTree b27) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb28 : Covered mP (blockTree b28) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb29 : Covered mP (blockTree b29) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb30 : Covered mP (blockTree b30) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb31 : Covered mP (blockTree b31) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb32 : Covered mP (blockTree b32) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb33 : Covered mP (blockTree b33) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb34 : Covered mP (blockTree b34) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb35 : Covered mP (blockTree b35) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb36 : Covered mP (blockTree b36) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb37 : Covered mP (blockTree b37) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb38 : Covered mP (blockTree b38) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb39 : Covered mP (blockTree b39) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb40 : Covered mP (blockTree b40) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb41 : Covered mP (blockTree b41) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb42 : Covered mP (blockTree b42) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb43 : Covered mP (blockTree b43) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb44 : Covered mP (blockTree b44) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb45 : Covered mP (blockTree b45) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb46 : Covered mP (blockTree b46) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb47 : Covered mP (blockTree b47) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb48 : Covered mP (blockTree b48) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb49 : Covered mP (blockTree b49) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb50 : Covered mP (blockTree b50) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb51 : Covered mP (blockTree b51) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb52 : Covered mP (blockTree b52) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb53 : Covered mP (blockTree b53) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb54 : Covered mP (blockTree b54) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb55 : Covered mP (blockTree b55) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb56 : Covered mP (blockTree b56) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb57 : Covered mP (blockTree b57) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb58 : Covered mP (blockTree b58) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb59 : Covered mP (blockTree b59) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb60 : Covered mP (blockTree b60) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb61 : Covered mP (blockTree b61) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb62 : Covered mP (blockTree b62) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb63 : Covered mP (blockTree b63) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb64 : Covered mP (blockTree b64) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb65 : Covered mP (blockTree b65) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb66 : Covered mP (blockTree b66) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb67 : Covered mP (blockTree b67) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb68 : Covered mP (blockTree b68) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb69 : Covered mP (blockTree b69) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb70 : Covered mP (blockTree b70) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb71 : Covered mP (blockTree b71) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb72 : Covered mP (blockTree b72) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb73 : Covered mP (blockTree b73) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb74 : Covered mP (blockTree b74) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb75 : Covered mP (blockTree b75) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb76 : Covered mP (blockTree b76) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb77 : Covered mP (blockTree b77) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb78 : Covered mP (blockTree b78) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb79 : Covered mP (blockTree b79) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb80 : Covered mP (blockTree b80) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb81 : Covered mP (blockTree b81) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb82 : Covered mP (blockTree b82) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb83 : Covered mP (blockTree b83) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb84 : Covered mP (blockTree b84) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb85 : Covered mP (blockTree b85) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb86 : Covered mP (blockTree b86) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb87 : Covered mP (blockTree b87) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb88 : Covered mP (blockTree b88) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb89 : Covered mP (blockTree b89) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb90 : Covered mP (blockTree b90) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb91 : Covered mP (blockTree b91) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb92 : Covered mP (blockTree b92) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb93 : Covered mP (blockTree b93) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb94 : Covered mP (blockTree b94) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb95 : Covered mP (blockTree b95) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb96 : Covered mP (blockTree b96) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb97 : Covered mP (blockTree b97) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb98 : Covered mP (blockTree b98) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb99 : Covered mP (blockTree b99) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb100 : Covered mP (blockTree b100) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb101 : Covered mP (blockTree b101) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb102 : Covered mP (blockTree b102) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb103 : Covered mP (blockTree b103) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb104 : Covered mP (blockTree b104) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb105 : Covered mP (blockTree b105) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb106 : Covered mP (blockTree b106) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb107 : Covered mP (blockTree b107) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb108 : Covered mP (blockTree b108) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb109 : Covered mP (blockTree b109) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb110 : Covered mP (blockTree b110) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb111 : Covered mP (blockTree b111) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb112 : Covered mP (blockTree b112) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb113 : Covered mP (blockTree b113) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb114 : Covered mP (blockTree b114) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb115 : Covered mP (blockTree b115) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb116 : Covered mP (blockTree b116) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb117 : Covered mP (blockTree b117) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb118 : Covered mP (blockTree b118) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb119 : Covered mP (blockTree b119) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb120 : Covered mP (blockTree b120) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb121 : Covered mP (blockTree b121) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb122 : Covered mP (blockTree b122) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb123 : Covered mP (blockTree b123) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb124 : Covered mP (blockTree b124) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb125 : Covered mP (blockTree b125) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb126 : Covered mP (blockTree b126) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb127 : Covered mP (blockTree b127) := coveredBlock _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct0 : Covered mP t0 := coveredNode cb0 cb1 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct1 : Covered mP t1 := coveredNode cb2 cb3 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct2 : Covered mP t2 := coveredNode ct0 ct1 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct3 : Covered mP t3 := coveredNode cb4 cb5 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct4 : Covered mP t4 := coveredNode cb6 cb7 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct5 : Covered mP t5 := coveredNode ct3 ct4 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct6 : Covered mP t6 := coveredNode ct2 ct5 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct7 : Covered mP t7 := coveredNode cb8 cb9 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct8 : Covered mP t8 := coveredNode cb10 cb11 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct9 : Covered mP t9 := coveredNode ct7 ct8 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct10 : Covered mP t10 := coveredNode cb12 cb13 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct11 : Covered mP t11 := coveredNode cb14 cb15 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct12 : Covered mP t12 := coveredNode ct10 ct11 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct13 : Covered mP t13 := coveredNode ct9 ct12 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct14 : Covered mP t14 := coveredNode ct6 ct13 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct15 : Covered mP t15 := coveredNode cb16 cb17 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct16 : Covered mP t16 := coveredNode cb18 cb19 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct17 : Covered mP t17 := coveredNode ct15 ct16 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct18 : Covered mP t18 := coveredNode cb20 cb21 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct19 : Covered mP t19 := coveredNode cb22 cb23 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct20 : Covered mP t20 := coveredNode ct18 ct19 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct21 : Covered mP t21 := coveredNode ct17 ct20 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct22 : Covered mP t22 := coveredNode cb24 cb25 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct23 : Covered mP t23 := coveredNode cb26 cb27 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct24 : Covered mP t24 := coveredNode ct22 ct23 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct25 : Covered mP t25 := coveredNode cb28 cb29 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct26 : Covered mP t26 := coveredNode cb30 cb31 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct27 : Covered mP t27 := coveredNode ct25 ct26 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct28 : Covered mP t28 := coveredNode ct24 ct27 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct29 : Covered mP t29 := coveredNode ct21 ct28 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct30 : Covered mP t30 := coveredNode ct14 ct29 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct31 : Covered mP t31 := coveredNode cb32 cb33 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct32 : Covered mP t32 := coveredNode cb34 cb35 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct33 : Covered mP t33 := coveredNode ct31 ct32 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct34 : Covered mP t34 := coveredNode cb36 cb37 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct35 : Covered mP t35 := coveredNode cb38 cb39 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct36 : Covered mP t36 := coveredNode ct34 ct35 (h := [(1024,82596),(1024,1222)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct37 : Covered mP t37 := coveredNode ct33 ct36 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct38 : Covered mP t38 := coveredNode cb40 cb41 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct39 : Covered mP t39 := coveredNode cb42 cb43 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct40 : Covered mP t40 := coveredNode ct38 ct39 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct41 : Covered mP t41 := coveredNode cb44 cb45 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct42 : Covered mP t42 := coveredNode cb46 cb47 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct43 : Covered mP t43 := coveredNode ct41 ct42 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct44 : Covered mP t44 := coveredNode ct40 ct43 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct45 : Covered mP t45 := coveredNode ct37 ct44 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct46 : Covered mP t46 := coveredNode cb48 cb49 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct47 : Covered mP t47 := coveredNode cb50 cb51 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct48 : Covered mP t48 := coveredNode ct46 ct47 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct49 : Covered mP t49 := coveredNode cb52 cb53 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct50 : Covered mP t50 := coveredNode cb54 cb55 (h := [(1024,208004),(1024,5314)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct51 : Covered mP t51 := coveredNode ct49 ct50 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct52 : Covered mP t52 := coveredNode ct48 ct51 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct53 : Covered mP t53 := coveredNode cb56 cb57 (h := [(1024,3281),(1024,5314)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct54 : Covered mP t54 := coveredNode cb58 cb59 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct55 : Covered mP t55 := coveredNode ct53 ct54 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct56 : Covered mP t56 := coveredNode cb60 cb61 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct57 : Covered mP t57 := coveredNode cb62 cb63 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct58 : Covered mP t58 := coveredNode ct56 ct57 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct59 : Covered mP t59 := coveredNode ct55 ct58 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct60 : Covered mP t60 := coveredNode ct52 ct59 (h := [(1024,333004),(1024,5314),(1025,132857)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct61 : Covered mP t61 := coveredNode ct45 ct60 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct62 : Covered mP t62 := coveredNode ct30 ct61 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct63 : Covered mP t63 := coveredNode cb64 cb65 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct64 : Covered mP t64 := coveredNode cb66 cb67 (h := [(1024,328791),(1024,197638)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct65 : Covered mP t65 := coveredNode ct63 ct64 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct66 : Covered mP t66 := coveredNode cb68 cb69 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct67 : Covered mP t67 := coveredNode cb70 cb71 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct68 : Covered mP t68 := coveredNode ct66 ct67 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct69 : Covered mP t69 := coveredNode ct65 ct68 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct70 : Covered mP t70 := coveredNode cb72 cb73 (h := [(1024,15759),(1024,203842)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct71 : Covered mP t71 := coveredNode cb74 cb75 (h := [(1024,638031),(1024,201730)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct72 : Covered mP t72 := coveredNode ct70 ct71 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct73 : Covered mP t73 := coveredNode cb76 cb77 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct74 : Covered mP t74 := coveredNode cb78 cb79 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct75 : Covered mP t75 := coveredNode ct73 ct74 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct76 : Covered mP t76 := coveredNode ct72 ct75 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct77 : Covered mP t77 := coveredNode ct69 ct76 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct78 : Covered mP t78 := coveredNode cb80 cb81 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct79 : Covered mP t79 := coveredNode cb82 cb83 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct80 : Covered mP t80 := coveredNode ct78 ct79 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct81 : Covered mP t81 := coveredNode cb84 cb85 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct82 : Covered mP t82 := coveredNode cb86 cb87 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct83 : Covered mP t83 := coveredNode ct81 ct82 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct84 : Covered mP t84 := coveredNode ct80 ct83 (h := [(1024,205954),(1024,208490)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct85 : Covered mP t85 := coveredNode cb88 cb89 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct86 : Covered mP t86 := coveredNode cb90 cb91 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct87 : Covered mP t87 := coveredNode ct85 ct86 (h := [(1024,5314),(1024,68823),(1025,645881)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct88 : Covered mP t88 := coveredNode cb92 cb93 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct89 : Covered mP t89 := coveredNode cb94 cb95 (h := [(1024,705145),(1024,203842),(1025,14736),(1025,667319)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct90 : Covered mP t90 := coveredNode ct88 ct89 (h := [(1024,83138),(1024,410828)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct91 : Covered mP t91 := coveredNode ct87 ct90 (h := [(1024,5314),(1024,333004)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct92 : Covered mP t92 := coveredNode ct84 ct91 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct93 : Covered mP t93 := coveredNode ct77 ct92 (h := [(1024,5794),(1024,205425)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct94 : Covered mP t94 := coveredNode cb96 cb97 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct95 : Covered mP t95 := coveredNode cb98 cb99 (h := [(1024,134905),(1024,5314)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct96 : Covered mP t96 := coveredNode ct94 ct95 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct97 : Covered mP t97 := coveredNode cb100 cb101 (h := [(1024,202348),(1024,405106),(1024,208486),(1025,343665),(1025,641785)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct98 : Covered mP t98 := coveredNode cb102 cb103 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct99 : Covered mP t99 := coveredNode ct97 ct98 (h := [(1024,83684)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct100 : Covered mP t100 := coveredNode ct96 ct99 (h := [(1024,399020),(1024,71330),(1025,132793),(1025,134905)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct101 : Covered mP t101 := coveredNode cb104 cb105 (h := [(1024,198250),(1024,67223),(1025,82679),(1025,407287)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct102 : Covered mP t102 := coveredNode cb106 cb107 (h := [(1024,145609),(1024,1222),(1024,66760),(1025,202412),(1025,79607),(1025,206449)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct103 : Covered mP t103 := coveredNode ct101 ct102 (h := [(1024,67223)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct104 : Covered mP t104 := coveredNode cb108 cb109 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct105 : Covered mP t105 := coveredNode cb110 cb111 (h := [(1024,197638),(1024,68817)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct106 : Covered mP t106 := coveredNode ct104 ct105 (h := [(1024,197638),(1024,68823)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct107 : Covered mP t107 := coveredNode ct103 ct106 (h := [(1024,636930),(1024,207878)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct108 : Covered mP t108 := coveredNode ct100 ct107 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct109 : Covered mP t109 := coveredNode cb112 cb113 (h := []) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct110 : Covered mP t110 := coveredNode cb114 cb115 (h := [(1024,639737),(1024,69367)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct111 : Covered mP t111 := coveredNode ct109 ct110 (h := [(1024,416428),(1024,88738),(1025,342643),(1025,631539)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct112 : Covered mP t112 := coveredNode cb116 cb117 (h := [(1024,208198),(1024,1431),(1024,66760),(1025,202412),(1025,204172),(1025,405175),(1025,202478)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct113 : Covered mP t113 := coveredNode cb118 cb119 (h := [(1024,69367),(1024,5314),(1025,1222),(1025,678649)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct114 : Covered mP t114 := coveredNode ct112 ct113 (h := [(1024,140962),(1024,632144),(1024,632210),(1024,141028),(1024,632464)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct115 : Covered mP t115 := coveredNode ct111 ct114 (h := [(1024,341190),(1024,341616),(1024,67255),(1024,205954),(1024,407191),(1024,767129)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct116 : Covered mP t116 := coveredNode cb120 cb121 (h := [(1024,213610),(1024,343663)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct117 : Covered mP t117 := coveredNode cb122 cb123 (h := [(1024,207944),(1024,204866),(1024,213064),(1024,637010),(1024,772183)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct118 : Covered mP t118 := coveredNode ct116 ct117 (h := [(1024,208198),(1024,632144)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct119 : Covered mP t119 := coveredNode cb124 cb125 (h := [(1024,699799),(1024,205954),(1025,206449),(1025,638617)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct120 : Covered mP t120 := coveredNode cb126 cb127 (h := [(1024,206449),(1024,342640),(1024,213610),(1025,342640),(1025,206449)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct121 : Covered mP t121 := coveredNode ct119 ct120 (h := [(1024,72898),(1024,69367),(1025,140911),(1025,407287)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct122 : Covered mP t122 := coveredNode ct118 ct121 (h := [(1024,1111),(1024,66760),(1024,132121),(1025,132298),(1025,67255),(1025,68808),(1025,140492)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct123 : Covered mP t123 := coveredNode ct115 ct122 (h := [(1024,776260),(1024,201794)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct124 : Covered mP t124 := coveredNode ct108 ct123 (h := [(1024,80498),(1024,204866),(1024,207940),(1025,408178),(1025,342640),(1025,638617)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct125 : Covered mP t125 := coveredNode ct93 ct124 (h := [(1024,3281),(1024,5314)]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ct126 : Covered mP t126 := coveredNode ct62 ct125 (h := []) (by decide +kernel)
theorem mgood : Covered mP mT := ct126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (12063829 : ℕ).testBit (5 * u.val + v.val)) C) :=
  bigSigned 12063829 10 0 1 PD_ PM_ XS_ G_ mT (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) mgood (by decide +kernel)
end PEqualNP.Outside.L_meta_19524_aux

theorem PEqualNP.Outside.L_meta_19524 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (12063829 : ℕ).testBit (5 * u.val + v.val)) C) := PEqualNP.Outside.L_meta_19524_aux.result
